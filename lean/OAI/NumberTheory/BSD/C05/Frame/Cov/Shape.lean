module
public import OAI.NumberTheory.BSD.C05.Frame.Param
public import OAI.NumberTheory.BSD.C05.Frame.Cov.World
import Mathlib.Probability.Independence.Integration

noncomputable section
set_option autoImplicit false
namespace OAI.NumberTheory.BSD.GFrame.Cov
open MeasureTheory ProbabilityTheory World

@[expose] public section

abbrev Param (m : ℕ) := Pair (Fin m)

variable {m : ℕ}

def col (i : Fin m) (a b : ℝ) : Param m :=
  (Pi.single i a, Pi.single i b)

theorem J_col (i : Fin m) (a b c d : ℝ) :
    J (col i a b) (col i c d) = a*c - b*d := by
  simp [J,col]

theorem J_col_ne {i j : Fin m} (h : i ≠ j) (a b c d : ℝ) :
    J (col i a b) (col j c d) = 0 := by
  simp [J,col,Ne.symm h]

theorem run_col {ι : Type*} (F : Frame ι m) (i : Fin m) (a b : ℝ) :
    run F (col i a b) = (a • (F i).1, b • (F i).2) := by
  simp [run_def,col,Pi.single_apply]

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]

structure Anchored (W : World Ω) (H : Param m → Param m → RV Ω) : Prop where
  quad : ∀ s n z, Quad (fun t => H s t n z)
  symm : ∀ s t n z, H s t n z = H t s n z
  pos : ∀ w, IsMask w → ∀ s t, J s s = 0 →
    0 ≤ W.lim (fun n z => w n z * H s t n z)
  diag : ∀ s, J s s = 0 → W.lim (H s s) = 0
  orth : ∀ s t, J s s = 0 → s.1 ⬝ᵥ t.1 = 0 → s.2 ⬝ᵥ t.2 = 0 → W.lim (H s t) = 0
  meas : ∀ s t n, Measurable (H s t n)
  int : ∀ s t, W.IntVar (H s t)
  fair : ∀ s t, W.Fair (H s t)
  indep : ∀ i j : Fin m, i ≠ j → ∀ a b c d n, IndepFun
    (H (col i a b) (col i c d) n) (H (col j a b) (col j c d) n) (W.μ n)

namespace Anchored

variable {W : World Ω} {H : Param m → Param m → RV Ω}
variable [Nonempty (Fin m)]

theorem mask_shape (h : Anchored W H) {w : RV Ω} (hw : IsMask w) :
    ∃ u v, ∀ s t,
      W.lim (fun n z => w n z * H s t n z) =
        u * J s t ^ 2 + v * J s s * J t t := by
  have vanish (s t) (hs : J s s = 0) (hv : W.lim (H s t) = 0) :
      W.lim (fun n z => w n z * H s t n z) = 0 := by
    have hc := h.pos _ hw.compl s t hs
    simp_rw [sub_mul, one_mul, lim_sub, hv] at hc
    exact le_antisymm (sub_nonneg.mp hc) (h.pos _ hw s t hs)
  refine Rigidity.shape (fun s t => W.lim (fun n z => w n z * H s t n z)) ?_
    (fun s t => lim_congr fun n z => by rw [h.symm])
    (h.pos _ hw)
    (fun s hs => vanish s s hs (h.diag s hs))
    (fun s t hs hl hr => vanish s t hs (h.orth s t hs hl hr))
  intro s
  exact Quad.map (q := fun t n z => w n z * H s t n z)
    (Quad.pi fun _ => Quad.pi fun _ => (h.quad ..).const_mul _) W.limLinear

theorem shape (h : Anchored W H) :
    ∃ u v, ∀ s t, W.lim (H s t) = u * J s t ^ 2 + v * J s s * J t t := by
  simpa only [one_mul] using h.mask_shape IsMask.one

private theorem center_criterion {X : RV Ω} (hx : W.Fair X) (hi : W.IntVar X)
    (c : ℝ) (hc : W.lim X = c)
    (hw : let w := fun n z => plusMask (X n z - c)
          W.lim (fun n z => w n z * X n z) = W.lim w * W.lim X) :
    W.Tiny (fun n z => X n z - c) := by
  apply (hx.sub (W.fair_const _)).tiny_of_mask (fun n => (hi n).sub (integrable_const _))
  · rw [lim_sub, hc, lim_const, sub_self]
  · simp_rw [mul_sub, lim_sub]
    rw [hw, lim_mul_const, hc, sub_self]

private theorem factor_of_center {X w : RV Ω} (hi : W.IntVar X)
    (hx : W.Tiny (fun n z => X n z - W.lim X)) (hw : IsMask w) :
    W.lim (fun n z => w n z * X n z) = W.lim w * W.lim X := by
  have h := (hw.control_mul hx).lim_zero (hw.int_mul (fun n => (hi n).sub (integrable_const _)))
  simp_rw [mul_sub, lim_sub, lim_mul_const] at h
  exact sub_eq_zero.mp h

private theorem concentrate_col (h : Anchored W H) (i j : Fin m) (ne : i ≠ j)
    (a b c d : ℝ) :
    let X := H (col i a b) (col i c d)
    W.Tiny (fun n z => X n z - W.lim X) := by
  intro X
  let Y := H (col j a b) (col j c d)
  refine center_criterion (h.fair ..) (h.int _ _) _ rfl ?_
  intro w
  have hw : IsMask w := IsMask.plus fun _ => (h.meas ..).sub measurable_const
  have e : W.lim X = W.lim Y := by
    obtain ⟨_,_,s⟩ := h.shape
    simp only [X,Y,s,J_col]
  have e' : W.lim (fun n z => w n z * X n z) = W.lim (fun n z => w n z * Y n z) := by
    obtain ⟨_,_,s⟩ := h.mask_shape hw
    simp only [X,Y,s,J_col]
  rw [e', e]
  have iY : W.IntVar Y := h.int _ _
  refine hw.lim_mul_of_indep (h.fair ..) iY fun n => ?_
  have ind : IndepFun (w n) (Y n) (W.μ n) :=
    (h.indep i j ne a b c d n).comp
      (measurable_plusMask.comp (measurable_id.sub_const (W.lim X))) measurable_id
  unfold avg
  rw [av_eq (hw.int_mul iY n), av_eq (hw.int W n), av_eq (iY n)]
  exact ind.integral_fun_mul_eq_mul_integral (hw.int W n).aestronglyMeasurable
    (iY n).aestronglyMeasurable

omit [Nonempty (Fin m)] in
theorem concentrate (h : Anchored W H) (hm : 2 ≤ m) (s t : Param m) :
    W.Tiny (fun n z => H s t n z - W.lim (H s t)) := by
  let i : Fin m := ⟨0,by omega⟩
  let j : Fin m := ⟨1,by omega⟩
  have ne : i ≠ j := by simp [i,j]
  have : Nonempty (Fin m) := ⟨i⟩
  refine center_criterion (h.fair ..) (h.int _ _) _ rfl ?_
  intro w
  have hw : IsMask w := IsMask.plus fun _ => (h.meas ..).sub measurable_const
  obtain ⟨u,v,e⟩ := h.shape
  obtain ⟨u',v',e'⟩ := h.mask_shape hw
  have read (a b c d : ℝ) :=
    factor_of_center (h.int _ _) (h.concentrate_col i j ne a b c d) hw
  simp only [e,e',J_col] at read
  have eu : u' = W.lim w * u := by linarith only [read 1 1 1 0]
  have ev : v' = W.lim w * v := by linarith only [read 1 0 0 1]
  rw [e', e, eu, ev]
  ring

end Anchored

/-!
## Null control of a nonnegative quadratic

For a single finite instance, a nonnegative quadratic at any allowed point
of a ball is controlled by its values at finitely many allowed null points.
This is used to extend residual estimates after sampling.
-/

def proj (b : Bool) : Param m →ₗ[ℝ] Param m :=
  if b then LinearMap.id else
    { toFun := fun s => (s.1,s.1)
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }

theorem proj_allowed (b : Bool) (s : Param m) : Allowed b (proj b s) := by
  cases b
  · exact Allowed.diag ..
  · exact Allowed.true ..

theorem proj_fix {b : Bool} {s : Param m} (h : Allowed b s) : proj b s = s := by
  cases b
  · exact Prod.ext rfl (h.resolve_left (by decide))
  · rfl

def nullSplit : Bool → Param m →ₗ[ℝ] Param m
  | false =>
    { toFun := fun s => let a := (2:ℝ)⁻¹ • (s.1+s.2); (a,a)
      map_add' := by intros; ext <;> simp <;> ring
      map_smul' := by intros; ext <;> simp <;> ring }
  | true =>
    { toFun := fun s => let a := (2:ℝ)⁻¹ • (s.1-s.2); (a,-a)
      map_add' := by intros; ext <;> simp <;> ring
      map_smul' := by intros; ext <;> simp <;> ring }

theorem nullSplit_add (s : Param m) :
    nullSplit false s + nullSplit true s = s := by
  ext <;> simp [nullSplit] <;> ring

theorem nullSplit_null (d : Bool) (s : Param m) :
    J (nullSplit d s) (nullSplit d s) = 0 := by
  cases d <;> simp [nullSplit,J]
  ring

theorem nullSplit_allowed {b : Bool} {s : Param m} (h : Allowed b s) (d : Bool) :
    Allowed b (nullSplit d s) := by
  rcases h with rfl | h
  · exact Allowed.true ..
  cases d
  · exact Allowed.diag ..
  · right; simp [nullSplit,h]

abbrev NullIndex (m : ℕ) := Bool × QGrid.Index (Param m)

def nullPoint (b : Bool) (i : NullIndex m) : Param m :=
  nullSplit i.1 (proj b (QGrid.point _ i.2))

theorem nullPoint_allowed (b : Bool) (i : NullIndex m) :
    Allowed b (nullPoint b i) :=
  nullSplit_allowed (proj_allowed ..) _

theorem nullPoint_null (b : Bool) (i : NullIndex m) :
    J (nullPoint b i) (nullPoint b i) = 0 :=
  nullSplit_null ..

theorem nullPoint_bounded (m : ℕ) :
    ∃ R, ∀ b (i : NullIndex m), ‖nullPoint b i‖ ≤ R :=
  let ⟨R,h⟩ := Finite.exists_le fun p : Bool × NullIndex m => ‖nullPoint p.1 p.2‖
  ⟨R,fun b i => h (b,i)⟩

theorem bound_of_null {q : Param m → ℝ} (hq : Quad q) (pos : ∀ s, 0 ≤ q s)
    {b : Bool} {B : ℝ} (hB : 0 ≤ B) (hb : ∀ i, q (nullPoint b i) ≤ B)
    {s : Param m} (hs : Allowed b s) {R : ℝ} (hs' : ‖s‖ ≤ R) :
    q s ≤ 4 * QGrid.cost (Param m) R * B := by
  have seg (d : Bool) : q (nullSplit d s) ≤ QGrid.cost (Param m) R * B := by
    rw [← proj_fix hs, ← Real.norm_of_nonneg (pos _)]
    exact ((hq.comp (nullSplit d)).comp (proj b)).bound hB
      (fun i => by rw [Real.norm_of_nonneg (pos _)]; exact hb (d,i)) hs'
  have e := hq.parallelogram (nullSplit false s) (nullSplit true s)
  rw [nullSplit_add] at e
  simp at e
  linarith [seg false, seg true, pos (nullSplit false s - nullSplit true s)]

theorem absorb_null (m : ℕ) (R ε : ℝ) (hε : 0 < ε) :
    ∃ δ > 0, ∀ (b : Bool) (s : Param m), Allowed b s → ‖s‖ ≤ R → ∀ x : ℝ, 0 ≤ x →
      ∀ q : Param m → ℝ, Quad q → (∀ t, 0 ≤ q t) → x ^ 2 ≤ q s + δ →
        (∀ i, q (nullPoint b i) ≤ x * δ + δ) → x ≤ ε := by
  let K := 4 * QGrid.cost (Param m) R
  have kp : 0 < K := mul_pos (by norm_num) (QGrid.cost_pos ..)
  let δ := ε ^ 2 / ((K+1)*(ε+1))
  have dp : 0 < δ := by unfold δ; positivity
  refine ⟨δ,dp,fun b s hs hs' x xp q hq qp hq' hb => ?_⟩
  have h : x ^ 2 ≤ (K+1) * δ * (x+1) := by
    refine hq'.trans ?_
    have hh : q s ≤ K * (x * δ + δ) :=
      bound_of_null hq qp (by positivity) hb hs hs'
    linarith only [hh, mul_nonneg xp dp.le]
  have e : ε ^ 2 = (K+1) * δ * (ε+1) := by unfold δ; field_simp
  have he : (K+1) * δ ≤ ε := by
    by_contra! h
    linarith only [e,hε,mul_lt_mul_of_pos_right h (show 0 < ε+1 by positivity)]
  by_contra! hx
  have hn : 0 < x + ε - (K+1)*δ := by linarith
  linarith only [h,e,mul_pos (sub_pos.mpr hx) hn]

theorem mixed_cancel {b : Bool} {H : Param m → Param m → ℝ} (R δ α κ : ℝ)
    (hδ : 0 ≤ δ) (hκ : b = true → κ = 1)
    (close : ∀ s t, Allowed b s → Allowed b t → ‖s‖ ≤ 2 * R → ‖t‖ ≤ 2 * R →
      |H s t - gram α s t| ≤ δ)
    (s t) (hs : Allowed b s) (ht : Allowed b t) (sR : ‖s‖ ≤ R) (tR : ‖t‖ ≤ R) :
    |κ * mixedRead H s t - H s t| ≤ (|κ| + 1) * δ := by
  have R2 : R ≤ 2 * R := by linarith [norm_nonneg s]
  have lead : κ * gram α s t = gram α s t := by
    cases b
    · simp [gram, hs.null hs, hs.null ht]
    · rw [hκ rfl, one_mul]
  have sm : |mixedRead H s t - gram α s t| ≤ δ := by
    rw [← mixedRead_gram]
    have ha : ‖s+t‖ ≤ 2*R := by linarith [norm_add_le s t]
    have hb : ‖s-t‖ ≤ 2*R := by linarith [norm_sub_le s t]
    unfold mixedRead
    apply abs_le.mpr
    constructor <;> linarith only [hδ,
      abs_le.mp (close _ _ (hs.add ht) (hs.add ht) ha ha),
      abs_le.mp (close _ _ (hs.add ht) (hs.sub ht) ha hb),
      abs_le.mp (close _ _ (hs.sub ht) (hs.add ht) hb ha),
      abs_le.mp (close _ _ (hs.sub ht) (hs.sub ht) hb hb)]
  have km : |κ * mixedRead H s t - gram α s t| ≤ |κ| * δ := by
    rw [← lead, ← mul_sub, abs_mul]
    gcongr
  apply abs_le.mpr
  constructor <;> linarith only [abs_le.mp km, abs_le.mp (close s t hs ht (sR.trans R2) (tR.trans R2))]

end
end OAI.NumberTheory.BSD.GFrame.Cov

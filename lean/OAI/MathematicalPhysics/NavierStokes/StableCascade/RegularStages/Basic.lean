module

import OAI.Analysis.AsymptoticField.NI
import OAI.Analysis.AsymptoticField.Ultrametric
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.RegularStages.Definition
import OAI.Analysis.AsymptoticField.Magnitude
public import Mathlib.Analysis.Normed.Group.Ultra
public import Mathlib.Analysis.Normed.Operator.Prod

/-!
# Calculus of regular stages

Contains chaining, pairing and elementary stages, and identification of
the tangent lift with differentiation. Stability and cost are local to
qualified inputs. See `Arrow.Reg.comp` and `Arrow.Reg.prod`.

The context has a non-Archimedean norm with real values.
-/

open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace StableCascade.RegularStages

open Analysis.AsymptoticField Set
open scoped FastCol

/-! ## Evaluating a run -/

namespace Dot

variable {X Y : Type}

@[simp] theorem rest_val [Zero X] (x : X) : (rest x).val = x := rfl

@[simp] theorem rest_vel [Zero X] (x : X) : (rest x).vel = 0 := rfl

@[simp] theorem l_pair (x : Dot X) (y : Dot Y) : ⦗x, y⦘.l = x := rfl
@[simp] theorem r_pair (x : Dot X) (y : Dot Y) : ⦗x, y⦘.r = y := rfl
@[simp] theorem pair_l_r (p : Dot (X × Y)) : ⦗p.l, p.r⦘ = p := rfl

end Dot

namespace Arrow

variable [Scale] {A B C : VS} {L M : ℝ}

theorem At.ok {f : A ⇝ B} {x y} (h : f.At x y) : f.Ok x.val := h.1
theorem At.run {f : A ⇝ B} {x y} (h : f.At x y) : f.run x = y := h.2

theorem At.val {f : A ⇝ B} {x y} (h : f.At x y) : f.out x.val = y.val :=
  congrArg Dot.val h.run

theorem At.vel {f : A ⇝ B} {x y} (h : f.At x y) : f.push x.val x.vel = y.vel :=
  congrArg Dot.vel h.run

theorem At.unique {f : A ⇝ B} {x y z} (h : f.At x y) (k : f.At x z) : y = z :=
  h.2.symm.trans k.2

theorem At.run_eq {f : A ⇝ B} {x x' y y'} (h : f.At x y) (k : f.At x' y') (e : x = x') :
    y = y' := by subst x'; exact h.unique k

theorem At.val_eq {f : A ⇝ B} {x x' y y'} (h : f.At x y) (k : f.At x' y')
    (e : x.val = x'.val) : y.val = y'.val :=
  h.val.symm.trans ((congrArg f.out e).trans k.val)

theorem At.comp {g : B ⇝ C} {f : A ⇝ B} {x y z} (hg : g.At y z) (hf : f.At x y) :
    (g.comp f).At x z := by
  obtain ⟨hf, rfl⟩ := hf
  exact ⟨⟨hf, hg.ok⟩, hg.run⟩

theorem comp_at_iff {g : B ⇝ C} {f : A ⇝ B} {x z} :
    (g.comp f).At x z ↔ ∃ y, f.At x y ∧ g.At y z := by
  constructor
  · rintro ⟨⟨a, b⟩, h⟩
    exact ⟨_, ⟨a, rfl⟩, b, h⟩
  · rintro ⟨_, hf, hg⟩
    exact hg.comp hf

theorem At.prod {f : A ⇝ B} {g : A ⇝ C} {x y z} (hf : f.At x y) (hg : g.At x z) :
    (f.prod g).At x ⦗y, z⦘ := by
  obtain ⟨hf, rfl⟩ := hf
  obtain ⟨hg, rfl⟩ := hg
  exact ⟨⟨hf, hg⟩, rfl⟩

theorem prod_at_iff {f : A ⇝ B} {g : A ⇝ C} {x p} :
    (f.prod g).At x p ↔ f.At x p.l ∧ g.At x p.r := by
  constructor
  · rintro ⟨⟨a, b⟩, rfl⟩
    exact ⟨⟨a, rfl⟩, b, rfl⟩
  · rintro ⟨a, b⟩
    exact a.prod b

/-! ## Regularity and derivatives -/

/-- Linearization at a point. -/
def d (f : A ⇝ B) (x : A.X) : A.X →L[𝓡] B.X := fderiv 𝓡 f.out x

open Filter Topology in
theorem hasFDerivAt_of_taylor {x : A.X} {f : A.X → B.X} {d : A.X →L[𝓡] B.X}
    (hL : 0 < L)
    (h : ∀ y, ‖y - x‖ ≤ L⁻¹ → ‖f y - f x - d (y - x)‖ ≤ L^2 * ‖y - x‖^2) :
    HasFDerivAt f d x := by
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  have e : ∀ᶠ y in 𝓝 x, L^2 * ‖y - x‖ < c :=
    (show Continuous (fun y => L^2 * ‖y - x‖) by fun_prop).continuousAt.eventually
      (gt_mem_nhds (by simpa))
  filter_upwards [Metric.closedBall_mem_nhds x (inv_pos.mpr hL), e] with y hy hy'
  refine (h y ((dist_eq_norm y x) ▸ show dist y x ≤ _ from hy)).trans ?_
  rw [sq ‖_‖, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hy'.le (norm_nonneg _)

namespace Reg
variable {f : A ⇝ B}

theorem pos (hf : f.Reg L) : 0 < L := zero_lt_one.trans_le hf.one
theorem nonneg (hf : f.Reg L) : 0 ≤ L := hf.pos.le

theorem mono (hf : f.Reg L) (h : L ≤ M) : f.Reg M where
  one := hf.one.trans h
  ni := hf.ni
  safe hx hy := hf.safe hx (hy.trans (inv_anti₀ hf.pos h))
  slope hx := by
    obtain ⟨d, e, n⟩ := hf.slope hx
    exact ⟨d, e, n.trans h⟩
  taylor hx hy := (hf.taylor hx (hy.trans (inv_anti₀ hf.pos h))).trans <|
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hf.nonneg h _) (sq_nonneg _)

open Filter Topology in
theorem small_nhds (hf : f.Reg L) (x : A.X) :
    ∀ᶠ y in 𝓝 x, ‖y - x‖ ≤ L⁻¹ := by
  simp only [← dist_eq_norm]
  exact Metric.closedBall_mem_nhds x (inv_pos.mpr hf.pos)

theorem isOpen (hf : f.Reg L) : IsOpen {x | f.Ok x} :=
  isOpen_iff_mem_nhds.mpr fun x hx =>
    (hf.small_nhds x).mono fun _ => hf.safe hx

private theorem slope' (hf : f.Reg L) {x} (hx : f.Ok x) :
    HasFDerivAt f.out (f.d x) x ∧ f.push x = f.d x ∧ ‖f.d x‖ ≤ L := by
  obtain ⟨D, e, n⟩ := hf.slope hx
  have h : HasFDerivAt f.out D x := by
    apply hasFDerivAt_of_taylor hf.pos
    rw [← e]
    exact fun _ => hf.taylor hx
  rw [d, h.fderiv]
  exact ⟨h, e, n⟩

theorem hasFDerivAt (hf : f.Reg L) {x} (hx : f.Ok x) : HasFDerivAt f.out (f.d x) x :=
  (hf.slope' hx).1

theorem push (hf : f.Reg L) {x} (hx : f.Ok x) : f.push x = f.d x :=
  (hf.slope' hx).2.1

theorem norm_d (hf : f.Reg L) {x} (hx : f.Ok x) : ‖f.d x‖ ≤ L :=
  (hf.slope' hx).2.2

theorem norm_d_apply (hf : f.Reg L) {x} (hx : f.Ok x) (v) :
    ‖f.d x v‖ ≤ L * ‖v‖ :=
  (f.d x).le_of_opNorm_le (hf.norm_d hx) _

theorem norm_push (hf : f.Reg L) {x} (hx : f.Ok x) (v) :
    ‖f.push x v‖ ≤ L * ‖v‖ := by
  rw [hf.push hx]
  exact hf.norm_d_apply hx v

theorem taylor_d (hf : f.Reg L) {x y} (hx : f.Ok x) (hy : ‖y - x‖ ≤ L⁻¹) :
    ‖f.out y - f.out x - f.d x (y - x)‖ ≤ L^2 * ‖y - x‖^2 := by
  rw [← hf.push hx]
  exact hf.taylor hx hy

theorem lip (hf : f.Reg L) {x y} (hx : f.Ok x) (hy : ‖y - x‖ ≤ L⁻¹) :
    ‖f.out y - f.out x‖ ≤ L * ‖y - x‖ := by
  refine um_pass ((hf.taylor hx hy).trans ?_) (hf.norm_push hx _)
  rw [← mul_pow, sq]
  exact mul_le_of_le_one_right (mul_nonneg hf.nonneg (norm_nonneg _))
    ((mul_le_mul_of_nonneg_left hy hf.nonneg).trans_eq (mul_inv_cancel₀ hf.pos.ne'))

private theorem op_bound (T : A.X →L[𝓡] B.X) {H r : ℝ} (hH : 0 ≤ H) (hr : 0 < r)
    (h : ∀ x : A.X, ‖x‖ = r → ‖T x‖ ≤ H * r) : ‖T‖ ≤ H := by
  apply T.opNorm_le_bound hH
  intro x
  by_cases hx : x = 0
  · simp [hx]
  have hx' := norm_pos_iff.mpr hx
  let c : 𝓡 := cpowN (Real.log (r / ‖x‖))
  have hc : ‖c‖ = r / ‖x‖ := (norm_cpowN _).trans (Real.exp_log (div_pos hr hx'))
  have he : ‖c‖ * ‖x‖ = r := by rw [hc, div_mul_cancel₀ _ hx'.ne']
  have hh := h (c • x) (by rwa [norm_smul])
  rw [map_smul, norm_smul, ← he, mul_left_comm H] at hh
  exact le_of_mul_le_mul_left hh (by rw [hc]; exact div_pos hr hx')

/-- Slope stability is automatic. Compare Taylor estimates at x and y on
the ball of radius ‖y - x‖; the two affine approximations agree to
that accuracy throughout the ball. -/
theorem slope_lip (hf : f.Reg L) {x y} (hx : f.Ok x) (hy : ‖y - x‖ ≤ L⁻¹) :
    ‖f.d y - f.d x‖ ≤ L^2 * ‖y - x‖ := by
  by_cases h : y = x
  · simp [h]
  refine op_bound _ (by positivity) (norm_pos_iff.mpr (sub_ne_zero.mpr h)) ?_
  intro v hv
  have hs : ‖y + v - x‖ ≤ ‖y - x‖ := by
    rw [add_sub_right_comm]
    exact um_add le_rfl hv.le
  have hz : ‖f.out (y + v) - f.out y - f.d y v‖ ≤ L^2 * ‖y - x‖^2 := by
    have hm := hf.taylor_d (hf.safe hx hy) (y := y + v) (by rwa [add_sub_cancel_left, hv])
    rwa [add_sub_cancel_left, hv] at hm
  have hn : ‖f.out (y + v) - f.out x - f.d x (y + v - x)‖ ≤ L^2 * ‖y - x‖^2 :=
    (hf.taylor_d hx (hs.trans hy)).trans <|
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hs _) (sq_nonneg _)
  rw [sub_apply, show f.d y v - f.d x v =
      (f.out (y + v) - f.out x - f.d x (y + v - x)) -
      ((f.out y - f.out x - f.d x (y - x)) +
      (f.out (y + v) - f.out y - f.d y v)) by rw [add_sub_right_comm y, map_add]; abel,
    mul_assoc, ← sq]
  exact um_sub hn (um_add (hf.taylor_d hx hy) hz)

/-- Stability of a run (including its tangent). -/
theorem run_lip (hf : f.Reg L)
    {x y u v} (hx : f.Ok x) (hy : ‖y - x‖ ≤ L⁻¹) :
    ‖f.run (y, v) - f.run (x, u)‖ ≤
      max (L * ‖y - x‖) (max (L * ‖v - u‖) (L ^ 2 * ‖y - x‖ * ‖u‖)) := by
  refine max_le_max (hf.lip hx hy) ?_
  change ‖f.push y v - f.push x u‖ ≤ _
  have ok := hf.safe hx hy
  rw [hf.push ok, hf.push hx, ← sub_add_sub_cancel _ (f.d y u), ← map_sub]
  exact um_add' (hf.norm_d_apply ok _)
    (ContinuousLinearMap.le_of_opNorm_le _ (hf.slope_lip hx hy) u)

theorem at_rest (hf : f.Reg L) {x} (hx : f.Ok x) : f.At (.rest x) (.rest (f.out x)) := by
  refine ⟨hx, Prod.ext rfl ?_⟩
  change f.push x 0 = 0
  rw [hf.push hx, map_zero]

theorem rest (hf : f.Reg L) {x y} (h : f.At x y) : f.At (.rest x.val) (.rest y.val) := by
  rw [← h.val]
  exact hf.at_rest h.ok

/-! ## Cumulating prices -/

theorem prod {g : A ⇝ C} (hf : f.Reg L) (hg : g.Reg L) : (f.prod g).Reg L where
  one := hf.one
  ni := (hf.ni.mono (fun _ h => h.1)).prod (hg.ni.mono (fun _ h => h.2))
  safe hx hy := ⟨hf.safe hx.1 hy, hg.safe hx.2 hy⟩
  slope {x} hx := by
    refine ⟨(f.d x).prod (g.d x), ?_, ?_⟩
    · funext v
      exact Prod.ext (congrFun (hf.push hx.1) v) (congrFun (hg.push hx.2) v)
    · rw [ContinuousLinearMap.opNorm_prod]
      exact max_le (hf.norm_d hx.1) (hg.norm_d hx.2)
  taylor hx hy := max_le (hf.taylor hx.1 hy) (hg.taylor hx.2 hy)

theorem comp {g : B ⇝ C} (hg : g.Reg M) (hf : f.Reg L) :
    (g.comp f).Reg (M * L) := by
  have radius := inv_anti₀ hf.pos (le_mul_of_one_le_left hf.nonneg hg.one)
  have small {x y} (hx : f.Ok x) (hy : ‖y - x‖ ≤ (M * L)⁻¹) :
      ‖f.out y - f.out x‖ ≤ M⁻¹ := by
    refine (hf.lip hx (hy.trans radius)).trans <|
      (mul_le_mul_of_nonneg_left hy hf.nonneg).trans ?_
    rw [mul_inv_rev, ← mul_assoc, mul_inv_cancel₀ hf.pos.ne', one_mul]
  constructor
  · exact one_le_mul_of_one_le_of_one_le hg.one hf.one
  · exact hg.ni.comp (hf.ni.mono fun _ h => h.1) (fun _ h => h.2)
  · intro x y hx hy
    exact ⟨hf.safe hx.1 (hy.trans radius), hg.safe hx.2 (small hx.1 hy)⟩
  · intro x hx
    refine ⟨(g.d (f.out x)).comp (f.d x), ?_, ?_⟩
    · funext v
      change g.push (f.out x) (f.push x v) = _
      rw [hf.push hx.1, hg.push hx.2]; rfl
    · exact (ContinuousLinearMap.opNorm_comp_le ..).trans
        (mul_le_mul (hg.norm_d hx.2) (hf.norm_d hx.1) (norm_nonneg _) hg.nonneg)
  · intro x y hx hy
    let d := g.d (f.out x)
    change ‖g.out (f.out y) - g.out (f.out x) - g.push (f.out x) (f.push x (y - x))‖ ≤ _
    rw [hg.push hx.2, mul_pow, mul_assoc,
      ← sub_add_sub_cancel _ (d (f.out y - f.out x)), ← d.map_sub]
    apply um_add
    · refine (hg.taylor_d hx.2 (small hx.1 hy)).trans ?_
      rw [← mul_pow L]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) (hf.lip hx.1 (hy.trans radius)) _) (sq_nonneg _)
    · exact (hg.norm_d_apply hx.2 _).trans
        (mul_le_mul (le_self_pow₀ hg.one (by decide)) (hf.taylor hx.1 (hy.trans radius))
          (norm_nonneg _) (sq_nonneg _))

end Reg

theorem reg_clm (T : A.X →L[𝓡] B.X) (hL : 1 ≤ L) (hni : NearlyInternal T) (h : ‖T‖ ≤ L) :
    (clm T).Reg L where
  one := hL
  ni := hni
  safe _ _ := trivial
  slope _ := ⟨T, rfl, h⟩
  taylor {x y} _ _ := by
    change ‖T y - T x - T (y - x)‖ ≤ _
    rw [map_sub, sub_self, norm_zero]
    positivity

theorem reg_id : (id : A ⇝ A).Reg 1 :=
  reg_clm (ContinuousLinearMap.id _ _) le_rfl NearlyInternalOn.id ContinuousLinearMap.norm_id_le

theorem reg_fst : (fst : A ×ₚ B ⇝ A).Reg 1 :=
  reg_clm (A := A ×ₚ B) (ContinuousLinearMap.fst _ _ _) le_rfl NearlyInternalOn.id.fst
    (ContinuousLinearMap.norm_fst_le ..)

theorem reg_snd : (snd : A ×ₚ B ⇝ B).Reg 1 :=
  reg_clm (A := A ×ₚ B) (ContinuousLinearMap.snd _ _ _) le_rfl NearlyInternalOn.id.snd
    (ContinuousLinearMap.norm_snd_le ..)

theorem reg_const (b : B.X) : (const b : A ⇝ B).Reg 1 where
  one := le_rfl
  ni := NearlyInternalOn.const _
  safe _ _ := trivial
  slope _ := ⟨0, rfl, by simp⟩
  taylor _ _ := by
    change ‖b - b - 0‖ ≤ _
    rw [sub_self, sub_zero, norm_zero]
    positivity

theorem Reg.fst {f : A ⇝ B ×ₚ C} (hf : f.Reg L) : (fst.comp f).Reg L := by
  simpa only [one_mul] using reg_fst.comp hf

theorem Reg.snd {f : A ⇝ B ×ₚ C} (hf : f.Reg L) : (snd.comp f).Reg L := by
  simpa only [one_mul] using reg_snd.comp hf

/-- Replace the qualification by any stronger stable condition. -/
theorem Reg.withGate {f : A ⇝ B} (hf : f.Reg L) (P : A.X → Prop)
    (ok : ∀ {x}, P x → f.Ok x)
    (safe : ∀ {x y}, P x → ‖y - x‖ ≤ L⁻¹ → P y) :
    Reg { f with Ok := P } L where
  one := hf.one
  ni := hf.ni.mono fun _ => ok
  safe := safe
  slope h := hf.slope (ok h)
  taylor h := hf.taylor (ok h)

/-- Restrict an arrow by extra qualifications. -/
def restrict (f : A ⇝ B) (P : A.X → Prop) : A ⇝ B :=
  { f with Ok := fun x => f.Ok x ∧ P x }

theorem Reg.restrict {f : A ⇝ B} (hf : f.Reg L) {P : A.X → Prop}
    (hp : ∀ {x y}, f.Ok x → P x → ‖y - x‖ ≤ L⁻¹ → P y) :
    (f.restrict P).Reg L :=
  hf.withGate _ (fun h => h.1) (fun hx hy => ⟨hf.safe hx.1 hy, hp hx.1 hx.2 hy⟩)

/-! ## Checking near-internality -/

section NI

/-- A nearly internal normalization of vectors. -/
private theorem exists_mag (A : VS) (bp : 0 < L) :
    ∃ m : A.X → 𝓡, NearlyInternal m ∧ (∀ v, m v ≠ 0) ∧ ∀ v, ‖(m v)⁻¹ • v‖ ≤ L⁻¹ := by
  obtain ⟨_, _, _⟩ := ModelVectorSpace.exists_norm (Z := A.X) (Z₀ := A.raw)
  let c := cpowN (Real.log L)
  have eq : ‖c‖ = L := (norm_cpowN _).trans (Real.exp_log bp)
  have ne v : c * (cmag (v : A.X) + 1) ≠ 0 :=
    mul_ne_zero (norm_pos_iff.mp (eq.symm ▸ bp))
      (add_pos_of_nonneg_of_pos (cmag_nonneg _) one_pos).ne'
  refine ⟨_, (NearlyInternalOn.const _).mul (ni_cmag.add (.const _)), ne, fun v => ?_⟩
  rw [norm_smul, norm_inv, inv_mul_le_iff₀ (norm_pos_iff.mpr (ne v)),
    norm_mul, eq, mul_right_comm, mul_inv_cancel₀ bp.ne', one_mul]
  exact norm_mono_cmag (le_add_of_nonneg_right zero_le_one)

variable {I : Type} {I₀ : RepresentativeSequence Type} [Model I I₀]

/-- Joint near-internality of output implies that of tangents. -/
theorem ni_run_family [Nonempty I] {f : I → A ⇝ B}
    (hf : ∀ i, (f i).Reg L)
    (hn : NearlyInternalOn (fun p : A.X × I => (f p.2).out p.1) {p | (f p.2).Ok p.1}) :
    NearlyInternalOn (fun p : Dot A.X × I => (f p.2).run p.1) {p | (f p.2).Ok p.1.1} := by
  have u := hf Classical.ofNonempty
  obtain ⟨m, hm, ne, hw⟩ := exists_mag A u.pos
  let w v := (m v)⁻¹ • v
  have ni : NearlyInternal w := (hm.inv fun _ _ => ne _).smul NearlyInternalOn.id

  let s := {p : Dot A.X × I | (f p.2).Ok p.1.1}
  refine (hn.comp (NearlyInternalOn.id.fst.fst.prod NearlyInternalOn.id.snd) (fun _ h => h)).prod ?_
  suffices k : NearlyInternalOn (fun p => (f p.2).d p.1.1 (w p.1.2)) s by
    refine ((hm.after NearlyInternalOn.id.fst.snd).smul k).congr ?_
    rintro ⟨⟨x, v⟩, i⟩ hx
    change (f i).push x v = m v • (f i).d x ((m v)⁻¹ • v)
    rw [(hf i).push hx, ← map_smul, smul_inv_smul₀ (ne v)]

  have shift x v {t : 𝓡} (ht : ‖t‖ < 1) : ‖x + t • w v - x‖ ≤ L⁻¹ := by
    rw [add_sub_cancel_left, norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.le).trans (hw v)
  refine ni_limit_secant (A := L^2)
    (f := fun p t => (f p.2).out (p.1.1 + t • w p.1.2)) ?_ ?_
  · exact fun t ht => hn.comp ((NearlyInternalOn.id.fst.fst.add
      ((NearlyInternalOn.const _).smul (ni.after NearlyInternalOn.id.fst.snd))).prod
        NearlyInternalOn.id.snd)
      (fun p h => (hf p.2).safe h (shift _ _ ht))
  · rintro ⟨⟨x, v⟩, i⟩ hx t ht
    have h := (hf i).taylor_d hx (shift x v ht)
    rw [add_sub_cancel_left, map_smul, norm_smul] at h
    rw [zero_smul, add_zero, mul_comm]
    exact h.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      (mul_le_of_le_one_right (norm_nonneg _) ((hw v).trans (inv_le_one_of_one_le₀ u.one))) _)
      (sq_nonneg _))

end NI

theorem Reg.ni_run {f : A ⇝ B} (hf : f.Reg L) :
    NearlyInternalOn f.run {p | f.Ok p.val} :=
  (ni_run_family (f := fun _ : 𝓡 => f) (fun _ => hf)
    (hf.ni.comp NearlyInternalOn.id.fst fun _ h => h)).comp
      (NearlyInternalOn.id.prod (.const 0)) fun _ h => h

theorem Reg.ni_push {f : A ⇝ B} (hf : f.Reg L) :
    NearlyInternalOn (fun p : A.X × A.X => f.push p.1 p.2) {p | f.Ok p.1} :=
  hf.ni_run.snd

theorem Reg.ni_d {f : A ⇝ B} (hf : f.Reg L) {x} (hx : f.Ok x) : NearlyInternal (f.d x) := by
  rw [← hf.push hx]
  exact hf.ni_push.comp ((NearlyInternalOn.const x).prod NearlyInternalOn.id) fun _ _ => hx

/-!
## Arithmetic as stages

* `lin`: stage constructed from a linear function (need not bundle the function as CLM)
* `bi R`: from a bilinear function (on inputs bounded by R)
* add, sub, smul
* Adding outputs on arrows from the same domain
-/

variable {R : ℝ}

/-- Like `clm`, without bundling. -/
def lin (f : A.X → B.X) : A ⇝ B where
  Ok _ := True
  out := f
  push _ := f

/-- A linear function of price L. -/
structure Lin (A B : VS) (f : A.X → B.X) (L : ℝ) : Prop where
  one : 1 ≤ L
  ni : NearlyInternal f
  bound x : ‖f x‖ ≤ L * ‖x‖
  add x y : f (x + y) = f x + f y
  smul (c : 𝓡) x : f (c • x) = c • f x

/-- To prove the slope clause of Reg, one only needs linearity and boundedness. -/
theorem exists_clm (A B : VS) {f : A.X → B.X} (hL : 0 ≤ L)
    (hadd : ∀ x y, f (x + y) = f x + f y) (hsmul : ∀ (c : 𝓡) x, f (c • x) = c • f x)
    (bound : ∀ x, ‖f x‖ ≤ L * ‖x‖) :
    ∃ d : A.X →L[𝓡] B.X, f = d ∧ ‖d‖ ≤ L := by
  let g : A.X →ₗ[𝓡] B.X := ⟨⟨f, hadd⟩, hsmul⟩
  exact ⟨g.mkContinuous L bound, rfl, ContinuousLinearMap.opNorm_le_bound _ hL bound⟩

theorem Lin.reg {f} (hf : Lin A B f L) : (lin f).Reg L := by
  obtain ⟨d, rfl, h⟩ := exists_clm A B (zero_le_one.trans hf.one) hf.add hf.smul hf.bound
  exact reg_clm d hf.one hf.ni h

theorem lin_clm (T : A.X →L[𝓡] B.X) (hL : 1 ≤ L) (hni : NearlyInternal T) (h : ‖T‖ ≤ L) :
    Lin A B T L :=
  ⟨hL, hni, T.le_of_opNorm_le h, map_add T, map_smul T⟩

namespace Lin

/-- Extract linearity/price from a tangent. -/
private theorem tangent {r : A ⇝ B} (hr : r.Reg L) (h : r.Ok 0) :
    Lin A B (r.push 0) L := by
  rw [hr.push h]
  exact lin_clm _ hr.one (hr.ni_d h) (hr.norm_d h)

theorem through {f g} (hf : Lin A B f 1) (hg : Lin B C g L) :
    Lin A C (fun x => g (f x)) L :=
  mul_one L ▸ tangent (hg.reg.comp hf.reg) ⟨trivial, trivial⟩

theorem pair {f g} (hf : Lin A B f L) (hg : Lin A C g L) :
    Lin A (B ×ₚ C) (fun x => (f x, g x)) L :=
  tangent (hf.reg.prod hg.reg) ⟨trivial, trivial⟩

theorem wire (A : VS) : Lin A A (fun x => x) 1 := tangent reg_id trivial

theorem fst {f} (hf : Lin A (B ×ₚ C) f L) : Lin A B (fun x => (f x).1) L :=
  tangent hf.reg.fst ⟨trivial, trivial⟩

theorem snd {f} (hf : Lin A (B ×ₚ C) f L) : Lin A C (fun x => (f x).2) L :=
  tangent hf.reg.snd ⟨trivial, trivial⟩

theorem zero : Lin A B (fun _ => 0) 1 :=
  tangent (reg_const 0) trivial

theorem sub {f} (hf : Lin A B f L) (x y) : f (x - y) = f x - f y := by
  rw [eq_sub_iff_add_eq, ← hf.add, sub_add_cancel]

theorem le {f} (hf : Lin A B f 1) (x) : ‖f x‖ ≤ ‖x‖ :=
  (hf.bound x).trans_eq (one_mul _)

end Lin

/-- Stage for a bilinear operation, qualified on the closed ball of radius R. -/
def bi (R : ℝ) (f : A.X → B.X → C.X) : A ×ₚ B ⇝ C where
  Ok x := ‖x‖ ≤ R
  out x := f x.1 x.2
  push x v := f v.1 x.2 + f x.1 v.2

/-- A bilinear function of price L. -/
structure Bi (A B C : VS) (f : A.X → B.X → C.X) (L : ℝ) : Prop where
  one : 1 ≤ L
  ni : NearlyInternal (Function.uncurry f)
  bound x y : ‖f x y‖ ≤ L * ‖x‖ * ‖y‖
  add_left x z y : f (x + z) y = f x y + f z y
  add_right x y z : f x (y + z) = f x y + f x z
  smul_left (c : 𝓡) x y : f (c • x) y = c • f x y
  smul_right (c : 𝓡) x y : f x (c • y) = c • f x y

theorem Bi.quadratic {f} (hf : Bi A B C f L) (x y : A.X × B.X) :
    f y.1 y.2 - f x.1 x.2 - (f (y.1 - x.1) x.2 + f x.1 (y.2 - x.2)) =
      f (y.1 - x.1) (y.2 - x.2) := by
  have e := hf.add_left (y.1 - x.1) x.1 (y.2 - x.2 + x.2)
  rw [hf.add_right (y.1 - x.1), hf.add_right x.1, sub_add_cancel, sub_add_cancel] at e
  rw [e]
  abel

theorem Bi.reg {f} (hf : Bi A B C f L) (hR : 1 ≤ R) : (bi R f).Reg (L * R) := by
  have p := one_le_mul_of_one_le_of_one_le hf.one hR
  have l := zero_le_one.trans hf.one
  have r := zero_le_one.trans hR
  constructor
  · exact p
  · exact hf.ni.mono (Set.subset_univ _)
  · intro x y hx hy
    exact um_transfer hx hy ((inv_le_one_of_one_le₀ p).trans hR)
  · intro x hx
    apply exists_clm _ _ (zero_le_one.trans p)
    · intro u v
      change f (u.1 + v.1) x.2 + f x.1 (u.2 + v.2) = _
      rw [hf.add_left, hf.add_right, add_add_add_comm]
      rfl
    · intro c v
      change f (c • v.1) x.2 + f x.1 (c • v.2) = _
      rw [hf.smul_left, hf.smul_right, ← smul_add]
      rfl
    · intro v
      change ‖f v.1 x.2 + f x.1 v.2‖ ≤ _
      refine um_add ((hf.bound ..).trans ?_) ((hf.bound ..).trans ?_)
      · rw [mul_right_comm L]
        exact mul_le_mul (mul_le_mul_of_nonneg_left ((norm_snd_le x).trans hx) l)
          (norm_fst_le v) (norm_nonneg _) (mul_nonneg l r)
      · exact mul_le_mul (mul_le_mul_of_nonneg_left ((norm_fst_le x).trans hx) l)
          (norm_snd_le v) (norm_nonneg _) (mul_nonneg l r)
  · intro x y _ _
    change ‖f y.1 y.2 - f x.1 x.2 - (f (y.1 - x.1) x.2 + f x.1 (y.2 - x.2))‖ ≤ _
    rw [hf.quadratic, sq ‖_‖, ← mul_assoc]
    refine (hf.bound ..).trans ?_
    have h : L ≤ (L * R)^2 :=
      (le_mul_of_one_le_right l hR).trans (le_self_pow₀ p (by decide))
    exact mul_le_mul (mul_le_mul h (norm_fst_le (y - x)) (norm_nonneg _) (sq_nonneg _))
      (norm_snd_le (y - x)) (norm_nonneg _) (by positivity)

theorem bi_clm (T : A.X →L[𝓡] B.X →L[𝓡] C.X) (hL : 1 ≤ L)
    (hni : NearlyInternal (fun p : A.X × B.X => T p.1 p.2)) (h : ‖T‖ ≤ L) :
    Bi A B C (fun x y => T x y) L where
  one := hL
  ni := hni
  bound x y := (T x).le_of_opNorm_le (T.le_of_opNorm_le h x) y
  add_left _ _ _ := by rw [map_add]; rfl
  add_right _ _ _ := map_add ..
  smul_left _ _ _ := by rw [map_smul]; rfl
  smul_right _ _ _ := map_smul ..

theorem bi_smul (A : VS) : Bi VS.r A A (· • ·) 1 where
  one := le_rfl
  ni := NearlyInternalOn.id.fst.smul NearlyInternalOn.id.snd
  bound x y := by rw [one_mul, norm_smul]
  add_left := add_smul
  add_right := smul_add
  smul_left := smul_assoc
  smul_right c a v := smul_comm a c v

def smul (R : ℝ) : VS.r ×ₚ A ⇝ A := bi R (· • ·)

theorem reg_smul (hR : 1 ≤ R) : (smul R : VS.r ×ₚ A ⇝ A).Reg R := by
  simpa only [smul, one_mul] using (bi_smul A).reg hR

def add : A ×ₚ A ⇝ A := lin (fun p => p.1 + p.2)

theorem lin_add (A : VS) : Lin (A ×ₚ A) A (fun p => p.1 + p.2) 1 where
  one := le_rfl
  ni := NearlyInternalOn.id.fst.add NearlyInternalOn.id.snd
  bound p := by rw [one_mul]; exact IsUltrametricDist.norm_add_le_max ..
  add _ _ := add_add_add_comm ..
  smul _ _ := (smul_add ..).symm

theorem lin_sub (A : VS) : Lin (A ×ₚ A) A (fun p => p.1 - p.2) 1 where
  one := le_rfl
  ni := NearlyInternalOn.id.fst.sub NearlyInternalOn.id.snd
  bound p := by
    rw [one_mul]
    exact um_sub_max ..
  add _ _ := add_sub_add_comm ..
  smul _ _ := (smul_sub ..).symm

theorem reg_add : (add : A ×ₚ A ⇝ A).Reg 1 := (lin_add _).reg

section output

variable {f g : A ⇝ B}

theorem reg_congr {f g : A ⇝ B} (hf : f.Reg L)
    (ok : ∀ x, g.Ok x ↔ f.Ok x) (out : g.out = f.out) (push : g.push = f.push) :
    g.Reg L := by
  have e : g = f := by
    have ok' : g.Ok = f.Ok := funext fun x => propext (ok x)
    cases f
    cases g
    cases ok'
    cases out
    cases push
    rfl
  exact e.symm ▸ hf

def plus (f g : A ⇝ B) : A ⇝ B where
  Ok x := f.Ok x ∧ g.Ok x
  out x := f.out x + g.out x
  push x v := f.push x v + g.push x v

theorem Reg.plus (hf : f.Reg L) (hg : g.Reg L) : (f.plus g).Reg L :=
  reg_congr ((reg_add.comp (hf.prod hg)).mono (one_mul _).le)
    (fun _ => ⟨fun h => ⟨h, trivial⟩, fun h => h.1⟩) rfl rfl

end output

end Arrow
end StableCascade.RegularStages

end

end OAI.MathematicalPhysics.NavierStokes

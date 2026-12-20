module

public import OAI.NumberTheory.BSD.C05.Grid.Probe.Pattern
public import OAI.NumberTheory.BSD.C05.Grid.Sect.Volume
public import OAI.NumberTheory.BSD.C05.Grid.Pair.CoordCap

/-!
# Probe test satisfies trial specification
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace OAI.NumberTheory.BSD.C05.Probe

open ShaFiniteness Stage
open Pattern

variable {L m : ℝ} {C : Stage} {M : MarkAlg} {k : C.Scalars Kalg}
variable {d : GDiag M Ax C}

lemma Mask.cap_face (hL : 0 < L) (u : Mask) (A : Mat) :
    (Face.coord (fun i => if u.free i then 0 else L)).cap (L • A) = L^2 * u.cap A := by
  cases u with
  | point =>
    change (Face.coord (fun _ => L)).cap _ = _ * 1
    rw [Face.cap_coord_pos (fun _ => hL)]
    simp
  | plane =>
    change (Face.coord 0).cap _ = _ * A.delta
    rw [Face.coord_zero, Face.cap_bot, Herm.delta_smul hL.le]
    simp
  | curve i =>
    let t (j : Fin 2) := if (curve i).free j then 0 else L
    have e j (hj : j ≠ i) : t j = L := by simp [t, free, Ne.symm hj]
    have hi : t i ≤ 0 := by simp [t, free]
    change (Face.coord t).cap _ = _ * max _ _
    have w : ∏ j ∈ Finset.univ.erase i, t j = L := by
      rw [Finset.prod_congr rfl (show ∀ j ∈ _, t j = L from fun j hj => e j (Finset.mem_erase.mp hj).1)]
      simp
    rw [Face.cap_coord_except_one hi (fun j hj => hL.trans_eq (e j hj).symm), w,
        Herm.smul_apply, sq, mul_assoc, mul_max_of_nonneg (A i i) _ hL.le, mul_zero]
    rfl

lemma Pattern.cap_face (hL : 0 < L) (p : Pattern) (X) :
    (p.face L).cap (L • X) = L^4 * p.cap X := by
  rw [DFace.cap, cap]
  change Face.cap (Face.coord _) (L • _) * Face.cap (Face.coord _) (L • _) = _
  rw [Mask.cap_face hL, Mask.cap_face hL]
  ring

lemma chart [SectionAPI] [C.Full] (hd : d.Grid k m) (hL : 0 < L) : Chart d hL where
  cap := Pattern.cap_face hL
  inject p _ hx := hd.eval_injective (show (p.face L).Large _ (root.face L) from
    (DFace.large_coord_iff (t := fun _ _ => L) (subset_root p) (fun _ _ => hL)).mpr
      fun b i _ => mul_le_of_le_one_right hL.le (hx b i).2)
  has := hd.hasSections

/-! ## Freezing -/

section
variable {ι κ σ : Bool → Type} [∀ b, Finite (ι b)] [∀ b, Finite (κ b)] [∀ b, Finite (σ b)]

lemma leftWidth_eq_res (e : DEquiv (DSum ι κ) σ) (W : DWidth σ) :
    e.toIso.leftWidth W = W.res e.toInc.left := by
  unfold DIso.leftWidth
  have h := congrArg (DWidth.res · e.toInc) (W.lift_symm' e.toIso)
  rw [e.toIso_toEmb, DWidth.lift_pad, DWidth.res_pad] at h
  rw [h]
  rfl

lemma frame_grid (s : DSplit ι κ σ) {a : DFace ι → Prop} {b : DFace σ → Prop}
    {D : Diagram M σ b C} (hd : D.Grid k m) {p : DFace κ} (hp : p.Point)
    (V : DWidth κ) (h : ∀ f, a f → b (s.joinFace f p)) :
    (D.reframe (s.frame p V h)).Grid k (m * s.factor p) where
  toReg := hd.toReg.reframe (s.frame_valid ..)
  nonneg := mul_nonneg hd.nonneg (mul_nonneg s.scale_pos.le p.b_pos.le)
  vol f W := by
    refine (hd.vol ⟨_,h _ f.prop⟩ (s.joinWidth W V)).trans ?_
    rw [s.cap_joinFace, hp.cap, DIso.factor]
    ring

namespace Rooted

variable {I : Type} [Fintype I]

lemma freeze_star (s : DSplit ι κ σ) {p : DFace κ} (hp : p.Point)
    (r : Rooted ι I) (q : Rooted σ I)
    (h : s.joinFace r.root.val p = q.root.val)
    (hl : ∀ i, s.joinFace (r.leaf i).val p = (q.leaf i).val) :
    r.star.freeze s hp = q.star := by
  unfold DTest.freeze DTest.push star test
  congr 1
  · funext c
    cases c
    · exact Subtype.ext (hl _)
    · exact Subtype.ext h
  · exact funext fun _ => Subtype.ext h

lemma vol_le_star (r : Rooted ι I) {D : GDiag M ι C} {W}
    (hi : Function.Injective (D.seval r.root bot_le W)) :
    D.vol ⊥ W ≤ r.star.vol D W := by
  let f := r.star.proj D W (.inr ())
  rw [← seval_len hi]
  refine le_trans (HeckeWeil.AR.len_mono ?_) (f.len_map_le ⊤)
  intro x hx
  obtain ⟨z,hz⟩ := (r.mem_outputs (d := D) (W := W) (fun _ (_ : Unit) => 1)
      (fun _ => x)).mpr (fun i => by simpa using r.seval_le (i := i) bot_le hx)
  exact Obj.Hom.mem_range.mpr ⟨z, congrFun hz ()⟩

end Rooted
end

/-! ## Frozen test -/

namespace Line

def point (L : ℝ) : DFace Line := .coord (fun _ _ => L)

def edge (L : ℝ) (b : Bool) : DFace Line := .coord (fun c _ => if c = b then 0 else L)

lemma point_isPoint (hL : 0 < L) : (point L).Point :=
  DFace.point_coord.mpr fun _ _ => hL

lemma edge_cuts (hL : 0 < L) (b) :
    (edge L b).Cuts (point L) (.coord b (index b)) L := by
  apply DFace.cuts_coord _ hL
  · cases b <;> rintro ⟨⟩ h <;> exact (h rfl).elim
  · intro c h; simp [h]
  · simp

lemma edge_curve (hL : 0 < L) (b) : (edge L b).Curve := by
  rw [DFace.Curve, ← (edge_cuts hL b).dim, show (point L).dim = 0 from point_isPoint hL]

@[implicit_reducible]
def rays (hL : 0 < L) : Rooted Line Bool where
  root := ⟨point L,(point_isPoint hL).tiny⟩
  leaf b := ⟨edge L b,(edge_curve hL b).tiny⟩
  reach b := (edge_cuts hL b).le

lemma rays_freeze (hL : 0 < L) :
    (rays hL).star.freeze split (point_isPoint hL) =
      ((quad hL).two (false,0) (true,0)).star := by
  apply Rooted.freeze_star
  · exact combine.joinFace_coord (fun _ _ => rfl) (fun _ _ => rfl)
  · intro b
    have e : cond b (true,(0 : Fin 2)) (false,0) = (b,0) := by cases b <;> rfl
    change split.joinFace _ _ = (leaf (cond b _ _)).face L
    rw [e]
    apply combine.joinFace_coord
    · intro c i; cases b <;> cases c <;> rfl
    · intro c i; cases b <;> cases c <;> rfl

lemma factor_point (hL : 0 < L) : split.factor (point L) = L^2 := by
  let : ∀ b, Fintype (Line b)
    | false => inferInstanceAs (Fintype Unit)
    | true => inferInstanceAs (Fintype Unit)
  rw [DIso.factor, split_scale, one_mul, point, DFace.b_coord_pos (fun _ _ => hL)]
  change (∏ _ : Unit, L) * (∏ _ : Unit, L) = _
  simp [sq]

lemma point_large (hL : 0 < L) {W} (hw : ∀ b, atColor b W ≤ L) :
    (⊥ : DFace Line).Large W (point L) := by
  rw [← DFace.coord_zero]
  apply DFace.large_coord (fun _ _ => hL)
  · intro b i h; exact (lt_irrefl (0 : ℝ) h).elim
  · intro b i _; cases b <;> cases i <;> exact hw _

end Line

@[implicit_reducible] def trial (hL : 0 < L) : Trial where
  test := (quad hL).score
  point := Line.point L
  isPoint := Line.point_isPoint hL

private lemma calc_score {s t r a c : ℝ} (hL : 0 < L) (hm : 0 < m)
    (hs : s + t ≤ m * L^4 * (c+a)) (ht : r * (L^2 * a) ≤ t)
    (hr : r ≤ m * L^2) (ha : a ≤ 1) :
    (s - m * (L^4 * c)) / m * (L^4)⁻¹ ≤ 1 - r / (m * L^2) := by
  have h : (m * L^2 - r) * (L^2 * a) ≤ (m * L^2 - r) * L^2 :=
    mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (sq_nonneg _) ha) (sub_nonneg.mpr hr)
  rw [← div_eq_mul_inv, div_div, div_le_iff₀ (by positivity),
      one_sub_div (by positivity), show m*L^4 = (m*L^2)*L^2 by ring, ← mul_assoc _ _ (L^2),
      div_mul_cancel₀ _ (by positivity)]
  linear_combination hs + ht + h

variable [SectionAPI] [C.Full]

lemma trial_ok (hL : 0 < L) (X : DWidth Ax)
    (hx : ∀ b, OpenBox (X b)) (hw : ∀ b, 1 ≤ L * X b 0 0) :
    ((trial hL).probe L X).OK M k := by
  intro d m hd hm
  have dx := fun b => (hx b).box.diagOK 0
  let D := d.freeze split (Line.point_isPoint hL) 0
  have hD : D.Grid k (m * L^2) := by
    rw [← Line.factor_point hL]
    exact frame_grid split hd.toGrid (Line.point_isPoint hL) 0 _
  rw [freq, show ((trial hL).probe L X).factor = L^2 from Line.factor_point hL]
  refine calc_score hL hm ((chart hd.toGrid hL).upper hd.toGrid hd.ortho hx) ?_
    (hD.rvol_le ⊥ 1) ((mul_le_of_le_one_left (dx _).1 (dx _).2).trans (dx _).2)
  let W := focus (L • X)
  have e b : Line.atColor b W = L * X b 0 0 := focus_at _ _
  have ec : (⊥ : DFace Line).cap W = L^2 * (X false 0 0 * X true 0 0) := by
    rw [DFace.cap_bot, Line.delta_full W (fun b => by rw [e]; exact zero_le_one.trans (hw b)),
        e, e]
    ring
  rw [← ec]
  have hw1 : 1 ≤ W := Line.le fun b => by rw [Line.at_one, e]; exact hw b
  apply le_trans (mul_le_mul_of_nonneg_right (hD.rvol_monotone ⊥ hw1) (DFace.cap_nonneg _ _))
  rw [hD.rvol_mul_cap, ← Line.rays_freeze]
  have he : split.leftWidth (L • X) = W := leftWidth_eq_res combine _
  rw [← DTest.vol_freeze_eq _ hd.toGrid split _ 0 he]
  exact (Line.rays hL).vol_le_star <| hD.eval_injective <| Line.point_large hL fun b =>
    by rw [e]; exact mul_le_of_le_one_right hL.le (dx b).2

lemma trial_spec (hL : 0 < L) : (trial hL).Spec L M k where
  ample _ hx _ hd full := by simpa only [one_mul, trial] using (chart hd hL).lower hd full hx
  ok := trial_ok hL
  bound X r hr hx d hd := by
    apply ((chart hd hL).score_le hd hr hx).trans
    rw [one_mul, mul_left_comm]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (by norm_num) (zero_le_one.trans hr)) (by positivity)

end OAI.NumberTheory.BSD.C05.Probe

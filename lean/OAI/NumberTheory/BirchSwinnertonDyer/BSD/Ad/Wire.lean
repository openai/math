module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Macro.GridDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.MarchDef
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Macro.Roll.March
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.MultiCost
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Pad.ShearCost
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Pad.NodeFacts

/-!
# Complex wire calculus

Thin interface over the real label calculus, including the matrix
of arrows criterion and the lead-from-dilation rule.

Wire sense (dual to label): an identity matrix is an arrow `x → y`
iff `x ≤ y`. Frame and arrow matrices are both given in wire sense.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad

open _root_.Matrix Matrix _root_.Filter Filter

variable {α β γ : Type} [Fintype α] [DecidableEq α]
  [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ]
variable {S : World} {ι : Type} {e : Macro ι} {I J : Span}

private lemma frames (f : Matrix β α ℂ) {g : Matrix α α ℂ} (h : Matrix β β ℂ)
    (hg : IsUnit g) :
    labels g * rMat (h⁻¹ * f * g)ᵀ = rMat fᵀ * labels h := by
  unfold labels
  rw [← rMat_mul, ← rMat_mul, ← transpose_mul, ← transpose_mul,
    Matrix.mul_assoc, SqMat.mul_inv hg, Matrix.mul_one]

namespace World.Pad

variable (x : S.Pad I (α × Fin 2)) (y : S.Pad I (β × Fin 2))

lemma wireCost_turn (f : Matrix β α ℂ) {g : Matrix α α ℂ} {h : Matrix β β ℂ}
    (hg : IsUnit g) (hh : IsUnit h) :
    (x.turn g).wireCost f (y.turn h) = x.wireCost (h⁻¹ * f * g) y :=
  shearCost_frame y x (labels_det hh) (labels_det hg) (frames _ _ hg)

lemma wireCost_multi (x : α → S.Pad I (Fin 2)) (y : β → S.Pad I (Fin 2))
    (f : Matrix β α ℂ) :
    (multi x).wireCost f (multi y) ≤
      ∑ a, ∑ b, (y b).shearCost (rMul (f b a)) (x a) :=
  shearCost_multi y x (rMat fᵀ)

lemma wireCost_turn_multi (x : α → S.Pad I (Fin 2)) (y : β → S.Pad I (Fin 2))
    (f : Matrix β α ℂ) {g : Matrix α α ℂ} {h : Matrix β β ℂ}
    (hg : IsUnit g) (hh : IsUnit h) :
    ((multi x).turn g).wireCost f ((multi y).turn h) ≤
      ∑ a, ∑ b, (y b).shearCost (rMul ((h⁻¹ * f * g) b a)) (x a) := by
  rw [wireCost_turn _ _ _ hg hh]
  exact wireCost_multi ..

end World.Pad

namespace Macro.Roll

section

variable {x x' : e.Roll I (α × Fin 2)} {y y' : e.Roll I (β × Fin 2)}
  {f f' : ι → Matrix β α ℂ}

/-- Label formulation; can use e.g. `Arrow.restrict`. -/
lemma Leads.arrow (p : x.Leads f y) : y.Arrow (fun i => rMat (f i)ᵀ) x := p

lemma Leads.congr (p : x.Leads f y) (h : f =ᶠ[e.filter] f') : x.Leads f' y :=
  p.arrow.congr (h.mono fun _ hi => by simp only [hi])

lemma Leads.mono (p : x.Leads f y)
    (hx : x'.full ≤ x.full) (hy : y.full ≤ y'.full) :
    x'.Leads f y' :=
  p.arrow.mono hy hx

lemma leads_zero : x.Leads 0 y := by
  simp only [Leads, Pi.zero_apply, transpose_zero, rMat_zero]
  exact arrow_zero y x

@[simp] lemma leads_one : x.Leads 1 x' ↔ x.full ≤ x'.full := by
  simp only [Leads, Pi.one_apply, transpose_one, rMat_one]
  exact arrow_one

lemma Leads.add (p : x.Leads f y) (q : x.Leads f' y) : x.Leads (f+f') y :=
  (p.arrow.add q.arrow).congr (.of_forall fun _ => by simp [rMat_add])

lemma Leads.neg (p : x.Leads f y) : x.Leads (-f) y :=
  p.arrow.neg.congr (.of_forall fun _ => by simp [rMat_neg])

lemma Leads.sub (p : x.Leads f y) (q : x.Leads f' y) : x.Leads (f-f') y := by
  rw [sub_eq_add_neg]
  exact p.add q.neg

lemma Leads.comp {k : ι → Matrix γ β ℂ} {z : e.Roll I (γ × Fin 2)}
    (q : y.Leads k z) (p : x.Leads f y) :
    x.Leads (fun i => k i * f i) z :=
  (p.arrow.comp q.arrow).congr (.of_forall fun _ => by simp only [transpose_mul, rMat_mul])

lemma Leads.low (p : x.Leads f y) (q : x'.Leads f y') :
    (x.low x').Leads f (y.low y') :=
  p.arrow.low q.arrow

lemma Leads.high (p : x.Leads f y) (q : x'.Leads f y') :
    (x.high x').Leads f (y.high y') :=
  p.arrow.high q.arrow

lemma leads_from_high :
    (x.high x').Leads f y ↔ x.Leads f y ∧ x'.Leads f y :=
  arrow_to_high

lemma leads_to_low :
    x.Leads f (y.low y') ↔ x.Leads f y ∧ x.Leads f y' :=
  arrow_from_low

lemma Leads.clip (p : x.Leads f y) (hj : J ≤ I) :
    (x.clip hj).Leads f (y.clip hj) :=
  p.arrow.clip hj

lemma Leads.dilate (p : x.Leads f y) (t : ι → ℝ) :
    (x.dilate t).Leads f (y.dilate t) :=
  p.arrow.dilate t

variable {g : ι → Matrix α α ℂ} {h : ι → Matrix β β ℂ}

lemma turn_one (x : e.Roll I (α × Fin 2)) : x.turn 1 = x := by
  simp only [turn, Pi.one_apply, labels_one]
  exact act_one _

lemma turn_full_le : (x.turn g).full ≤ (x'.turn g).full ↔ x.full ≤ x'.full :=
  act_full_le ..

lemma turn_full_eq : (x.turn g).full = (x'.turn g).full ↔ x.full = x'.full :=
  act_full_eq ..

lemma leads_turn
    (hg : ∀ᶠ i in e.filter, IsUnit (g i))
    (hh : ∀ᶠ i in e.filter, IsUnit (h i)) :
    (x.turn g).Leads f (y.turn h) ↔
      x.Leads (fun i => (h i)⁻¹ * f i * g i) y :=
  arrow_frame (hh.mono fun _ => labels_det) (hg.mono fun _ => labels_det)
    (hg.mono fun _ => frames _ _)

lemma leads_turn_source (hg : ∀ᶠ i in e.filter, IsUnit (g i)) :
    (x.turn g).Leads f y ↔ x.Leads (fun i => f i * g i) y := by
  simpa [turn_one] using
    (leads_turn (x := x) (f := f) (y := y) (h := 1) hg (by simp))

lemma leads_turn_target (hh : ∀ᶠ i in e.filter, IsUnit (h i)) :
    x.Leads f (y.turn h) ↔ x.Leads (fun i => (h i)⁻¹ * f i) y := by
  simpa [turn_one] using
    (leads_turn (x := x) (f := f) (y := y) (g := 1) (by simp) hh)

/-- Invertible wire arrow read as order. -/
lemma leads_iff_turn (hg : ∀ᶠ i in e.filter, IsUnit (g i)) :
    x.Leads g x' ↔ (x.turn g).full ≤ x'.full := by
  rw [← leads_one, leads_turn_source hg]
  simp

lemma le_turn_iff_leads (hg : ∀ᶠ i in e.filter, IsUnit (g i)) :
    x.full ≤ (x'.turn g).full ↔ x.Leads (fun i => (g i)⁻¹) x' := by
  rw [← leads_one, leads_turn_target hg]
  simp

end

section

variable {x y : e.Roll I (Fin 2)} {z w : ι → ℂ}

lemma Lead.arrow (p : x.Lead z y) : y.Arrow (fun i => rMul (z i)) x := p

lemma Lead.congr (p : x.Lead z y) (h : z =ᶠ[e.filter] w) : x.Lead w y :=
  p.arrow.congr (h.mono fun _ hi => congrArg rMul hi)

lemma lead_zero : x.Lead 0 y := by
  simp only [Lead, Pi.zero_apply, rMul_zero]
  exact arrow_zero y x

@[simp] lemma lead_one : x.Lead 1 y ↔ x.full ≤ y.full := by
  simp only [Lead, Pi.one_apply, rMul_one]
  exact arrow_one

lemma lead_dilate (s t : ι → ℝ) :
    (x.dilate s).Lead z (y.dilate t) ↔
      x.Lead (fun i => Real.exp (t i - s i) • z i) y := by
  simp only [Lead, arrow_dilate, rMul_smul]

lemma lead_iff_norm (hy : y.Node) (hz : ∀ᶠ i in e.filter, z i ≠ 0) :
    x.Lead z y ↔ x.full ≤ (y.dilate (fun i => Real.log ‖z i‖)).full := by
  rw [Lead, arrow_invertible (hz.mono fun _ => rMul_det)]
  apply iff_of_eq
  congr 1
  exact full_congr (hz.mono fun i hi => (hy i).phase_norm _ hi)

lemma lead_of_dilate (hy : y.Node) {t : ι → ℝ}
    (h : (x.dilate t).full ≤ y.full)
    {C : ℝ} (hz : ∀ᶠ i in e.filter, ‖z i‖ ≤ C * Real.exp (-t i)) :
    x.Lead z y := by
  rcases Ultrafilter.eventually_or.mp
    (show ∀ᶠ i in e.filter, z i = 0 ∨ z i ≠ 0 from .of_forall fun _ => em _) with eq | nz
  · exact lead_zero.congr (eq.mono fun _ hi => hi.symm)

  rw [lead_iff_norm hy nz, ← dilate_full_le _ _ t, dilate_dilate]
  refine h.trans ?_
  rw [← full_dilate_const y C]
  apply dilate_le_dilate
  filter_upwards [hz,nz] with i hi ni
  change Real.log ‖z i‖ + t i ≤ C
  rw [← le_sub_iff_add_le, Real.log_le_iff_le_exp (norm_pos_iff.mpr ni),
    sub_eq_add_neg, Real.exp_add]
  exact hi.trans (mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp C])
    (Real.exp_pos _).le)

lemma lead_of_bounded (hy : y.Node) (h : x.full ≤ y.full)
    {C : ℝ} (hz : ∀ᶠ i in e.filter, ‖z i‖ ≤ C) :
    x.Lead z y :=
  lead_of_dilate hy (t := 0) (by rwa [dilate_zero]) (C := C) (by simpa)

lemma lead_const (hy : y.Node) (h : x.full ≤ y.full) (z : ℂ) :
    x.Lead (fun _ => z) y :=
  lead_of_bounded hy h (.of_forall fun _ => le_rfl)

end

/-! ## Matrix of arrows -/

variable {x : α → e.Roll I (Fin 2)} {y : β → e.Roll I (Fin 2)}
  {f : ι → Matrix β α ℂ}
  {g : ι → Matrix α α ℂ} {h : ι → Matrix β β ℂ}

lemma leads_multi :
    (multi x).Leads f (multi y) ↔
      ∀ a b, (x a).Lead (fun i => f i b a) (y b) :=
  arrow_multi y x (fun i => rMat (f i)ᵀ)

lemma leads_turn_multi
    (hg : ∀ᶠ i in e.filter, IsUnit (g i))
    (hh : ∀ᶠ i in e.filter, IsUnit (h i)) :
    ((multi x).turn g).Leads f ((multi y).turn h) ↔
      ∀ a b, (x a).Lead (fun i => ((h i)⁻¹ * f i * g i) b a) (y b) := by
  rw [leads_turn hg hh, leads_multi]

/-- Fixed frame changes preserve repeated nodes in full. -/
lemma Node.turn_repeat {v : e.Roll I (Fin 2)} (hv : v.Node)
    {k : Matrix α α ℂ} (hk : IsUnit k) :
    ((multi (fun _ : α => v)).turn (fun _ => k)).full = (multi (fun _ : α => v)).full := by
  apply le_antisymm
  · apply (leads_iff_turn (.of_forall fun _ => hk)).mp
    exact leads_multi.mpr fun _ _ => lead_const hv le_rfl _
  · apply (le_turn_iff_leads (.of_forall fun _ => hk)).mpr
    exact leads_multi.mpr fun _ _ => lead_const hv le_rfl _

end Macro.Roll

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad

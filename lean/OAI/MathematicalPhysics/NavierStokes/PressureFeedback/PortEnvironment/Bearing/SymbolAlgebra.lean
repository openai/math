module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PortEnvironment.Service
public import OAI.Analysis.AsymptoticField.MovingDomain.CompositionBounds
public import OAI.Analysis.AsymptoticField.SpacetimeFrames
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast

/-!
# The K re-anchor chart: broad width, rate fit, horizontal prices

Analysis of a `Box` ψ: the static switch to late labels (yard 8).
Its basis is the inverse differential; axes are basis columns.
We secure

* sharp analytic prices on horizontal axes and their divergence,
* fit on the actual paid widths (`paid_fit`),
* affordability of horizontal derivatives on our broad ledger
  (`tilt_lineExtensionBound`),
* routes to chord-based prices for such derivatives, by really
  doing the change of labels (`pairs`).

Cf. `PressureFeedback.StressInverse.ProbeBudget`; here we work independently of desk data.
Our `basis`, `axis` match its basis and (time-independent) axes;
`tilt` is the directional derivative that there is called
`anchored`. **Here** (`Bearing`) `anchored` is a whole frame:
Jacobian postmultiplied by the basis (cf. `ProbeBudget.frameLate`).
-/

open OAI.Analysis AsymptoticField SeparatedParameters
open SpatialIntegral
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open scoped Hyperfinite MovingDomain
open scoped NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.PortEnvironment

open AsymptoticField MovingDomain Set
open scoped FastCol Matrix Matrix.Norms.Elementwise

namespace Bearing
open HarmonicTransfer (FarApart)

variable [Scale] [p : Params]

/-!
## The roomy spatial sheet

Horizontal rate (inverse width) `late`; vertical `tall`.
-/

section

abbrev tall := Real.exp (2 * p.B 800)
abbrev width := StressInverse.cap late tall

omit [Scale] in
lemma warm : 0 < late := Real.exp_pos _
lemma linear : IsLinearMap 𝓡 width := StressInverse.cap_linear _ _

variable [FarApart]

lemma high : late ≤ tall := by tfast

lemma widths {v : AsymptoticVector3} : ‖width v‖ ≤ 1 ↔ v ∈ roomy := by
  simpa only [roomy, tall, neg_mul, Real.exp_neg, mem_ofPred_eq] using
    StressInverse.cap_le warm high (v := v)

lemma sideways {i : Fin 3} (hi : i ≠ 2) : ‖width (asymptoticUnitVec i)‖ = late :=
  StressInverse.norm_cap_asymptoticUnitVec_eq warm high hi

variable [Material.Farm] [YardLaws]

lemma width_stable {x y : AsymptoticVector3} (hx : x ∈ yard 8)
    (h : ‖width (y - x)‖ ≤ 1) : y ∈ yard 8 :=
  YardLaws.stable hx ((widths.mp h).1.trans (by tfast))

def broad : MovingDomain.Sheet AsymptoticVector3 :=
  ⟨yard 8, fun _ => {v | ‖width v‖ < 1}⟩

lemma broad_ok : broad.OK :=
  MovingDomain.plate_ok_cap linear fun _ hx _ hv => width_stable hx (by simpa using hv.le)

lemma yard_bound {x} (hx : x ∈ yard 8) : ‖x‖ ≤ Real.exp (p.B 290) :=
  (YardLaws.bands.bounded _ (yard_band (by norm_num) hx)).trans (by tfast)

variable {E : Type} {E₀ : ℕ → Type} [Model E E₀]
  [NormedAddCommGroup E] [NormedSpace 𝓡 E] [ModelVectorSpace E E₀] [FiniteDimensional 𝓡 E]
variable {f : AsymptoticVector3 → E} {A : ℝ}

lemma broad_lineExtensionBound (ha : 0 ≤ A) (hf : RegularOn f (yard 8))
    (h : ∀ x ∈ yard 8, JetBound roomy f x A) : MovingDomain.LineExtensionBound broad f A :=
  MovingDomain.lineExtensionBound_plate_of_cjet broad_ok
    (MovingDomain.cap_dilates linear) ha hf fun x hx =>
    (h x hx).mono_set fun _ hv => widths.mp (le_of_lt hv)

lemma broad_improve (hf : MovingDomain.HasLineExtensionBound broad f) (ha : 0 ≤ A)
    (h : ∀ x ∈ yard 8, ‖f x‖ ≤ A) : MovingDomain.LineExtensionBound broad f A :=
  hf.improve_plate broad_ok (MovingDomain.cap_dilates linear) ha h

lemma broad_cjet (hf : MovingDomain.LineExtensionBound broad f A) {x} (hx : x ∈ yard 8) :
    JetBound roomy f x A :=
  (hf.cjet_cap broad_ok linear hx).mono_set fun _ hv => widths.mpr hv

lemma broad_dirDerivWithin (hf : MovingDomain.LineExtensionBound broad f A) (v) :
    MovingDomain.LineExtensionBound broad (dirDerivWithin univ v f) (A * ‖width v‖) :=
  hf.dirDerivWithin_cap broad_ok linear v

lemma broad_inv {f : AsymptoticVector3 → 𝓡} (h : MovingDomain.LineExtensionBound broad f 1)
    (he : ∀ x ∈ yard 8, ‖f x‖ = 1) :
    MovingDomain.LineExtensionBound broad (fun x => (f x)⁻¹) 1 := by
  have n := fun x hx => norm_pos_iff.mp (zero_lt_one.trans_eq (he x hx).symm)
  refine broad_lineExtensionBound zero_le_one ((h.reg broad_ok).inv n) fun x hx => ?_
  simpa only [inv_one] using (broad_cjet h hx).inv (n x hx) (he x hx).ge

end

/-!
## Static anchor chart

Jacobian determinant is close to 1; vertical coordinate fixed.
File the inverse Jacobian using adjugate and cheap reciprocal density.
For horizontal axes, sharpen to price 1 by the pointwise bound
(horizontal columns for the reverse box).
Importantly the vertical term in the divergence vanishes.
-/

section

abbrev jac (ψ : AsymptoticVector3 → AsymptoticVector3) := jacobianWithin univ ψ
def basis (ψ : AsymptoticVector3 → AsymptoticVector3) (x : AsymptoticVector3) := (jac ψ x)⁻¹
def axis (ψ : AsymptoticVector3 → AsymptoticVector3) (i : Fin 3)
    (x : AsymptoticVector3) := basis ψ x *ᵥ asymptoticUnitVec i

variable [Material.Farm]
abbrev undo (ψ : AsymptoticVector3 → AsymptoticVector3) := Function.invFunOn ψ (yard 8)

namespace Box

variable {ψ : AsymptoticVector3 → AsymptoticVector3} (h : Box ψ) {x : AsymptoticVector3}
include h

lemma left (hx : x ∈ yard 8) : undo ψ (ψ x) = x :=
  h.onto.injOn.leftInvOn_invFunOn hx

lemma det (hx : x ∈ yard 8) : ‖(jac ψ x).det‖ = 1 := by
  trop [h.density x hx]

lemma unit (hx : x ∈ yard 8) : IsUnit (jac ψ x).det :=
  isUnit_iff_ne_zero.mpr (norm_pos_iff.mp (zero_lt_one.trans_eq (h.det hx).symm))

lemma pos (hx : x ∈ yard 8) : 0 < (jac ψ x).det := by
  by_contra! he
  have e : 1 ≤ 1 - (jac ψ x).det := (le_sub_self_iff _).mpr he
  exact (h.density x hx).not_ge
    (by simpa [norm_sub_rev] using AsymptoticField.norm_mono zero_le_one e)

variable {i : Fin 3}

lemma unit_column (hi : i ≠ 2) (hx : x ∈ yard 8) :
    ‖dirDerivWithin univ (asymptoticUnitVec i) ψ x‖ ≤ 1 := by
  rw [← jacobianWithin_mulVec]
  trop [h.shoulder x hx i hi, norm_asymptoticUnitVec i]

variable [YardLaws]

lemma change : IsChange (yard 8) ψ :=
  ⟨YardLaws.region _, h.reg, h.onto.injOn, fun _ hx => (h.unit hx).ne_zero⟩

lemma at_x (hx : x ∈ yard 8) : RegularAt ψ x :=
  h.reg.regAt (h.change.op.isOpen.mem_nhds hx)

omit [YardLaws] in
lemma undo_bij : BijOn (undo ψ) (yard 8) (yard 8) :=
  h.onto.symm h.onto.invOn_invFunOn.symm

lemma undo_reg : RegularOn (undo ψ) (yard 8) :=
  h.onto.image_eq ▸ h.change.regularOn_invFunOn

lemma undo_at (hx : x ∈ yard 8) : RegularAt (undo ψ) (ψ x) :=
  h.undo_reg.regAt ((YardLaws.region _).isOpen.mem_nhds (h.onto.mapsTo hx))

lemma flat (hi : i ≠ 2) (hx : x ∈ yard 8) : axis ψ i x 2 = 0 := by
  have n := h.change.op.isOpen.mem_nhds hx
  have row := (h.at_x hx).inverse_fixed
    (Filter.eventually_of_mem n (fun _ hx => h.vertical _ hx))
      (h.unit hx).ne_zero (asymptoticUnitVec i)
  exact row.trans (by simp [asymptoticUnitVec, hi.symm])

lemma inverse (hx : x ∈ yard 8) : jac (undo ψ) (ψ x) = basis ψ x := by
  have k := h.change
  have m := h.undo_at hx
  have e : undo ψ ∘ ψ =ᶠ[nhds x] id :=
    Filter.eventually_of_mem (k.op.isOpen.mem_nhds hx) (fun _ hx => h.left hx)
  exact (Matrix.inv_eq_left_inv ((jacobianWithin_comp m.diff (h.at_x hx).diff).symm.trans
    ((jacobianWithin_congr e).trans (jacobianWithin_id _)))).symm

variable [FarApart]

lemma broad_price : MovingDomain.LineExtensionBound broad ψ (Real.exp (p.B 290)) := by
  obtain ⟨A, k⟩ := h.roomy
  have c := broad_lineExtensionBound (le_max_left 0 A) h.reg
    (fun x hx => (k x hx).mono (le_max_right ..))
  exact broad_improve c.filed (Real.exp_pos _).le fun _ hx => yard_bound (h.onto.mapsTo hx)

lemma hasLineExtensionBound_jac : MovingDomain.HasLineExtensionBound broad (jac ψ) :=
  (LineExtensionBound.pi_jetMax
    (fun i => broad_dirDerivWithin h.broad_price (asymptoticUnitVec i))).matrix_of.transpose.filed

lemma density_price : MovingDomain.LineExtensionBound broad (fun x => (jac ψ x).det) 1 :=
  broad_improve h.hasLineExtensionBound_jac.loan.det.filed zero_le_one fun _ hx => (h.det hx).le

lemma basis_hasLineExtensionBound : MovingDomain.HasLineExtensionBound broad (basis ψ) := by
  have d := broad_inv h.density_price (fun _ hx => h.det hx)
  unfold basis
  simpa only [Matrix.inv_def,
    Ring.inverse_eq_inv] using (d.smul h.hasLineExtensionBound_jac.loan.adjugate).filed

lemma axis_price (rev : Box (undo ψ)) (hi : i ≠ 2) :
    MovingDomain.LineExtensionBound broad (axis ψ i) 1 :=
  broad_improve (h.basis_hasLineExtensionBound.loan.mulVec
    (.const _ _)).filed zero_le_one fun _ hx => by
    rw [axis, ← h.inverse hx, jacobianWithin_mulVec]
    exact rev.unit_column hi (h.onto.mapsTo hx)

lemma divergence (rev : Box (undo ψ)) (hi : i ≠ 2) :
    MovingDomain.LineExtensionBound broad (fun x => (jac (axis ψ i) x).trace) late := by
  have b := h.axis_price rev hi
  refine LineExtensionBound.sum warm.le (fun j _ => ?_)
  by_cases hj : j = 2
  · subst j
    refine ((LineExtensionBound.zero _).mono warm.le).congr (fun x hx => ?_)
    have near := broad_ok.open_dom.mem_nhds hx
    have hf : (fun y => axis ψ i y 2) =ᶠ[nhds x] fun _ => 0 :=
      Filter.eventually_of_mem near (fun _ hy => h.flat hi hy)
    change dirDerivWithin univ (asymptoticUnitVec 2) (axis ψ i) x 2 = 0
    rw [← ((b.reg broad_ok).regAt near).cdr.dirDerivWithin_apply]
    exact (cds_congr_nhds hf [asymptoticUnitVec 2]).trans (dirDerivWithin_const ..)
  · simpa only [one_mul, sideways hj] using! (broad_dirDerivWithin b (asymptoticUnitVec j)).apply j

end Box

end

/-!
## Pricing static reanchoring movements

Along broad-test increments v charge for the induced anchor
increments. Horizontal columns are cheap; vertical column may be
huge (shear), so also charge for vertical increment times shear.
Use these first-derivative loans to map full jets, in particular on
the narrower paid cap for K.
-/

section

namespace Box

variable [Material.Farm] [FarApart] [YardLaws]
variable {ψ : AsymptoticVector3 → AsymptoticVector3} (h : Box ψ)
include h

abbrev shear := Real.exp (p.B 290) * tall

lemma point {v : AsymptoticVector3} {A} (hx : ‖v‖ ≤ A) (hz : ‖v 2‖ * shear ≤ A) :
    MovingDomain.LineExtensionBound broad (dirDerivWithin univ v ψ) A := by
  rw [funext (dirDerivWithin_eq_sum_asymptoticUnitVec _ v ψ)]
  refine LineExtensionBound.sum ((norm_nonneg _).trans hx) (fun j _ => ?_)
  have f := LineExtensionBound.const broad (v j)
  have m := broad_dirDerivWithin h.broad_price (asymptoticUnitVec j)
  by_cases e : j = 2
  · subst j
    have k : ‖width (asymptoticUnitVec 2)‖ ≤ tall :=
      StressInverse.norm_cap_asymptoticUnitVec_le warm high _
    exact (f.smul (m.mono (mul_le_mul_of_nonneg_left k (Real.exp_pos _).le))).mono hz
  · exact (f.smul (broad_improve m.filed zero_le_one
      (fun _ hx => h.unit_column e hx))).mono
      (by rw [mul_one]; exact (norm_le_pi_norm v j).trans hx)

lemma fit {P : Set AsymptoticVector3} {A} (hr : P ⊆ Bearing.roomy)
    (hp : ∀ v ∈ P, ‖v‖ ≤ A ∧ ‖v 2‖ * shear ≤ A)
    {x} (hx : x ∈ yard 8) : PositiveOrderJetBound P ψ x {u | ‖u‖ ≤ A} :=
  .of_dirDerivWithin (h.at_x hx) fun v hv =>
    let ⟨a, b⟩ := hp v hv
    ((broad_cjet (h.point a b) hx).mono_set hr).bound

end Box

local notation "X" => StressInverse.Tier.K.H
local notation "Z" => StressInverse.Tier.K.payZ
abbrev paid := StressInverse.cap X Z

variable [FarApart]

lemma paid_le {v} : ‖paid v‖ ≤ 1 ↔ ‖v‖ ≤ X⁻¹ ∧ ‖v 2‖ ≤ Z⁻¹ :=
  StressInverse.cap_le (Real.exp_pos _) (by tfast)

lemma paid_broad {v} (h : ‖paid v‖ ≤ 1) : ‖width v‖ < 1 :=
  (StressInverse.cap_lt warm high).mpr
    ⟨(paid_le.mp h).1.trans_lt (by tfast), (paid_le.mp h).2.trans_lt (by tfast)⟩

variable [Material.Farm] [YardLaws]
variable {ψ : AsymptoticVector3 → AsymptoticVector3} (h : Box ψ) {x : AsymptoticVector3}
include h

lemma Box.paid_fit (hx : x ∈ yard 8) :
    PositiveOrderJetBound {v | ‖paid v‖ ≤ 1} ψ x {u | ‖u‖ ≤ X⁻¹} :=
  h.fit (fun _ hv => widths.mp (paid_broad hv).le)
    (fun _ hv => ⟨(paid_le.mp hv).1,
      (mul_le_mul_of_nonneg_right (paid_le.mp hv).2 (by tfast)).trans (by tfast)⟩) hx

lemma Box.paid_size (hx : x ∈ yard 8) :
    JetBound {v | ‖paid v‖ ≤ 1} (fun y => ψ y - ψ x) x X⁻¹ :=
  ((h.paid_fit hx).sub_const (ψ x)).cjet (by simp; tfast)

lemma Box.paid_shift (hx : x ∈ yard 8) {v} (hv : ‖paid v‖ ≤ 1) :
    ‖jac ψ x *ᵥ v‖ ≤ X⁻¹ := by
  rw [jacobianWithin_mulVec]
  exact (h.paid_fit hx).maps [v] (by simpa) (by simp)

end

/-!
## Late spacetime book in K
-/

section

variable [Material.Farm]

def book (c : MovingDomain.Clock) : MovingDomain.Ledger AsymptoticVector3 :=
  ⟨c, fun _ => width, c.dom ×ˢ yard 8⟩

variable {c : MovingDomain.Clock}

lemma leaf {t} (ht : t ∈ c.dom) : MovingDomain.fibre (book c).dom t = yard 8 :=
  Set.ext fun _ => and_iff_right ht

variable [FarApart] [YardLaws]

lemma book_ok (h : c.OK) : (book c).OK :=
  StressInverse.ledger_ok_const warm high h (fun hp => hp.1) fun hp e =>
    ⟨h.mem hp.1 e.1, width_stable hp.2 e.2.le⟩

local notation "ST" => 𝓡 × AsymptoticVector3

omit [FarApart] [YardLaws] in
lemma to_broad {L : MovingDomain.Ledger AsymptoticVector3} (sub : ∀ q ∈ L.dom, q.2 ∈ yard 8)
    (cap : ∀ t v, ‖L.cap t v‖ < 1 → ‖width v‖ < 1) :
    L.sheet.Maps broad Prod.snd where
  ni := NearlyInternalOn.id.snd
  maps := fun _ => sub _
  dir {_ v} h := by
    refine ⟨v.2, ?_, fun _ _ => rfl⟩
    rcases h.dir with (a | b) | rfl
    · exact Or.inr a.1
    · exact Or.inl (cap _ _ b.2)
    · exact Or.inr rfl

omit [FarApart] [YardLaws] in
lemma from_broad (c) : (book c).sheet.Maps broad Prod.snd :=
  to_broad (fun _ h => h.2) (fun _ _ h => h)

variable {E : Type} {E₀ : ℕ → Type} [Model E E₀]
  [NormedAddCommGroup E] [NormedSpace 𝓡 E] [ModelVectorSpace E E₀] [FiniteDimensional 𝓡 E]

def tilt (ψ : AsymptoticVector3 → AsymptoticVector3) (i) (f : ST → E) (q : ST) :=
  dirDerivWithin univ (0, axis ψ i q.2) f q

/-- Horizontal tilt costs only a factor of the horizontal rate:
the expansion in basis derivatives has zero vertical term,
and price-one coefficients. -/
lemma tilt_lineExtensionBound (h : (book c).OK) {ψ} (b : Box ψ) (rev : Box (undo ψ))
    {i} (hi : i ≠ 2)
    {f : ST → E} {A} (hf : MovingDomain.LineExtensionBound (book c) f A) :
    MovingDomain.LineExtensionBound (book c) (tilt ψ i f) (A * late) := by
  have pos := mul_nonneg hf.nonneg warm.le
  unfold tilt
  rw [funext (fun q : ST => dirDerivWithin_eq_sum_asymptoticUnitVec_right _ (axis ψ i q.2) f q)]
  refine LineExtensionBound.sum pos (fun j _ => ?_)
  by_cases hj : j = 2
  · subst j
    exact ((LineExtensionBound.zero _).mono pos).congr
      fun _ hq => by rw [b.flat hi hq.2, zero_smul]
  have d : MovingDomain.LineExtensionBound (book c)
    (dirDerivWithin univ (0, asymptoticUnitVec j) f) (A * late) :=
    hf.dirDerivWithin_price h.sheet warm.le fun a ha _ _ =>
      Or.inr ⟨by simp,
        show ‖width (a • asymptoticUnitVec j)‖ < 1 by rwa [linear.map_smul, norm_smul, sideways hj]⟩
  exact ((((b.axis_price rev hi).comp (from_broad c)).apply j).smul d).mono (one_mul _).le

end

/-!
## Spatial Lipschitz in reanchored labels

`pairs` works at one time t. Assuming a good bound for the
inverse reanchored frame of Y, get Lipschitz (chords of Y)
for a column of the reanchored frame of f.

Roll both into the new labels. Apply cutoff criterion: uniform
label margin (yard), derivative and size bounds. For the derivative
of that column, use symmetry of second derivatives: only need to
control the column-axis derivative (tilt) of f's reanchored frame.
-/

section

local notation "ST" => 𝓡 × AsymptoticVector3

variable [Material.Farm]

/-- In reanchored labels. -/
def roll (ψ : AsymptoticVector3 → AsymptoticVector3) {E : Type} (f : ST → E) (p : ST) :=
  f (p.1, undo ψ p.2)

/-- Column of the reanchored frame. -/
def prong (ψ : AsymptoticVector3 → AsymptoticVector3) (f : ST → AsymptoticVector3) (i) (p) :=
  anchored f ψ p *ᵥ asymptoticUnitVec i

namespace Box

open scoped Topology
open Filter

variable {ψ : AsymptoticVector3 → AsymptoticVector3} (h : Box ψ)
variable {x : AsymptoticVector3} {t : 𝓡}
include h

lemma turn {E : Type} (f : ST → E) (hx : x ∈ yard 8) :
    roll ψ f (t, ψ x) = f (t, x) := by
  simp only [roll, h.left hx]

variable [YardLaws]

variable {f : ST → AsymptoticVector3}

lemma frame_roll (hx : x ∈ yard 8)
    (hf : RegularAt (MovingDomain.freeze f t) x) :
    MovingDomain.frame (roll ψ f) (t, ψ x) = anchored f ψ (t, x) := by
  change jacobianWithin univ (MovingDomain.freeze f t ∘ undo ψ) (ψ x) = _
  rw [jacobianWithin_comp (by rw [h.left hx]; exact hf.diff) (h.undo_at hx).diff,
    h.left hx]
  exact congrArg (_ * ·) (h.inverse hx)

lemma change_roll (hf : IsChange (yard 8) (MovingDomain.freeze f t)) :
    IsChange (yard 8) (MovingDomain.freeze (roll ψ f) t) where
  op := hf.op
  reg := hf.reg.comp h.undo_reg h.undo_bij.mapsTo
  inj := hf.inj.comp h.undo_bij.injOn h.undo_bij.mapsTo
  det _ hy := by
    obtain ⟨x, hx, rfl⟩ := h.onto.surjOn hy
    have a := hf.reg.regAt (hf.op.isOpen.mem_nhds hx)
    change (MovingDomain.frame _ (t, ψ x)).det ≠ 0
    rw [h.frame_roll hx a, anchored, Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv]
    exact mul_ne_zero (hf.det x hx) (inv_ne_zero (h.unit hx).ne_zero)

omit h [Params] [YardLaws] [Material.Farm] in
private lemma swap {g : AsymptoticVector3 → AsymptoticVector3} (hg : RegularAt g x) (v) :
    jac (dirDerivWithin univ v g) x = dirDerivWithin univ v (jac g) x := by
  apply Matrix.ext_of_mulVec_single
  intro j
  unfold jac
  rw [jacobianWithin_mulVec, hg.dirDerivWithin_of_jacobianWithin, hg.dirDerivWithin_comm]

/-- Jacobian of that column (in rolled coordinates). -/
lemma stiffness (hf : RegularOn (MovingDomain.freeze f t) (yard 8))
    (hx : x ∈ yard 8) (ha : RegularAt (anchored f ψ) (t, x)) (i) :
    jac (dirDerivWithin univ (asymptoticUnitVec i) (MovingDomain.freeze (roll ψ f) t))
      (ψ x) = tilt ψ i (anchored f ψ) (t, x) := by
  let g := MovingDomain.freeze (roll ψ f) t
  let F := MovingDomain.freeze (anchored f ψ) t
  have n := (YardLaws.region _).isOpen.mem_nhds (h.onto.mapsTo hx)
  have hg : RegularAt g (ψ x) := (hf.comp h.undo_reg h.undo_bij.mapsTo).regAt n
  have e : jac g =ᶠ[𝓝 (ψ x)] (fun y => F (undo ψ y)) := by
    filter_upwards [n] with y hy
    obtain ⟨z, hz, rfl⟩ := h.onto.surjOn hy
    rw [h.left hz]
    exact h.frame_roll hz (hf.regAt ((YardLaws.region _).isOpen.mem_nhds hz))
  have r : RegularAt F (undo ψ (ψ x)) := by rw [h.left hx]; exact ha.freeze
  have d : dirDerivWithin univ (asymptoticUnitVec i) (undo ψ) (ψ x) = axis ψ i x :=
    (jacobianWithin_mulVec ..).symm.trans (congrArg (· *ᵥ _) (h.inverse hx))
  rw [swap hg, MovingDomain.dirDerivWithin_congr e,
    r.cdr.dirDerivWithin_after (h.undo_at hx).cdr, h.left hx, d]
  exact MovingDomain.dirDerivWithin_freeze ha _

end Box

abbrev steel := Real.exp (p.B 540)

variable [FarApart] [YardLaws] [Geo.CollarTheory]
variable {ψ : AsymptoticVector3 → AsymptoticVector3} {f Y : ST → AsymptoticVector3} {t : 𝓡}

lemma Box.pairs (h : Box ψ) (i)
    (hy : IsChange (yard 8) (MovingDomain.freeze Y t))
    (hb : ∀ x ∈ yard 8, ‖(anchored Y ψ (t, x))⁻¹‖ ≤ steel)
    (hf : RegularOn (MovingDomain.freeze f t) (yard 8))
    (ha : ∀ x ∈ yard 8, RegularAt (anchored f ψ) (t, x) ∧
      ‖anchored f ψ (t, x)‖ ≤ steel ∧ ‖tilt ψ i (anchored f ψ) (t, x)‖ ≤ steel) :
    Geo.PairBound (yard 8) (MovingDomain.freeze Y t)
      (MovingDomain.freeze (prong ψ f i) t) StressInverse.Tier.K.G := by
  let g := MovingDomain.freeze (roll ψ f) t
  have r : RegularOn g (yard 8) := hf.comp h.undo_reg h.undo_bij.mapsTo
  have E {x} (hx : x ∈ yard 8) :
      dirDerivWithin univ (asymptoticUnitVec i) g (ψ x) = MovingDomain.freeze (prong ψ f i) t x :=
    (jacobianWithin_mulVec ..).symm.trans
      (congrArg (· *ᵥ _) (h.frame_roll hx (hf.regAt (hy.op.isOpen.mem_nhds hx))))
  intro a ha' b hb'
  rw [← E ha', ← E hb', MovingDomain.freeze, MovingDomain.freeze,
    ← h.turn Y ha', ← h.turn Y hb']
  refine Geo.CollarTheory.cutoff (A := 1) (r := Real.exp (-p.B 281))
    (Real.exp_pos _) (Real.exp_pos _).le (by simp) (h.change_roll hy)
    (fun _ hx _ e => YardLaws.stable hx (by simpa using e.le))
    (r.cds_univ hy.op.isOpen [asymptoticUnitVec i]) ?_ ?_
    _ (h.onto.mapsTo ha') _ (h.onto.mapsTo hb')
  all_goals
    intro y hy'
    obtain ⟨x, hx, rfl⟩ := h.onto.surjOn hy'
    obtain ⟨reg, u, v⟩ := ha x hx
    have frame_eq : jacobianWithin univ (MovingDomain.freeze (roll ψ Y) t) (ψ x) = _ :=
      h.frame_roll hx (hy.reg.regAt (hy.op.isOpen.mem_nhds hx))
    rw [frame_eq]
  · apply (norm_matMul_le ..).trans
    apply (mul_le_mul _ (hb x hx) (norm_nonneg _) (Real.exp_pos _).le).trans
    · show steel * steel ≤ _
      tfast
    · exact (congrArg _ (h.stiffness hf hx reg i)).trans_le v
  · rw [one_mul]
    have w : ‖dirDerivWithin univ (asymptoticUnitVec i) g (ψ x)‖ ≤ steel := by
      rw [E hx, MovingDomain.freeze, prong]
      exact (norm_mulVec_le ..).trans (by rwa [norm_asymptoticUnitVec, mul_one])
    exact (mul_le_mul w (hb x hx) (norm_nonneg _) (Real.exp_pos _).le).trans (by tfast)

end
end Bearing

end PressureFeedback.PortEnvironment

end

end OAI.MathematicalPhysics.NavierStokes

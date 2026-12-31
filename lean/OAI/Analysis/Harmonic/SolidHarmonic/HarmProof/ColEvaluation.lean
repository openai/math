module

public import OAI.Analysis.Harmonic.SolidHarmonic.HarmProof.Bounds
public import OAI.Analysis.Harmonic.SolidHarmonic.NearlyInternalCalculus
public import OAI.Analysis.Harmonic.SolidHarmonic.SmoothRep
public import OAI.Analysis.AsymptoticField.DescendJet
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import OAI.Analysis.AsymptoticField.MatrixJet
import OAI.Analysis.AsymptoticField.DirectionalJets
import OAI.Analysis.AsymptoticField.NearlyInternalFunctions

/-! # Evaluations of Col velocity jets

* Tools for descending operator families with polynomial growth.
* Lift evaluation of potentials and velocities, regular and outgoing,
  using dilation bounds on their operator norms.
* Descend harmonicity.
-/

open OAI.Analysis.AsymptoticField.SmoothRepresentative OAI.Analysis.Calculus.JetBounds
open OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus

namespace OAI.Analysis.Harmonic

noncomputable section

namespace SolidHarmonic.HarmProof

open AsymptoticField Set Filter Metric
open scoped ContDiff FastNormed FastVector FastRealJet FastCol FastVJet
open VJet

/-! ## Descent for families of linear operators

This does not yet depend on `VJet`. We have functions `x ↦ L x`,
each value a continuous linear map (CLM). We control standard jets
of the family, either of polynomial growth (`PolyJet`) or decaying
and with possible singularity at zero (`InverseJet`). The growth costs
give both `SMRep` and `JetBound` for the lift to Col. Finally we look at
the action `(x,j) ↦ L x j`, bilinear in the CLM and the input `j`.
This lets us propagate the bounds to joint evaluation in space/time.
-/

section
variable [Scale] {X Y : Type} {X₀ Y₀ : ℕ → Type} [Model X X₀] [Model Y Y₀]
  [NormedAddCommGroup X] [NormedSpace 𝓡 X] [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]
  {x : X} {R A : ℝ}

public theorem jetNorm_fst {y : Y} (hx : ‖x‖ ≤ R) :
    JetBound ({v | ‖v‖ ≤ R} ×ˢ {v | ‖v‖ ≤ A}) Prod.fst (x, y) R :=
  (positiveOrderJetBound_fst (by simpa using (norm_nonneg _).trans hx) fun _ h => h.1).cjet hx

public theorem jetNorm_snd {y : Y} (hy : ‖y‖ ≤ A) :
    JetBound ({v | ‖v‖ ≤ R} ×ˢ {v | ‖v‖ ≤ A}) Prod.snd (x, y) A :=
  (positiveOrderJetBound_snd (by simpa using (norm_nonneg _).trans hy) fun _ h => h.2).cjet hy

end

section
variable {E F X : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [Scale] [Model X (fun _ => E)]

@[expose] public
def liftField (f : E → F) (x : X) : Col F :=
  DCol.lift (fun i => f (reprSeq x i))

section
variable [NormedAddCommGroup X] [NormedSpace 𝓡 X] [ModelNorm X (fun _ => E)] {s : Set X}

theorem lift_smooth {f : E → F} (h : TameOn (fun _ => f) s) :
    SMRepOn (fun _ => f) (liftField f) s := by
  obtain ⟨g, hg⟩ := h.exists_sMRepOn (Col F)
  refine hg.congr fun x hx => ?_
  have hr := represents_reprSeq x
  exact (DCol.represents_lift (h hx hr).value).eq (hg.repOn hx hr)

/-- Radial bound on representatives. -/
def Cost (f : E → F) (z : ℕ → E) (R A : ℝ) : Prop :=
  0 < R ∧ 0 < A ∧ FundedJet (fun _ => f) z (Real.log R) (Real.log A)

variable {f : E → F} {z : ℕ → E} {x : X} {R A : ℝ}

theorem Cost.cjet (hf : SMRepOn (fun _ => f) (liftField f) s) (hs : IsOpen s)
    (hx : x ∈ s) (h : Cost f (reprSeq x) R A) :
    JetBound {v | ‖v‖ ≤ R} (liftField f) x A := by
  rw [← Real.exp_log h.1, ← Real.exp_log h.2.1]
  exact h.2.2.jetNorm hf hs hx (represents_reprSeq _)

theorem cost_of_jetNorm {r a : ℕ → ℝ} {u v : 𝓡} (hr : Represents r u) (ha : Represents a v)
    (hu : 0 < u) (hv : 0 < v)
    (h : ∀ k, ∃ C : ℝ, Ev i, JetBoundAt k 1 (r i) f (z i) (C * a i)) :
    Cost f z ‖u‖ ‖v‖ := by
  have hu' := norm_pos_iff.mpr hu.ne'
  have hv' := norm_pos_iff.mpr hv.ne'
  refine ⟨hu', hv', fun k => ?_⟩
  obtain ⟨C, hC⟩ := h k
  refine FundedJet.at_order ?_ (((represents_fixed C).mul ha).norm_le_exp_iff.mp ?_)
    ((Represents.zero.lt hr hu).and hC)
  · exact (hr.inv hu.ne').norm_le_exp_iff.mp (by rw [norm_inv, Real.exp_neg, Real.exp_log hu'])
  · rw [norm_mul, Real.exp_log hv']
    exact mul_le_of_le_one_left (norm_nonneg _) (norm_fixed_le _)

theorem norm_max {a b : 𝓡} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ‖max a b‖ = max ‖a‖ ‖b‖ := by
  rcases le_total a b with h | h
  · rw [max_eq_right h, max_eq_right (norm_mono ha h)]
  · rw [max_eq_left h, max_eq_left (norm_mono hb h)]

variable {d m : ℕ}

theorem PolyJet.cost (h : PolyJet d f) (hz : Represents z x) (hR : max 1 ‖x‖ ≤ R) :
    Cost f z R (R ^ d) := by
  have hr := (Represents.one.max hz.cmag).max (represents_cpowN (Real.log R))
  have hR' : 0 < R := lt_of_lt_of_le (by positivity) hR
  have h' : 0 < max (max 1 (cmag x)) (cpowN (Real.log R)) := by positivity
  have cost := cost_of_jetNorm (f := f) (z := z) hr (hr.pow d) h' (pow_pos h' d) fun k => by
    obtain ⟨C, -, hC⟩ := h k
    exact ⟨C, .of_forall fun _ => hC _ _ (le_max_left ..)⟩
  rwa [norm_pow, norm_max (by positivity) (cpowN_pos _).le,
    norm_max zero_le_one (cmag_nonneg _), norm_one, norm_cmag, norm_cpowN,
    Real.exp_log hR', max_eq_right hR] at cost

public theorem PolyJet.rep (h : PolyJet d f) :
    SMRep (fun _ => f) (liftField (X := X) f) :=
  lift_smooth fun _ _ _ hz => (h.cost hz le_rfl).2.2.tame

public theorem PolyJet.cjet (h : PolyJet d f) (hR : max 1 ‖x‖ ≤ R) :
    JetBound {v | ‖v‖ ≤ R} (liftField f) x (R ^ d) :=
  Cost.cjet h.rep isOpen_univ trivial (h.cost (represents_reprSeq _) hR)

theorem InverseJet.cost (h : InverseJet d m f) (hz : Represents z x) (hx : x ≠ 0) :
    Cost f z ‖x‖ (‖x‖⁻¹ ^ m * (max 1 ‖x‖⁻¹) ^ d) := by
  have hx' := cmag_pos.mpr hx
  have hi := hz.cmag.inv hx'.ne'
  have ha := (hi.pow m).mul ((Represents.one.max hi).pow d)
  have cost := cost_of_jetNorm (f := f) (z := z) hz.cmag ha hx' (by positivity) fun k => by
    obtain ⟨C, -, hC⟩ := h k
    exact ⟨C, (Represents.zero.lt hz.cmag hx').mono fun _ hh => hC _ (norm_pos_iff.mp hh)⟩
  rwa [norm_mul, norm_pow, norm_pow, norm_max zero_le_one (by positivity),
    norm_one, norm_inv, norm_cmag] at cost

theorem InverseJet.rep (h : InverseJet d m f) :
    SMRepOn (fun _ => f) (liftField f) {x : X | x ≠ 0} :=
  lift_smooth fun _ _ hx hz => (h.cost hz hx).2.2.tame

theorem InverseJet.cjet (h : InverseJet d m f) (hx : x ≠ 0) :
    JetBound {v | ‖v‖ ≤ ‖x‖} (liftField f) x (‖x‖⁻¹ ^ m * (max 1 ‖x‖⁻¹) ^ d) :=
  Cost.cjet h.rep (isOpen_ne_fun continuous_id continuous_const) hx (h.cost (represents_reprSeq _) hx)

end

variable {Y J : Type} [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]
  [NormedAddCommGroup J] [NormedSpace ℝ J]
variable [Model Y (fun _ => F)] [ModelNorm Y (fun _ => F)]
variable {L : E → J →L[ℝ] F}

variable (Y) in
@[expose] public
def action (L : E → J →L[ℝ] F) (x : X) : Col J →L[𝓡] Y :=
  actCLM _ _ (liftField L x)

variable {Z G : Type} [Model Z (fun _ => G)] {s : Set X}

public theorem action_smooth [NormedAddCommGroup G] [NormedSpace ℝ G]
    {p : Z → X} {q : Z → Col J} {t : Set Z} {p' : ℕ → G → E} {q' : ℕ → G → J}
    (h : SMRepOn (fun _ => L) (liftField L) s)
    (hp : SMRepOn p' p t) (hq : SMRepOn q' q t) (hm : MapsTo p t s) :
    SMRepOn (fun i z => L (p' i z) (q' i z)) (fun z => action Y L (p z) (q z)) t where
  tameOn _ _ hz hr :=
    ((h.comp hp hm).tameOn hz hr).clm_apply (hq.tameOn hz hr)
  repOn _ _ hz hr :=
    ((h.comp hp hm).repOn hz hr).actCLM _ (hq.repOn hz hr)

variable [NormedAddCommGroup X] [NormedSpace 𝓡 X] [ModelNorm X (fun _ => E)]
  [NormedAddCommGroup Z] [NormedSpace 𝓡 Z] {R A : ℝ}

public theorem action_jetNorm [FiniteDimensional ℝ F] [FiniteDimensional ℝ J]
    {p : Z → X} {q : Z → Col J} {w : Z} {P : Set Z} {B : ℝ}
    (hp : JetBound P p w R) (hq : JetBound P q w A)
    (h : JetBound {v | ‖v‖ ≤ R} (liftField L) (p w) B) :
    JetBound P (fun z => action Y L (p z) (q z)) w (B * A) :=
  ((h.comp_ball hp).bilinear hq _).mono
    (mul_le_of_le_one_left (mul_nonneg h.nonneg hq.nonneg)
      (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun _ => by rw [norm_actCLM, one_mul]))

end

/-! ## Evaluation -/

/-! ### Radial bounds at standard level -/

public theorem scale_ge (d) {r : ℝ} (hr : 1 ≤ r) : ‖scale (d := d) r‖ ≤ r ^ d := by
  simpa [abs_of_pos (one_pos.trans_le hr), max_eq_right hr] using norm_scale_le d r

section
variable [HarmTheory]

theorem poly_eval (d) : PolyJet d (evalL (d := d)) := by
  apply Dilation.bound
  apply dilation_clm ((contDiff_evalL d).of_le le_top)
  intro r hr
  refine ⟨.id .., scale r, ?_, fun x j => (eval_scale j r x).symm⟩
  exact (mul_le_of_le_one_left (norm_nonneg _) ContinuousLinearMap.norm_id_le).trans
    (scale_ge d hr)

theorem poly_potential (d) : PolyJet (d + 1) (potentialL (d := d)) := by
  apply Dilation.bound
  apply dilation_clm
  · exact contDiff_clm_apply_iff.mpr fun j => contDiff_iff_contDiffAt.mpr fun x =>
      (harm_potential j x).contDiffAt
  intro r hr
  refine ⟨r • ContinuousLinearMap.id ℝ ℝ, scale r, ?_, ?_⟩
  · have hr0 := (one_pos.trans_le hr).le
    rw [pow_succ', norm_smul, Real.norm_of_nonneg hr0]
    exact mul_le_mul (mul_le_of_le_one_right hr0 ContinuousLinearMap.norm_id_le)
      (scale_ge d hr) (norm_nonneg _) hr0
  · intro x j
    change j.potential (r • x) = r * (scale r j).potential x
    simp only [potential_eq_sum, Solid.eval_smul, scale_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [pow_succ', mul_assoc, Solid.eval, Solid.eval, map_smul, smul_eq_mul]

theorem inverse_outerPotential (d) : InverseJet d 2 (outerPotentialL (d := d)) := by
  apply inverse_of_radial
  · intro x hx
    apply ContDiffOn.contDiffAt (s := {y | y ≠ 0}) _
      ((isOpen_ne_fun continuous_id continuous_const).mem_nhds hx)
    exact contDiffOn_clm_apply.mpr fun j _ hy =>
      (harm_outerPotential j hy).contDiffAt.contDiffWithinAt
  intro r hr
  refine radial_clm ⟨r⁻¹ ^ 2 • ContinuousLinearMap.id ℝ ℝ, scale r⁻¹, ?_, ?_⟩
  · rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    refine mul_le_mul (mul_le_of_le_one_right (by positivity) ContinuousLinearMap.norm_id_le)
      ?_ (norm_nonneg _) (by positivity)
    simpa [abs_of_pos hr] using norm_scale_le d r⁻¹
  · intro x j
    change j.outerPotential (r • x) = r⁻¹ ^ 2 * (scale r⁻¹ j).outerPotential x
    simp only [outerPotential_eq_sum, Solid.outer_smul _ hr, scale_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [add_assoc, pow_add, mul_comm (_ ^ i.val), mul_assoc, Solid.outer, Solid.outer,
      map_smul, smul_eq_mul]

end

/-! ### Descent and evaluation -/

open Function

section
variable [Scale] {d : ℕ}

def euclid : AsymptoticVector3 ≃ₗᵢ[𝓡] CEu 3 := LinearIsometryEquiv.refl 𝓡 AsymptoticVector3

section

variable {X : Type} {X₀ : ℕ → Type} [Model X X₀]
  [NormedAddCommGroup X] [NormedSpace 𝓡 X] {P : Set X} {p : X} {A : ℝ}

public theorem jetNorm_ofVc {f : X → AsymptoticVector3} (h : JetBound P f p A) :
    JetBound P (fun x => CEu.ofVc (f x)) p A :=
  h.clm_maps euclid.toContinuousLinearEquiv.toContinuousLinearMap CEu.ofVc_smooth.regOn
    (fun _ hy => hy)

theorem jetNorm_toVc {f : X → CEu 3} (h : JetBound P f p A) :
    JetBound P (fun x => (f x).toVc) p A :=
  h.clm_maps euclid.symm.toContinuousLinearEquiv.toContinuousLinearMap CEu.toVc_smooth.regOn
    (fun _ hy => hy)

end

section
/-- An operator-valued family descends to an evaluation (of velocity or potential). -/
structure Evaluation {F Y : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]
    [Model Y (fun _ => F)] [ModelNorm Y (fun _ => F)]
    (L : R3 → VJet d →L[ℝ] F) (s : Set AsymptoticVector3)
      (v : Col (VJet d) → AsymptoticVector3 → Y) : Prop where
  isOpen : IsOpen s
  smooth : SMRepOn (fun _ => L) (liftField L) (CEu.toVc ⁻¹' s)
  eq : ∀ {x}, x ∈ s → ∀ j, v j x = action Y L (CEu.ofVc x) j
  zero : ∀ {x}, x ∉ s → ∀ j, v j x = 0

variable {F Y : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]
    [Model Y (fun _ => F)] [ModelNorm Y (fun _ => F)]
    {L : R3 → VJet d →L[ℝ] F} {s : Set AsymptoticVector3} {v : Col (VJet d) → AsymptoticVector3 → Y}

theorem represents_app (hl : SMRepOn (fun _ => L) (liftField L) (CEu.toVc ⁻¹' s))
    {x} (hs : x ∈ s) (j) :
    Represents (fun i => L (WithLp.toLp 2 (reprSeq x i)) (reprSeq j i))
      (action Y L (CEu.ofVc x) j) :=
  (hl.repOn (show CEu.ofVc x ∈ _ from hs)
    (Rep.toEuclid (represents_reprSeq x))).actCLM _ (represents_reprSeq j)

namespace Evaluation

theorem add (h : Evaluation L s v) (j k) (x) :
    v (j + k) x = v j x + v k x := by
  by_cases hx : x ∈ s
  · simp only [h.eq hx, map_add]
  · simp only [h.zero hx, add_zero]

theorem smul (h : Evaluation L s v) (a : 𝓡) (j) (x) :
    v (a • j) x = a • v j x := by
  by_cases hx : x ∈ s
  · simp only [h.eq hx, map_smul]
  · simp only [h.zero hx, smul_zero]

theorem joint (h : Evaluation L s v) :
    SMRepOn (fun _ => uncurry (fun j x => L x j))
      (uncurry (fun j (x : CEu 3) => v j x.toVc)) {p | p.2.toVc ∈ s} := by
  refine SMRepOn.congr (action_smooth (Y := Y) h.smooth
    (p := Prod.snd) SMRepOn.id.snd SMRepOn.id.fst (fun _ hp => hp)) ?_
  exact fun _ hp => h.eq hp _

theorem rep (h : Evaluation L s v)
    {j' : ℕ → VJet d} {j : Col (VJet d)} {x' : ℕ → R3} {x}
    (hj : Represents j' j) (hx : Represents (fun i => (x' i).ofLp) x) (hs : x ∈ s) :
    Represents (fun i => L (x' i) (j' i)) (v j x) :=
  h.joint.repOn hs (hj.prod (Rep.toEuclid hx))

omit [NormedAddCommGroup F] [NormedSpace ℝ F] [ModelNorm Y (fun _ => F)] in
theorem reg_asymptoticVector {f : Col (VJet d) → AsymptoticVector3 → Y}
    (hf : RegularOn (fun p : Col (VJet d) × CEu 3 => f p.1 p.2.toVc) {p | p.2.toVc ∈ s}) :
    RegularOn (uncurry f) {p | p.2 ∈ s} :=
  hf.comp (f := fun p : Col (VJet d) × AsymptoticVector3 => (p.1, CEu.ofVc p.2))
    (RegularOn.id.fst.prod (CEu.ofVc_smooth.regOn.comp RegularOn.id.snd (mapsTo_univ _ _)))
    (fun _ hp => hp)

theorem reg_joint (h : Evaluation L s v) :
    RegularOn (uncurry v) {p | p.2 ∈ s} :=
  reg_asymptoticVector h.joint.regOn

end Evaluation

theorem Evaluation.cjet [FiniteDimensional ℝ F] (h : Evaluation L s v)
    {x : AsymptoticVector3} {j : Col (VJet d)} {R A B : ℝ} (hs : x ∈ s) (hx : ‖x‖ ≤ R) (hj : ‖j‖ ≤ A)
    (hl : JetBound {y | ‖y‖ ≤ R} (liftField L) (CEu.ofVc x) B) :
    JetBound ({k | ‖k‖ ≤ A} ×ˢ {y | ‖y‖ ≤ R}) (uncurry v) (j, x) (A * B) := by
  rw [mul_comm]
  refine (action_jetNorm (Y := Y) (jetNorm_ofVc (jetNorm_snd hx)) (jetNorm_fst hj) hl).congr ?_
  exact (continuous_snd.continuousAt.eventually (h.isOpen.mem_nhds hs)).mono fun p hp =>
    h.eq hp p.1

end

theorem lift_eq {z : ℕ → ℝ} {a : 𝓡} (h : Represents z a) : DCol.lift z = a :=
  (DCol.represents_lift h.poly).eq h

variable [HarmTheory]

theorem eval_ok (d) :
    Evaluation (evalL (d := d)) univ (fun j x => CEu.ofVc (ceval j x)) where
  isOpen := isOpen_univ
  smooth := (poly_eval d).rep
  eq {x} hs j := by
    have h := represents_app (Y := CEu 3) (poly_eval d).rep hs j
    refine funext fun k => ?_
    change ceval j x k = _
    rw [ceval]
    exact lift_eq (Rep.ofEuclid h k)
  zero h := (h trivial).elim

theorem outer_ok (d) :
    Evaluation (outerL (d := d)) {x | x ≠ 0} (fun j x => CEu.ofVc (couter j x)) where
  isOpen := isOpen_ne_fun continuous_id continuous_const
  smooth := (inverse_outer d).rep
  eq {x} hs j := by
    have h := represents_app (Y := CEu 3) (inverse_outer d).rep hs j
    rw [couter, ite_eq_right hs]
    exact funext fun k => lift_eq (Rep.ofEuclid h k)
  zero {x} h j := by
    rw [couter, ite_eq_left (not_not.mp h)]
    rfl

theorem potential_ok (d) :
    Evaluation (potentialL (d := d)) univ cpotential where
  isOpen := isOpen_univ
  smooth := (poly_potential d).rep
  eq hs j := by
    rw [cpotential]; exact lift_eq (represents_app (poly_potential d).rep hs j)
  zero h := (h trivial).elim

theorem outerPotential_ok (d) :
    Evaluation (outerPotentialL (d := d)) {x | x ≠ 0} couterPotential where
  isOpen := isOpen_ne_fun continuous_id continuous_const
  smooth := (inverse_outerPotential d).rep
  eq hs j := by
    rw [couterPotential, ite_eq_right hs]
    exact lift_eq (represents_app (inverse_outerPotential d).rep hs j)
  zero h j := by rw [couterPotential, ite_eq_left (not_not.mp h)]

theorem eval_joint {j : Col (VJet d)} {x : AsymptoticVector3}
    {A R : ℝ} (hj : ‖j‖ ≤ A) (hx : max 1 ‖x‖ ≤ R) :
    JetBound ({k | ‖k‖ ≤ A} ×ˢ {y | ‖y‖ ≤ R}) (uncurry ceval) (j, x) (A * R ^ d) :=
  jetNorm_toVc ((eval_ok d).cjet trivial ((le_max_right ..).trans hx) hj ((poly_eval d).cjet hx))

theorem outer_joint {j : Col (VJet d)} {x : AsymptoticVector3} {A : ℝ}
    (hj : ‖j‖ ≤ A) (hx : x ≠ 0) :
    JetBound ({k | ‖k‖ ≤ A} ×ˢ {y | ‖y‖ ≤ ‖x‖}) (uncurry couter) (j, x)
      (A * ‖x‖⁻¹ ^ 3 * (max 1 ‖x‖⁻¹) ^ d) := by
  rw [mul_assoc]
  exact jetNorm_toVc ((outer_ok d).cjet hx le_rfl hj ((inverse_outer d).cjet hx))

/-! ### Potentials -/

omit [HarmTheory] in
public theorem vrep_seq (x : AsymptoticVector3) : VRep (fun i => WithLp.toLp 2 (reprSeq x i)) x :=
  represents_reprSeq x

theorem gradient (j : Col (VJet d)) (x) :
    cgrad univ (cpotential j) x = ceval j x := by
  have hx := vrep_seq x
  have hj := represents_reprSeq j
  have h := potential_ok d
  exact ((h.joint.grad_snd (fun _ => h.isOpen)).repOn trivial (hj.prod (Rep.toEuclid hx))).eq_of_eq
    ((eval_ok d).rep hj hx trivial)
    (.of_forall fun _ => congrFun (grad_potential _) _)

theorem outer_gradient (j : Col (VJet d)) {x} (hne : x ≠ 0) :
    cgrad univ (couterPotential j) x = couter j x := by
  have hx := vrep_seq x
  have hj := represents_reprSeq j
  have h := outerPotential_ok d
  exact ((h.joint.grad_snd (fun _ => h.isOpen)).repOn hne (hj.prod (Rep.toEuclid hx))).eq_of_eq
    ((outer_ok d).rep hj hx hne)
    (((Rep.toEuclid hx).ev_ne_zero hne).mono fun _ => grad_outerPotential _)

public theorem colPotential : ColPotential where
  represents_cpotential hj hx := (potential_ok _).rep hj hx trivial
  represents_couterPotential hj hx hne := (outerPotential_ok _).rep hj hx hne
  regular_cpotential d := (potential_ok d).reg_joint
  regularOn_couterPotential d := (outerPotential_ok d).reg_joint
  cgrad_cpotential j := funext (gradient j)
  cgrad_couterPotential := outer_gradient
  cpotential_add := (potential_ok _).add
  cpotential_smul := (potential_ok _).smul
  couterPotential_add := (outerPotential_ok _).add
  couterPotential_smul := (outerPotential_ok _).smul
  cjet_cpotential_joint {d} _ _ _ _ hj hx :=
    (potential_ok d).cjet trivial ((le_max_right ..).trans hx) hj ((poly_potential d).cjet hx)
  cjet_couterPotential_joint hj hx := by
    rw [mul_assoc]
    exact (outerPotential_ok _).cjet hx le_rfl hj ((inverse_outerPotential _).cjet hx)

/-! ### Velocity fields -/

open scoped Matrix.Norms.Elementwise

namespace Evaluation

variable {L : R3 → VJet d →L[ℝ] R3} {s : Set AsymptoticVector3}
  {v : Col (VJet d) → AsymptoticVector3 → AsymptoticVector3}

omit [HarmTheory]

theorem reg (h : Evaluation L s (fun j x => CEu.ofVc (v j x))) :
    RegularOn (uncurry v) {p | p.2 ∈ s} :=
  CEu.toVc_smooth.regOn.comp h.reg_joint (mapsTo_univ _ _)

theorem jacobian (h : Evaluation L s (fun j x => CEu.ofVc (v j x))) :
    SMRepOn (fun _ p => Matrix.of fun l k => partialDeriv k (fun z => L z p.1) p.2 l)
      (fun p : Col (VJet d) × CEu 3 => jacobianWithin univ (v p.1) p.2.toVc)
      {p | p.2.toVc ∈ s} :=
  SMRepOn.matrix_iff.mpr fun l k =>
    (CEu.toVc_smooth.comp_univ (h.joint.partialDeriv_snd (fun _ => h.isOpen) k)).proj l

theorem reg_jacobian (h : Evaluation L s (fun j x => CEu.ofVc (v j x))) :
    RegularOn (fun p : Col (VJet d) × AsymptoticVector3 => jacobianWithin univ (v p.1) p.2)
      {p | p.2 ∈ s} :=
  reg_asymptoticVector (f := fun j => jacobianWithin univ (v j)) h.jacobian.regOn

theorem potential (h : Evaluation L s (fun j x => CEu.ofVc (v j x)))
    {j' : ℕ → VJet d} {j} {x' : ℕ → R3} {x}
    (hj : Represents j' j) (hx : VRep x' x) (hs : x ∈ s)
    (hp : Ev i, IsPotentialAt (fun z => L z (j' i)) (x' i)) :
    cdiv univ (v j) x = 0 ∧ ccurl univ (v j) x = 0 := by
  have hr := hj.prod (Rep.toEuclid hx)
  have hd := (h.joint.coordDivergence_snd (fun _ => h.isOpen)).repOn hs hr
  have hc := (h.joint.curl_snd (fun _ => h.isOpen)).repOn hs hr
  exact ⟨hd.eq_of_eq Represents.zero (hp.mono fun _ hi => hi.coordDivergence_zero),
    hc.eq_of_eq Represents.zero (hp.mono fun _ hi => hi.curl_zero)⟩

end Evaluation

theorem pot_ceval (j : Col (VJet d)) (x) :
    cdiv univ (ceval j) x = 0 ∧ ccurl univ (ceval j) x = 0 :=
  (eval_ok d).potential (represents_reprSeq j) (vrep_seq x) trivial (.of_forall fun _ => pot_eval _ _)

theorem pot_couter (j : Col (VJet d)) {x} (hx : x ≠ 0) :
    cdiv univ (couter j) x = 0 ∧ ccurl univ (couter j) x = 0 :=
  (outer_ok d).potential (represents_reprSeq j) (vrep_seq x) hx
    (((Rep.toEuclid (vrep_seq x)).ev_ne_zero hx).mono fun _ hi => pot_outer _ hi)

omit [HarmTheory] in
theorem slice {v : Col (VJet d) → AsymptoticVector3 → AsymptoticVector3} {j x} {R A : ℝ} (hR : 0 ≤ R)
    (h : JetBound ({k | ‖k‖ ≤ ‖j‖} ×ˢ {y | ‖y‖ ≤ R}) (uncurry v) (j, x) A) :
    JetBound {y | ‖y‖ ≤ R} (v j) x A :=
  h.comp ((JetBound.const j).map.prod (PositiveOrderJetBound.id (by simpa) subset_rfl))

theorem jetNorm_eval (j : Col (VJet d)) (x) :
    JetBound {y | ‖y‖ ≤ max 1 ‖x‖} (ceval j) x (‖j‖ * (max 1 ‖x‖) ^ d) :=
  slice (by positivity) (eval_joint le_rfl le_rfl)

theorem jetNorm_outer (j : Col (VJet d)) {x} (hx : x ≠ 0) :
    JetBound {y | ‖y‖ ≤ ‖x‖} (couter j) x (‖j‖ * ‖x‖⁻¹ ^ 3 * (max 1 ‖x‖⁻¹) ^ d) :=
  slice (norm_nonneg _) (outer_joint le_rfl hx)

theorem jacobian_eval (j : Col (VJet d)) {x} (hx : ‖x‖ ≤ 1) :
    JetBound {y | ‖y‖ ≤ 1} (jacobianWithin univ (ceval j)) x ‖j‖ :=
  JetBound.jacobianWithin_of_asymptoticUnitVec_mem
    (by simpa [max_eq_left hx] using jetNorm_eval j x) (fun i => (norm_asymptoticUnitVec i).le)

theorem jacobian_outer (j : Col (VJet d)) {x} (hx : ‖x‖ = 1) :
    JetBound {y | ‖y‖ ≤ 1} (jacobianWithin univ (couter j)) x ‖j‖ := by
  have h : x ≠ 0 := norm_ne_zero_iff.mp (by simp [hx])
  exact JetBound.jacobianWithin_of_asymptoticUnitVec_mem
    (by simpa [hx] using jetNorm_outer j h) (fun i => (norm_asymptoticUnitVec i).le)

omit [HarmTheory] in
theorem lip {s : Set AsymptoticVector3}
    {f : AsymptoticVector3 → AsymptoticMatrix3} {A : ℝ} (hf : RegularOn f s)
    (hj : ∀ x ∈ s, JetBound {y | ‖y‖ ≤ 1} f x A)
    {x y} (hx : x ∈ s) (hy : y ∈ s) (hs : ball y 1 ⊆ s) :
    ‖f x - f y‖ ≤ A * ‖x - y‖ := by
  rcases lt_or_ge ‖x - y‖ 1 with h | h
  · rw [mul_comm]
    exact (hf.mono hs).lip_unit isOpen_ball (fun _ => seg_ball (mem_ball_iff_norm.mpr h))
      (fun _ hz => hj _ (hs hz))
  · apply le_trans _ (le_mul_of_one_le_right (hj x hx).nonneg h)
    exact um_sub (hj _ hx).norm (hj _ hy).norm

theorem colFunctions : ColFunctions where
  represents_ceval hj hx := (eval_ok _).rep hj hx trivial
  represents_jacobianWithin_ceval hj hx :=
    ((eval_ok _).jacobian.repOn trivial (hj.prod (Rep.toEuclid hx)) :)
  represents_couter hj hx hne := (outer_ok _).rep hj hx hne
  represents_jacobianWithin_couter hj hx hne :=
    ((outer_ok _).jacobian.repOn hne (hj.prod (Rep.toEuclid hx)) :)
  regular_ceval d := (eval_ok d).reg
  regularOn_couter d := (outer_ok d).reg
  regular_jacobianWithin_ceval d := (eval_ok d).reg_jacobian
  regularOn_jacobianWithin_couter d := (outer_ok d).reg_jacobian
  cdiv_ceval j x := (pot_ceval j x).1
  ccurl_ceval j x := (pot_ceval j x).2
  cdiv_couter j _ hx := (pot_couter j hx).1
  ccurl_couter j _ hx := (pot_couter j hx).2
  ceval_add := (eval_ok _).add
  ceval_smul := (eval_ok _).smul
  couter_add := (outer_ok _).add
  couter_smul := (outer_ok _).smul
  cjet_ceval_joint := eval_joint
  cjet_couter_joint := outer_joint
  cjet_ceval := jetNorm_eval
  cjet_couter := jetNorm_outer
  norm_jacobianWithin_ceval_unit j _ hx := (jacobian_eval j hx).norm
  lip_jacobianWithin_couter_unit {d} j x y hx hy := by
    refine lip (s := {v | ‖v‖ = 1}) ?_ (fun _ => jacobian_outer j) hx hy ?_
    · refine (outer_ok d).reg_jacobian.comp (f := fun z : AsymptoticVector3 => (j, z))
        ((RegularOn.const j).prod .id) ?_
      exact fun _ h => norm_pos_iff.mp (one_pos.trans_eq (Eq.symm h))
    · intro z hz
      exact (um_eq_of_near ((mem_ball_iff_norm.mp hz).trans_eq hy.symm)).trans hy

end

public theorem col [HarmTheory] : HarmCol where
  functions := colFunctions

public theorem evalTheory [HarmTheory] : HarmEvalTheory where
  smooth_eval d :=
    (((VJet.contDiff_evalL d).of_le le_top).comp contDiff_snd).clm_apply contDiff_fst
  smooth_outer {d p} hp :=
    (((VJet.contDiffAt_outerL d hp).of_le le_top).comp p
      contDiffAt_snd).clm_apply contDiffAt_fst
  rep_eval d := (HarmProof.eval_ok d).joint
  rep_outer d := (HarmProof.outer_ok d).joint

end SolidHarmonic.HarmProof

end

end OAI.Analysis.Harmonic

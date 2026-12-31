module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube.Lines
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube.ProfileGeometry
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

/-!
# Field estimates and uniform margins for the symbol algebra

This file completes `SymAPI`; see `Lines` for definitions and `Charged`
for algebraic proofs at a point. Geometric inputs here are the margins
on ray charts and coframes from the hypotheses of slab continuation
(further developed in `Profile.Geometry`, `Room`); no further geometry
or combinatorics of the interaction region is needed.

* Fields without charge dependence have `Static` estimates. In
  particular `lay` fields are globally extended via smooth maps; to
  bound their derivatives it is enough to have bounded arguments
  with the right derivative costs.
* Charge dependence only via scaled winding numbers, inverses thereof
  (`beat`), and branching (`pickBranch`), all constant in spacetime
  and family parameter. Thus estimates with depth-power loss, i.e.,
  subpower loss in the small parameter (`Pricing`). We build fields
  with these bounds via bilinear operations.

We also have to justify the extension from algebra over the collars:
make sure denominators don't vanish there, with uniform margin.

* An adapted dual pair of bases `Sym.Compass` varies in a compact range.
  The transverse metric is uniformly positive definite
  (`Lines.within_angle`).
* Likewise the two sheets' optical cross-term is separated from zero
  uniformly where on both collars.
* Thus we have the exact symbol laws during all sheet interactions,
  also the margins needed to divide at modes in the winding band.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube

set_option autoImplicit false

@[expose] public section
noncomputable section

section
open scoped Extensions.Matrix Ultra.Grow
open CEFE
open scoped Matrix Matrix.Norms.Elementwise ContDiff
open scoped FastInstances FastInstances.Normed FastInstances.Elementwise Fleet

sb_fix_matrix
open Ultra

namespace Lines
open scoped DecArith PolyFamily

variable [Setup]
variable {E F G : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-! ## Static fields -/

namespace Static

variable {f : [UIdx] → [Load] → Fld E} {g : [UIdx] → [Load] → Fld F}

lemma make (h : Ev (Family (vary f)))
    (hs : ∀ [Pick] (x : Hy (V 4)), Ev (x ∈ slab) → SeasonAt q₀ 19 f x) :
    Static f where
  family := h
  season := hs _
  spot := season_to_spot (h.mono fun H => H.fine param) hs
  pdSpot i := season_to_spot (h.mono fun H => (H.fine param).pd i)
    (fun x hx => (hs x hx).pd i)

lemma const {c : Hy E} (hc : ‖c‖ ≲ 1) :
    Static (fun _ => c) :=
  make (.of_forall (Family.fixed (Fine.const _))) (fun _ _ => .const hc)

lemma pair (hf : Static f) (hg : Static g) :
    Static (fun x => (f x, g x)) :=
  make ((hf.family.and hg.family).mono fun h => h.1.pair h.2)
    (fun _ hx => (hf.season hx).pair (hg.season hx))

lemma smooth [FiniteDimensional ℝ E] {φ : E → F} (hf : Static f)
    (h : ContDiff ℝ ∞ φ) :
    Static (fun x => φ (f x)) :=
  make (hf.family.mono fun H => H.post fun _ _ => h.contDiffAt)
    (fun _ hx => (hf.season hx).smooth h)

lemma combine {ι : Type} [Fintype ι] {q : [UIdx] → [Load] → ι → Fld E}
    (h : ∀ i, Static (q i)) :
    Static (fun x i => q i x) := by
  refine make ?_ (fun _ hx => SeasonAt.pi (fun i => (h i).season hx))
  have hh : Ev (∀ i, Family (vary (q i))) := Filter.eventually_all.mpr fun i => (h i).family
  exact hh.mono fun H => Family.pi H

end Static

section
variable [Ready] (s : Bool)

lemma static_ref : Static refSol :=
  Static.make (Ready.inputs.mono fun h => h.refFamily) fun _ hx =>
    (given.refTame.season hx (loaded.mono fun h => h.refFine.cd.contDiffAt)).mono (by decide)

lemma static_frame : Static frame :=
  static_ref.smooth (φ := Split.cof) (by poly_fam)

lemma static_along (i : Fin 4) : Static (along s i) :=
  Static.make (rack.mono fun h => h.along_family s i) (fun _ => along_season s i)

lemma static_across (i : Fin 4) : Static (across s i) :=
  Static.make (rack.mono fun h => h.across_family s i) (fun _ => across_season s i)

lemma static_beam : Static (beam s) := static_along s 0

lemma static_optic : Static (optic s) := static_across s 1

lemma static_prism : Static (prism s) :=
  static_frame.pair ((static_optic s).pair (static_across s 2))

lemma static_lay (f : Sym.Prism → E) : Static (lay s f) :=
  (static_prism s).smooth blanket_cd

lemma static_send : Static (send s) := by unfold send; apply static_lay

lemma static_hear : Static (hear s) := by unfold hear; apply static_lay

lemma static_clear : Static (clear s) := by unfold clear; apply static_lay

lemma static_soundOut : Static (soundOut s) := by unfold soundOut; apply static_lay

lemma static_speed : Static (speed s) := by unfold speed; apply static_lay

lemma static_whole : Static (whole s) := by unfold whole; apply static_lay

lemma static_readPP : Static (readPP s) := by unfold readPP; apply static_lay

lemma static_inside : Static (inside s) := by unfold inside; apply static_lay

lemma static_axis : Static (axis s) := by unfold axis; apply static_lay

lemma static_time : Static (time s) := by unfold time; apply static_lay

lemma static_invTime : Static (invTime s) := by unfold invTime; apply static_lay

lemma static_crossTerm : Static crossTerm :=
  ((static_optic true).pair ((static_time false).pair (static_beam false))).smooth
    (φ := fun d : V 4 × ℝ × V 4 => dot4 d.1 (d.2.1 • d.2.2)) (by poly_fam)

lemma static_crossInv : Static crossInv := static_crossTerm.smooth blanket_cd

omit [Ready] in
private lemma cut_range :
    0 ≤ r * 0.65 ∧ r * 0.65 < r * 0.75 ∧ r * 0.75 < r :=
  ⟨by darith [Setup.r_pos], by darith [Setup.r_pos], by darith [Setup.r_pos]⟩

lemma static_cut : Static (viaRay s (rayCut (r * 0.65) (r * 0.75))) := by
  obtain ⟨ha,hc,hr⟩ := cut_range
  exact Static.make (rack.mono fun h => h.rayCut_family s ha hc hr)
    (fun _ hx => (via_rayCut_season s ha hc hr hx).mono (by decide))

lemma static_isolate : Static (isolate s) := by
  unfold isolate
  let φ (d : ((Current →L[ℝ] ℝ) × V 4) × (ℝ × ℝ × V 4) × ℝ) :=
    let uno := d.1.1.comp (asCL (long4 d.1.2))
    let dos := (d.2.1.1 * d.2.1.2.1) • asCL (mdot d.2.1.2.2)
    uno + d.2.2 • (dos - uno)
  refine (((static_readPP s).pair (static_beam s)).pair
    (((static_invTime s).pair (static_crossInv.pair (static_inside (!s)))).pair
      (static_cut (!s)))).smooth (φ := φ) ?_
  dsimp only [φ]
  apply contDiffOn_univ.mp
  apply contDiffOn_clm_apply.mpr
  intro v
  apply ContDiff.contDiffOn
  simp only [add_apply, sub_apply, ContinuousLinearMap.comp_apply, smul_apply]
  apply ContDiff.add
  · exact ContDiff.clm_apply (by fun_prop) (by poly_fam)
  apply ContDiff.fun_smul
  · fun_prop
  apply ContDiff.sub
  · poly_fam
  exact ContDiff.clm_apply (by fun_prop) (by poly_fam)

/-- Bases on both sides of the coframe. -/
abbrev PairingData := Mtx × Frm (V 4) × Frm (V 4)

def pairData [Load] (s : Bool) (x : V 4) : PairingData :=
  (frame x, fun i => across s i x, fun i => along s i x)

lemma static_data : Static (pairData s) :=
  static_frame.pair ((Static.combine (static_across s)).pair (Static.combine (static_along s)))

omit [Ready] in
lemma spatial_span [Load] (k : V 3) (x : V 4) :
    spatialCov s k x = Sym.span3 (pairData s x).2.1 k := rfl

omit [Ready] in
lemma angle_span [Load] (k : V 2) (x : V 4) :
    spatialCov s (tx 0 k) x = Sym.span2 (pairData s x).2.1 k := by
  rw [spatial_span, Sym.span3, tx_zero, zero_smul, zero_add]
  rfl

lemma static_strike {k : Hy (V 3)} (hk : ‖k‖ ≲ 1) : Static (strike s k) := by
  have hd : ‖sideDir k‖ ≲ 1 := by simp only [sideDir_norm]; ugrow []
  let φ (d : PairingData × V 2 × V 3) : Sym.Prism × V 4 :=
    ((d.1.1, d.1.2.1 1, Sym.span2 d.1.2.1 d.2.1), Sym.span3 d.1.2.1 d.2.2)
  unfold strike
  simp only [sidePrism_eq, angle_span]
  exact (((static_data s).pair ((Static.const hd).pair (Static.const hk))).smooth
    (φ := φ) (by dsimp only [φ]; poly_fam)).smooth blanket_cd

end

/-! ## Pricing rules -/

abbrev Batch (E : Type) := [UIdx] → [Load] → Charge → Fld E

lemma Static.pricing {f : [UIdx] → [Load] → Fld E} (hf : Static f) : Pricing (fun _ => f) where
  family := hf.family.mono fun H _ => H
  spot _ := hf.spot
  pdSpot _ := hf.pdSpot

namespace Pricing
open Size.Extensions

lemma const {c : Hy (Charge → E)} (hc : ∀ k : Hy Charge, Ev (Band k) → Size 0 (c k)) :
    Pricing (fun k _ => c k) where
  family := .of_forall fun _ => Family.fixed (Fine.const _)
  spot hk := Spot.const (hc _ hk)
  pdSpot _ _ := Spot.zero.congr (.of_forall (funext fun _ => (pd_const ..).symm))

variable {f g : Batch E} {y : Batch F}

lemma add (hf : Pricing f) (hg : Pricing g) : Pricing (fun k x => f k x + g k x) where
  family := (hf.family.and hg.family).mono fun h k => (h.1 k).add (h.2 k)
  spot hk := (hf.spot hk).add (hg.spot hk)
  pdSpot hk i := ((hf.pdSpot hk i).add (hg.pdSpot hk i)).congr <|
    ((hf.spot hk).fine.and (hg.spot hk).fine).mono fun h => funext fun x =>
      (pd_add (h.1.diff x) (h.2.diff x)).symm

lemma map [FiniteDimensional ℝ E] (hf : Pricing f) {L : E → F} (h : IsLinearMap ℝ L) :
    Pricing (fun k x => L (f k x)) where
  family := hf.family.mono fun H k => (H k).map h
  spot hk := (hf.spot hk).map h
  pdSpot hk i := ((hf.pdSpot hk i).map h).congr <|
    (hf.spot hk).fine.mono fun H => funext fun x => (pd_clm_comp h.tubeCL (H.diff x)).symm

lemma bi [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (hf : Pricing f) (hy : Pricing y) {L : E → F → G} (h : IsBilinearMap ℝ L) :
    Pricing (fun k x => L (f k x) (y k x)) where
  family := (hf.family.and hy.family).mono fun H k => (without_expected_type (H.1 k).bi h (H.2 k))
  spot hk := by simpa only [add_zero] using (hf.spot hk).bi h (hy.spot hk)
  pdSpot hk i := by
    have h' := ((hf.pdSpot hk i).bi h (hy.spot hk)).add ((hf.spot hk).bi h (hy.pdSpot hk i))
    rw [add_zero] at h'
    exact h'.congr (((hf.spot hk).fine.and (hy.spot hk).fine).mono fun H => funext fun x =>
      (pd_bilinear h.toContinuousBilinearMap (H.1.diff x) (H.2.diff x)).symm)

lemma zero : Pricing (fun _ _ => (0 : E)) := const (fun _ _ => .zero)

lemma congr (hf : Pricing f) (e : ∀ [UIdx] [Load] k x, f k x = g k x) : Pricing g :=
  (show @f = @g by funext _ _ k x; exact e k x) ▸ hf

lemma choose (hf : Pricing f) (hg : Pricing g) (p : Charge → Prop) [DecidablePred p] :
    Pricing (fun k => if p k then f k else g k) where
  family := by
    filter_upwards [hf.family, hg.family] with _ H H'
    intro k
    by_cases h : p k
    · simpa only [ite_eq_left h] using H k
    · simpa only [ite_eq_right h] using H' k
  spot {_ k} hk := by
    by_cases h : Ev (p k)
    · exact (hf.spot hk).congr (h.mono fun hp => by rw [ite_eq_left hp])
    · exact (hg.spot hk).congr ((ev_not.mpr h).mono fun hp => by rw [ite_eq_right hp])
  pdSpot {_ k} hk i := by
    by_cases h : Ev (p k)
    · exact (hf.pdSpot hk i).congr (h.mono fun hp => by rw [ite_eq_left hp])
    · exact (hg.pdSpot hk i).congr ((ev_not.mpr h).mono fun hp => by rw [ite_eq_right hp])

lemma pick {q : [UIdx] → [Load] → Charge → Bool → Fld E}
    (hq : ∀ i, Pricing (fun k => q k i)) (hf : Pricing f) :
    Pricing (fun k => pickBranch k (q k) (f k)) :=
  (hq true).choose ((hq false).choose hf _) _

lemma sum {ι : Type} {q : [UIdx] → [Load] → ι → Charge → Fld E}
    (hq : ∀ i, Pricing (q i)) (s : Finset ι) :
    Pricing (fun k x => ∑ i ∈ s, q i k x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using zero
  | insert i s hi ih =>
    simpa only [Finset.sum_insert hi] using (hq i).add ih

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] {l : Batch (E →L[ℝ] F)}

lemma clm (h : ∀ v, Pricing (fun k x => l k x v)) : Pricing l := by
  let b := Module.finBasis ℝ E
  let L i := ContinuousLinearMap.smulRightL ℝ E F (b.coord i).toContinuousLinearMap
  have hsum : Pricing (fun k x => ∑ i, L i (l k x (b i))) :=
    Pricing.sum (fun i => (h (b i)).map (L i).isLinear) _
  refine hsum.congr (fun k x => ContinuousLinearMap.ext (fun v => ?_))
  rw [sum_apply]
  change ∑ i, (b.repr v i) • l k x (b i) = _
  simp only [← map_smul, ← map_sum, b.sum_repr]

lemma sub (hf : Pricing f) (hg : Pricing g) :
    Pricing (fun k x => f k x - g k x) := by
  simp only [sub_eq_add_neg]
  exact hf.add (hg.map (plin% (fun z : E => -z)))

lemma pair (hf : Pricing f) (hy : Pricing y) :
    Pricing (fun k x => (f k x, y k x)) :=
  ((hf.map (LinearMap.inl ℝ E F).isLinear).add
    (hy.map (LinearMap.inr ℝ E F).isLinear)).congr (by intros; simp)

lemma smul {c : Batch ℝ} (hc : Pricing c) (hf : Pricing f) :
    Pricing (fun k x => c k x • f k x) :=
  hc.bi hf (by poly_fam)

lemma eval (hl : Pricing l) (v : E) : Pricing (fun k x => l k x v) :=
  hl.map (ContinuousLinearMap.apply ℝ F v).isLinear

lemma apply (hl : Pricing l) (hf : Pricing f) :
    Pricing (fun k x => l k x (f k x)) :=
  hl.bi hf ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ => map_add _, fun c l => map_smul l c⟩

end Pricing

/-! ## Charge estimates -/

section
variable [Ready]

lemma pricing_beat (s : Bool) : Pricing (fun k _ => beat s k) :=
  Pricing.const fun _ h => beat_cost h s

lemma pricing_invBeat (s : Bool) : Pricing (fun k _ => (beat s k)⁻¹) :=
  Pricing.const fun k h => by
    by_cases hk : Ev (k s = 0)
    · exact Size.zero.congr (hk.mono fun he => by rw [beat_vanish he, inv_zero])
    · have hb := band_beat h (ev_not.mpr hk)
      simp only [Size.real, Real.rpow_zero]
      ugrow [hb]

lemma pricing_moment : Pricing moment :=
  (((pricing_beat false).smul (static_optic false).pricing).add
    ((pricing_beat true).smul (static_optic true).pricing)).congr
    fun k x => (moment_pair k x).symm

set_option backward.isDefEq.respectTransparency.types false in
lemma pricing_symbol : Pricing symbol := by
  unfold symbol princ
  apply Pricing.clm
  intro u
  simp only [asCL_apply]
  refine (pricing_moment.map (plin% (fun p => long4 p u.I))).pair <|
    (pricing_moment.map (plin% (fun p => wedgeK p u.U))).pair <|
      (pricing_moment.map (plin% (fun p => wedge₂ p u.b))).pair ?_
  exact static_frame.pricing.bi pricing_moment
    (show IsBilinearMap ℝ (fun m p => Wave.kin m p u.a) by poly_fam)

lemma pricing_probe : Pricing probe := by
  unfold probe
  refine Pricing.pick (fun s => (pricing_invBeat s).smul (static_axis s).pricing)
    ((((pricing_invBeat true).smul static_crossInv.pricing).smul
      (static_time false).pricing).smul (static_beam false).pricing)

lemma pricing_cmpE : Pricing cmpE := by
  unfold cmpE
  exact Pricing.clm fun v => pricing_probe.map (plin% (fun p => contract4 p v))

lemma pricing_cmpF : Pricing cmpF := by
  unfold cmpF
  exact Pricing.clm fun v => pricing_probe.map (plin% (fun p => Sym.ctr₂ p v))

lemma pricing_cmpG : Pricing cmpG := by
  unfold cmpG
  exact Pricing.clm fun v => pricing_probe.map (plin% (fun p => ctr₃ p v))

lemma pricing_project [FiniteDimensional ℝ E] :
    Pricing (fun k x =>
      asCL (long4 (moment k x) ∘ contract4 (probe k x)) : Batch (Frm E →L[ℝ] Frm E)) :=
  Pricing.clm fun v => pricing_moment.bi pricing_probe
    (show IsBilinearMap ℝ (fun p z => long4 p (contract4 z v)) by poly_fam)

lemma pricing_gaugeU : Pricing gaugeU := by unfold gaugeU; exact pricing_project

lemma pricing_gaugeE : Pricing gaugeE := by unfold gaugeE; exact pricing_project

lemma pricing_gaugeA : Pricing gaugeA := by unfold gaugeA; exact pricing_project

lemma pricing_gaugeB : Pricing gaugeB := by
  unfold gaugeB
  exact Pricing.clm fun v => pricing_moment.bi pricing_probe
    (show IsBilinearMap ℝ (fun p z => wedgeK p (Sym.ctr₂ z v)) by poly_fam)

lemma pricing_gauge : Pricing gauge := by
  unfold gauge
  exact Pricing.clm fun v => Pricing.zero.pair <|
    (pricing_gaugeU.eval v.U).pair ((pricing_gaugeB.eval v.b).pair (pricing_gaugeA.eval v.a))

lemma pricing_tt : Pricing tt := by
  unfold tt
  apply Pricing.pick _ Pricing.zero
  intro s
  exact Pricing.clm fun v => (static_send s).pricing.apply ((static_hear s).pricing.eval v)

lemma pricing_cok : Pricing cok := by
  unfold cok
  exact Pricing.pick (fun s => (static_soundOut s).pricing) Pricing.zero

lemma pricing_cmpH : Pricing cmpH := by
  unfold cmpH
  refine Pricing.pick (fun s => (pricing_invBeat s).smul (static_clear s).pricing) ?_
  have hr : Pricing (fun k _ => (2 * beat false k * beat true k)⁻¹) := by
    simp only [mul_inv_rev]
    exact (pricing_invBeat true).smul ((pricing_invBeat false).map
      (plin% (fun x : ℝ => x * (2:ℝ)⁻¹)))
  have hp := (static_frame.smooth (show ContDiff ℝ ∞ (blanket port.range biPole)
    from blanket_cd)).pricing.apply pricing_moment
  exact Pricing.clm fun v => (hr.smul static_crossInv.pricing).smul
    ((hp.eval v).sub (pricing_gaugeA.apply (hp.eval v)))

lemma pricing_cmp : Pricing cmp := by
  unfold cmp
  exact Pricing.clm fun v => (pricing_cmpE.eval v.E).pair <|
    (pricing_cmpF.eval v.F).pair ((pricing_cmpG.eval v.G).pair (pricing_cmpH.eval v.H))

end

/-! ## Optical constraints

We work with pairs of bases and the ambient coframe. These data on
the collar (in the slab) stay in a compact satisfying the optical
constraints. Chart and inverse-chart Jacobians give the bases there.

In particular `Sym.Compass` applies, and raising the optical
covector gives a multiple of the beam.
-/

namespace PairingData

abbrev Y (d : PairingData) := d.2.1
abbrev Z (d : PairingData) := d.2.2

def low (d : PairingData) := Sym.lower d.1 (d.Z 0)
def rate (d : PairingData) := dot4 d.low (d.Z 1)

def Valid (d : PairingData) : Prop :=
  d.1 ∈ port.range ∧
  d.Z 0 0 = 1 ∧
  (∀ i j, dot4 (d.Y i) (d.Z j) = if i = j then 1 else 0) ∧
  ∀ i, i ≠ 1 → dot4 d.low (d.Z i) = 0

lemma closed : IsClosed {d | Valid d} := by
  simp only [Valid, Set.ofPred_and, Set.ofPred_forall]
  refine (port.compact.isClosed.preimage continuous_fst).inter
    ((isClosed_eq (by unfold Z; fun_prop) continuous_const).inter
      ((isClosed_iInter fun i => isClosed_iInter fun j => isClosed_eq ?_ continuous_const).inter
        (isClosed_iInter fun i => isClosed_iInter fun _ => isClosed_eq ?_ continuous_const)))
  · exact (show ContDiff ℝ ∞ (fun d : PairingData => dot4 (d.Y i) (d.Z j)) by
      poly_fam).continuous
  · exact (show ContDiff ℝ ∞ (fun d : PairingData => dot4 d.low (d.Z i)) by
      poly_fam).continuous

variable {d : PairingData}

lemma Valid.rate_mul (h : d.Valid) : d.low = d.rate • d.Y 1 := by
  let A : Mtx := d.Y
  let B : Mtx := d.Z
  have e : A * Bᵀ = 1 := by
    ext i j
    rw [Matrix.one_apply]
    change d.Y i ⬝ᵥ d.Z j = _
    rw [← Sym.euclid_dot, h.2.2.1]
  have e' : d.low ᵥ* Bᵀ = (d.rate • d.Y 1) ᵥ* Bᵀ := by
    funext i
    change d.low ⬝ᵥ d.Z i = (d.rate • d.Y 1) ⬝ᵥ d.Z i
    rw [← Sym.euclid_dot, ← Sym.euclid_dot, (Sym.euclid_r ..).map_smul, h.2.2.1]
    by_cases hi : i = 1
    · rw [hi, ite_eq_left rfl, smul_eq_mul, mul_one]; rfl
    · rw [ite_eq_right (Ne.symm hi), h.2.2.2 i hi, smul_zero]
  have f := congrArg (· ᵥ* A) e'
  simpa only [Matrix.vecMul_vecMul, mul_eq_one_comm.mp e, Matrix.vecMul_one] using f

lemma Valid.vec_mul (h : d.Valid) :
    d.Z 0 = d.rate • Sym.vec d.1 (d.Y 1) := by
  rw [← (plin% (Sym.vec d.1)).map_smul, ← h.rate_mul, low,
    Sym.vec_lower (port_vertical h.1).det]

lemma Valid.rate_unit (h : d.Valid) : d.rate * Sym.vec d.1 (d.Y 1) 0 = 1 :=
  (congrFun h.vec_mul.symm 0).trans h.2.1

lemma Valid.beam (h : d.Valid) :
    Sym.vec d.1 (d.Y 1) = Sym.vec d.1 (d.Y 1) 0 • d.Z 0 := by
  rw [h.vec_mul, smul_smul, mul_comm, h.rate_unit, one_smul]

lemma Valid.compass (h : d.Valid) : Sym.Compass d.1 (d.Y 1) d.Y d.Z :=
  ⟨port_vertical h.1, rfl, fun i hi => by
    rw [Sym.dotQ, h.beam, (plin% (dot4 (d.Y i))).map_smul, h.2.2.1, ite_eq_right hi, smul_zero],
    h.2.2.1⟩

end PairingData

lemma collar_nine [Load] {s : Bool} : collar s ⊆ tube s (0.9*r) :=
  tube_mono (by darith [Setup.r_pos])

omit [Setup] in
lemma pairing_dot [Load] {x : V 4} (hd : (frame x).det ≠ 0) (u v : V 4) :
    pairing x u v = dot4 (Sym.lower (frame x) u) v := by
  have h := Sym.dotQ_inside (frame x) (Sym.lower (frame x) u) (Sym.lower (frame x) v)
  simp only [Sym.dotQ, Sym.inside_eq hd, Sym.vec_lower hd] at h
  exact h.symm

lemma valid [UIdx] [Load] (L : Sound) {s : Bool} {x : V 4} (hx : x ∈ slab ∩ collar s) :
    (pairData s x).Valid := by
  have ht := collar_nine hx.2
  refine ⟨L.mem hx.1, L.beam_time ht, fun i j => ?_, fun i hi => ?_⟩
  · rw [Sym.euclid_dot]
    exact L.dual_frame ht i j
  · exact (pairing_dot (L.thread _ hx.1).det (beam s x) (along s i x)).symm.trans
      (L.beam_optical hx.1 ht i hi)

lemma Static.ceiling {f : [UIdx] → [Load] → Fld E} (hf : Static f) :
    ∃ C : ℝ, ∀ [Pick], Ev (∀ x ∈ slab, ‖f x‖ ≤ C) := by
  obtain ⟨C, _, h⟩ := uniform_ceiling (fun z : Par × V 4 => z.2 ∈ slab)
    (fun z => ‖vary f z.1 z.2‖) (fun z hz => by
      let : Pick := ⟨z.1⟩
      exact (hf.season (x := z.2) hz).val)
  exact ⟨C, h.mono fun H x hx => (H (param,x) hx).le⟩

variable [Ready]

lemma compact_pairs :
    ∃ K : Set PairingData, IsCompact K ∧ (∀ d ∈ K, d.Valid) ∧
      ∀ [Pick] (s : Bool), Ev (∀ x ∈ slab ∩ collar s, pairData s x ∈ K) := by
  choose C h using fun s => (static_data s).ceiling
  refine ⟨_, (isCompact_closedBall 0 (max (C false) (C true))).inter_right PairingData.closed,
    fun _ hd => hd.2, ?_⟩
  intro _ s
  filter_upwards [sound, h s] with _ L H
  intro x hx
  exact ⟨by rw [Metric.mem_closedBall, dist_zero_right]
            refine (H _ hx.1).trans ?_
            cases s
            · exact le_max_left ..
            · exact le_max_right .., valid L hx⟩

/-! ## Passing to the symbol fields -/

lemma compact_angles :
    ∃ K : Set Sym.Prism, IsCompact K ∧ (∀ d ∈ K, Sym.Bright d) ∧
      ∀ [Pick] (s : Bool), Ev (∀ x ∈ slab ∩ collar s, ∀ k : V 2, ‖k‖ = 1 →
        (frame x, optic s x, k 0 • across s 2 x + k 1 • across s 3 x) ∈ K) := by
  obtain ⟨K,hc,hv,h⟩ := compact_pairs
  let φ (z : PairingData × V 2) : Sym.Prism := (z.1.1,z.1.Y 1,Sym.span2 z.1.Y z.2)
  have hc' : ContDiff ℝ ∞ φ := by dsimp only [φ]; poly_fam
  refine ⟨_, (hc.prod (isCompact_sphere 0 1)).image hc'.continuous, ?_, fun s =>
    (h s).mono (fun H x hx k hk => ⟨(pairData s x, k), ⟨H _ hx, ?_⟩, rfl⟩)⟩
  · rintro _ ⟨z,hz,rfl⟩
    refine (hv _ hz.1).compass.bright (fun he => ?_)
    simpa [he] using hz.2
  · simpa [Metric.mem_sphere] using hk

lemma within_angle [Pick] (s : Bool) {k : Hy (V 2)} (hk : Ev (‖k‖ = 1))
    {x : Hy (V 4)} (hx : Ev (x ∈ slab ∩ collar s)) :
    Within Sym.Bright (frame x, optic s x, k 0 • across s 2 x + k 1 • across s 3 x) := by
  obtain ⟨K,hc,hb,h⟩ := compact_angles
  exact ⟨K,hc,hb, by filter_upwards [h s,hx,hk] with _ H Hx Hk using H _ Hx k Hk⟩

lemma shell_spec :
    IsCompact shell ∧ (∀ d ∈ shell, Sym.Bright d) ∧
      ∀ [Pick] (s : Bool), Ev (∀ x ∈ slab ∩ collar s, prism s x ∈ shell) := by
  obtain ⟨K,hc,hb,h⟩ := compact_angles
  let p (u : Set Sym.Prism) :=
    IsCompact u ∧ (∀ d ∈ u, Sym.Bright d) ∧
      ∀ [Ready] [Pick] (s : Bool), Ev (∀ x ∈ slab ∩ collar s, prism s x ∈ u)
  have ho : p shell := Classical.epsilon_spec (p := p) ⟨K,hc,hb,fun s =>
    (h s).mono fun H x hx => by
      have y := H x hx (tx 1 0) (by simp [norm_tx])
      change (_,_,(1:ℝ) • _ + (0:ℝ) • _) ∈ K at y
      rw [one_smul, zero_smul, add_zero] at y
      exact y⟩
  exact ⟨ho.1, ho.2.1, ho.2.2⟩

lemma within_prism [Pick] {s : Bool} {x : Hy (V 4)}
    (hx : Ev (x ∈ slab ∩ collar s)) :
    Within Sym.Bright (prism s x) :=
  ⟨shell, shell_spec.1, shell_spec.2.1,
    by filter_upwards [shell_spec.2.2 s,hx] with _ H Hx using H _ Hx⟩

lemma side_spec :
    IsCompact sideShell ∧ (∀ z ∈ sideShell, Sym.Bright z.1 ∧ z.2 ≠ 0) ∧
      ∀ [Pick] (s : Bool), Ev (∀ k : V 3, ‖k‖ = 1 → ∀ x ∈ slab ∩ collar s,
        (sidePrism s k x, spatialCov s k x) ∈ sideShell) := by
  obtain ⟨A,hc,hb,ha⟩ := compact_angles
  obtain ⟨K,hc',hv,h⟩ := compact_pairs
  let φ (z : PairingData × V 3) := Sym.span3 z.1.Y z.2
  have hc'' : ContDiff ℝ ∞ φ := by dsimp only [φ]; poly_fam
  let p (u : Set (Sym.Prism × V 4)) :=
    IsCompact u ∧ (∀ z ∈ u, Sym.Bright z.1 ∧ z.2 ≠ 0) ∧
      ∀ [Ready] [Pick] (s : Bool), Ev (∀ k : V 3, ‖k‖ = 1 → ∀ x ∈ slab ∩ collar s,
        (sidePrism s k x, spatialCov s k x) ∈ u)
  suffices ho : p sideShell from ⟨ho.1,ho.2.1,ho.2.2⟩
  refine Classical.epsilon_spec (p := p)
    ⟨_,hc.prod ((hc'.prod (isCompact_sphere 0 1)).image hc''.continuous),?_,?_⟩
  · rintro ⟨_,_⟩ ⟨ha',z,hz,rfl⟩
    refine ⟨hb _ ha', (hv _ hz.1).compass.span3_ne (fun he => ?_)⟩
    simpa [he] using hz.2
  · intro _ _ s
    filter_upwards [ha s,h s] with _ Ha Hp
    intro k hk x hx
    rw [sidePrism_eq, angle_span]
    exact ⟨Ha _ hx _ (sideDir_norm _), (pairData s x,k),
      ⟨Hp _ hx, by simpa [Metric.mem_sphere] using hk⟩, rfl⟩

variable [EngineAPI] [Wave.KineticAPI] [Wave.LiftAPI]

lemma lights [Pick] :
    Ev (∀ s, ∀ x ∈ slab ∩ collar s, Illuminated s x) :=
  Filter.eventually_all.mpr fun s =>
    (sound.and (shell_spec.2.2 s)).mono fun h x hx =>
      illuminated shell_spec.1 shell_spec.2.1 (h.2 x hx) (valid h.1 hx).beam

lemma strike_exact [Pick] (s : Bool) :
    Ev (∀ k : V 3, ‖k‖ = 1 → ∀ x ∈ slab ∩ collar s,
      Wave.kin (frame x) (spatialCov s k x) (strike s k x) =
        fun i => (0, whole s x i)) :=
  (lights.and (side_spec.2.2 s)).mono fun h k hk x hx =>
    kin_strike_at (h.1 _ _ hx) side_spec.1 side_spec.2.1 (h.2 k hk x hx)

/-! ## Mixed terms -/

lemma cross_unit [Pick] {x : Hy (V 4)}
    (hx : Ev (x ∈ slab ∩ (collar false ∩ collar true))) :
    crossTerm x ≐ 1 := by
  have hx' := hx.mono fun h => h.1
  have h := beam_margin (show true ≠ false by decide) hx'
    (hx.mono fun h => collar_nine h.2.2) (hx.mono fun h => collar_nine h.2.1)
  have hr : Static (fun z => (pairData true z).rate) :=
    (static_data true).smooth (φ := PairingData.rate) (by poly_fam)
  have e : Ev (pairing x (beam true x) (beam false x) =
      (pairData true x).rate * (invTime false x * crossTerm x)) := by
    filter_upwards [hx,sound,lights] with _ hx L hl
    have ht := valid L (s := true) ⟨hx.1,hx.2.2⟩
    have hf := hl false _ ⟨hx.1,hx.2.1⟩
    rw [pairing_dot (L.thread _ hx.1).det, hf.invTime_eq, crossTerm,
      (plin% (dot4 (optic true x))).map_smul, smul_eq_mul, inv_mul_cancel_left₀ hf.time_ne]
    change dot4 (pairData true x).low _ = _
    rw [ht.rate_mul, (Sym.euclid_r ..).map_smul]
    rfl
  ugrow [h, e, (hr.season hx').val, ((static_invTime false).season hx').val,
    (static_crossTerm.season hx').val]

lemma cross_spec :
    IsCompact crossShell ∧ 0 ∉ crossShell ∧
      ∀ [Pick], Ev (∀ x ∈ slab ∩ (collar false ∩ collar true), crossTerm x ∈ crossShell) := by
  let p (u : Set ℝ) :=
    IsCompact u ∧ 0 ∉ u ∧
      ∀ [Ready] [Pick], Ev (∀ x ∈ slab ∩ (collar false ∩ collar true), crossTerm x ∈ u)
  have hc {a : Hy ℝ} (ha : a ≐ 1) : Within (· ≠ 0) a := by
    obtain ⟨b,hb⟩ := bound_one_iff.mp ha.1
    obtain ⟨c,_,hc⟩ := ha.2
    refine ⟨_, (isCompact_closedBall (0 : ℝ) b).inter_right
      (isClosed_le (continuous_const (y := |(1:ℝ)|))
        (continuous_const (y := c) |>.mul continuous_id.abs)), ?_,
      ev_and.mpr ⟨by simpa only [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
                    using hb, hc⟩⟩
    rintro _ ⟨_,h⟩ rfl
    change |1| ≤ c * |0| at h
    norm_num at h
  obtain ⟨K,hk,hn,h⟩ := uniform_within isOpen_ne
    {z : Par × V 4 | z.2 ∈ slab ∩ vary (collar false ∩ collar true) z.1}
    (fun z => vary crossTerm z.1 z.2) (fun z hz => by
      let : Pick := ⟨z.1⟩
      exact hc (cross_unit (x := z.2) hz))
  have ho : p crossShell := Classical.epsilon_spec (p := p)
    ⟨K,hk,fun h => hn _ h rfl,h.mono fun H x hx => H (param,x) hx⟩
  exact ⟨ho.1,ho.2.1,ho.2.2⟩

lemma cross_inv [Pick] :
    Ev (∀ x ∈ slab ∩ (collar false ∩ collar true),
      crossTerm x ≠ 0 ∧ crossInv x = (crossTerm x)⁻¹) := by
  have hn : crossShell ⊆ {a | a ≠ 0} := by rintro _ h rfl; exact cross_spec.2.1 h
  exact cross_spec.2.2.mono fun H x hx =>
    ⟨hn (H _ hx),
     (blanket_agree cross_spec.1 isOpen_ne hn (fun _ ha => contDiffAt_id.inv ha)
       _ (H _ hx)).eq_of_nhds⟩

lemma dual_exact [Pick] (s t : Bool) :
    Ev (∀ x ∈ slab ∩ tube t (r * 0.65), ∀ i,
      isolate s x (whole t x i) = if s = t then beam t x i else 0) := by
  obtain ⟨ha,hc,hr⟩ := cut_range
  have hd : r * 0.75 ≤ r * 0.8 := by darith [Setup.r_pos]
  filter_upwards [lights,cross_inv,loaded] with _ hl hi L
  intro x hx i
  have ht : x ∈ collar t := tube_mono (hc.le.trans hd) hx.2
  have h := hl t _ ⟨hx.1,ht⟩
  split
  next he =>
    subst t
    refine isolate_self h (fun hn => ?_) i
    have hu := tube_mono hd (not_imp_comm.mp (via_rayCut_off ha hc) hn)
    exact ⟨hl _ _ ⟨hx.1, hu⟩, hi _ ⟨hx.1,by cases s; exact ⟨ht,hu⟩; exact ⟨hu,ht⟩⟩⟩
  next he =>
    obtain rfl : t = !s := by cases s <;> cases t <;> first | rfl | exact (he rfl).elim
    exact isolate_other h (L.rayCut_inner ha hc hr (subset_closure hx.2)) i

lemma lit [Pick] :
    Ev (∀ k, k ≠ 0 → Band k → ∀ x ∈ slab ∩ joint k, Lit k x) := by
  have hb : Ev (∀ s k, Band k → k s ≠ 0 → beat s k ≠ 0) :=
    Filter.eventually_all.mpr fun _ => ev_forall.mpr fun _ => ev_imp.mpr fun hk =>
      ev_imp.mpr fun hs => by ugrow [band_beat hk hs]
  filter_upwards [hb,sound,lights,cross_inv] with _ hb L hl hi
  intro k hn hk x hx
  have hc (s : Bool) (hs : k s ≠ 0) : x ∈ collar s :=
    L.closure_tube (by darith [Setup.r_pos]) (hx.2 _ hs)
  have hm (h : Mixed k) := hi x ⟨hx.1,hc _ (h _),hc _ (h _)⟩
  exact ⟨hn, hb _ _ hk, fun hs => hl _ _ ⟨hx.1,hc _ hs⟩,
    fun h => (hm h).1, fun h => (hm h).2,
    pole_blanket port.compact (fun _ h => (port_vertical h).det) (L.mem hx.1)⟩

lemma moment_unit [Pick] {k : Hy Charge} (hk : Ev (k ≠ 0 ∧ Band k))
    {x : Hy (V 4)} (hx : Ev (x ∈ slab ∩ joint k)) :
    ‖moment k x‖ ≐[loss] 1 := by
  have hb := (ev_and.mp hk).2
  have hs := hx.mono fun h => h.1
  have hp := (pricing_probe.spot hb).val hs
  have hm := (pricing_moment.spot hb).val hs
  simp only [Size, Real.rpow_zero] at hp hm
  let D := (show IsBilinearMap ℝ dot4 by poly_fam).toContinuousBilinearMap
  have h : Ev (D (moment k x) (probe k x) = 1) := by
    filter_upwards [lit,hk,hx] with _ l b h using (l k b.1 b.2 x h).probe_dot
  vgrow [hp, hm, h]

lemma mixed_unit [Pick] {k : Hy Charge} (hk : Ev (Mixed k ∧ Band k))
    {x : Hy (V 4)} (hx : Ev (x ∈ slab ∩ joint k)) :
    Wave.quad (frame x) (moment k x) ≐[loss] 1 := by
  have h : Ev (Wave.quad (frame x) (moment k x) = 2 * beat false k * beat true k * crossTerm x) := by
    filter_upwards [lit,hk,hx] with _ l b h
    exact (l k (fun e => b.1 false (by rw [e]; rfl)) b.2 x h).quad_mixed b.1
  have hc := cross_unit (x := x) (by
    filter_upwards [loaded,hk,hx] with _ L b h
    have a (s) : x ∈ collar s := L.closure_tube (by darith [Setup.r_pos]) (h.2 s (b.1 s))
    exact ⟨h.1,a _,a _⟩)
  have hb (s : Bool) := band_beat (ev_and.mp hk).2 (hk.mono fun h => h.1 s)
  vgrow [hc, hb false, hb true, h]

end Lines

open Lines in
theorem symbol_fields [EngineAPI] [Wave.KineticAPI] [Wave.LiftAPI] : SymAPI where
  send := static_send
  hear := static_hear
  clear := static_clear
  soundOut := static_soundOut
  speed := static_speed
  whole := static_whole
  readPP := static_readPP
  inside := static_inside
  axis := static_axis
  time := static_time
  invTime := static_invTime
  symbol := pricing_symbol
  probe := pricing_probe
  cmpE := pricing_cmpE
  cmpF := pricing_cmpF
  cmpG := pricing_cmpG
  cmpH := pricing_cmpH
  cmp := pricing_cmp
  gaugeU := pricing_gaugeU
  gaugeE := pricing_gaugeE
  gaugeB := pricing_gaugeB
  gaugeA := pricing_gaugeA
  gauge := pricing_gauge
  tt := pricing_tt
  cok := pricing_cok
  illuminates := lights
  shape := .of_forall Lines.shape
  rows := lit.mono fun h k hn hb x hx => (h k hn hb x hx).rows
  within := within_prism
  cross hx := (cross_unit hx).2
  moment := moment_unit
  mixed := mixed_unit
  strike s k hk := by
    have h := static_strike s (k := k) (by ugrow [hk])
    exact ⟨h.spot.fine, fun _ => h.season⟩
  kin_strike := strike_exact
  isolate := static_isolate
  dual := dual_exact

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Tube.symbol_fields

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube

module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Activation.Spacetime.Screen
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Guard.ExteriorEstimatesForOneMatchedSlot
public import OAI.MathematicalPhysics.NavierStokes.Singularities.Assembly.Notation
public import OAI.Analysis.PotentialTheory.BiotSavart.Newton
import OAI.MathematicalPhysics.NavierStokes.StableCascade.Activation.Spacetime.SmoothingUnderFeedback
import OAI.Analysis.Calculus.JointSpatial.TimeDependence
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast
import OAI.MathematicalPhysics.NavierStokes.StableCascade.CommonCoordinatesForNominalSeam
import OAI.MathematicalPhysics.NavierStokes.StableCascade.PhysicalCascade.Stamp
import OAI.Analysis.AsymptoticField.VectorOps
import OAI.Analysis.AsymptoticField.SmoothRepresentative.Descent
import OAI.Analysis.AsymptoticField.SmoothRepresentative.Euclid
import OAI.Analysis.AsymptoticField.VectorRepresentatives
import OAI.Analysis.AsymptoticField.Tropical.LargeParameterEstimates


open OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.SmoothRepresentative OAI.Analysis.AsymptoticField.Tropical
open OAI.Analysis.Calculus.JetBounds OAI.Analysis.Calculus.JointSpatial
open OAI.Analysis.Calculus.RightDerivative OAI.Analysis.IncompressibleFlow.Vorticity
open OAI.Analysis.PotentialTheory.BiotSavart OAI.Analysis.VectorCalculus
open OAI.MathematicalPhysics.NavierStokes.PressureFeedback
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace StableCascade.Activation.Spacetime

open Filter Set Topology
open Analysis.AsymptoticField Chamber Main AmbientField PhysicalCascade RankOneShear
open scoped FastVector FastCol

variable [Scale] [p : Params] [Downbeat]

section
open scoped ContDiff

/-- The physical observation window. -/
abbrev run : Window where
  L := AmbientField.P
  pos := holds_of_all fun _ => scalePower_pos ..
  poly := polyGrowth_scalePower _
  a := Downbeat.stop
  b := lastTime

abbrev cut (A B : Print) (w u : RepresentativeSequence Film) : Rush :=
  ⟨run, A.per, w, B.per, u, vpow (-2)⟩

structure Takes [Almanac] (w : RepresentativeSequence Film) : Prop where
  tail : Ev i, ∀ t ∈ R.rest i, ∀ x ∈ R.region i, D i t x ≤ 0.32 →
    ‖w i t x‖ ≤ chilly 0.011 i

/-- Data left after opening a ledger and specializing the atmosphere. -/
structure Shot [Almanac] (A B : Print) (dial : Ports.Dial) (w u : RepresentativeSequence Film) :
    Prop where
  basis : A.Seal dial
  tilt : B.Tilt dial
  ready : (cut A B w u).Ready
  left : Takes w
  right : Takes u
  paid : Ev i, ∀ t ∈ R.rest i,
    bcNorm 2 (w i t) ≤ high 929 i

variable {A B : Print} {dial : Ports.Dial} {w u : RepresentativeSequence Film}

section

variable [Downbeat.Ready]

lemma rest_life : Ev i, R.rest i ⊆ R.life i :=
  Downbeat.Ready.times.mono fun _ t => Icc_subset_Icc t.1 le_rfl

lemma rest_wakes : Ev i, R.rest i ⊆ wakes i :=
  rest_life.mono fun _ h => h.trans (Icc_subset_Icc (by norm_num) le_rfl)

private lemma baked {b} (h : A.Bill dial b) : Baked run A.per := by
  refine ⟨h.roll.mono fun _ x => x.smooth, h.roll.mono fun _ x => x.per, fun k => ?_⟩
  obtain ⟨d, c⟩ := h.mixed k
  exact ⟨_, polyGrowth_scalePower d, (c.and rest_wakes).mono fun _ z _ ht => z.1 _ (z.2 ht)⟩

variable [Screens] [Cage.Cloud]

private abbrev Test (i) (x : R.Inp i) (A : Print) (v : ℝ) :=
  x.2.2 = (v, 0) ∧ ∀ t ∈ Ico (Downbeat.stop i) (lastTime i), ⇑(x.2.1.2 t) = A.per i t

omit [Downbeat.Ready] in
private lemma push {i} {x d : R.Inp i} (ha : Test i x A 1) (hb : Test i d B 0)
    (h : Linearized (P i) (R.load x.2) (w i) (R.dload x.2 d.2) (u i) (R.rest i)) :
    HasDtR (w i) ((cut A B w u).rhs₀ i) (R.rest i) ∧
    HasDtR (u i) ((cut A B w u).rhs₁ i) (R.rest i) := by
  have σ t : R.speed x.2 t = 1 := by simp [R.speed, R.rate, ha.1]
  have σ' t : R.rate d.2 t = 0 := by simp [R.rate, hb.1]
  have ν t : (R.load x.2).ν t = vpow (-2) i := by simp [R.load, σ, ha.1]
  have ν' t : (R.dload x.2 d.2).ν t = 0 := by simp [R.dload, σ', hb.1]
  have v t (ht : t ∈ Ico (Downbeat.stop i) (lastTime i)) :
      Chamber.vel (P i) (R.load x.2) (w i) t = (cut A B w u).v i t := by
    unfold Chamber.vel inducedSpeed R.load
    rw [Load.H_mk, Load.σ_mk, σ, one_smul, ite_eq_left ht.2,
      R.read, ite_eq_right (not_lt.mpr ht.1), ha.2 _ ht]
  have v' t (ht : t ∈ Ico (Downbeat.stop i) (lastTime i)) :
      vel₁ (P i) (R.load x.2) (w i) (R.dload x.2 d.2) (u i) t = (cut A B w u).dv i t := by
    unfold vel₁ Chamber.vel inducedSpeed R.load R.dload
    rw [Load.H_mk, Load.σ_mk, Load.σ_mk, σ', σ, zero_smul, one_smul, add_zero,
      ite_eq_left ht.2, R.read, ite_eq_right (not_lt.mpr ht.1), hb.2 _ ht]
  constructor
  · intro z
    refine .of_right (h.eqn z).cont (fun t ht => ?_)
    have e := (h.eqn z).right ht
    simp only [ν, v t ht, Pi.zero_apply, add_zero, sub_eq_add_neg] at e
    exact e
  · intro z
    refine .of_right (h.eqn₁ z).cont (fun t ht => ?_)
    have e := (h.eqn₁ z).right ht
    simp only [force₁, ν, ν', v t ht, v' t ht, zero_smul, sub_eq_add_neg, zero_add, add_assoc] at e
    exact e

variable [Almanac] [Tests.Cuts]

lemma take {x d e j y f g}
    (h : Ledger x d e j y w u f g) (a : A.Seal dial) (b : B.Tilt dial)
    (top : Shows x A 1) (turn : Shows d B 0) : Shot A B dial w u := by
  have play := h.plays.and rest_life
  have view := play.mono fun _ z => z.1.sol.mono z.2
  have cw := view.mono fun _ z => z.cx
  have cu := view.mono fun _ z => z.cx₁
  have paid : Ev i, ∀ t ∈ R.rest i, bcNorm 2 (w i t) ≤ high 929 i := by
    filter_upwards [play] with i ⟨v, s⟩ t ht
    have per := (v.sol.cx.slice _ (s ht)).of_le (nat_le_infty 20)
    exact (per.bcNorm_mono v.sol.pos (by decide)).trans (v.fee.cost _ (s ht))
  have flow := (view.and (top.and turn)).mono fun _ z => push z.2.1 z.2.2 z.1
  refine ⟨a, b, ?_,
    ⟨play.mono fun _ z _ t => z.1.marks.paid _ (z.2 t)⟩,
    ⟨play.mono fun _ z _ t => z.1.dmarks.paid _ (z.2 t)⟩, paid⟩
  refine ⟨holds_of_all (fun _ => scalePower_pos ..), polyGrowth_scalePower _, ?_, baked a, baked b,
    ⟨cw, play.mono (fun _ z _ t => z.1.marks.div _ (z.2 t)), flow.mono (fun _ z => z.1), ?_⟩,
    ⟨cu, play.mono (fun _ z _ t => z.1.dmarks.div _ (z.2 t)), flow.mono (fun _ z => z.2), ?_⟩⟩
  · change PolyGrowth ((scalePower _)⁻¹)
    rw [← scalePower_neg]; exact polyGrowth_scalePower _
  · intro t ht
    exact ⟨(cw.and ht).mono fun _ z => z.1.slice _ z.2,
      high 929, polyGrowth_scalePower _, (paid.and ht).mono fun _ z =>
        (z.1 _ z.2).trans_eq (mul_one _).symm⟩
  · intro t ht
    exact (Stock.make ((cu.and ht).mono fun _ z => z.1.slice _ z.2)
      (h.cost ((rest_life.and ht).mono fun _ z => z.1 z.2))).weaken (by decide)

end

/-! ## Lipschitz costs -/

abbrev Plays (w : RepresentativeSequence Film) := Ev i, CxPer ∞ (P i) (w i) (R.rest i)
abbrev Rate (C : RepresentativeSequence ℝ) (w : RepresentativeSequence Film) (k : ℕ) :=
  Ev i, ∀ t ∈ R.rest i, bcNorm k (w i t) ≤ C i

structure Fund (w F : RepresentativeSequence Film) (X Y : RepresentativeSequence ℝ) : Prop where
  movie : Plays w
  rate : Plays F
  dt : Ev i, HasDtR (w i) (F i) (R.rest i)
  low : Rate X w 2
  speedy : Rate Y F 0

/-- Spacetime Lipschitz charge. -/
def Lip (w : RepresentativeSequence Film) (C : RepresentativeSequence ℝ) : Prop :=
  Ev i, ∀ t ∈ R.rest i, ∀ s ∈ R.rest i, ∀ x y,
    ‖w i t x - w i s y‖ ≤ C i * max ‖t - s‖ ‖x - y‖

abbrev biot (w : RepresentativeSequence Film) :
    RepresentativeSequence Film := fun i t => biotSavart (P i) (w i t)

variable {F : RepresentativeSequence Film} {X Y : RepresentativeSequence ℝ}

lemma Fund.lip (h : Fund w F X Y) : Lip w (X + Y) := by
  filter_upwards [h.movie, h.rate, h.dt, h.low, h.speedy] with i m r d a b
  intro t ht s hs x y
  have l : 0 < P i := scalePower_pos ..
  have space := (m.slice t ht).of_le (nat_le_infty 2)
  have time := fun t ht => HasDerivR.deriv_of_continuous (d y) ordConnected_Icc
    (r.continuousOn.comp (continuousOn_id.prodMk continuousOn_const)
      (fun _ j => ⟨j, trivial⟩)) (t := t) ht
  have tr := dist_triangle (w i t x) (w i t y) (w i s y)
  simp only [dist_eq_norm] at tr
  refine tr.trans ?_
  rw [Pi.add_apply, add_mul]
  apply add_le_add
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_right ..) ((bc_nn ..).trans (a t ht)))
    refine convex_univ.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => space.smooth.differentiable (by simp) z) (fun z _ => ?_) trivial trivial
    simpa using ((space.jetOn l z trivial).weaken (a t ht)).fderiv_le zero_lt_one (by decide)
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_left ..) ((bc_nn ..).trans (b t ht)))
    exact (convex_Icc ..).norm_image_sub_le_of_norm_hasDerivWithin_le time
      (fun _ j => (((r.slice _ j).of_le (nat_le_infty 0)).norm_le l y).trans (b _ j)) hs ht

structure Calm (w : RepresentativeSequence Film) : Prop where
  movie : Plays w
  rate : ∃ X, PolyGrowth X ∧ Rate X w 2
  lip : ∃ C, PolyGrowth C ∧ Lip w C

lemma Fund.calm (h : Fund w F X Y) (a : PolyGrowth X) (b : PolyGrowth Y) :
    Calm w :=
  ⟨h.movie, ⟨_, a, h.low⟩, _, a.add b, h.lip⟩

abbrev boost (X : RepresentativeSequence ℝ) :
    RepresentativeSequence ℝ := fun i => chamberBSC * P i * X i

lemma Fund.biot_push [KernelTheory] (h : Fund w F X Y) :
    Fund (biot w) (biot F) (boost X) (boost Y) := by
  have l i : 0 < P i := scalePower_pos ..
  have fee {w k X} (m : Plays w) (r : Rate X w k) : Rate (boost X) (biot w) k := by
    filter_upwards [m, r] with i a b t ht
    exact (((a.slice _ ht).of_le (nat_le_infty k)).bcNorm_biotSavart_le (l i)).trans
      (mul_le_mul_of_nonneg_left (b t ht) (mul_nonneg chamberBSC_pos.le (l i).le))
  refine ⟨h.movie.mono (fun _ a => a.biotSavart (l _)),
    h.rate.mono (fun _ a => a.biotSavart (l _)), ?_,
    fee h.movie h.low, fee h.rate h.speedy⟩
  filter_upwards [h.dt, h.movie, h.rate] with i d a b
  exact HasDtR.lin d (l i) (.biotSavart (l i)) (a.of_le (nat_le_infty _))
    ((b.of_le (nat_le_infty _)).cxRPer (l i) isCompact_Icc)

private lemma rhs (m : Plays w) (s : Plays F) :
    Plays (fun i t => vpow (-2) i • coordLaplacian (w i t) + F i t) := by
  filter_upwards [m, s] with i a b
  exact (a.lin (scalePower_pos ..)
    ((BUCLin.map (vpow (-2) i • ContinuousLinearMap.id ℝ R3)).comp (.coordLaplacian ℝ))
      (by per_order)).add b

namespace Shot

private lemma budget {w k}
    (h : ∀ t, (Ev i, t i ∈ R.rest i) → Stock run.toVenue k (slice w t)) :
    ∃ X, PolyGrowth X ∧ Rate X w k := by
  obtain ⟨X, c, -, r⟩ := uniform_on (s := R.rest)
    (fun i t x => bcNorm k (w i t) ≤ x)
    (fun _ _ _ _ e j => j.trans e)
    (fun _ t => ⟨_, (h _ t).poly, holds_of_all fun _ => le_rfl⟩)
  exact ⟨X, c, r⟩

private def fee₁ := ‖(BUCLin.coordLaplacian ℝ (d := 3) (E := R3)).lift 0‖
private def fee₂ := ‖(BUCBil.lieTwo (𝕜 := ℝ) (d := 3)).lift 0‖

omit [Scale] [Params] [Downbeat] in
private lemma fee₁_nonneg : 0 ≤ fee₁ := ContinuousLinearMap.opNorm_nonneg _
omit [Scale] [Params] [Downbeat] in
private lemma fee₂_nonneg : 0 ≤ fee₂ := ContinuousLinearMap.opNorm_nonneg _

variable [KernelTheory]

private abbrev bill (i : ℕ) :=
  let x := high 929 i
  let y := big 23 i * big 299.5 i
  ‖vpow (-2) i‖ * (fee₁ * x) + fee₂ * (y + chamberBSC * P i * x) * x

omit [Downbeat] in
private lemma rho {i} {f g : VF}
    (s : SpatiallyPeriodic ∞ (P i) f) (a : SpatiallyPeriodic ∞ (P i) g)
    (b : bcNorm 2 f ≤ high 929 i)
    (d : bcNorm 1 g ≤ big 23 i * big 299.5 i) :
    bcNorm 0 (vpow (-2) i • coordLaplacian f + -lieTwo (g + biotSavart (P i) f) f) ≤ bill i := by
  have l : 0 < P i := scalePower_pos ..
  have t := a.add (s.biotSavart l)
  have lf := s.lin (l := ((0 : ℕ) : ℕ∞ω)) l (.coordLaplacian ℝ) (by per_order)
  have tr := (t.bil s l .lieTwo (l := ((0 : ℕ) : ℕ∞ω)) (by per_order) (by per_order))
  have f2 := s.of_le (nat_le_infty 2)
  have f1 := s.of_le (nat_le_infty 1)
  have r : bcNorm 1 f ≤ high 929 i := (f2.bcNorm_mono l (by decide)).trans b
  refine ((lf.smul (vpow (-2) i)).bcNorm_add_le tr.neg l).trans ?_
  refine (add_le_add (lf.bcNorm_smul l (vpow (-2) i)).le (tr.bcNorm_neg l).le).trans ?_
  apply add_le_add
  · exact mul_le_mul_of_nonneg_left
      (((BUCLin.coordLaplacian ℝ).bound (k := 0) l f2).trans
        (mul_le_mul_of_nonneg_left b fee₁_nonneg))
      (norm_nonneg _)
  · have y := (a.of_le (nat_le_infty 1)).bcNorm_add_le (f1.biotSavart l) l
    have y' := y.trans (add_le_add d ((f1.bcNorm_biotSavart_le l).trans
      (mul_le_mul_of_nonneg_left r (mul_nonneg chamberBSC_pos.le l.le))))
    exact (BUCBil.lieTwo.bound (k := 0) l (t.of_le (nat_le_infty 1)) f1).trans
      (mul_le_mul (mul_le_mul_of_nonneg_left y' fee₂_nonneg) r (bc_nn ..)
        (mul_nonneg fee₂_nonneg ((bc_nn ..).trans y')))

variable [Almanac] (h : Shot A B dial w u)
include h

lemma calm' : Calm u := by
  obtain ⟨X, c, x⟩ := budget h.ready.u.cheap
  obtain ⟨Y, d, y⟩ := budget (fun _ => h.ready.rate₁)
  have a := h.ready.u
  exact Fund.calm ⟨a.cx, rhs a.cx h.ready.forcing, a.dt, x, y⟩ c d

variable [Downbeat.Ready] [HarmonicTransfer.FarApart]

omit h [Downbeat] [Downbeat.Ready] [Almanac] in
private lemma cheap : Ev i, bill i ≤ high 950 i := by
  filter_upwards [eventually_funded,
    holds_le_scalePower zero_lt_one chamberBSC,
    holds_le_scalePower zero_lt_one fee₁,
    holds_le_scalePower zero_lt_one fee₂] with i f a b c
  bank [a, b, c, chamberBSC_pos, fee₁_nonneg, fee₂_nonneg]

private lemma fund : Fund w (cut A B w u).rhs₀ (high 929) (high 950) := by
  have m := h.ready.w.cx
  refine ⟨m, rhs m h.ready.source, h.ready.w.dt, h.paid, ?_⟩
  filter_upwards [m, h.ready.A.cx, h.basis.roll, h.paid, cheap, rest_wakes, eventually_funded]
    with i c top r paid y s funded t ht
  refine (rho (c.slice _ ht) (top.slice _ ht) (paid _ ht) ?_).trans y
  have z : 1 ≤ big 23 i := by bank []
  apply JetBoundOn.sup_le _ univ_nonempty
  intro x _
  have e := (r.price 1 (s ht) x trivial).scale z
  rw [pow_one, mul_inv_cancel₀ (scalePower_pos ..).ne'] at e
  exact ⟨e.smooth, by simpa only [jetNorm_one] using e.le⟩

lemma calm : Calm w :=
  h.fund.calm (polyGrowth_scalePower _) (polyGrowth_scalePower _)

lemma raw_slide : Lip (biot w) (big 1001) := by
  filter_upwards [h.fund.biot_push.lip, eventually_funded, holds_le_scalePower zero_lt_one chamberBSC]
    with i r f b t ht s hs x y
  refine (r t ht s hs x y).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  rw [Pi.add_apply]
  bank [b, chamberBSC_pos]

end Shot

end

/-!
## Trim to a compact screen

* Closed spacetime values by moderate Lipschitz charge (so arbitrary
  reps in the remainder window are fine).
* Within the chamber aperture, any nonzero sharp vorticity has
  seal clearance by the ledger tail price. Therefore can trim for
  compact support without changing these values. Use a smooth
  cutoff to retain near-internal regularity.
* This gives compatibility on the reach region also for induced
  velocity, by static slice recovery.
-/

open Function
open ProbeEstimates (reach)

section
open Slot

variable {T S : RepresentativeSequence ℝ} {t s : 𝓡}
  {X Y : RepresentativeSequence R3} {x y : AsymptoticVector3}

section

variable [Downbeat.Ready]

lemma interior (r : Represents T t) (ht : t ∈ phase) :
    Ev i, T i ∈ Ioo (Downbeat.stop i) (lastTime i) :=
  (Downbeat.Ready.end_represents.lt r ht.1).and (r.lt represents_physLast ht.2)

lemma warm (r : Represents T t) (ht : t ∈ phase) : Frame T t :=
  ⟨r, (interior r ht).mono fun _ u => Ioo_subset_Icc_self u⟩

end

variable {w u : RepresentativeSequence Film} {ω η : Field3}

abbrev val (w : RepresentativeSequence Film) (T : RepresentativeSequence ℝ)
    (X : RepresentativeSequence R3) := fun i => w i (T i) (X i)

omit [Params] in
lemma Lip.estimate {C} {c : 𝓡} (h : Lip w C) (k : Represents C c)
    (a : Frame T t) (b : Frame S s) (r : VRep X x) (r' : VRep Y y)
    {v v'} (p : VRep (val w T X) v) (q : VRep (val w S Y) v') :
    ‖v - v'‖ ≤ ‖c‖ * max ‖t - s‖ ‖x - y‖ := by
  have gap : Represents (fun i => ((T i - S i), (X i - Y i))) ((t - s), CEu.ofVc (x - y)) :=
    (a.rep.sub b.rep).prod (r.sub r')
  have out : Represents (fun i => val w T X i - val w S Y i) (CEu.ofVc (v - v')) := p.sub q
  rw [show max ‖t - s‖ ‖x - y‖ = ‖(t - s, CEu.ofVc (x - y))‖ from rfl, ← norm_smul]
  refine out.norm_le_norm_of_ev (k.smul gap) ?_
  filter_upwards [h, a.inside, b.inside] with i l e e'
  rw [norm_smul, Prod.norm_def]
  exact (l _ e _ e' _ _).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))

/-- Untrimmed values. -/
def Images (w : RepresentativeSequence Film) (ω : Field3) : Prop :=
  ∀ ⦃T t X x⦄, Frame T t → VRep X x → VRep (val w T X) (ω t x)

namespace Calm
variable (h : Calm w)
include h

private lemma exists_val (a : Frame T t) (X) : ∃ v, VRep (val w T X) v := by
  obtain ⟨_, c, d⟩ := h.rate
  refine VRep.of_poly (c.mono ?_)
  filter_upwards [d, h.movie, a.inside] with i low m j
  have p := (m.slice _ j).of_le (nat_le_infty 2)
  exact (p.norm_le (scalePower_pos ..) (X i)).trans ((low _ j).trans (le_abs_self _))

lemma images [Downbeat.Ready] : ∃ ω, Images w ω := by
  have every (t) (x : AsymptoticVector3) :
    ∃ v, ∀ ⦃T X⦄, Frame T t → VRep X x → VRep (val w T X) v := by
    by_cases ht : t ∈ lifetime
    · obtain ⟨S, b⟩ := frame ht
      obtain ⟨Y, r⟩ := VRep.exists_rep x
      obtain ⟨v, q⟩ := h.exists_val b Y
      refine ⟨v, fun T X a z => ?_⟩
      obtain ⟨v', p⟩ := h.exists_val a X
      obtain ⟨C, hC, l⟩ := h.lip
      obtain ⟨c, k⟩ := (poly_iff_represents (X := 𝓡)).mp hC
      have e : v' = v := by simpa [sub_eq_zero] using l.estimate k a b z r p q
      exact e ▸ p
    · exact ⟨0, fun _ _ a => (ht a.time).elim⟩
  choose ω hω using every
  exact ⟨ω, fun _ t _ x a b => hω t x a b⟩

end Calm

private abbrev width := Real.exp (p.S 218.5)
abbrev fits (X : RepresentativeSequence R3) := Ev i, ‖X i‖ ≤ 0.39 * cash 218 i

/-- Enough regularity for smooth descent through the open time phase. -/
def Warm (w : RepresentativeSequence Film) : Prop :=
  ∀ ⦃z : RepresentativeSequence (ℝ × R3)⦄ ⦃t⦄, Represents (fun i => (z i).1) t → t ∈ phase →
    TameAt (fun i => uncurry (w i)) z

variable [Downbeat.Ready]

private lemma smooth (m : Images w ω) (h : Warm w) :
    RegularOn (uncurry ω) (phase ×ˢ univ) := by
  let f (t) (x : CEu 3) := CEu.ofVc (ω t x.toVc)
  have s : SMRepOn (fun i => uncurry (w i)) (uncurry f) (phase ×ˢ univ) :=
    { repOn := fun _ _ j r => m (warm r.fst j.1) r.snd
      tameOn := fun _ _ j r => h r.fst j.1 }
  exact (SMRepOn.euclidean_joint.mp s).regOn

private lemma span (h : Frame T t) : t ∈ HarmonicTransfer.Guard.dSpan := by
  have r : Represents (fun _ => 1 / 6) (1 / 6 : 𝓡) := by
    simpa using Represents.one.div (Represents.natCast (𝕜 := ℝ) 6) (by norm_num)
  exact ⟨(show HarmonicTransfer.Guard.dStart ≤
    1 / 6 by unfold HarmonicTransfer.Guard.dStart; norm_num).trans
    (r.le h.rep ((h.inside.and rest_life).mono fun _ z =>
      le_trans (by norm_num) (z.2 z.1).1)), h.time.2⟩

variable [HarmonicTransfer.FarApart]

omit [Downbeat] [Downbeat.Ready] in
private lemma see (r : VRep X x) (d : ‖x‖ ≤ width) : fits X := by
  have a := r.eventually_lt (d.trans_lt (by tfast : width < Real.exp (p.S 218.4)))
  filter_upwards [a, eventually_funded] with i h f
  bank [h]

omit [Downbeat] [Downbeat.Ready] in
lemma fits_reach (r : VRep X x) (d : ‖x‖ ≤ reach) : fits X :=
  see r (d.trans (by tfast))

variable [z : HarmonicTransfer.Guard.Rooms]

section
variable [Almanac] [Echo]
variable [HarmonicTransfer.Guard.Keel] [HarmonicTransfer.BufferedCylinder.Day]
  [HarmonicTransfer.Guard.Patch] [HarmonicTransfer.Guard.Shoal]

private lemma clearance (h : Takes w) (a : Frame T t) (r : VRep X x)
    (d : fits X) {v} (q : VRep (val w T X) v) (nz : v ≠ 0) :
    0.30 ≤ z.d t x ∧ ‖x‖ ≤ reach := by
  suffices u : 0.30 ≤ z.d t x from
    ⟨u, (HarmonicTransfer.Guard.Shoal.main_small (span a)
      ((by norm_num : (0 : 𝓡) < 0.30).trans_le u)).trans
      (by tfast)⟩
  by_contra! e
  have frac : Represents (fun _ => 5 / 16) (5 / 16 : 𝓡) := by
    simpa using (Represents.natCast 5).div (Represents.natCast (𝕜 := ℝ) 16) (by norm_num)
  have time := (a.inside.and rest_wakes).mono fun _ z => z.2 z.1
  have cheap := (Echo.d a.rep r time).lt frac (e.trans (by norm_num))
  apply nz
  rw [q.eq_iff VRep.zero]
  change Rapid (_ - 0)
  rw [sub_zero]
  refine rapid_of_chilly (a := 0.011) (by norm_num) ?_
  filter_upwards [h.tail, a.inside, d, cheap] with i tail ht low c
  refine tail _ ht _ (fun j => ?_) (c.le.trans (by norm_num))
  have p := scalePower_pos (p.S 218) i
  refine (PiLp.norm_apply_le (X i) j).trans (low.trans ?_)
  change 0.39 * cash 218 i ≤ cash 218 i / 2
  linarith only [show 0 < cash 218 i from p]

lemma trim (paid : Takes w) (c : Calm w) (h : Warm w) :
    ∃ ω, Screen w ω ∧ Smooth phase ω := by
  obtain ⟨ω, m⟩ := c.images
  obtain ⟨χ, g, -, small, one⟩ := exists_ballCut (0 : AsymptoticVector3) (r := width) (Real.exp_pos _)
  let f t x := χ x • ω t x
  have guarded t (ht : t ∈ lifetime) x (nz : f t x ≠ 0) :
      0.30 ≤ z.d t x ∧ ‖x‖ ≤ reach := by
    obtain ⟨_, a⟩ := frame ht
    obtain ⟨_, r⟩ := VRep.exists_rep x
    have s : χ x ≠ 0 := fun e => nz (by unfold f; rw [e, zero_smul])
    have d := small (mem_support.mpr s)
    rw [Metric.mem_closedBall, dist_zero_right] at d
    exact clearance paid a r (see r d) (m a r)
      (fun e => nz (by unfold f; rw [e, smul_zero]))
  refine ⟨f, ⟨?_, fun ht nz => (guarded _ ht _ nz).1⟩, phase, isOpen_Ioo, Subset.rfl, ?_⟩
  · intro T t rt ht
    have a : Frame T t := ⟨rt, ht⟩
    refine ⟨(c.movie.and ht).mono (fun _ z => (z.1.slice _ z.2).smooth.continuous), ?_,
      fun _ nz => (guarded _ a.time _ nz).2⟩
    intro X x r d
    have q := m a r
    convert! q using 1
    by_cases e : ω t x = 0
    · rw [e]; unfold f; rw [e, smul_zero]
    · unfold f
      rw [one _ _, one_smul]
      rw [Metric.mem_ball, dist_zero_right]
      exact (clearance paid a r d q e).2.trans_lt (by tfast)
  · exact RegularOn.smul (g.after (by fun_prop)) (smooth m h)

end

namespace Screen
variable (h : Screen w ω)
include h

omit [HarmonicTransfer.FarApart] in
lemma footprint (ht : t ∈ lifetime) (d : reach < ‖x‖) : ω t x = 0 := by
  obtain ⟨_, a⟩ := frame ht
  by_contra e
  exact d.not_ge ((h.slice a.rep a.inside).support e)

lemma home : Home phase (ReturnCalibration.tier 620) ω :=
  fun _ ht _ d => h.footprint (Ioo_subset_Icc_self ht) ((by tfast : reach ≤ _).trans_lt d)

lemma compact : CompactThrough phase ω :=
  ⟨_, isOpen_Ioo, Subset.rfl, _, h.home⟩

omit [Downbeat.Ready] in
lemma represents (a : Frame T t) (r : VRep X x) (d : ‖x‖ ≤ reach) :
    VRep (val w T X) (ω t x) :=
  (h.slice a.rep a.inside).matchRep r (fits_reach r d)

variable [NearlyInternal.ColKernelTheory] [KernelTheory]

omit [Downbeat.Ready] in
lemma self (a : Frame T t) (r : VRep X x) (d : ‖x‖ ≤ reach) :
    VRep (val (biot w) T X) (selfVel ω t x) :=
  ProbeEstimates.Slicing.whole (h.slice a.rep a.inside) r d

lemma rolls (l : Lip (biot w) (big 1001)) : Rolls ω := by
  intro t s x y ht hs hx hy
  obtain ⟨_, a⟩ := frame ht
  obtain ⟨_, b⟩ := frame hs
  obtain ⟨_, r⟩ := VRep.exists_rep x
  obtain ⟨_, r'⟩ := VRep.exists_rep y
  unfold ReturnCalibration.tier
  rw [← norm_cpowN]
  exact l.estimate (represents_cpowN _) a b r r' (h.self a r hx) (h.self b r' hy)

end Screen

end

/-! ## Descend equations -/

section

def RawEq (w F : RepresentativeSequence Film) : Prop :=
  (Ev i, ∀ t ∈ R.rest i, coordDivergence (w i t) = 0) ∧
  (Ev i, HasDtR (w i) (fun t => curl (F i t) + vpow (-2) i • coordLaplacian (w i t)) (R.rest i))

def At (ω G : Field3) (t : 𝓡) (x : AsymptoticVector3) : Prop :=
  cdiv univ (ω t) x = 0 ∧
    dt ω t x = ccurl univ (G t) x + viscosity • clap univ (ω t) x

abbrev eu (ω : Field3) (t) (x : CEu 3) := CEu.ofVc (ω t x.toVc)

abbrev Chart (w : RepresentativeSequence Film) (ω : Field3) (D : Set (CEu 3)) :=
  SMRepOn (fun i => uncurry (w i)) (uncurry (eu ω)) (phase ×ˢ D)

variable [Downbeat.Ready] {w F : RepresentativeSequence Film}
  {ω G : Field3} {t : 𝓡} {x : AsymptoticVector3}

/-- Either Inside or Outside; use suitable raw representatives. -/
lemma transfer {D} (o : IsOpen D) (cw : Chart w ω D) (cf : Chart F G D) (h : RawEq w F)
    (ht : t ∈ phase) (hx : CEu.ofVc x ∈ D) :
    At ω G t x := by
  obtain ⟨T, a⟩ := exists_represents t
  obtain ⟨X, b⟩ := exists_represents (CEu.ofVc x)
  have p : (t, CEu.ofVc x) ∈ phase ×ˢ D := ⟨ht, hx⟩
  have s : IsOpen (phase ×ˢ D) := isOpen_Ioo.prod o
  have sx t : IsOpen (Prod.mk t ⁻¹' phase ×ˢ D) := s.preimage (by fun_prop)
  have r := a.prod b
  have time := interior a ht
  constructor
  · have d := (cw.coordDivergence_snd sx).repOn p r
    exact (d.congr ((time.and h.1).mono fun _ z =>
      congrFun (z.2 _ (Ioo_subset_Icc_self z.1)) _)).eq Represents.zero
  · have d := (cw.deriv_fst s).repOn p r
    simp only [dirDerivWithin, fderivWithin_univ] at d
    have l : Chart (fun i t => coordLaplacian (w i t)) (fun t => clap univ (ω t)) D :=
      SMRepOn.sum (s := Finset.univ) fun j _ => cw.iteratedPartialDeriv_snd sx [j, j]
    have c := (cf.curl_snd sx).repOn p r
    have m := c.add ((represents_cpowN (Expo.visc * -2)).smul (l.repOn p r))
    refine (d.congr ?_).eq m
    filter_upwards [time, h.2, (cw.tameOn p r).contDiffAt 1] with i ti eqn smooth
    have g : DifferentiableAt ℝ (fun t => w i t (X i)) (T i) :=
      (smooth.differentiableAt (by simp)).comp (T i) (f := fun t => (t, X i))
        (differentiableAt_id.prodMk (differentiableAt_const (X i)))
    exact (uniqueDiffWithinAt_Ici _).eq_deriv _
      g.hasDerivAt.hasDerivWithinAt ((eqn (X i)).right ⟨ti.1.le, ti.2⟩)

def Focus (w : RepresentativeSequence Film) (ω : Field3) :=
  ∀ ⦃T t X x⦄, Frame T t → VRep X x → ‖x‖ ≤ reach → VRep (val w T X) (ω t x)

structure Captured (w : RepresentativeSequence Film) (ω : Field3) : Prop where
  heat : Warm w
  focus : Focus w ω
  black : Home lifetime reach ω

lemma Captured.inside (h : Captured w ω) : Chart w ω {x | ‖x‖ ≤ reach} where
  repOn _ _ j r := h.focus (warm r.fst j.1) r.snd j.2
  tameOn _ _ j r := h.heat r.fst j.1

omit [Downbeat.Ready] in
lemma Captured.outside (h : Captured w ω) : Chart 0 ω {x | reach < ‖x‖} :=
  SMRepOn.zero.congr fun _ j => h.black (Ioo_subset_Icc_self j.1) j.2

omit [Downbeat.Ready] in
lemma quiet : RawEq 0 0 := by
  refine ⟨holds_of_all fun _ _ _ => funext (coordDivergence_op.const 0), holds_of_all fun i => ?_⟩
  have c : curl (fun _ => (0 : R3)) = 0 := funext (curl_op.const 0)
  have l : coordLaplacian (fun _ : R3 => (0 : R3)) = 0 := by
    funext x
    unfold coordLaplacian partialDeriv; simp
  refine (HasDtR.const _ _).congr (fun _ _ => rfl) (fun _ _ => ?_)
  change curl (fun _ => (0 : R3)) + _ • coordLaplacian (fun _ => 0) = 0
  rw [c, l, smul_zero, add_zero]

lemma develops (cw : Captured w ω) (cf : Captured F G) (h : RawEq w F)
    (ht : t ∈ phase) (x : AsymptoticVector3) : At ω G t x := by
  rcases le_or_gt ‖x‖ reach with hx | hx
  · have o : IsOpen {x : AsymptoticVector3 | ‖x‖ ≤ reach} := by
      simpa [Metric.closedBall] using IsUltrametricDist.isOpen_closedBall
        (0 : AsymptoticVector3) (r := reach) (Real.exp_pos _).ne'
    exact transfer (D := {x | ‖x‖ ≤ reach}) o cw.inside cf.inside h ht hx
  · exact transfer (isOpen_lt continuous_const continuous_norm)
      cw.outside cf.outside quiet ht hx

end

section

variable {A B : Print} {dial : Ports.Dial} {w u : RepresentativeSequence Film}
variable [Downbeat.Ready]

variable [Almanac] [KernelTheory]

lemma warm_all (h : Shot A B dial w u) :
    Warm w ∧ Warm u ∧ Warm (cut A B w u).flux ∧ Warm (cut A B w u).tangent := by
  have obtain_all (z : RepresentativeSequence (ℝ × R3)) (t)
    (r : Represents (fun i => (z i).1) t) (ht : t ∈ phase) :=
    h.ready.mixed (z := z)
      ⟨(warm r ht).inside, (interior r ht).mono (fun _ j => j.1),
        ((r.sub Downbeat.Ready.end_represents).inv (sub_pos.mpr ht.1).ne').poly⟩
      ((interior r ht).mono fun _ j => j.2)
  exact ⟨fun z t r ht => (obtain_all z t r ht).1, fun z t r ht => (obtain_all z t r ht).2.1,
    fun z t r ht => (obtain_all z t r ht).2.2.1, fun z t r ht => (obtain_all z t r ht).2.2.2⟩

variable [HarmonicTransfer.FarApart]
open scoped Matrix

omit [Downbeat] [Downbeat.Ready] [Almanac] [KernelTheory] in
lemma ambient {b} (g : A.Bill dial b) (I : Set 𝓡) :
    Smooth I A.wind ∧ Home I (ReturnCalibration.tier 620) A.wind :=
  ⟨⟨_, isOpen_univ, subset_univ _, g.reg.mono (subset_univ _)⟩,
    fun _ _ _ d => g.home trivial (lt_of_le_of_lt (by tfast) d)⟩

variable [HarmonicTransfer.Guard.Rooms] [NearlyInternal.ColKernelTheory]

omit [Downbeat.Ready] [Almanac] in
lemma screen_velocity {b ω} (g : A.Bill dial b) (c : Screen w ω) :
    Focus (A.per + biot w) (A.wind + selfVel ω) :=
  fun _ _ _ _ frame r hx =>
    (g.follows frame.rep r (hx.trans_lt (by tfast))).add (c.self frame r hx)

variable [Echo] [HarmonicTransfer.Guard.Keel] [HarmonicTransfer.BufferedCylinder.Day]
  [HarmonicTransfer.Guard.Patch] [HarmonicTransfer.Guard.Shoal]

lemma show_all (h : Shot A B dial w u) :
    ∃ ω η, Screen w ω ∧ Screen u η ∧ Rolls ω ∧
      Evolves phase (ReturnCalibration.tier 620) viscosity ⟨A.wind, ω, B.wind, η⟩ := by
  let r := cut A B w u
  obtain ⟨warm₀, warm₁, warmF, warmG⟩ := warm_all h
  obtain ⟨ω, a, sa⟩ := trim h.left h.calm warm₀
  obtain ⟨η, b, sb⟩ := trim h.right h.calm' warm₁
  let z : Stage := ⟨A.wind, ω, B.wind, η⟩
  have c : Captured w ω := ⟨warm₀, (fun _ _ _ _ => a.represents), fun _ ht _ => a.footprint ht⟩
  have d : Captured u η := ⟨warm₁, (fun _ _ _ _ => b.represents), fun _ ht _ => b.footprint ht⟩
  have v : Focus r.v z.u := screen_velocity h.basis a
  have v' : Focus r.dv z.v := screen_velocity h.tilt b
  have f : Captured r.flux (fun t x => z.u t x ⨯₃ ω t x) :=
    ⟨warmF, (fun _ _ _ _ t r hx => (v t r hx).cross (c.focus t r hx)),
      fun _ t _ x => by rw [c.black t x, map_zero]⟩
  have g : Captured r.tangent (fun t x => z.u t x ⨯₃ η t x + z.v t x ⨯₃ ω t x) :=
    ⟨warmG, (fun _ _ _ _ t r hx =>
      ((v t r hx).cross (d.focus t r hx)).add ((v' t r hx).cross (c.focus t r hx))),
      fun _ t _ x => by rw [d.black t x, c.black t x, map_zero, map_zero, add_zero]⟩
  have primal {t} (ht : t ∈ phase) := develops c f ⟨h.ready.w.sol, h.ready.flow₀⟩ ht
  have tangent {t} (ht : t ∈ phase) := develops d g ⟨h.ready.u.sol, h.ready.flow₁⟩ ht
  obtain ⟨smoothA, homeA⟩ := ambient h.basis phase
  obtain ⟨smoothB, homeB⟩ := ambient h.tilt phase
  exact ⟨ω, η, a, b, a.rolls h.raw_slide,
    smoothA, sa, smoothB, sb, homeA, a.home, homeB, b.home, a.compact, b.compact,
    (fun _ _ => h.basis.sol _), (fun _ ht => funext fun x => (primal ht x).1),
    (fun _ _ => h.tilt.sol _), (fun _ ht => funext fun x => (tangent ht x).1),
    (fun _ ht => funext fun x => (primal ht x).2), (fun _ ht => funext fun x => (tangent ht x).2)⟩

end

end StableCascade.Activation.Spacetime

namespace StableCascade.Activation.Spacetime

public theorem screen [NearlyInternal.ColKernelTheory] [KernelTheory] :
    WStep (Main.Downbeat.Ready PhysicalCascade.Echo
      HarmonicTransfer.Guard.Shoal HarmonicTransfer.FarApart
      Tests.Cuts Cage.Cloud Screens)
      (: ScreenLaw) := by
  filter_upwards with p
  intros
  constructor
  intros
  exact show_all (take ‹_› ‹_› ‹_› ‹_› ‹_›)

end StableCascade.Activation.Spacetime

end

end OAI.MathematicalPhysics.NavierStokes

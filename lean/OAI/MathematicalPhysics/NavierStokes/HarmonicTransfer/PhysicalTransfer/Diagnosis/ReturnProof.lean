module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.PhysicalTransfer.Delay.DelayBasic
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.PhysicalTransfer.ConstructionOnSequenceOfRegimes
import OAI.Analysis.AsymptoticField.Flow.Representation
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import OAI.Analysis.AsymptoticField.DescendJet
import OAI.Analysis.ODE.CompleteFlow.Regularity
import OAI.Analysis.AsymptoticField.Tropical.NormRules


open OAI.Analysis.AsymptoticField Flow
open SeparatedParameters
open SmoothRepresentative OAI.Analysis.Calculus.JointSpatial
open OAI.Analysis.ODE.CompleteFlow OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section
namespace HarmonicTransfer.PhysicalTransfer.Diagnosis

open Analysis.AsymptoticField Set Metric Function Filter Return
open scoped ContDiff Topology FastCol
open Real (exp)
open Delay Slot Transfer TwoRegionControl

/-! ## Representatives -/

section

abbrev VecSeq := ℕ → R3 → R3
abbrev PathSeq := ℕ → ℝ → R3 → R3
variable [Scale]
abbrev CPath := 𝓡 → AsymptoticVector3 → AsymptoticVector3
abbrev E3 := CEu 3

/-- Map sequence representing a slice of a path chart on aperture L.
Lift with C∞ real functions. -/
structure Slice (L : Set AsymptoticVector3) (F : VecSeq)
    (f : AsymptoticVector3 → AsymptoticVector3) : Prop where
  rep : SMRepOn F (show E3 → E3 from f) L
  smooth : Ev i, ContDiff ℝ ∞ (F i)

/-- Joint smooth lift (for use on a cylinder in time-space). -/
structure Film (I : Set 𝓡) (L : Set AsymptoticVector3) (F : PathSeq) (f : CPath) : Prop where
  rep : SMRepOn (fun i => uncurry (F i)) (show 𝓡 × E3 → E3 from uncurry f) (I ×ˢ L)
  smooth : Ev i, ContDiff ℝ ∞ (uncurry (F i))

variable {I : Set 𝓡} {L : Set AsymptoticVector3} {V F : PathSeq} {v f : CPath}

theorem Slice.congr {G : VecSeq} {g g' : AsymptoticVector3 → AsymptoticVector3} (h : Slice L G g)
    (e : EqOn g' g L) : Slice L G g' :=
  ⟨h.rep.congr e, h.smooth⟩

theorem Film.slice (h : Film I L F f) {T t} (ht : t ∈ I) (rt : Represents T t) :
    Slice L (fun i => F i (T i)) (f t) :=
  ⟨h.rep.comp ((SMRepOn.const rt).prodMk SMRepOn.id) fun _ hx => ⟨ht, hx⟩,
    h.smooth.mono fun _ hg => hg.comp (contDiff_const.prodMk contDiff_id)⟩

theorem Film.add (h : Film I L F f) (g : Film I L V v) :
    Film I L (F + V) (f + v) :=
  ⟨h.rep.add g.rep, (h.smooth.and g.smooth).mono fun _ hg => hg.1.add hg.2⟩

theorem Film.mono {J} (h : Film I L V v) (sub : J ⊆ I) : Film J L V v :=
  ⟨h.rep.mono (prod_mono sub Subset.rfl), h.smooth⟩

end

/-! ## Reading jets shrunk to a coarse width

Normalization is fixed **without** knowing the requested order or accuracy.
We have small jet discrepancy in Col and thus small discrepancy for the
normalized real derivatives. Thus any finite request inherits high precision
with no accumulation of order-dependent costs.
-/

section Jets

variable [Scale] [p : Params]

theorem testArrival [FarApart] {P : ℕ → R3 → Prop}
    (h : ∀ X (x : E3), x ∈ labels → Represents X x → Ev i, P i (X i)) :
    Ev i, ∀ x ∈ (tempos i).arrival, P i x := by
  simp only [Regime.arrival, mem_closedBall_zero_iff]
  refine test_norm E3 ((represents_P 390).inv (cpowN_pos _).ne') fun X x rx hx _ =>
    h X x (mem_closedBall_zero_iff.mpr (hx.trans ?_)) rx
  trop []

variable {F G : VecSeq} {f g : AsymptoticVector3 → AsymptoticVector3}
abbrev Shadow (F : VecSeq) (f : AsymptoticVector3 → AsymptoticVector3) :=
  SMRepOn F (show E3 → E3 from f) labels

/-- The real normalized jet inherits the cost of the Col jet. -/
theorem read (hf : Shadow F f) {x : E3} (hx : x ∈ labels)
    {X} (rx : Represents X x)
    {A} (jet : JetBound (closedBall 0 fare⁻¹) f x A)
    {r} (budget : A < exp r)
    {k} (width : fare ≤ fee k) (n : ℕ) :
    Ev i, ‖(tempos i).labelJet k n (F i) (X i)‖ ≤ scalePower r i := by
  simp only [pi_norm_le_iff_of_nonneg (scalePower_pos _ _).le]
  refine holds_all_fin.mpr fun j => ?_
  have op : IsOpen (show Set E3 from labels) := labels_open
  refine (SMRepOn.test_box hf op.uniqueDiffOn hx rx (represents_cpowN r) (cpowN_pos _).le
    (p := fun i u => ‖u‖ ≤ ((tempos i).P k)⁻¹) (· ∈ closedBall 0 fare⁻¹)
    ?_ ?_ j.1).mono fun i hi => hi _ (fun _ => ?_)
  · intro l hl
    rw [cds_of_mem_nhds (op.mem_nhds hx), norm_cpowN]
    exact (jet.bound l hl).trans_lt budget
  · intro u hu
    obtain ⟨rep, bound⟩ := ((represents_P k).inv (cpowN_pos _).ne').capture_norm E3 hu
    rw [norm_inv, norm_cpowN] at bound
    exact ⟨_, rep, mem_closedBall_zero_iff.mpr
      (bound.trans (inv_anti₀ (Real.exp_pos _) width))⟩
  · simp [norm_smul, unitVec, abs_of_pos ((tempos i).P_pos k)]

/-- Jet comparison of Col charts implies the real comparison through
the prescribed order **everywhere** in our aperture. -/
theorem alignment [Spec] [FarApart]
    (hf : Shadow F f) (hg : Shadow G g)
    (err : ∀ x ∈ labels, JetBound (closedBall 0 fare⁻¹) (fun y => f y - g y) x ((fee 1025)⁻¹)) :
    Ev i, ∀ x ∈ (tempos i).arrival,
      dist ((tempos i).rjet (F i) x) ((tempos i).rjet (G i) x) ≤
        ((tempos i).P 1020)⁻¹ := by
  refine testArrival fun X x hx rx => ?_
  have shift : Ev i,
      (tempos i).rjet (F i - G i) (X i) =
      (tempos i).rjet (F i) (X i) - (tempos i).rjet (G i) (X i) := by
    simp only [funext_iff, holds_all_fin]
    intro j
    filter_upwards [(hf.tameOn hx rx).contDiffAt j.1, (hg.tameOn hx rx).contDiffAt j.1]
      with i hf hg
    rw [Regime.rjet, Regime.labelJet, iteratedFDeriv_sub_apply hf hg]
    rfl
  have h := read (hf.sub hg) hx rx (err _ hx) (r := -p.B 1020) (by trop [])
    (k := 400) (by trop []) Spec.L
  rw [scalePower_neg] at h
  filter_upwards [h, shift] with i bound eq
  rw [dist_eq_norm, ← eq]
  exact bound

theorem target_rep : Shadow (fun i => (tempos i).diag) Trims.goal := by
  have r := represents_cpowN Ex.Rc
  have a := r.inv (cpowN_pos _).ne'
  have b := (r.pow 2).div ((represents_cpowN Ex.N).pow 3) (pow_ne_zero _ (cpowN_pos _).ne')
  have c := (CEu.toVc_smooth (d := 3)).mono (subset_univ labels)
  exact ((SMRepOn.const a).mul (c.proj 0)).triple ((SMRepOn.const a).mul (c.proj 1))
    ((SMRepOn.const b).mul (c.proj 2))

/-- Accuracy through the requested order, from a lifted chart in parent. -/
theorem aligned [FarApart] [Spec] {v w : CPath} {c : Chart} (d : Aligned v w c)
    {pax : ℕ → Passage}
    (f : Film parentSpan labels (fun i => (pax i).parent) c.parent) :
    Ev i, ∀ x ∈ (tempos i).arrival,
      dist ((tempos i).rjet ((tempos i).inverse (pax i)) x)
           ((tempos i).rjet (tempos i).diag x) ≤ ((tempos i).P 1020)⁻¹ := by
  let g x := toSide (c.parent tPlace x)
  have at_place : tPlace ∈ parentSpan := left_mem_Icc.mpr place_before
  have shade : Shadow (fun i => (tempos i).inverse (pax i)) g :=
    (SMRepOn.const (represents_rSide.inv (cpowN_pos _).ne')).smul
      ((f.slice at_place represents_tPlace).rep.sub (SMRepOn.const represents_pSide))
  exact alignment shade target_rep d.near

end Jets

/-! ## Lifting paths of a Col return chart

Given representatives of the velocity and the positions at the end of
one stage, we need representatives of the paths through that stage. Use
divergence-free and determinant to infer stability in Col, then
`SMRepOn.cflow` for the actual flow and its tameness. Trajectories need
the actual representative velocities, not just a negligible discrepancy.
We arrange completeness by cutting off in a giant superpolynomial ball;
the path segments of interest stay clear.
-/

section Lift

variable [Scale] {I : Set 𝓡} {L : Set AsymptoticVector3} {V : PathSeq} {v f : CPath}

/-- With a nondegenerate Jacobian at one time, Col return chart paths are
stable in either direction. Applied going backwards from arrival time. -/
theorem stable {A : ℝ}
    (hi : I.OrdConnected) (hl : IsOpen L) (ha : 0 < A)
    (ride : Rides I L A v f)
    (reg : RegularOn (uncurry (CEu.field v)) (I ×ˢ univ))
    {a b : 𝓡} (hs : a ∈ I) (ht : b ∈ I)
    {x : AsymptoticVector3} (hx : x ∈ L)
    (low : A⁻¹ ≤ ‖(jacobianWithin univ (f a) x).det‖) :
    (a, b, f a x) ∈ stableDom (CEu.field v) I ∧
      f b x = cflow (CEu.field v) a b (f a x) := by
  have sub := hi.uIcc_subset hs ht
  have traj := (ride.traj x hx).mono sub
  have st : StableFlow (CEu.field v) a b (f a x) :=
    CEu.stability ⟨_, traj, rfl, _, ride.stable ha hi hl hx hs ht low⟩
  have good := st.good (reg.mono (prod_mono sub Subset.rfl))
  exact ⟨⟨hs, ht, st⟩, good.unique _ right_mem_uIcc _ (CEu.trajectory.mpr traj) rfl⟩

-- Ensure completeness by cutting off very far outside.
def edge (i : ℕ) : ContDiffBump (0 : R3) :=
  ⟨scalePower (Scale.n i) i, _ + 1, scalePower_pos _ _, lt_add_one _⟩

def far (V : PathSeq) : PathSeq :=
  fun i t x => edge i x • V i t x

theorem far_vc (i : ℕ) (h : ContDiff ℝ ∞ (uncurry (V i))) :
    CompleteVelocity ∞ (far V i) univ ∧ ContDiff ℝ ∞ (uncurry (far V i)) := by
  have d : ContDiff ℝ ∞ (uncurry (far V i)) :=
    ((edge i).contDiff.comp contDiff_snd).smul h
  refine ⟨CompleteVelocity.of_support (by simp) le_rfl ordConnected_univ (cxOn_of_contDiff d)
    (isCompact_closedBall 0 (edge i).rOut) ?_, d⟩
  intro t _ x hx
  rw [mem_closedBall, not_le] at hx
  rw [far, (edge i).zero_of_le_dist hx.le, zero_smul]

theorem inner {X : ℕ → R3} {x : E3} (rx : Represents X x) :
    Ev i, ‖X i‖ < (edge i).rIn :=
  let small := rx.eventually_lt ((lt_add_one _).trans_le (Real.add_one_le_exp _))
  (small.and (Scale.huge ‖x‖)).mono fun i h =>
    h.1.trans_le (Real.rpow_le_rpow_of_exponent_le (one_le_two.trans (Scale.two i)) h.2)

theorem far_eq {i : ℕ} {t : ℝ} {x} (hx : ‖x‖ < (edge i).rIn) :
    far V i t x = V i t x := by
  rw [far, (edge i).one_of_mem_closedBall (mem_closedBall_zero_iff.mpr hx.le), one_smul]

theorem far_rep (hv : Film I univ V v) :
    SMRepOn (fun i => uncurry (far V i)) (uncurry (CEu.field v)) (I ×ˢ univ) := by
  refine hv.rep.congr_represents fun p _ _ hp => (inner hp.snd).mono fun _ h => ?_
  exact (continuous_snd.norm.continuousAt.eventually
    (gt_mem_nhds h)).mono fun _ hx => far_eq hx

variable [p : Params] [FarApart] [Spec]

/-- Lift one aligned segment, backwards from the given right endpoint. -/
theorem leg {a b v f} (d : Segment (Icc a b) v f)
    {A B} (ra : Represents A a) (rb : Represents B b) (le : a ≤ b)
    {V G} (hv : Film (Icc a b) univ V v) (hg : Slice labels G (f b)) :
    ∃ F, Film (Icc a b) labels F f ∧ (∀ i, F i (B i) = G i) ∧
      (Ev i, (tempos i).Leg (Icc (A i) (B i)) (V i) (F i)) := by
  let F : PathSeq := fun i t x => flow (far V i) (B i) t (G i x)
  have hb := right_mem_Icc.mpr le
  have st t x ht hx := stable ordConnected_Icc labels_open (Real.exp_pos _) d.rides
    hv.rep.regOn hb (b := t) ht hx (d.det _ hb x hx)
  have vc := hv.smooth.mono fun i => far_vc (V := V) i
  have lift : Film (Icc a b) labels F f := by
    constructor
    · have rep := SMRepOn.cflow (far_rep hv) ordConnected_Icc vc
      exact (rep.comp ((SMRepOn.const rb).prodMk (SMRepOn.id.fst.prodMk
        (hg.rep.comp SMRepOn.id.snd fun _ hx => hx.2)))
        (fun _ hx => (st _ _ hx.1 hx.2).1)).congr fun _ hx => (st _ _ hx.1 hx.2).2
    · refine (vc.and hg.smooth).mono fun i h => ?_
      have d := h.1.1.flow_joint h.1.2.contDiffOn
      rw [univ_prod_univ, univ_prod_univ, contDiffOn_univ] at d
      exact d.comp (contDiff_const.prodMk (contDiff_fst.prodMk (h.2.comp contDiff_snd)))
  refine ⟨F, lift, by simp [F, flow_self], (lift.smooth.and ?_).mono fun _ h => ⟨h.1, h.2⟩⟩

  -- Check motion at an arbitrary label and time.
  refine test_Icc ra rb fun T t rt ht _ => testArrival fun X x hx rx => ?_
  have slice := (lift.slice ht rt).rep
  have r := slice.repOn hx rx
  refine Eventually.and ?_ (Eventually.and ?_ ?_)
  · refine (vc.and (inner r)).mono fun i h => ?_
    rw [← far_eq (V := V) h.2]
    exact hasDerivWithinAt_univ.mp (h.1.1.flow_deriv trivial trivial _)
  · exact r.ev_bound (represents_rSide.mul (represents_e _))
      (mul_nonneg (cpowN_pos _).le (cpowN_pos _).le)
      ((mem_closedBall_zero_iff.mp (d.loc _ ht hx)).trans_lt (by trop []))
  · exact read slice hx rx (d.rides.jet _ ht _ hx)
      (r := p.B 380) (by trop []) (k := 380) (by trop []) _

end Lift

/-! ## Joining the legs -/

section

variable [Scale] [Params] [FarApart]

theorem twice : Ev i,
    ((tempos i).P 1020)⁻¹ + ((tempos i).P 1020)⁻¹ ≤ (tempos i).acc ∧
    (tempos i).acc ≤ ((tempos i).P 490)⁻¹ := by
  have p := (represents_P 1020).inv (cpowN_pos _).ne'
  filter_upwards [(p.add p).ev_bound represents_acc (inv_nonneg.mpr (cpowN_pos _).le) (by trop []),
    represents_acc.ev_bound ((represents_P 490).inv (cpowN_pos _).ne')
      (inv_nonneg.mpr (cpowN_pos _).le)
      (by trop [])] with i h k
  exact ⟨(le_abs_self _).trans h, (le_abs_self _).trans k⟩

variable [Spec]

/-- Lift both stages and produce the passage in real variables. -/
theorem pass {v w : CPath} {c : Chart} (d : Aligned v w c)
    {V W : PathSeq} (vRep : Film parentSpan univ V v)
    (wRep : Film childSpan univ W w) :
    ∃ pax : ℕ → Passage, Ev i,
      (tempos i).Returns (V i) (W i) (pax i) ∧
      dist ((tempos i).key (pax i)) (tempos i).forecast ≤ ((tempos i).P 1020)⁻¹ := by
  -- Through child stage.
  have end_rep : Represents (fun _ => 0.021) (0.021 : 𝓡) := Represents.ofScientific ..
  have stop : Slice labels (fun i x => (tempos i).rSide • x) (fun x => rSide • x) :=
    ⟨(SMRepOn.const represents_rSide).smul SMRepOn.id,
      holds_of_all fun i => (contDiff_const (c := (tempos i).rSide)).smul contDiff_id⟩
  obtain ⟨F, child, arrives, childLeg⟩ :=
    leg d.child represents_aStar end_rep start_before wRep
      (stop.congr (fun x hx => d.arrival x hx))
  -- Through parent stage.
  have dep := child.slice (left_mem_Icc.mpr start_before) represents_aStar
  have at_join : Slice labels
      (fun i x => (tempos i).center (tempos i).issue + (tempos i).n⁻¹ • F i aStar x)
      (fun x => center issue + Nscl⁻¹ • c.child start x) :=
    ⟨(SMRepOn.const (sm_center.repOn (mem_univ _) represents_issue)).add
      ((SMRepOn.const (represents_n.inv Nscl_pos.ne')).smul dep.rep),
      dep.smooth.mono fun i h => (contDiff_const (c := (tempos i).center (tempos i).issue)).add
        ((contDiff_const (c := (tempos i).n⁻¹)).smul h)⟩
  obtain ⟨G, parent, joined, parentLeg⟩ :=
    leg d.parent represents_tPlace represents_issue place_before vRep
      (at_join.congr (fun x hx => d.joined x hx))

  let pax : ℕ → Passage := fun i => ⟨G i, F i⟩
  refine ⟨pax, ?_⟩
  filter_upwards [parentLeg, childLeg, aligned (pax := pax) d parent, twice]
    with i hg hf haj margin
  have once := (le_add_of_nonneg_right (inv_nonneg.mpr ((tempos i).P_pos _).le)).trans margin.1
  have zero : 0 ∈ (tempos i).arrival :=
    mem_closedBall_self (inv_nonneg.mpr ((tempos i).P_pos _).le)
  exact ⟨⟨hg, hf, fun x _ => congrFun (joined i) x,
    fun x _ => congrFun (arrives i) x, fun x hx => (haj x hx).trans once,
    (haj 0 zero).trans (once.trans margin.2)⟩, haj 0 zero⟩

end

/-! ## Step: diagnoses for both pairs of fields -/

section

variable [Scale]

theorem child_sub : childSpan ⊆ slotSpan :=
  Icc_subset_Icc_right early_last

variable [Params] [Capacity] [Nominal] [Proper]

theorem parent_sub :
    parentSpan ⊆ Icc Nominal.launch last :=
  Icc_subset_Icc (Proper.launch.2.le.trans watch.reset_place.le) issue_last

theorem parent_slot : parentSpan ⊆ slotSpan :=
  parent_sub.trans span_sub_slot

end

public theorem step :
    WStep (FarApart Spec Proper RegularRep SceneRep Trims.Aligned NearField)
      (KeySeq : DiagnosesLaw) := by
  filter_upwards with p
  intros
  have core : Film parentSpan univ (fun i => (vels i).combo (taus i)) Transfer.combo :=
    Film.mono ⟨SceneRep.combo, SceneRep.smooth_combo⟩ parent_sub
  have reg : Film slotSpan univ (fun i => (tempos i).regular (ports i)) Transfer.regular :=
    ⟨RegularRep.regular, RegularRep.smooth_regular⟩
  have neighbor : Film slotSpan univ
      (fun i => (tempos i).plate (taus i) (ports i) (vels i)) Transfer.plate :=
    ⟨SceneRep.plate, SceneRep.smooth_plate⟩
  obtain ⟨⟨_, d⟩, ⟨_, d'⟩⟩ := Delay.paired
  obtain ⟨c, hc⟩ := pass d (core.add (reg.mono parent_slot)) (reg.mono child_sub)
  obtain ⟨c', hc'⟩ := pass d' (core.add (neighbor.mono parent_slot)) (neighbor.mono child_sub)
  let ks : KeySeq := ⟨fun i => (tempos i).key (c i)⟩
  refine ⟨ks, ⟨?_, hc.mono fun _ h => h.2⟩⟩
  filter_upwards [hc, hc', twice] with i h h' margin
  refine ⟨c i, c' i, h.1, rfl, h'.1, ?_⟩
  exact (dist_triangle_right _ _ (tempos i).forecast).trans
    ((add_le_add h.2 h'.2).trans margin.1)

end HarmonicTransfer.PhysicalTransfer.Diagnosis

end

end OAI.MathematicalPhysics.NavierStokes

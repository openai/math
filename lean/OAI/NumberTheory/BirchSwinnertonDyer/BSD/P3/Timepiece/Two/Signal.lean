module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Two.Pair
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Refinement.Refined
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Refinement.ResultsImpl
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Partition
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Early

/-!
# Box signals: window operators on square slots and boxes

We record compatibility of projected phase-pair operators with
the window operators ("signal" in the square slot; "tape" in the
evaluated square box). We include the local rephasing under a
focus: eventually on the event, the place-normalized window
operator is also one single phase-normalized scalar. The choice of
scalar uses the limiting point; continuity with finite precision
is crucial.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Two

open _root_.CategoryTheory CategoryTheory Limits SharedCat P2
open Common.Hodge _root_.MeasureTheory MeasureTheory Filter
open scoped Topology NNReal Cut

open Log Current Patch Patch.Space TopologicalSpace
attribute [local irreducible] QSlot

namespace Panel

variable {p : Nat.Primes} {σ : Bench p} (P : Panel σ)

abbrev clock (i : Side) : WindowActions p (TowerEnd P.X [σ.win i 1]) :=
  P.M.windowActs σ.n P.B (σ.axis i)

lemma live_exp (m i) : QSlot.Live P.X [expPin p (σ.axis i) 1] (σ.square m) :=
  (P.live m).subset i.sub

lemma live_win (m i) : QSlot.Live P.X [σ.win i 1] (σ.square m) :=
  live_expPin_iff.mp (P.live_exp m i)

def signal (m) (i : Side) : WindowActions p (End (P.slot m)) :=
  (P.clock i).map (TowerEnd.slot _ (P.live_win m i))

def play (m) : End (P.slot m) →+* P.Op m := testEnd _ P.F

def tape (m) (i : Side) : WindowActions p (P.Op m) :=
  (P.signal m i).map (P.play m)

lemma signal_place (m i s) :
    (P.signal m i).place s =
      TowerEnd.slot _ (P.live_exp m i)
        ((P.M.phaseActions σ.n P.B).event (σ.axis i) (Phase.place ⁻¹' s)) := by
  rw [(P.M.phase_fits ..).place]
  rfl

lemma signal_time (m i) {s} (hs : MeasurableSet s) :
    (P.signal m i).time s =
      TowerEnd.slot _ (P.live_exp m i)
        ((P.M.phaseActions σ.n P.B).event (σ.axis i) (Phase.time ⁻¹' s)) := by
  rw [(P.M.phase_fits ..).time _ _ hs]
  rfl

lemma proj_unary (m i) {s} (hs : MeasurableSet s) :
    P.proj m ((i : Side).proj ⁻¹' s) =
      P.play m (TowerEnd.slot _ (P.live_exp m i)
        ((P.M.phaseActions σ.n P.B).event (σ.axis i) s)) := by
  simp only [proj_eq, P.layer.proj_side i hs]
  rfl

lemma tape_place (m i s) :
    (P.tape m i).place s = P.proj m (i.proj ⁻¹' (Phase.place ⁻¹' s)) := by
  simp only [tape, WindowActions.map_place, signal_place,
    proj_unary _ _ _ (s.isOpen.measurableSet.preimage Phase.measurable_place)]

lemma tape_time (m i) {s} (hs : MeasurableSet s) :
    (P.tape m i).time s = P.proj m (i.proj ⁻¹' (Phase.time ⁻¹' s)) := by
  simp only [tape, WindowActions.map_time_apply, signal_time _ _ _ hs,
    proj_unary _ _ _ (hs.preimage Phase.measurable_time)]

private lemma sig_comm (m i x) {s} (hs : MeasurableSet s) :
    Commute (TowerEnd.slot _ (P.live m)
      ((P.M.phaseActions σ.n P.B).pair σ.ne s)) ((P.signal m i).t x) := by
  simp only [PhaseEvents.pair_eq _ _ hs]
  exact (P.M.phase_fits ..).joint_comm _ (σ.axis i) _ (.t x) _ _ (P.live_win m i)

lemma proj_t (m i x) {s} (hs : MeasurableSet s) :
    Commute (P.proj m s) ((P.tape m i).t x) :=
  (sig_comm P m i x hs).map (P.play m)

end Panel

def port (p : Nat.Primes) (a : TimeAxis) := (Phase.of p a).place

@[fun_prop] lemma continuous_port (p) : Continuous (port p) :=
  Phase.continuous_place.comp Phase.continuous_of

lemma port_rep {p} (q : Phase p) : port p q.rep = q.place := by
  rw [port, Phase.of_rep]

private lemma exists_orientation (p) (a : TimeAxis) :
    ∃ g : Gp p, (ratPlace p).loc g = (port p a).transport⁻¹ * a.g := by
  apply (ratPlace p).mem_decomp_iff.mpr
  intro x
  have h := Phase.place_abs (p := p) ⟨0, (port p a).transport⟩ (a.g x)
  rw [PhasePlace.place_transport, port, Phase.place_abs,
    show a.g⁻¹ (a.g x) = x from AlgEquiv.symm_apply_apply _ _] at h
  exact h.symm

/-- The adjustment, extending `Phase.adjust` to limits of representatives. -/
@[no_expose] def orientation (p) (a) := (exists_orientation p a).choose

lemma loc_orientation (p a) :
    (ratPlace p).loc (orientation p a) = (port p a).transport⁻¹ * a.g :=
  (exists_orientation p a).choose_spec

lemma orientation_rep {p} (q : Phase p) : orientation p q.rep = q.adjust := by
  apply (ratPlace p).loc_injective
  rw [loc_orientation, port_rep, Phase.loc_adjust]

@[fun_prop] lemma continuous_orientation (p) : Continuous (orientation p) := by
  rw [(ratPlace p).isClosedEmbedding_loc.isEmbedding.continuous_iff]
  simp only [Function.comp_def, loc_orientation]
  exact (PhasePlace.continuous_transport.comp (continuous_port p)).inv.mul TimeType.continuous_g

variable {p : Nat.Primes}

private lemma small_open (n k : ℕ) (a : TimeAxis) (x : AInf p) :
    ∃ U, IsOpen U ∧ a ∈ U ∧
      ∀ q : Phase p, q.rep ∈ U →
        WInt.z p n ^ k ∣ q.adjust • WInt.map p n ((orientation p a)⁻¹ • x) - WInt.map p n x := by
  have h := (continuous_orientation p).continuousAt (x := a)
  obtain ⟨U,sub,hU,ha⟩ := mem_nhds_iff.mp (h (WInt.eventually_z_pow_dvd k
    (WInt.map p n ((orientation p a)⁻¹ • x)) _))
  refine ⟨U,hU,ha,fun q hq => ?_⟩
  have := sub hq
  simp only [Set.mem_preimage, _root_.Set.mem_ofPred, orientation_rep] at this
  simpa only [WInt.smul_map, smul_inv_smul] using this

namespace Panel

variable {σ : Bench p} (P : Panel σ)

private lemma rephase (m) (i : Side) (x y : AInf p) (s : Set (Phase p))
    (hs : MeasurableSet s)
    (h : ∀ q ∈ s, WInt.z p σ.n ^ cap p m ∣
      q.adjust • WInt.map p σ.n y - WInt.map p σ.n x) :
    P.scalar m i y * P.proj m (i.proj ⁻¹' s) =
      (P.tape m i).t x * P.proj m (i.proj ⁻¹' s) := by
  have e := congrArg (P.play m) (P.M.phase_rephased σ.n P.B (σ.axis i) _ (P.live_exp m i)
    (cap p m) ((P.killed m i).mono (le_cap m))
    (SimpleFunc.const _ (WInt.map p σ.n y)) x s (.of_forall h))
  simp only [map_mul] at e
  simp only [proj_unary _ _ _ hs]
  exact e

/-- Phase scalar and tape scalar agree, eventually on a focus. -/
lemma focused_t (m) {U : ℕ → Set (Pair p)} {a} (hu : Focus U a) (x : AInf p) :
    ∀ᶠ j in atTop,
      P.scalar m .fst ((orientation p a.1)⁻¹ • x) * P.proj m (U j) =
        (P.tape m .fst).t x * P.proj m (U j) := by
  obtain ⟨V,hV,ha,h⟩ := small_open σ.n (cap p m) a.1 x
  have ms := hV.measurableSet.preimage (Phase.measurable_rep (p := p))
  filter_upwards [hu.near (continuous_fst.continuousAt (hV.mem_nhds ha))] with j hj
  have sub : U j ⊆ Side.fst.proj ⁻¹' Phase.rep ⁻¹' V := fun z hz => hj z hz
  rw [← (P.proj m).mul_of_subset' sub (ms.preimage Side.fst.measurable),
    ← mul_assoc, rephase _ _ _ x _ _ ms h, mul_assoc]

end Panel
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Two

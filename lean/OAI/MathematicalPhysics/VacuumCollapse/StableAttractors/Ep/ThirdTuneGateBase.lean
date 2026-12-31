module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdLensGateClock
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdTunePre
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdTuneLow
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdTuneGateClear -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdTuneSimultaneous -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tune.Serial.Fixture -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorCore -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.VDom -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tactic.Generic -- internal
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdTuneActual -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcTapeJets -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI

-- internal

/-!
# Regularity and accuracy of tuned gates

After tuning and filling. Exact normal coordinates to first order,
tiny readings through the full depth.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

open scoped Tactic.Generic

public section
variable [Epoch]

/-- Input to flatness. `read` (by tuning) and `ric` (vacuum) are both for
this specific metric. -/
structure GateBase (s : ℋ Sill) (G : ℋ (X 4 → Mat 4)) : Prop where
  make : Ev (Sill.make G s.x s.coframe = s)
  solid : Sill.Solid s G
  temporal {x : ℋ (X 4)} :
    (¬ K.Lo 0 (x - s.x)) → Ev (TemporalAt ⊤ G x)
  low {x : ℋ (X 4)} :
    (¬ K.Lo 0 (x - s.x)) → ordinary.Sym (gateD + 5 : ℕ) G x 1 1
  high {x : ℋ (X 4)} :
    (¬ K.Lo 0 (x - s.x)) → K.g.Sym ⊤ G x (fun _ => H.val ^ (0.01 : ℝ)) 1
  read : K.Negl (Gate.read gateD G s.x)
  ric : K.Negl (tape (gateD - 2) (ric (Gate.physical G s.x)) s.x)

/-- Regularity, tuning and vacuum accuracy transferred to g0. After tuning,
gates are placed periodically; near any translate their metric has a good comparison
with the station metric. -/
class GateBases : Prop where
  base {a : ℋ Addr} (i : ℋ ℤ) :
    Ev (a ∈ board.gates) → GateBase (sillAt a i) (ER.tensor g0)
  ready {p : ℋ Port} (i : ℋ ℤ) :
    Ev (board.HasPort p) →
    Sill.Ready (sillAt p.gate i) (ER.tensor g0) (optic.label p) (optic.chirp p)
  time {a : ℋ Addr} (i : ℋ ℤ) :
    Ev (a ∈ board.gates) → Ev ((sillAt a i).time = gateTime + mark i)
  center {a : ℋ Addr} (i : ℋ ℤ) :
    Ev (a ∈ board.gates) →
    H.Bd (-0.47) ((sillAt a i).x - ((seat a).x + X.cons (mark i) 0))
  coframe {a : ℋ Addr} (i : ℋ ℤ) :
    Ev (a ∈ board.gates) → H.Bd (-0.47) ((sillAt a i).coframe - (seat a).A)
  compare {a : ℋ Addr} {i : ℋ ℤ} {x : ℋ (X 4)} :
    Ev (a ∈ board.gates) → (¬ K.Lo 0 (x - (sillAt a i).x)) →
    ordinary.Sym (gateD + 5 : ℕ) (ER.tensor g0 - stationI) x 1 (H.val ^ (-0.47 : ℝ))

end

-- begin internal

open scoped Accelerate
open Tune Tune.Serial Tune.Paint Sill

class Finish [Epoch] : Prop extends Fixture where
  read {a : ℋ Addr} : Ev (a ∈ board.gates) →
    K.Negl (Gate.read gateD (host tuned) (sill a).x)
  clear {a : ℋ Addr} {i : ℋ ℤ} {x : ℋ (X 4)} :
    Ev (a ∈ board.gates) →
    (¬ K.Lo 0 (x - ((seat a).x + X.cons (mark i) 0))) →
    EuMacro tuned x ∧
      Ev (g0 =ᶠ[nhds x] gHostNiceOn tuned) ∧
      Ev (g0 =ᶠ[nhds x] gUNiceOn tuned)

theorem finish : Usually Finish := by
  generic[3] e =>
    have h := demand% fixture
    exact ⟨(demand% tuned_read) _, (demand% gate_clear) _ _ _⟩

section
open StableAttractors.Extensions
open scoped Dominance EvRW VDom

variable [Epoch]

lemma legal : Legal tuned := Ev.all tuned_norm

variable [Finish] {a : ℋ Addr} {i : ℋ ℤ}

lemma lit : Lit (trial tuned) := trial_lit legal

lemma host_periodic (i : ℋ ℤ) :
    Ev (Function.Periodic (host tuned) (X.cons (mark i) 0)) := by
  evt [(Fixture.book legal).nice.host.periodic] with h
  exact fun x => congrArg ER.unpack (Cyl.Periodic.int_mul h i x)

variable (ha : Ev (a ∈ board.gates))
include ha

lemma location :
    H.Bd (-0.47) ((sillAt a i).x - ((seat a).x + X.cons (mark i) 0)) := by
  have v : Sill.Close (sill a) (sillPre a) error := lit.close ha
  have d := v.dx
  simp only [sillPre, make_x] at d
  simp only [sillAt, shift, add_sub_add_right_eq_sub]
  dominance only [d]

lemma frame_bd :
    H.Bd (-0.47) ((sillAt a i).coframe - (seat a).A) := by
  have h : Solid (sill a) (host tuned) := (lit.data ha).solid
  have d := h.close_coframe (Serial.good ha).solid (lit.close ha)
  evrw [(Serial.good ha).make_coframe] at d
  simp only [sillAt, coframe_shift]
  dominance only [d]

lemma get_time :
    Ev ((sillAt a i).time = gateTime + mark i) := by
  simp only [sillAt, time_shift, add_left_inj]
  change Ev ((gateOn (trial tuned) a).time = gateTime)
  simp only [gateOn, Sill.time, make_x]
  exact repaint_time ha

structure Here (x : ℋ (X 4)) : Prop where
  germ : Ev (ER.tensor g0 =ᶠ[nhds x] host tuned)
  temporal : Ev (TemporalAt ⊤ (ER.tensor g0) x)
  high : K.g.Sym ⊤ (ER.tensor g0) x (fun _ => H.val ^ (0.01 : ℝ)) 1
  low : ordinary.Sym (gateD + 5 : ℕ) (ER.tensor g0) x 1 1
  compare : ordinary.Sym (gateD + 5 : ℕ) (ER.tensor g0 - stationI) x 1 (H.val ^ (-0.47 : ℝ))
  ric : K.Negl (tape (gateD - 2) (StableAttractors.ric (Gate.physical (ER.tensor g0) x)) x)

omit ha in
lemma ric_here {x : ℋ (X 4)} (m : EuMacro tuned x)
    (unc : Ev (g0 =ᶠ[nhds x] gUNiceOn tuned)) :
    K.Negl (tape (gateD - 2) (ric (Gate.physical (ER.tensor g0) x)) x) := by
  have w : Ev (ric (Gate.physical (ER.tensor g0) x) =ᶠ[nhds x]
      ric (Gate.physical (ER.tensor (gUNiceOn tuned)) x)) := by
    evt [unc]
    filter_upwards [unc.eventuallyEq_nhds] with y hy
    apply ric_congr
    filter_upwards [hy] with z hz
    rw [Gate.physical, Gate.physical, ER.tensor, ER.tensor, hz]
  evrw [w.mono fun e => tape_congr (n := gateD - 2) e]
  intro b
  apply Scale.Bd.pi; intro w
  exact (((Fixture.book legal).nice.vacuum_high m).ric x).bound w.1 le_top b

/-- Local estimates, by clearance (equality of metric germs) then trial estimates
(high-order control after translation to the original gate). -/
lemma bounds {x : ℋ (X 4)} (hx : ¬ K.Lo 0 (x - (sillAt a i).x)) : Here x := by
  have hn : ¬ K.Lo 0 (x - ((seat a).x + X.cons (mark i) 0)) := by
    vdom [hx, location ha (i := i)]
  obtain ⟨hm, raw, unc⟩ := Finish.clear ha hn
  have e : Ev (ER.tensor g0 =ᶠ[nhds x] host tuned) :=
    raw.mono fun e => e.fun_comp ER.unpack
  have book := Fixture.book legal
  have ht := lit.temp
  have v : Cv (x + -X.cons (mark i) 0 - (seat a).x) 0 := cv_zero_iff.mpr (by vdom [hn])
  have c : Cv (x + -X.cons (mark i) 0) site := by
    simpa using v.add (Seated.center_cv ha)
  have p := host_periodic i
  have le : ((gateD + 5 : ℕ) : ℕ∞) ≤ depth := by
    exact_mod_cast Nat.add_le_add_left (by decide : 5 ≤ 6) gateD
  refine ⟨e, ?_, ?_, ?_, ?_, ric_here hm unc⟩
  · evt [ht, book.smooth_gHost, e] with ht h e
    apply TemporalAt.congr _ e
    refine ⟨?_, (ht x).eventually_temporal⟩
    exact (h x trivial).clm ER.unpackCLM
  · have : Ladder := inferInstance -- expose constants for `dominance`
    exact (((book.nice.host.high hm).clm ER.unpackCLM).cost (fun _ => by
      unfold RI σI; dominance only)).congr e
  · have w : ordinary.Sym depth (host tuned) (x + -X.cons (mark i) 0) 1 1 :=
      (lit.cv c).sym
    apply (w.translate.lower le).congr
    evt [e, p] with e p
    filter_upwards [e] with y hy; rw [hy, p.neg]
  · apply (((host_near legal c).translate.lower le).mono (by dominance only)).congr
    evt [e, p, Backdrop.periodic] with e p q
    filter_upwards [e] with y hy
    rw [Pi.sub_apply, Pi.sub_apply, hy, p.neg, (q i).neg]

/-- At the center of a translated gate, translate back, use trial estimates for
host, then use clearance (equality of metric germs). -/
lemma base : GateBase (sillAt a i) (ER.tensor g0) := by
  have center := bounds ha (i := i) (x := (sillAt a i).x) (by vdom)
  have tape_eq : Ev (tape gateD (ER.tensor g0) (sillAt a i).x =
      tape gateD (host tuned) (sill a).x) := by
    evt [center.germ, host_periodic i] with g p
    exact (tape_congr g).trans (p.tape_jet gateD _)
  obtain ⟨solid, made⟩ := (lit.data ha).shifted (mark i)
    (center.temporal.mono fun t => t.of_le le_top) tape_eq
  refine ⟨made, solid, fun hx => (bounds ha hx).temporal, fun hx => (bounds ha hx).low,
    fun hx => (bounds ha hx).high, ?_, center.ric⟩
  unfold Gate.read
  evrw [tape_eq]
  exact Finish.read ha

end

-- end internal

public theorem gateBases : Usually GateBases := /-impl-/ by
  apply Usually.mono finish
  intro ep inst
  exact ⟨fun _ ha => base ha,
    fun _ hp => Serial.ready hp (base (gate hp)).solid,
    fun _ ha => get_time ha, fun _ ha => location ha,
    fun _ ha => frame_bd ha,
    fun ha hx => (bounds ha hx).compare⟩

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

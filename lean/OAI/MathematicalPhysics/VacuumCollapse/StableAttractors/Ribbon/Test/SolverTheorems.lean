module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.Test.Growth
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.SolverInterface
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.Inner.SolverRecovery -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.Inner.SolverDamping -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.Inner.GraphAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.LinValid -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance

-- internal

/-!
# Inner ribbon lemma

We use plots with mixed parameter derivatives.
For an admissible plot, bounded iterates (`bounds_approx`), graph existence
(`exists_graph`) and uniqueness up to negligible errors. On the graph:
leading order estimates (`Graph.strong`), trace (`Graph.initial`) and
equation (`Graph.resid`). Finally, restriction and stability lemmas.

The iteration covers the carrier and edge together. No separate fixed point
for the edge is required here. For an auxiliary operator estimate at these
solutions see also `AuxAPI`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.Test

set_option autoImplicit false

public noncomputable section

open ER

open scoped Dominance
open Filter
open scoped Topology

variable {P ι : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [Axes P ι] [fι : Fintype ι]
  {T : Test ι} {p : ℋ P} {g g' : ℋ (P → Tube)} {b : ℋ (P → Incoming)}
  {Q F : ℋ (P → Fields)}

-- Throughout this API we consistently work with finite parameter axis sets.

set_option linter.unusedSectionVars false
include fι

/-! ## Transport coefficients -/

theorem Geo.toGeometry (hg : T.Geo p g) (hT : T.Valid)
    {μ : ℋ (ℝ × ℝ → ℝ)} {N : ℋ (X 4 → Norms)} {t₀ : ℝ}
    (hd : T.Damping (g p) μ N t₀) :
    T.Geometry p g := /-impl-/
  Inner.geometry hg hT hd

theorem Geo.ready_tt (hg : T.Geo p g) (hT : T.Valid) :
    T.Ready p (fun v => (g v).ttLead T.s) := /-impl-/
  Inner.readyTT hg hT

-- Retain the common arguments for interface stability.

section
set_option linter.unusedVariables false

theorem Geo.circular (hg : T.Geo p g) (hT : T.Valid) :
    T.Circular p (fun v => (g v).ttLead T.s) := /-impl-/
  Inner.circular hg

theorem Geo.tt_real (hg : T.Geo p g) (hT : T.Valid)
    {z : ℋ (ℝ × ℝ)} (hz : T.In (axisPt z)) :
    Ev (∀ᶠ w : P × (ℝ × ℝ) in 𝓝 (p, z),
      (((g w.1).ttLead T.s).D w.2 1).re = (g w.1).focus T.s w.2) := /-impl-/
  Inner.focus hg hz

end

theorem Geo.wave_c (hg : T.Geo p g) (hT : T.Valid) :
    T.Wave p (fun v => (g v).linC T.s) := /-impl-/
  Inner.waveC hg hT

/-! ## Existence, bounds and equation -/

theorem bounds_approx (hT : T.Valid) (hg : T.Geometry p g) (hb : T.IncomingOK p b)
    (n : ℕ) :
    T.Bounds p (fun v => approx n T.s (g v) (b v)) := /-impl-/
  Inner.GraphAPI.bounds_approx hT hg hb n

/-- Uniform selector of plot realizations. -/
theorem graph_selector (hT : T.Valid) {S : ℋ (Set P)}
    (h : ∀ p : ℋ P, Ev (p ∈ S) → T.Geometry p g ∧ T.IncomingOK p b)
    (hp : Ev (p ∈ S)) :
    T.Graph p g b (selector T.K P T.s T.R T.hi T.taper T.w S g b) := /-impl-/
  Inner.GraphAPI.graph_selector hT h hp

theorem exists_graph (hT : T.Valid) (hg : T.Geometry p g) (hb : T.IncomingOK p b) :
    ∃ Q : ℋ (P → Fields), T.Graph p g b Q := /-impl-/
  Inner.GraphAPI.exists_graph hT hg hb

theorem Graph.unique (hQ : T.Graph p g b Q) (hF : T.Graph p g b F) (hT : T.Valid)
    (n : ℕ) :
    T.Bounds p (fun v => Q v - F v) (T.K.val ^ (-(n : ℤ))) := /-impl-/
  Inner.GraphAPI.graph_unique hQ hF hT n

theorem Graph.strong_close (hQ : T.Graph p g b Q) (hT : T.Valid)
    (hg : T.Geometry p g) (hb : T.IncomingOK p b)
    (hc : T.Bounds p (fun v => Q v - F v) (T.s.ℓ ^ 2)) :
    T.Strong p g b F := /-impl-/ by
  have k : Inner.Kit T p g b := ⟨hT, hg, hb⟩
  obtain ⟨q, hq, rfl⟩ := Inner.GraphAPI.graph_FP k hQ
  apply (k.settled hq).strong hc
  have h₀ := Inner.GraphAPI.weaken (z' := 1) hc (by dominance only [hT.sep])
  exact Inner.GraphAPI.perturb (Inner.GraphAPI.bounds_trial k hq.toTrial) h₀

theorem Graph.strong (hQ : T.Graph p g b Q) (hT : T.Valid)
    (hg : T.Geometry p g) (hb : T.IncomingOK p b) :
    T.Strong p g b Q := /-impl-/
  hQ.strong_close hT hg hb (Inner.GraphAPI.bounds_self ..)

theorem strong_approx (hT : T.Valid) (hg : T.Geometry p g) (hb : T.IncomingOK p b)
    {n : ℕ} (hn : T.K.g.Dom (T.s.err n) (T.s.ℓ ^ 2)) :
    T.Strong p g b (fun v => approx n T.s (g v) (b v)) := /-impl-/ by
  obtain ⟨Q, hQ⟩ := exists_graph hT hg hb
  exact hQ.strong_close hT hg hb (Inner.GraphAPI.weaken (hQ.close n) hn)

theorem Graph.initial (hQ : T.Graph p g b Q) (hT : T.Valid)
    (hg : T.Geometry p g) (hb : T.IncomingOK p b) (n : ℕ) :
    T.BdryAng p (fun v z =>
      (Q v).h (Fin.snoc z.1 T.s.lo, z.2) - T.s.dt T.s.lo • (b v).field z)
      T.s.lo (fun _ => T.s.dt T.s.lo * T.K.val ^ (-(n : ℤ))) := /-impl-/ by
  have k : Inner.Kit T p g b := ⟨hT, hg, hb⟩
  obtain ⟨q, hq, rfl⟩ := Inner.GraphAPI.graph_FP k hQ
  exact (k.settled hq).initial n

/-- Inner residual equation, through all plot derivatives.

After reconstructing each shifted phase and applying F, test again with
independent phase variable. Error measured relative to the linear equation
scale in the deep tail.
-/
theorem Graph.resid (hQ : T.Graph p g b Q) (hT : T.Valid)
    (hg : T.Geometry p g) (hb : T.IncomingOK p b)
    {x : ℋ (X 4)} (hx : T.In x) (ψ : ℋ ℝ) (n : ℕ) :
    T.J p (fun v => (g v).residWave T.s (Q v)) (x, ψ) (x 3) (ang (T.s.core T.R))
      (T.s.dt (x 3) / T.s.d (x 3) * T.K.val ^ (-(n : ℤ))) := /-impl-/ by
  have k : Inner.Kit T p g b := ⟨hT, hg, hb⟩
  obtain ⟨q, hq, rfl⟩ := Inner.GraphAPI.graph_FP k hQ
  exact ((k.settled hq).stem hx 0).residual n ψ

/-- Change of representative, for anchoring a plot on coordinate slices.
We re-remove the mean since addition globally (even off tube) needn't
preserve totalized zero-mean. -/
theorem Graph.patch (hQ : T.Graph p g b Q) (hT : T.Valid)
    {b' : ℋ (P → Incoming)} {F' : ℋ (P → Fields)}
    (h₁ : T.Graph p g' b' F) (h₂ : T.Graph p g' b' F') :
    T.Graph p g b (fun v =>
      let w := Q v - (F v - F' v)
      { w with h := Cyc.osc w.h }) := /-impl-/
  Inner.GraphAPI.graph_patch hQ hT h₁ h₂

/-! ## Stability under restriction -/

theorem Graph.agree (hQ : T.Graph p g b Q) (hT : T.Valid)
    (hg : T.Geometry p g) (hb : T.IncomingOK p b) (he : T.Agree p g g') :
    T.Graph p g' b Q := /-impl-/
  Inner.GraphAPI.graph_agree hQ hT hg hb he

variable {P' κ : Type} [NormedAddCommGroup P'] [NormedSpace ℝ P'] [Axes P' κ]
  [fκ : Fintype κ] {S : Test κ} {p' : ℋ P'} {f : ℋ (P' → P)} {j : κ → Option ι}

include fκ

theorem Bounds.slice {z : ℋ ℝ} (h : T.Bounds p Q z) (hT : T.Valid) (hS : S.Valid)
    (hs : T.Slice S f j) (hp : Ev (f p' = p)) :
    S.Bounds p' (fun v => Q (f v)) z := /-impl-/
  Inner.GraphAPI.bounds_slice h hT hS hs hp

theorem IncomingOK.slice (h : T.IncomingOK p b) (hT : T.Valid) (hS : S.Valid)
    (hs : T.Slice S f j) (hp : Ev (f p' = p)) :
    S.IncomingOK p' (fun v => b (f v)) := /-impl-/
  Inner.GraphAPI.incomingok_slice h hT hS hs hp

theorem Geometry.slice (h : T.Geometry p g) (hT : T.Valid) (hS : S.Valid)
    (hs : T.cheap.Slice S.cheap f j) (hp : Ev (f p' = p)) :
    S.Geometry p' (fun v => g (f v)) := /-impl-/
  Inner.GraphAPI.geometry_slice h hT hS hs hp

theorem Graph.slice (h : T.Graph p g b Q) (hT : T.Valid) (hS : S.Valid)
    (hs : T.Slice S f j) (hp : Ev (f p' = p)) :
    S.Graph p' (fun v => g (f v)) (fun v => b (f v)) (fun v => Q (f v)) := /-impl-/
  Inner.GraphAPI.graph_slice h hT hS hs hp

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.Test

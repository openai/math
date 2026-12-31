module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Company
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DeckStat.Ri.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.Prepare
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.Wave.Link
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.Catalog

/-!
# Running the statistical render

We combine the launch, residual estimates, Picard iteration and anchor
disk selection, with the order of choices required by `Company`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D

set_option autoImplicit false

open scoped VacuumCollapse.Extensions.Matrix

open Ultra Render DeckStat
open scoped Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise Render.ModuleShortcut
sb_fix_matrix

open Cyl

local notation "N" => Freq.N

open Catalog Classical Filter in
/-- Maximize anchor estimates while maintaining an internal success criterion. -/
public theorem Calendar.Good.moor [Freq] [Later] [YSpaceAPI]
    {C : Hy Calendar} {ag δ : ℝ} {P : Hy ℕ} {d : Hy Core}
    {w : Family (Core → Seed → NoiseSlot → Tensor)} {M : Family (Master NoiseSlot)}
    (hc : Calendar.Good C) (hd : Ev (d ∈ C.K))
    (ha : GoodAg ag) (hδ : GoodDelta ag δ)
    (hp : Ev (C.p ∣ P)) (hq : Quiet C.K P ag δ w M)
    {S : Hy Type} [∀ [UIdx], Nonempty S]
    (get : Family (S → Tensor)) (Z : Family (Dice → S → Prop))
    (ok : ∀ i : ℕ, ∀ᶠ (g : Family Dice) in odds, Ev (∃ s, Z g s ∧ Anchorage N i d C.l δ M g (get s))) :
    ∃ r : Family (Dice → S), (∀ᶠ (g : Family Dice) in odds, Ev (Z g (r g))) ∧
      Ri.Anchored d ag δ M (fun g => get (r g)) := by
  let hit : Family (Dice → ℕ → S × Parts × Tensor × Tensor → Prop) :=
    fun g i x => Z g x.1 ∧
      AnchorSpec N i d C.l δ M g (get x.1) x.2.1 x.2.2.1 x.2.2.2
  let order : Family (Dice → ℕ) := fun g => Nat.findGreatest (fun i => ∃ x, hit g i x) ⌈N⌉₊
  let R : Family (Dice → S × Parts × Tensor × Tensor) :=
    fun g => epsilon (hit g (order g))
  have win : ∀ᶠ (g : Family Dice) in odds, ∀ i : ℕ, Ev (hit g i (R g)) := by
    refine eventually_countable_forall.mpr fun i => (ok i).mono fun g hg => ?_
    filter_upwards [hg, Freq.huge.const_lt i, Freq.huge.pos] with _ hg hn hp
    have hle : i ≤ ⌈N⌉₊ := by exact_mod_cast hn.le.trans (Nat.le_ceil _)
    have hx : ∃ x, hit g i x := let ⟨_,h,_,_,_,ha⟩ := hg; ⟨(_,_,_,_), h, ha⟩
    have he : hit g (order g) (R g) :=
      epsilon_spec (Nat.findGreatest_spec (P := fun j => ∃ x, hit g j x) hle hx)
    exact ⟨he.1, he.2.mono hp (Nat.le_findGreatest hle hx)⟩
  let U : Hy (Parts → Parts) := restrictBatch N C.l δ d
  have mem (v : Hy Parts) : Ev (U v ∈ batch N C.l δ d) :=
    Freq.huge.one_lt.mono fun hn => restrictBatch_mem _ _ _ hn.le _
  refine ⟨fun g => (R g).1, win.mono (fun _ h => (h 0).mono And.left),
    Parts, inferInstance, U, fun g => (R g).2.2.1, fun g => (R g).2.2.2,
    fun v => YSpaceAPI.batch_allowed hc ha hδ hd (mem v), ?_⟩
  filter_upwards [win, hq.read_net hc ha hδ hp (.singleton _ d)] with g hw read
  refine ⟨(R g).2.1, read d (.of_forall (Finset.mem_singleton_self _)) hd _ (mem _), ?_⟩
  have e (i : ℕ) : Ev (AnchorSpec N i d C.l δ M g (get (R g).1)
      (U (R g).2.1) (R g).2.2.1 (R g).2.2.2) :=
    (hw i).mono fun h => by
      rw [show U _ = _ from ite_eq_left h.2.1]
      exact h.2
  constructor
  · exact (e 0).mono fun a => a.2.1
  · exact (e 0).mono fun a => a.2.2.1
  · rintro (_|j) hj
    · omega
    · exact .of_ball ((e j).mono fun a => a.2.2.2.2.1)
  · rintro (_|j) hj
    · omega
    · exact .of_ball ((e j).mono fun a => a.2.2.2.2.2)
  · exact fun j => .of_ball ((e j).mono fun a => a.2.2.2.1)

/-! ## Combining -/

variable [Render.BridgeAPI] [StationAPI] [Gas.BoundsAPI] [Chart.CalibrateAPI]
    [AngularAPI] [Wave.Solver] [Wave.Data] [LaunchAPI] [Mass.PlanesAPI] [Mass.BrightTheory]
    [Err.Provider] [WickTheory] [MaskTheory] [MusicAPI]
    [ProjectionAPI] [ProposalAPI] [YSpaceAPI] [DefectAPI]
    [Page.CageAPI] [Page.ModelAPI] [Page.CrudeAPI] [SealAPI] [Ri.API]

public theorem company : Company := by
  constructor
  intro _ _ k m μ sμ n sn hn hμ A sA hA
  obtain ⟨l,s,h⟩ := Catalog.obtain_catalog sμ sn hn hμ
  obtain ⟨P,hp,hr⟩ := h.toClassic.exists_regime
  obtain ⟨c,hc,sB,day⟩ := h.toClassic.calibrate
  obtain ⟨R,hR⟩ := Wave.Solver.solver hc
    fun d hd => ⟨(day d hd).background,(day d hd).calibrated.base⟩
  obtain ⟨op,hop⟩ := AngularAPI.divide
  obtain ⟨a,ha,perform⟩ := LaunchAPI.perform hr hc (fun _ => day _) hop
  obtain ⟨ag,δ,hag,hle,hδ⟩ := good_numbers ha
  obtain ⟨crew,hcrew,scene⟩ := perform _ _ hag hle hδ
  have plane (d : Hy Core) (hd : Ev (d ∈ (catalog μ l).K)) :=
    compatibility hr hop (day d hd) (scene hd)
  obtain ⟨M,hq⟩ := Err.Provider.quiet hr hag hδ hcrew hop hR (fun d hd => (plane d hd).1)
  -- High probability successful readout; use a single rendering function.
  have hd : Ev (entry μ μ.a₀ ∈ (catalog μ l).K) :=
    (h.grid.sub h.anchor).mono fun hx => entry_mem hx _
  have : Nonempty Vacuum := ⟨⟨0, 0, 0, 0, 0, 0⟩⟩
  obtain ⟨r, hits, anchor⟩ := h.toGood.moor hd hag hδ hp hq
    (fun v : Vacuum => v.h μ.a₀) (fun _ v => v.OK k m μ A)
    (h.snapshot hag hδ hr hp hq (fun d hd => (plane d hd).2) (repeats hcrew)
      k m A hA (sA.level_bound.mono sharp_le))
  exact ⟨r, hits,
    Ri.API.fork (crew := crew) hr hag hδ hd
      ⟨h.bg hd,h.exactData hd,(h.sound hd).mono (fun h => ⟨_,h⟩),h.halo hd⟩
      (day _ hd) sB (scene hd) hq anchor⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Stat.D.company

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D

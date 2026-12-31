module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TwoTone.RealizeAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.Prepare
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.Wave.Link
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.Catalog
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Giant

/-!
# The periodic statistical render for IV

An adaptation of the run in `Stat.D.Show` and `Stat.D.Catalog`. Since we
only need **one** spacetime (not paths of vacuum stations, a deck, or
even corresponding anchors), we use a singleton calendar/net,
calibrate once and select dice just to get the Green page; solve
centrally and read out just the local tests.

Here we do this *after* pacing the effective gas data. So the gas can
already have a long period when the calendar is made; we just allow a
still longer period (divisible by that one) for the vacuum.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TwoTone.Realize

set_option autoImplicit false

open scoped VacuumCollapse.Extensions.Matrix

open Ultra Cyl Render Stat Stat.D Stat.D.Page Filter
open scoped Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise Render.ModuleShortcut
sb_fix_matrix

local notation "N" => Freq.N

section
variable [Freq] [Later] {C : Hy Calendar} {P : Hy ℕ} {k : ℕ} {M : Hy ℝ}
    [MusicAPI] [ProposalAPI] [YSpaceAPI] [DefectAPI] [ModelAPI] [CageAPI] [SealAPI]

private theorem solve {t : D.Tune} {D : Hy Page}
    (hc : Calendar.Classic C) (ha : Ev (C.α = 2)) (hp : Ev (C.p ∣ P))
    (ht : t.Good) (hk : k + 5 ≤ t.k) (hg : Green C t D P)
    (m : ℕ) (hM : Ev (2 ≤ M)) (hB : M ≲ₛ 1) :
    Ev (∃ h, PRS.Vacuum.Goal k m P M D.d.g h) := by
  obtain ⟨p, pipe, prop⟩ := ProposalAPI.make hc ht
  have hs := (good_plain hc ht prop hg.mem hg.ready).central_solved
  have hf := SealAPI.finish hc hs ht.aux_le hp
    (.of_forall .zero) (.of_forall (map_zero Y.c)) hg.loops
  have tuned := hg.tuned hc.toGood ht (hs.inside.y.bot ht.top_run) hf
  have test := MusicAPI.tests (K := fun [UIdx] => (Set.univ : Set Unit)) (d := fun _ => D.d)
    (h := fun _ => D.metric (D.central N C t p).1) (fun _ _ => tuned) m M hM hB
  filter_upwards [test, ha, hf.good, hf.vac, hf.echo, hf.reg hk, hf.intrinsic]
    with _ htest ha good vac echo reg intrinsic
  obtain ⟨s, hs, hK, reach, tests⟩ := htest
  rw [ha] at vac intrinsic
  exact ⟨_, ⟨good, vac, echo, reg, intrinsic⟩, s, hs, hK, reach, tests () trivial⟩

variable [Gas.BoundsAPI] [Chart.CalibrateAPI] [Wave.Solver] [Wave.Data] [AngularAPI]
    [LaunchAPI] [Mass.PlanesAPI] [Mass.BrightTheory] [Err.Provider]
    [ProjectionAPI] [WickTheory]

private theorem render {d : Hy Core} (hc : Calendar.Classic C)
    (ha : Ev (C.α = 2)) (hd : Ev (d ∈ C.K)) (k m : ℕ)
    (sM : Std 1 M) (hM : Ev (2 ≤ M)) :
    Ev (∃ (p : ℕ) (h : Tensor), 0 < p ∧ C.p ∣ p ∧ PRS.Vacuum.Goal k m p M d.g h) := by
  -- Set up statistical estimates as in `Show`.
  obtain ⟨P, hp, hr⟩ := hc.exists_regime
  obtain ⟨c, valid, _, day⟩ := hc.calibrate
  obtain ⟨R, hR⟩ := Wave.Solver.solver valid
    fun d hd => ⟨(day d hd).background, (day d hd).calibrated.base⟩
  obtain ⟨op, hop⟩ := AngularAPI.divide
  obtain ⟨a, apos, perform⟩ := LaunchAPI.perform hr valid (fun _ => day _) hop
  obtain ⟨ag, δ, hag, hle, hδ⟩ := good_numbers apos
  obtain ⟨crew, hcrew, scene⟩ := perform _ _ hag hle hδ
  have plane (d : Hy Core) (hd : Ev (d ∈ C.K)) :=
    compatibility hr hop (day d hd) (scene hd)
  obtain ⟨master, hq⟩ := Err.Provider.quiet hr hag hδ hcrew hop hR (fun d hd => (plane d hd).1)
  -- Select dice; get a green page; solve.
  let t : D.Tune := ⟨ag, δ, 100 + auxLevel + k⟩
  have ht : t.Good := ⟨hag, hδ, by dsimp [t]; omega⟩
  obtain ⟨g, sig⟩ := (Quiet.signals (C := C) (t := t) (s := {d}) hq hc.toGood ht hr hp (.singleton _ d)
    (fun d hd => (plane d hd).2) (repeats hcrew)).exists
  obtain ⟨L, hL⟩ := ProjectionAPI.plan hc.toGood ht
  have hk : k + 5 ≤ t.k := by dsimp [t]; omega
  have out := solve hc ha hp ht hk
    ((sig d (.of_forall (Finset.mem_singleton_self _)) hd).green ht hp hL) m hM
    ((sM.mono (by decide : 1 ≤ 2)).level_bound.mono sharp_le)
  filter_upwards [hr.huge.pos, hp, out] with _ hpos hp out
  obtain ⟨h, hh⟩ := out
  exact ⟨P, h, by exact_mod_cast hpos, hp, hh⟩

end

private noncomputable def price (l : ℕ) : ℕ := gasBudget (4000+l)

private theorem setup [StationAPI] [BridgeAPI] {q l : ℕ} {y : Seed}
    (hl : 100 + densityLevel ≤ l) (h : Plot (gasMode 2) q y)
    (hm : (seedC (gasMode 2) (price l)).mem y)
    (hg : Damping.Gentle (price l) y.1) :
    Setup (gasMode 2) q l {stationed y} := by
  rw [← Set.image_singleton]
  have le : 4000+l ≤ price l := le_gasBudget _
  apply setup_stationed_plot isCut_two h.hp hl (by show 1000 + (3000+l) ≤ 4000+l; omega)
    (seedC_solid.valid.compact_singleton ((seedC_drop le).mem hm))
  · rintro _ rfl; exact h
  · rintro _ rfl; exact (hg.of_le (by omega)).damped
  · rintro _ rfl _; exact hg

public theorem make
    [StationAPI] [BridgeAPI] [Gas.BoundsAPI] [Chart.CalibrateAPI]
    [Wave.Solver] [Wave.Data] [AngularAPI] [LaunchAPI]
    [Mass.PlanesAPI] [Mass.BrightTheory] [Err.Provider] [WickTheory]
    [ProjectionAPI] [MusicAPI] [ProposalAPI] [YSpaceAPI]
    [DefectAPI] [ModelAPI] [CageAPI] [SealAPI] : RealizeAPI := by
  constructor
  intro k m
  -- Choose gas regularity before seeing either period or accuracy.
  apply ev_const.mp
  let l : Hy ℕ := giant 1
  have sl : Std 1 l := std_giant (by decide)
  refine ev_exists.mpr ⟨price l, ?_⟩
  rw [Std.ev_forall (k := 1)]
  swap; · ustd [sl]
  intro q sq
  rw [Std.ev_forall (k := 1)]
  swap; · ustd [sl, sq]
  intro y sy
  rw [Std.ev_forall (k := 1)]
  swap; · ustd [sl, sq, sy]
  simp only [ev_imp]
  intro M sM hp hm hg hM
  let C : Hy Calendar := ⟨2, q, l, {stationed y}⟩
  have hc : Calendar.Classic C := by
    refine Calendar.classic (by unfold C; ustd [sq, sl, sy])
      (fun _ hx => hx.lt_giant_real (by decide)) ?_ (.of_forall ?_)
    · filter_upwards [hp, hm, hg, (Std.const (100 + densityLevel)).lt_giant (by decide : 0 < 1)]
        with _ hp hm hg hl using setup hl.le hp hm hg
    · rintro _ _ rfl; rfl
  let : Freq := ⟨↑(giant 3), fun _ hx => hx.lt_giant_real (by decide)⟩
  have : Later := ⟨fun _ hx => hx.lt_giant_real (by decide)⟩
  exact render (d := stationed y) hc (.of_forall rfl) (.of_forall rfl) k m sM hM

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.TwoTone.Realize.make

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TwoTone.Realize

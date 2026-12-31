module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Close.Body
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red.Port
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Close.Local
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Close.Dyad
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Close.Track
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red.Scales
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Close.Pulse

/-!
# Admissibility for the vacuum reduction

Properties of the ansatz (`actual`) at tuning states:
* `entry`: legitimacy, including safety for cap inversion.
* `match_jet`: shadow controls jets even for actual metric.
* Coarse bound for Lipschitz secants.
* Continuity as both state and disk parameter vary.

Uses the statistical specification (`Ready`) and dyadic estimates.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Close

set_option autoImplicit false

open scoped Accelerate FastAdditive FastGear

public section
noncomputable section

open scoped Dominance StableAttractors.Price

attribute [local instance] Run.curr

variable [Cut] [Run] {η j : ℝ} {s : ℋ Book} {u : ℋ (X 4)}
  {x : ℋ State} {d : ℋ ℝ} {z : ℋ (Bool → State)}

open Red

theorem Here.temp_near (hu : Here u) {v : ℋ Met}
    (hv : Ev ((bg u + v).Symm)) (hs : Sup v (powN (-1))) :
    Ev (∀ x, x ≠ 0 → Temporal ((bg u + v) x) ∧
      temporalSize ((bg u + v) x) ≤ bank + 1) := by
  refine Ev.forall_imp.mpr fun x hx => ?_
  refine temporal_stable_bank id (hu.temp hx) (hv.mono fun h => h x) (e := -1) priced ?_
  simp only [Pi.add_apply, add_sub_cancel_left]
  dominance only [hs x hx, N_facts]

theorem Duet.bump_jet (h : Duet η s u j d z) (i : Probe) :
    Jet 1 freq (run d i (fun k => bump s u (z k))) (powN (-1)) := by
  simp only [bump, run_add]
  apply ((h.wave_cost i).jet.lower le_top).add
  exact (((h.X_norm i).jet_one h.level.huge).scale (by dominance only [N_facts])).mono
    (by dominance only [rad_eq, N_facts])

namespace Tune

theorem wave_full (h : Tune η s u j x) :
    Full freq (wave s u x) (powN (-1)) :=
  h.duet.wave_cost .atLeft

theorem allowed (h : Tune η s u j x) :
    Ev ((actual s u x).Allowed true Red.lip) := by
  evt [h.here.allowed, h.data.sym, h.ticket] with hw he ht
  have ha := hw.add ht.allowed
  exact ⟨hw.1.add (he.2.2.add ht.allowed.1), ha.2.sym, ha.2.supp, fun _ => rfl⟩

theorem bump_jet (h : Tune η s u j x) :
    Jet 1 freq (bump s u x) (powN (-1)) :=
  h.duet.bump_jet .atLeft

theorem actual_has (h : Tune η s u j x) :
    Ev (Gear.Has per (j+1) (actual s u x)) := by
  evt [(h.here.norm (j+1)).has, h.wave_full.has (j+1), h.has_h, (h.cmd_norm (j+1)).has]
    with hb he hv hc
  exact (hb.fst.add (he.add hv.2)).prod
    (Gear.has_zero.prod (hb.snd.snd.add hc.snd))

/-- Admissibility for reduction, including cap safety (from `Here.safe`). -/
theorem entry (h : Tune η s u j x) :
    Ev (Entry ⌊j⌋₊ per true (anchor u) (actual s u x)) := by
  have ht := h.here.temp_near (h.allowed.mono fun h => h.1) h.bump_jet.sup
  have hj : (⌊j⌋₊ : ℝ) = j := h.level.cast_floor
  have hg : Ev (∃ K, Base per (⌊j⌋₊+1) (actual s u x).g K) := by
    rw [hj]
    exact (h.actual_has.and ht).mono fun ha =>
      Base.exists per_pos ha.1.fst (fun x hx => (ha.2 x hx).1)
  have hs := h.here.safe h.bump_jet (hg.mono fun ⟨_, g⟩ =>
    ⟨_, g.lower (by price only [hj, h.level.huge])⟩)
  evt [hg, h.actual_has, h.allowed, hs, h.here.banked.dock ⌊j⌋₊, well_lt] with hg ha al hs hd hl
  exact ⟨⟨by price only [hj, h.level.huge], hg, ⟨_, hd⟩, hs⟩,
    ha.lower (by price only [hj]), al.lower hl.le, by simp⟩

/-- Shadow match with any admissible correction. -/
theorem match_wave (h : Tune η s u j x) {v : ℋ Met} {k : ℕ∞} (hk : k ≤ baseReg)
    (hv : Jet k freq v R) :
    Jet k freq (freq • (wave s u x + v) - (s u).shadow) (powN (-1000 * η)) := by
  have hw := (h.data.tail.jet.lower (k := k) le_top).mono
    (by dominance only [rad_eq, N_facts] : N.g.Dom (powN (-1.55)) R)
  have hy : Jet k freq (freq • (wave s u x - hard s u x + v)) (freq * R) :=
    fun y hy => (Gauge.Sym.const .refl).smul ((hw.add hv) y hy)
  refine ((h.data.match_jet.lower hk).add (hy.mono ?_)).congr ?_
  · dominance only [rad_eq, N_facts, h.tiny, beta_info]
  · evt []
    rw [smul_add, smul_sub, smul_add]
    abel

/-- The metric perturbation is, to leading order, the shadow divided by N. -/
theorem match_jet (h : Tune η s u j x) :
    Jet (↑(baseReg - 50)) freq
      (freq • ((actual s u x).g - bg u) - (s u).shadow)
      (powN (-1000 * η)) := by
  have hx := h.X_norm.jet h.level.huge (baseReg - 50) (by price only [h.level, m_big])
  refine (h.match_wave (ENat.natCast_le_natCast.mpr (Nat.sub_le baseReg 50)) hx).congr ?_
  evt []
  change _ = freq • ((bg u + (wave s u x + x.2)) - bg u) - _
  rw [add_sub_cancel_left]

end Tune

omit [Run] in
theorem run_command_field [Trial] (u : X 4) (d : ℝ) (i : Probe) (z : Bool → State) :
    run d i (fun k => cmd u (z k)) = cmd u (run d i z) :=
  run_map d i z ((LinearMap.snd ..).comp ((Solve.music u).M.comp (LinearMap.fst ..)))

namespace Duet

theorem cmd_norm (h : Duet η s u j d z) (i : Probe) (t : ℝ) :
    H t (run d i (fun k => cmd u (z k))) R :=
  ((h.probe i).cmd_norm t).congr (.all (run_command_field ..).symm)

/-- A coarse bound for Lipschitz secants. -/
theorem actual_bound (h : Duet η s u j d z) :
    H 100 (run d .slope (fun k => actual s u (z k))) (powN 100) := by
  have hw := (h.wave_cost .slope).high (.all one_lt_freq.le) (by norm_num : (0:ℝ) ≤ 100)
  have hv := (h.X_norm .slope).metric.middle (u := 100) priced
    (by price only [h.level.huge])
  change H _ (run d .slope (fun k => bg u + (wave s u (z k) + (z k).2)),
    run d .slope (fun _ => (0 : GasDir)),
    run d .slope (fun k => (wheel u).2.2 + (cmd u (z k)).2)) _
  simp only [run_add, run_const, zero_add]
  refine H.prod ((hw.mono ?_).add (hv.mono ?_))
    (H.zero.prod ((h.cmd_norm .slope 100).snd.mono ?_))
  all_goals dominance only [rad_eq, N_facts]

end Duet

theorem Ready.actual_band (hs : Ready η s) :
    Ev (Band m (fun v => actual s v.1 v.2) (floorSet η)) := by
  evt [desk, hs.wave_chart (m+1)] with d w
  have wheel := (d.data.comp continuousOn_fst broad_map).lower (t := m) roomy
  have wave := w.band (t := m) roomy roomy
  have cmd := d.cmd_band.lower (t := m) roomy
  have v : Chart (m+1) (fun v => v.2.2) (floorSet η) :=
    ⟨continuousOn_snd.snd, _, fun _ h => h.2.h.metric.hi⟩
  have v := v.band (t := m) roomy roomy
  have i := hs.tiny.floor_subset
  exact ((wheel.fst.mono i).add ((wave.mono i).add v)).prod
    (.prod .zero ((wheel.snd.snd.add cmd.snd).mono i))

theorem Ready.actual_stable (hs : Ready η s) :
    Ev (Stable (fun v => (actual s v.1 v.2).g) (floorSet η)) := by
  have k : Ev (∀ v ∈ floorSet η, ∀ z, z ≠ 0 →
      Temporal ((actual s v.1 v.2).g z) ∧ temporalSize ((actual s v.1 v.2).g z) ≤ bank+1) :=
    Ev.forall_imp.mpr fun v hv =>
      let h := hs.tune (hv.mono fun h => h.1) (hv.mono fun h => h.2)
      h.here.temp_near (h.allowed.mono fun h => h.1) h.bump_jet.sup
  exact k.mono fun k => ⟨_, k⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Close

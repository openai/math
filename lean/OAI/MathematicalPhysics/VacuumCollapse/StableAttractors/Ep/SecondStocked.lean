module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.SecondStationGood
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondRate
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondRate -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondReadyAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Primitive -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondEPlant -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Background.Raw -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondPBHTheorem -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondControllerMake -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Training -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Presented -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Surgery.Top -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.Good.SecondStationAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.BranchAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondAugSpectral -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondStationNearAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondAugInputAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tactic.Generic -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCv -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.EpochCarrierDefs

-- internal

/-!
# Stock: existence of stable stations at selectable rate
Starting at the primitive geometry ([V] B), reduce ([V] E), render with
control ([V] G), equip with PBH ([V] J), design controller ([V] I).
Build approximate solutions with pinned response ([V] K), exclude
spectral failure and correct ([V] L–M). Perform surgery ([V] N).
Vary rates at the resulting stable station. This gives the hypotheses
for site preparation and Carve.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

open scoped Tactic.Generic

-- begin internal

open Filter Set Topology Aug Focus

/-- Getting *some* stable station. -/
private theorem stable :
    BySchedule (∃ S : Station cfg, S.Good ∧ S.Stable) := by
  generic e =>
    have : cfg.Ready := demand% ready_by_schedule
    have big : Robust.required ≤ cfg.r := by
      have : 3 * Robust.required < J :=
        demand% (Early.const J_stage (3 * Robust.required)).lt_num_by_schedule
      dsimp only [cfg, root]
      omega

    -- From primitive geometry to the feedback controller
    obtain ⟨m, hm⟩ := demand% First.primitive
    obtain ⟨b, -, hb⟩ := hm.reduce
    obtain ⟨s, hs, he, hc⟩ := hb.render
    obtain ⟨u, -, hg, he', hc', R, hl, hp⟩ :=
      (demand% Station.exists_PBH) s hs he hc
    obtain ⟨j, v, harp, -, enh, ctrl, ord, g, ⟨F, hm, δ, hδ, drum⟩, cent, catch_, controller⟩ :=
      hg.make_controller he' hc' hl hp K

    -- Realize it
    obtain ⟨a, ha⟩ := training ord g cent.toSound cent.toSeams catch_ controller
    have presented : Presented v K a :=
      ⟨ha, g.deck, cent.toGuarded, ctrl, Or.inl ord, fun _ => ⟨R, cent⟩⟩
    obtain ⟨q, hq, hu, corr⟩ := presented.correct_zero (fun _ => big)
    have prov : Surgery.Provision j v K a q := by
      refine ⟨presented, ?_, g.cover, hu, hq.mono fun h => h.1, hq.mono fun h => h.2.2, corr⟩
      refine ⟨F, hm.engine, _, ⟨le_rfl, ?_⟩, _, ⟨hδ.1, hδ.2.le⟩, drum⟩
      rw [two_mul]
      exact le_add_of_nonneg_left hm.engine.upper.le
    obtain ⟨S, h, hstable, -⟩ := (demand% Surgery.provide) prov ord enh cent
    exact ⟨S, h, hstable⟩

/-- Vary rate on a local periodic branch and recommit as a station. -/
private theorem vary {c : Source.Config} [c.Ready] {S : Station c}
    (h : S.Good) (hs : S.Stable) :
    ∀ᶠ k in 𝓝 S.v.κ, ∃ T : Station c, T.Good ∧ T.Stable ∧ T.v.κ = k := by
  have hg := Play.Stable.grid hs h.host
  have ht : true = true → S.orbit.CanTune := fun _ => h.tune
  obtain ⟨b⟩ := h.host.branch hg ht Box.empty
  apply eventually_of_follows
  intro k hk
  let d : ℋ (Param S.orbit 0 ∅) := (((fun _ => k - S.v.κ), 0), 0)
  have hd : Cv d 0 := by
    refine Tendsto.prodMk_nhds (Tendsto.prodMk_nhds ?_ cv_const) cv_const
    have hsub := hk.sub_const S.v.κ
    rw [sub_self] at hsub
    exact tendsto_pi_nhds.mpr fun _ => hsub
  let p : ℋ (Play c) := b.play d
  have hn : Near S.orbit p := b.near h.host hg ht Box.empty hd
  have hz : Ev (p.force = 0 ∧ p.rates.κ = k) := by
    evt [hd.ev b.trial] with trial
    unfold Play.force Play.rates p
    rw [trial.feed]
    change (0 : ER.TenF) + 0 + 0 = 0 ∧ S.v.κ + (k - S.v.κ) + 0 = k
    simp
  obtain ⟨T, -, good⟩ := h.commit_near p hn (hz.mono fun e => e.1)
  evt [good, hz, hn.stable h.host hs] with g z s
  refine ⟨T, g.1, show T.orbit.Stable from g.2.1.symm ▸ s, ?_⟩
  change T.orbit.rates.κ = k
  rw [g.2.1, z.2]

private theorem window : BySchedule (Stock.Stocked cfg (lo, hi)) := by
  generic e =>
    have : cfg.Ready := demand% ready_by_schedule
    obtain ⟨S, h, hs⟩ := demand% stable
    change Stock.Stocked cfg (Stock.interval _)
    rw [Stock.interval, (early_cfg.mono (by decide : _ ≤ challenge_stage)).extend_past]
    apply Classical.epsilon_spec
    obtain ⟨δ, hδ, ball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (vary h hs)
    rw [Real.closedBall_eq_Icc] at ball
    exact ⟨(_, _), by dsimp; linarith only [hδ], fun _ hk => ball hk⟩

private theorem chosen : BySchedule (
    (∃ S : Station cfg, S.Good ∧ S.Stable ∧ S.v.κ = κ) ∧
    0 < lo ∧ lo < hi ∧ (challenge ∈ Ioo lo hi → κ = challenge)) := by
  generic e =>
    have : cfg.Ready := demand% ready_by_schedule
    obtain ⟨lt, ok⟩ := demand% window
    change lo < hi at lt
    have hq : requested ∈ Icc lo hi := by
      unfold requested
      split
      · next h => exact ⟨h.1.le, h.2.le⟩
      · constructor <;> linarith only [lt]
    obtain ⟨S, h, hs, hv⟩ := ok _ hq
    have eq : κ = requested :=
      ite_eq_left (hv ▸ And.intro h.source.pos h.geometry.rates)
    obtain ⟨T, ht, _, hl⟩ := ok lo ⟨le_rfl, lt.le⟩
    exact ⟨⟨S, h, hs, hv.trans eq.symm⟩, hl ▸ ht.source.pos, lt, fun h => eq.trans (ite_eq_left h)⟩

-- end internal

/-- A station at the chosen rate, ready for geometric preparation. -/
public theorem stocked :
    BySchedule (∃ S : Station cfg, S.Good ∧ S.Stable ∧ S.v.κ = κ) := /-impl-/
  chosen.mono fun h => h.1

/-- Selectable rates. -/
public theorem selectable :
    BySchedule (0 < lo ∧ lo < hi ∧ (challenge ∈ Set.Ioo lo hi → κ = challenge)) := /-impl-/
  chosen.mono fun h => h.2

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

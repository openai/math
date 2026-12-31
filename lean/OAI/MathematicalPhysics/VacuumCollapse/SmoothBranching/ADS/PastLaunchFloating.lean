module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Align.Arena
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSliced
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMDeriv

/-!
# Ports in launch charts

* `Canvas.Alive`: validity with margin on the set of interest.
  In particular, get a port on any compact horizontal section.
* `Launch.port_ok` as a special case.
* Also: time reflection, trivial update.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS

set_option autoImplicit false

@[expose] public section

noncomputable section

open Set Filter
open scoped ContDiff Real Matrix Topology Matrix.Norms.Elementwise

namespace Canvas

/-- Validity through a relative neighborhood. -/
def Alive (a : ℝ) (k : ℕ∞ω) (g : V 4 → Mat 4 4) (K : Set (V 4)) : Prop :=
  0 < a ∧ 2 ≤ k ∧ k ≤ ∞ ∧ K ⊆ ball a ∧ ∀ p ∈ K, ∀ᶠ q in 𝓝[ball a] p, Valid a k g q

variable {a : ℝ} {k : ℕ∞ω} {g : V 4 → Mat 4 4} {K : Set (V 4)} {p : V 4}

namespace Alive

theorem valid (h : Alive a k g K) (hp : p ∈ K) : Valid a k g p :=
  (h.2.2.2.2 p hp).self_of_nhdsWithin (h.2.2.2.1 hp)

theorem hood (h : Alive a k g K) {P : V 4 → Prop}
    (hp : ∀ x ∈ K, ∀ᶠ y in 𝓝[ball a] x, P y) :
    ∃ U : Set (V 4), K ⊆ U ∧ Open a U ∧
      (∀ x ∈ U, Valid a k g x) ∧ ∀ x ∈ U, P x := by
  let U := {x | x ∈ ball a ∧ ∀ᶠ y in 𝓝[ball a] x, Valid a k g y ∧ P y}
  have hu (x) (hx : x ∈ U) : Valid a k g x ∧ P x :=
    hx.2.self_of_nhdsWithin hx.1
  refine ⟨U, fun x hx => ⟨h.2.2.2.1 hx, (h.2.2.2.2 x hx).and (hp x hx)⟩,
    ⟨fun _ hx => hx.1, fun x hx => ?_⟩, fun x hx => (hu x hx).1, fun x hx => (hu x hx).2⟩
  exact inter_mem self_mem_nhdsWithin (eventually_eventually_nhdsWithin.mpr hx.2)

variable [API]

theorem around (h : Alive a k g K) : (wall a g).Around k K := by
  obtain ⟨U, hu, hU, hv, -⟩ := h.hood (P := fun _ => True) fun _ _ => eventually_true _
  exact ⟨U, (API.wall_good h.1 h.2.1 h.2.2.1 hU hv).toLocal, hu⟩

set_option backward.isDefEq.respectTransparency.types false in
/-- By agreement we have a copy, with no change of chart. -/
theorem copy (h : Alive a k g K) {y : V 4 → Mat 4 4}
    (he : ∀ p ∈ K, g =ᶠ[𝓝 p] y) :
    (wall a g).Copy (wall a y) k K id := by
  obtain ⟨U, hu, hU, hv, hE⟩ := h.hood (P := fun q => g =ᶠ[𝓝 q] y) fun p hp =>
    (eventually_eventually_nhds.mpr (he p hp)).filter_mono nhdsWithin_le_nhds
  have hv' (x) (hx : x ∈ U) := API.valid_congr (hv x hx) (hE x hx)
  have hd (x : V 4) : (jac (flat 4) (flat 4) id x).det ≠ 0 := by
    rw [jac_id, Matrix.det_one]
    exact one_ne_zero
  refine ⟨U, U, (API.wall_good h.1 h.2.1 h.2.2.1 hU hv).toLocal,
    (API.wall_good h.1 h.2.1 h.2.2.1 hU hv').toLocal, hu,
    { cdNear := ⟨univ, isOpen_univ, subset_univ U, reg_flat.id.cdOn⟩
      det := fun x _ => hd x
      phys := ⟨isOpen_interior, mapsTo_id _, reg_flat.id.cdOn, ?_, fun x _ => hd x⟩
      face := fun _ hx => hx
      mark := fun _ _ => rfl
      injOn := injOn_id U }⟩
  intro x hx
  rw [id_eq, jac_id, Cone.pull_one]
  have e : g x = y x := (hE x (interior_subset hx)).eq_of_nhds
  simp only [Wall.g, wall, Lor.ofSlice, e]

end Alive

theorem Basic.temporal (h : Basic a k g p) (t : ℝ) :
    (wall a g).h.TemporalAt (fun x => x 0 - t) p := by
  refine ⟨(cdAt_iff_contDiffAt (flat 4) line).mpr
    ((contDiffAt_apply _ _ 0 p).sub contDiffAt_const), ?_⟩
  intro v hv hn
  rw [jac_mulVec_line, mderiv_flat, ((hasFDerivAt_apply (𝕜 := ℝ) 0 p).sub_const t).fderiv]
  exact h.sliced.causal_pos hv hn

theorem Alive.port [API] (h : Alive a k g K)
    (hK : IsCompact K) (t : ℝ) (hh : ∀ p ∈ K, p 0 = t) :
    Port.Ok ⟨wall a g, K, fun p => p 0 - t⟩ k :=
  ⟨h.around, hK, fun _ hp => (h.valid hp).toBasic.temporal t,
    fun p hp => sub_eq_zero.mpr (hh p hp)⟩

end Canvas

namespace Launch
open SmoothBranching.Extensions

open Canvas

/-! ### Compactness and margin -/

variable [Request] [Design]

section
variable [Moment]

theorem compact_slab (L : ℝ) : IsCompact (slab L) := by
  have e : slab L = (fun x : ℝ × V 3 => tx x.1 x.2) ''
      (Metric.closedBall r0 L ×ˢ {x | rad x ≤ π / 2}) := by
    ext p
    constructor
    · intro hp
      exact ⟨(p 0, sp p), ⟨hp.1, hp.2⟩, tx_sp p⟩
    · rintro ⟨⟨t, x⟩, ⟨ht, hx⟩, rfl⟩
      change |tx t x 0 - _| ≤ _ ∧ _
      rw [tx_zero, sp_tx, ← Real.dist_eq]
      exact ⟨ht, hx⟩
  rw [e]
  exact ((isCompact_closedBall ..).prod (isCompact_rad_le _)).image
    (continuous_fst.tx continuous_snd)

theorem slab_near {L : ℝ} {p : V 4} (hp : |p 0 - r0| < L) :
    slab L ∈ 𝓝[ball 1] p := by
  have he : ∀ᶠ q in 𝓝 p, |q 0 - r0| < L :=
    (((continuous_apply 0).sub continuous_const).abs.continuousAt).eventually
      (gt_mem_nhds hp)
  filter_upwards [mem_nhdsWithin_of_mem_nhds he, self_mem_nhdsWithin] with q hq h
  exact ⟨le_of_lt hq, by simpa only [ball, one_mul, mem_ofPred] using h⟩

variable {k : ℕ∞ω} {g : V 4 → Mat 4 4}

theorem port_S (g : V 4 → Mat 4 4) : (port g).S = slab 0 := by
  ext p
  change _ ∧ _ ↔ |_ - _| ≤ 0 ∧ _
  rw [abs_nonpos_iff, sub_eq_zero]

theorem port_alive (h : ∀ p ∈ deck, Valid 1 k g p) :
    Alive 1 k g (port g).S := by
  have hL : 0 < 100 * r2 := mul_pos (by norm_num) r2_pos
  have h0 := h (tx r0 0)
    ⟨by rw [tx_zero, sub_self, abs_zero]; exact hL.le,
      by rw [sp_tx, rad_zero]; exact Real.pi_div_two_pos.le⟩
  refine ⟨one_pos, h0.low, h0.high, fun p hp => ?_, fun p hp => ?_⟩
  · change 1 * rad _ ≤ _
    rw [one_mul]
    exact hp.2
  · have ht : p 0 = _ := hp.1
    have hm : |p 0 - r0| < 100 * r2 := by rw [ht, sub_self, abs_zero]; exact hL
    exact eventually_mem_set.mpr (slab_near hm) |>.mono (fun x => h x)

theorem port_ok [API] (h : ∀ p ∈ deck, Valid 1 k g p) :
    (port g).Ok k :=
  (port_alive h).port ((port_S g).symm ▸ compact_slab 0) r0 fun _ hp => hp.1

end

/-! ### Close updates -/

open Ultra Align
open scoped FastInstances FastInstances.Elementwise

omit [Request] [Design] in
theorem Normalized.rev {g : V 4 → Mat 4 4} {p : V 4}
    (h : Normalized g (timeFlip p)) :
    Normalized (rev g) p := by
  intro hp v w hv hw
  rw [Canvas.rev, bil_pull]
  change bil _ (timeFlip v) (timeFlip w) = _
  rw [h (by rwa [sp_timeFlip]) _ _ (by rwa [sp_timeFlip, sp_timeFlip])
    (by rwa [sp_timeFlip, sp_timeFlip])]
  rw [sp_timeFlip, sp_timeFlip, timeFlip_coord, timeFlip_coord, neg_mul_neg]

private def pullFlip : Mat 4 4 →L[ℝ] Mat 4 4 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun b => pull b (eta 4)
      map_add' := by intros; simp only [pull, Matrix.mul_add, Matrix.add_mul]
      map_smul' := by intros; simp only [pull, Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply] }

variable [Scene]

theorem EqualClose.rev [API] {g y : Hy (V 4 → Mat 4 4)} (h : EqualClose g y) :
    EqualClose (rev g) (rev y) where
  move := h.move.mono fun h => h.rev
  normal := h.normal.mono fun h p hp =>
    (h _ (by rwa [timeFlip_coord, abs_neg])).rev
  cost {p} hp := by
    have hh := h.cost (p := timeFlip p)
      (hp.mono fun h => by rw [timeFlip_coord, abs_neg, sp_timeFlip]; exact h)
    have ht : AllJetAt bM 1 timeFlip p := by
      refine AllJetAt.of_compact
        (((isCompact_closedBall (0 : ℝ) 8).prod (isCompact_rad_le (π / 2))).image
          (continuous_fst.tx continuous_snd))
        (fun _ _ => API.smooth_timeFlip.contDiffAt)
        (hp.mono fun h => ⟨(p 0, sp p), ⟨?_, h.2⟩, tx_sp p⟩)
      rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
      have hr := r0_lt_h.trans (h_lt_d.trans d_lt_one)
      exact h.1.trans (by linarith only [hr])
    refine ((ht.comp_left hh).map pullFlip).congr (Ev.of_forall ?_)
    intro _
    apply Filter.Eventually.of_forall
    intro q
    exact (pullFlip.map_sub _ _).symm

theorem EqualClose.refl {g : Hy (V 4 → Mat 4 4)}
    (hv : Ev (∀ p : V 4, |p 0| ≤ 8 * r0 → rad (sp p) ≤ π / 2 →
      100 * r0 ≤ rad (sp p) → Valid 1 ∞ g p))
    (hn : Ev (∀ p : V 4, |p 0| ≤ 8 * r0 → Normalized g p)) :
    EqualClose g g where
  move := hv.mono fun h => Move.refl h
  normal := hn
  cost _ := by simp only [sub_self]; exact AllJetAt.zero

private theorem short_gap : Ev (12000 * m ≤ r0) := by
  have hd : Ev (d ≤ 1 / 12000) :=
    ((little_one_iff.mpr d_small) (show (0 : ℝ) < 1 / 12000 by norm_num)).mono fun h => by
      rwa [abs_of_pos d_pos, abs_one, mul_one] at h
  refine hd.mono fun h => ?_
  have hS : S 500 < S 800 :=
    (Slot.lt_step _).trans_le (S_step (by decide) (by decide) (by decide))
  have hg : m ≤ r0 * d := by
    rw [m, r0, ← Real.rpow_add_one (ne_of_gt d_pos)]
    apply Real.rpow_le_rpow_of_exponent_ge d_pos d_lt_one.le
    exact_mod_cast Nat.succ_le_of_lt hS
  calc
    _ ≤ 12000 * (r0 * d) := by gcongr
    _ ≤ 12000 * (r0 * (1 / 12000)) := by have hr := r0_pos; gcongr
    _ = _ := by ring

theorem EqualClose.arena_ext [Arenas] [ArenaAPI] (u : Use) :
    EqualClose (arena.ext u) (arena.ext u) := by
  have hb : u.bottomRadius Arenas.δ ≤ 12000 := by
    cases u
    · rw [Use.bottomRadius]; linarith only [ArenaAPI.δ_pos]
    · exact le_rfl
  refine EqualClose.refl ?_ ?_
  · refine ((ArenaAPI.valid u).and short_gap).mono fun ⟨hv, hg⟩ p ht hr hr' => ?_
    apply hv p ⟨ht.trans (by linarith only [r0_pos]), hr⟩
    calc
      _ ≤ m * 12000 := mul_le_mul_of_nonneg_left hb m_pos.le
      _ ≤ r0 := by rwa [mul_comm]
      _ ≤ _ := (show r0 ≤ 100 * r0 by linarith only [r0_pos]).trans hr'
  · refine (ArenaAPI.normalized u).mono fun hn p ht hr => ?_
    exact hn p ⟨ht.trans (by linarith only [r0_pos]), hr.le⟩ hr

end Launch

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS

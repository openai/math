module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Old.LawBridgeAddress
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Old.Web
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorPathAPI
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Old.FaceOptic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsIFT
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Evolution.ManODEEvolution

/-!
# Old address readout

Apply the web argument to the future old slab, with its two markings:
the radial bottom via `sec`, and the AP entry cut via `χ`.
This also gives the generators themselves as causal curves.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation

set_option autoImplicit false
noncomputable section
section
namespace Pulse.Old
open SmoothBranching

open Set Filter
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed
open SmoothBranching.ADS _root_.Star SmoothBranching.ADS.Star

variable {k : ℕ∞ω} {b : Slab} {G : V 4 → Mat 4 4} {n : V 3} {j : ℕ}
  {c : Core} {r : NP.Rig}

namespace Address
open SmoothBranching.Extensions

lemma regular (hk : 2 ≤ k) (hl : b.Later k) (hv : FutureVac k b G)
    (ht : b.Transverse G) : (b.web G).Regular where
  compact := compact_of_local hl.compact _ fun p hp hn =>
    ((hl.label_h hp).2.1 ((hl.label_h hp).1.lt_of_ne hn)).mono fun _ h => h.ne
  local_iff p hp := by
    filter_upwards [hl.local_iff hp.1] with q h
    exact ⟨fun hq => ⟨(h.mp hq.1).1, hq.2, (h.mp hq.1).2.2⟩,
      fun ⟨h0, he, hf⟩ => ⟨h.mpr ⟨h0, he.le, hf⟩, he⟩⟩
  solution p hp :=
    have v := hv.vacuum hp.1
    ⟨⟨v.self_of_nhds.1.of_le hk, v.mono fun _ h => h.2.1⟩,
      ((hl.label_h hp.1).2.2 hp.2).of_le hk, hv.optical hp.1 hp.2⟩
  face p hp hf :=
    ⟨((hl.label hp.1).2.2 hf).of_le (le_trans (by decide) hk), ht _ hp hf⟩
  inside _ hp := (hl.label hp.1).2.1

public lemma later_bot (hs : b.Shape k r c.sec) {x : V 3} (hx : c.sec x ≤ rad x)
    (hr : rad x ≤ 0.2) : tx 0 x ∈ b.late.K :=
  (hs.bottom x).mpr ⟨(hs.past.disk hr).1, hx⟩

public lemma ch_bot (hc : Clean j c) (hs : b.Shape k r c.sec) {x : V 3} :
    tx 0 x ∈ b.ch ↔ c.sec x = rad x := by
  refine ⟨fun h => (hs.mark h.1).mp h.2, fun he => ?_⟩
  have hp := later_bot hs he.le
    (he.symm.le.trans ((hc.sec_lt_rim x).le.trans (by norm_num [World.rim])))
  exact ⟨hp, (hs.mark hp).mpr he⟩

lemma bot_info (hc : Clean j c) (hs : b.Shape k r c.sec)
    {p : V 4} (hp : p ∈ b.ch) (h0 : p 0 = 0) :
    rad (N p) = 1 ∧ tx 0 (c.sec (N p) • N p) = p := by
  have e : tx 0 (sp p) = p := by rw [← h0, tx_sp]
  have he := (ch_bot hc hs).mp (show tx 0 (sp p) ∈ b.ch by rwa [e])
  have pos := he ▸ hc.sec_pos (sp p)
  have hs' := c.sec_smul pos (dir (sp p))
  rw [rad_smul_dir] at hs'
  unfold N
  exact ⟨rad_dir (rad_pos_iff.mp pos), by rwa [← hs', he, rad_smul_dir]⟩

public lemma sec_ch (hc : Clean j c) (hs : b.Shape k r c.sec) (hn : rad n = 1) :
    tx 0 (c.sec n • n) ∈ b.ch := by
  rw [ch_bot hc hs, c.sec_smul (hc.sec_pos n), rad_smul, abs_of_pos (hc.sec_pos n), hn, mul_one]

public abbrev crown (b : Slab) (n : V 3) := ap b.v (b.edge n) n

public lemma crown_info (hs : b.toCut.Regular k) (hn : rad n = 1) :
    crown b n ∈ b.hi ∧ W (crown b n) = b.edge n ∧ N (crown b n) = n :=
  have h := (hs.bounds hn).2
  ⟨hs.ap_hi hn ⟨h.1.le, le_rfl⟩, W_ap _ h.2 hn, N_ap _ h.2 hn⟩

public lemma crown_cd (hs : b.toCut.Regular k) (hn : rad n = 1) :
    ContDiffAt ℝ k (crown b) n :=
  contDiffAt_const.tx ((contDiffAt_const.sub (hs.edge_cd hn)).smul contDiffAt_id)

variable {sec : V 3 → ℝ}

public lemma exclusive (hs : b.Shape k r sec) {p : V 4} (hp : p ∈ b.ch)
    (he : b.late.f p = 0) : 0 < p 0 := by
  refine ((hs.late.local_iff hp.1).self_of_nhds.mp hp.1).1.lt_of_ne ?_
  obtain ⟨q, hq, rfl⟩ := hs.late.cut.surjOn ⟨hp.1, he⟩
  intro h0
  exact (hs.cut.bounds (rad_N hq.1.2.1)).2.1.ne
    (((hs.late.bottom_cut hq).mp h0.symm).symm.trans ((hs.late.horizon_cut hq).mp hp.2))

lemma top_bij (hs : b.Shape k r sec) :
    BijOn (b.web G).top {n | rad n = 1} {p ∈ b.ch | b.late.f p = 0} := by
  refine ⟨fun n hn => ?_, fun n hn m hm e => ?_, ?_⟩
  · obtain ⟨hq, w, n'⟩ := crown_info hs.cut hn
    obtain ⟨hk, hf⟩ := hs.late.cut.mapsTo hq
    exact ⟨⟨hk, (hs.late.horizon_cut hq).mpr (by rwa [n'])⟩, hf⟩
  · obtain ⟨hq, -, n'⟩ := crown_info hs.cut hn
    obtain ⟨hq', -, m'⟩ := crown_info hs.cut hm
    rw [← n', ← m', hs.late.cut.injOn hq hq' e]
  · rintro p ⟨⟨hp, hh⟩, hf⟩
    obtain ⟨q, hq, rfl⟩ := hs.late.cut.surjOn ⟨hp, hf⟩
    refine ⟨N q, rad_N hq.1.2.1, congrArg b.late.χ ?_⟩
    rw [← hq.1.1, ← (hs.late.horizon_cut hq).mp hh, ap_WN]

lemma valid (hk : 2 ≤ k) (hc : Clean j c) (hs : b.Shape k r c.sec)
    (hv : FutureVac k b G) (ht : b.Transverse G) : (b.web G).Valid where
  toRegular := regular hk hs.late hv ht
  bot := by
    refine ⟨c.sec, fun n hn => ⟨hc.sec_pos n, ?_⟩, ?_⟩
    · have h := rad_pos_iff.mp (hn.symm ▸ one_pos)
      exact (hc.sec_cd h).of_le (by simp)
    · ext p
      constructor
      · rintro ⟨n, hn, rfl⟩
        exact ⟨sec_ch hc hs hn, rfl⟩
      · rintro ⟨hp, he⟩
        have h := bot_info hc hs hp he
        exact ⟨_, h.1, h.2⟩
  top_bij := top_bij hs
  top_cd n hn :=
    (((hs.late.chart (crown_info hs.cut hn).1).1).comp n
      (crown_cd hs.cut hn)).of_le (le_trans (by decide) hk)
  top_inv n hn := by
    have hq := (crown_info hs.cut hn).1
    have h := hs.late.chart hq
    have cd := h.1.of_le (le_trans (by decide : (1 : ℕ∞ω) ≤ 2) hk)
    obtain ⟨_, v, vc, -, ve, -⟩ := (cd.tendsCAt (l := (⊤ : Filter Unit))).exists_inverse
      le_rfl (fderiv_inv h.2)
    refine ⟨N ∘ v, ?_, ?_⟩
    · refine ContDiffAt.comp (b.late.χ (crown b n)) ?_ vc.contDiffAt
      rw [ve.self_of_nhds]
      exact cd_N hq.1.2.1
    filter_upwards [(crown_cd hs.cut hn).continuousAt.eventually ve] with m e hm
    exact (congrArg N e).trans (crown_info hs.cut hm).2.2

lemma causal [Lor.PathTheory] {w : Web} (h : w.Regular) {p : V 4} (hp : p ∈ w.K) :
    (Lor.ofSlice w.G).CausalOn (w.run p) (Icc 0 (p 0)) := by
  refine .of_deriv (fun _ ht => (Web.hasDerivAt (h.segment hp ht).lives).differentiableAt) ?_
  intro t ht
  have sol := h.solution (h.segment hp ht).mem
  have hs := sol.regular.sliced
  have ho := sol.optical_near.self_of_nhds
  rw [(Web.hasDerivAt (h.segment hp ht).lives).deriv]
  refine hs.causal_iff.mpr ⟨?_, (Web.ray_time ho).symm ▸ zero_le_one⟩
  dsimp only [Web.ray, Eikonal.direction]
  rw [bil_smul_left, bil_smul_right, bil_raise_left hs.isSymm hs.det_ne,
    ← bil, ho.1, mul_zero, mul_zero]

lemma lines [Lor.PathTheory] (hc : Clean j c) (hs : b.Shape k r c.sec)
    (hv : (b.web G).Valid) : b.Lines G c.sec := by
  let w := b.web G
  change w.Valid at hv
  have h := hv.toRegular
  have km {n} (hn : rad n = 1) := hv.top_bij.mapsTo hn
  have pos {n} (hn : rad n = 1) : 0 < w.top n 0 :=
    exclusive hs (km hn).1 (km hn).2
  have interval {n t} (hn : rad n = 1) (ht : t ∈ Icc (0 : ℝ) 1) :
      t * w.top n 0 ∈ Icc 0 (w.top n 0) :=
    ⟨mul_nonneg ht.1 (pos hn).le, mul_le_of_le_one_left (pos hn).le ht.2⟩
  have hit {n t} hn ht := h.segment (km (n := n) hn).1 (interval (t := t) hn ht)
  have time {n t} (hn : rad n = 1) (ht : t ∈ Icc (0 : ℝ) 1) :
      b.line G n t 0 = t * w.top n 0 := (hit hn ht).time
  have endpt (n) : b.line G n 1 = w.top n := by
    change w.run _ (1 * _) = _
    rw [one_mul]
    exact Evolution.flow_self ..
  constructor
  · refine ⟨fun a ha => (hit ha.1 ha.2).mem, ?_, ?_⟩
    · rintro ⟨n, t⟩ ⟨hn, ht⟩ ⟨m, s⟩ ⟨hm, hs⟩ e
      have q := (h.foot_run (km hn).1 (hit hn ht)).symm.trans
        ((congrArg w.foot e).trans (h.foot_run (km hm).1 (hit hm hs)))
      obtain rfl : n = m := (h.foot_bij.comp hv.top_bij).injOn hn hm q
      change b.line G n t = b.line G n s at e
      exact Prod.ext rfl (mul_right_cancel₀ (pos hn).ne'
        (by rw [← time hn ht, ← time hm hs, e]))
    · intro p hp
      obtain ⟨q, hq, hf, hle, e⟩ := h.cover hp
      obtain ⟨n, hn, rfl⟩ := hv.top_bij.surjOn ⟨hq, hf⟩
      refine ⟨(n, p 0 / w.top n 0), ⟨hn, div_nonneg (h.nonneg hp) (pos hn).le,
        (div_le_one (pos hn)).mpr hle⟩, ?_⟩
      change w.run _ (_ / _ * _) = _
      rwa [div_mul_cancel₀ _ (pos hn).ne']
  · intro a ha
    have c := (hv.top_cd ha.1).continuousAt.comp (x := a) continuousAt_fst
    have d := (continuous_apply (0 : Fin 4)).continuousAt.comp c
    apply ContinuousAt.continuousWithinAt
    let f (z : V 3 × ℝ) := (w.top z.1 0, w.top z.1, z.2 * w.top z.1 0)
    change ContinuousAt (w.flow.flowMap ∘ f) a
    have cf : ContinuousAt f a := d.prodMk_nhds (c.prodMk_nhds (continuousAt_snd.mul d))
    exact ContinuousAt.comp (w.good.continuousAt_flowMap (p := f a) (hit ha.1 ha.2).lives) cf
  · intro n hn
    exact (causal h (km hn).1).reparam (φ := (· * w.top n 0)) (fun _ => interval hn)
      (continuousOn_id.mul continuousOn_const)
      (fun _ _ _ _ e => mul_le_mul_of_nonneg_right e (pos hn).le)
  · intro n hn
    change w.run _ (0 * _) = _
    rw [zero_mul]
    have hz := h.zero (km hn).1
    exact (bot_info hc hs hz.mem hz.time).2.symm
  · exact fun _ => endpt _
  · intro n t hn ht
    rw [time hn ht, mul_eq_zero, or_iff_left (pos hn).ne']
  · intro n t hn ht
    constructor
    · intro he
      have le := h.last_of_top (hit hn ht) he (h.start (km hn).1)
      exact mul_right_cancel₀ (pos hn).ne' (by rw [one_mul]; exact (interval hn ht).2.antisymm le)
    · rintro rfl
      rw [endpt]
      exact (km hn).2

public theorem provider [WebAPI] [Lor.PathTheory] : AddressAPI where
  toWebAPI := inferInstance
  regular hk := regular hk
  valid hk := valid hk
  path := by
    intro k hk b r G j c hc hs hv ht
    exact lines hc hs (valid hk hc hs hv ht)
  addr_tends := by
    intro ι l b G hw k hc b' G' hg hh hv hχ n hn he
    refine WebAPI.tends (W := fun i => (b' i).web (G' i)) hw hg hh hn ?_
    have hr := ((tendsCAt_const hv).prodMk (he.prodMk tendsCAt_id)).post cd_ap.contDiffAt
    exact hr.andThen (hχ _ (crown_info hc hn).1)

end Address
end Pulse.Old
end

public section
namespace Assembly.Main
attribute [scoped instance] BlackHoleFormation.Pulse.Old.Address.provider
end Assembly.Main

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation

module
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Law.ChamberKinematics
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsOps
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TendsCOn
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances.FastInstances

/-!
# Uniform geometry from the window hypothesis

Transfer kinematics to windows of a fixed size, where we can estimate
by compactness and convergence of the response fields. Put together
the early and late windows.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Law.Chamber

set_option autoImplicit false

noncomputable section

open SmoothBranching SmoothBranching.Extensions
open scoped SmoothBranching.RealArith

open _root_.Filter _root_.Set SmoothBranching.World SmoothBranching.Graph
open scoped _root_.Matrix Matrix.Norms.Elementwise Topology _root_.ContDiff
open SmoothBranching.ADS.Star (Core)
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

/-!
## Time shifts and conformal scaling preserve the response and fee
-/

section

namespace Stage

lemma minVel_scale (g : Mat 4 4) {w : ℝ} (hw : 0 < w) (t p : V 4) :
    minVel (w • g) t p = minVel g t p := by
  unfold minVel
  dsimp only
  rw [inv_smul_mat g hw.ne', minSpeed_smul g hw, Matrix.smul_mulVec, dotProduct_smul,
    smul_eq_mul, mul_inv_rev, inv_inv, mul_smul, smul_inv_smul₀ hw.ne']

lemma velocityAt_scale (g : Mat 4 4) {w : ℝ} (hw : 0 < w) (x r j) :
    velocityAt (w • g) x r j = velocityAt g x r j :=
  minVel_scale g hw ..

structure Shift (s r : Stage) (t w : ℝ) : Prop where
  pos : 0 < w
  metric (p) : r.g p = w • s.g (p + tx t 0)
  radius (q) : s.h.r (q + (t, 0)) = r.h.r q

namespace Shift
variable {s r : Stage} {t w : ℝ}

lemma sp (p : V 4) (t : ℝ) : SmoothBranching.sp (p + tx t 0) = SmoothBranching.sp p := by
  rw [sp_add, sp_tx, add_zero]

lemma base (p : V 4) (t : ℝ) :
    RadGraph.base (p + tx t 0) = RadGraph.base p + (t, 0) := by
  rw [RadGraph.base, sp, RadGraph.base, Prod.mk_add_mk, add_zero]
  rfl

variable (h : s.Shift r t w)
include h

lemma graph_speed (j : Jet) :
    Graph.speed s.g (j + ((t, 0), 0, 0)) = Graph.speed r.g j := by
  simp only [Graph.speed, Prod.fst_add, Prod.snd_add, add_zero, place_shift, h.metric,
    speedAt_smul _ h.pos]

lemma graph_velocity (j : Jet) :
    Graph.velocity s.g (j + ((t, 0), 0, 0)) = Graph.velocity r.g j := by
  simp only [Graph.velocity, Prod.fst_add, Prod.snd_add, add_zero, place_shift, h.metric,
    velocityAt_scale _ h.pos]

lemma jet_shift (p) : s.jet (p + tx t 0) = r.jet p + ((t, 0), 0, 0) := by
  rw [jet, base, sp, ← fderiv_comp_add_right, funext h.radius]
  simp only [jet, Prod.mk_add_mk, add_zero]

lemma same_response (p) : s.response (p + tx t 0) = r.response p := by
  unfold response alpha vel Graph.alpha
  rw [h.jet_shift, h.graph_velocity, ← fderiv_comp_add_right, funext h.graph_speed]

lemma same_covector (p) : s.covector (p + tx t 0) = r.covector p := by
  unfold covector dirAt speed
  rw [sp, h.jet_shift, h.graph_speed]
  simp only [Prod.snd_add, add_zero]

lemma lapse_shift (p) : r.lapse p = w⁻¹ * s.lapse (p + tx t 0) := by
  unfold lapse
  rw [h.metric, inv_smul_mat _ h.pos.ne', Matrix.smul_mulVec, h.same_covector]
  rfl

lemma same_fee (p u) : s.fee (p + tx t 0) u = r.fee p u := by
  rw [fee, fee, h.lapse_shift, h.metric, smul_bil]
  rw [mul_div_assoc, mul_mul_mul_comm, inv_mul_cancel₀ h.pos.ne', one_mul]

lemma same_margin (p) : s.margin (p + tx t 0) = r.margin p := by
  rw [margin, base, h.radius, margin]

end Shift
end Stage

/-! ## Transfer a common bound on all windows back to E -/

def window (ρ : ℝ) (c : Core) (n : ℕ) : Stage :=
  ⟨gWin ρ c n, ⟨rWin c n⟩⟩

def slab (c : Core) : Set (V 4) := chamber (Icc (-c.T) 0)

lemma slab_sub (c : Core) : slab c ⊆ eCoords :=
  fun _ hp => ⟨hp.1.2, hp.2⟩

lemma shift_window (ρ : ℝ) (c : Core) (n : ℕ) :
    (actual c).Shift (window ρ c n) (seam c n) ((unit ρ c n ^ 2)⁻¹) where
  pos := inv_pos.mpr (pow_pos (Real.exp_pos _) _)
  metric p := by rw [add_comm p]; rfl
  radius q := by
    rcases q with ⟨t, x⟩
    rw [Prod.mk_add_mk, add_zero, add_comm t]; rfl

variable {ρ : ℝ} {c : Core}

lemma exists_slab (hT : 0 < c.T) (t : ℝ) (ht : t ≤ 0) :
    ∃ n, t - seam c n ∈ Icc (-c.T) 0 := by
  refine ⟨⌊-t / c.T⌋₊, ?_⟩
  have hl := Nat.floor_le (div_nonneg (neg_nonneg.mpr ht) hT.le)
  have hr := Nat.lt_floor_add_one (-t / c.T)
  unfold seam
  exact ⟨by rarith [(div_lt_iff₀ hT).mp hr], by rarith [(le_div_iff₀ hT).mp hl]⟩

lemma write_shift {p : V 4} {n : ℕ} (hp : p ∈ eCoords)
    (hn : p 0 - seam c n ∈ Icc (-c.T) 0) :
    ∃ p' ∈ slab c, p = p' + tx (seam c n) 0 := by
  refine ⟨p - tx (seam c n) 0, ⟨hn, ?_⟩, (sub_add_cancel ..).symm⟩
  rw [sp_sub, sp_tx, sub_zero]
  exact hp.2

lemma control_of_windows {K : ℝ} (hT : 0 < c.T)
    (b : ∀ n, (window ρ c n).Control (slab c) K) :
    (actual c).Control eCoords K where
  one := (b 0).one
  amp hp := by
    obtain ⟨n, hn⟩ := exists_slab hT _ hp.1
    obtain ⟨p, hp', rfl⟩ := write_shift hp hn
    rw [(shift_window ρ c n).same_response]
    exact (b n).amp hp'
  room hp := by
    obtain ⟨n, hn⟩ := exists_slab hT _ hp.1
    obtain ⟨p, hp', rfl⟩ := write_shift hp hn
    rw [(shift_window ρ c n).same_margin]
    exact (b n).room hp'
  fee_unit hp hu := by
    obtain ⟨n, hn⟩ := exists_slab hT _ hp.1
    obtain ⟨p, hp', rfl⟩ := write_shift hp hn
    rw [(shift_window ρ c n).same_fee]
    exact (b n).fee_unit hp' hu
  lip hp hq he := by
    obtain ⟨n, hn⟩ := exists_slab hT _ hp.1
    obtain ⟨p, hp', rfl⟩ := write_shift hp hn
    obtain ⟨q, hq', rfl⟩ := write_shift hq (he ▸ hn)
    rw [(shift_window ρ c n).same_response, (shift_window ρ c n).same_response,
      dist_add_right]
    exact (b n).lip hp' hq' (add_right_cancel he)

end

/-!
## Pointwise convergence of response and fee
-/

section

namespace Stage

/-- Window family `s` tending at `p` to regular, spacious limit `r`. -/
structure TendsAt (l : Filter ℕ) (s : ℕ → Stage) (r : Stage) (p : V 4) : Prop where
  mem : p ∈ eCoords
  metric : TendsCAt 2 l (fun n => (s n).g) r.g p
  sliced : Sliced (r.g p)
  radius : TendsCAt 2 l (fun n => (s n).h.r) r.h.r (RadGraph.base p)
  room : 0 < r.margin p

namespace TendsAt

variable {l : Filter ℕ} {s : ℕ → Stage} {r : Stage} {p : V 4} (t : TendsAt l s r p)
include t

lemma base : TendsCAt 1 l (fun _ => RadGraph.base) RadGraph.base p :=
  (RadGraph.cd_base (sp_ne t.mem)).tendsCAt

lemma tendsto_margin : Tendsto (fun q => (s q.1).margin q.2) (l ×ˢ 𝓝 p) (𝓝 (r.margin p)) :=
  ((t.base.andThen (t.radius.of_le (by decide))).sub tendsCAt_fixed).tendsto

lemma jet_one : TendsCAt 1 l (fun n => (s n).jet) r.jet p := by
  have h : ContDiffAt ℝ 1 (fun p : V 4 => rad (sp p)) p :=
    (contDiffAt_rad (sp_ne t.mem)).comp _ contDiff_sp.contDiffAt
  exact t.base.prodMk (h.tendsCAt.prodMk (t.base.andThen (t.radius.fderiv_right le_rfl)))

omit t in
lemma place_jet : place (r.jet p).1 (r.jet p).2.1 = p :=
  place_base _

omit t in
lemma dir_ne : (r.jet p).1.2 ≠ 0 :=
  rad_pos_iff.mp (zero_lt_one.trans_eq (rad_angle _).symm)

lemma sliced_at : Sliced (r.g (place (r.jet p).1 (r.jet p).2.1)) := by
  rw [place_jet]; exact t.sliced

lemma rad_pos : 0 < (r.jet p).2.1 := rad_sp_pos t.mem

def feed (u : Stage) (j : Jet) := (u.g (place j.1 j.2.1), j.1.2, j.2)

lemma feed_two : TendsCAt 2 l (fun n => feed (s n)) (feed r) (r.jet p) := by
  have hp : ContDiffAt ℝ 2 (fun j => place j.1 j.2.1) (r.jet p) :=
    (place_cd dir_ne _).comp (f := fun j => (j.1, j.2.1)) (r.jet p)
      (contDiffAt_fst.prodMk contDiffAt_snd.fst)
  have hg : TendsCAt 2 l (fun n => (s n).g) r.g (place (r.jet p).1 (r.jet p).2.1) := by
    rw [place_jet]; exact t.metric
  exact (hp.tendsCAt.andThen hg).prodMk (tendsCAt_fst.snd.prodMk tendsCAt_snd)

variable [SpeedAPI]

lemma speed_two :
    TendsCAt 2 l (fun n => Graph.speed (s n).g) (Graph.speed r.g) (r.jet p) :=
  t.feed_two.post (speedAt_cd (by decide) t.sliced_at dir_ne t.rad_pos _)

lemma response_one : TendsCAt 1 l (fun n => (s n).response) r.response p := by
  have hv : TendsCAt 2 l (fun n => Graph.velocity (s n).g) (Graph.velocity r.g) (r.jet p) :=
    t.feed_two.post (velocityAt_cd (by decide) t.sliced_at dir_ne t.rad_pos _)
  have ha : TendsCAt 1 l (fun n => Graph.alpha (s n).g) (Graph.alpha r.g) (r.jet p) :=
    ((t.speed_two.fderiv_right le_rfl).clm_apply tendsCAt_fixed).neg
  exact t.jet_one.andThen (ha.prodMk (hv.of_le (by decide)))

lemma covector_one : TendsCAt 1 l (fun n => (s n).covector) r.covector p := by
  have hs : TendsCAt 1 l (fun n => (s n).speed) r.speed p :=
    t.jet_one.andThen (t.speed_two.of_le (by decide))
  have hn := (t.jet_one.fst.snd.prodMk t.jet_one.snd).post (normal_cd dir_ne t.rad_pos _)
  exact hn.neg.sub (hs.smul tendsCAt_fixed)

lemma tendsto_lapse :
    Tendsto (fun q => (s q.1).lapse q.2) (l ×ˢ 𝓝 p) (𝓝 (r.lapse p)) :=
  tendsto_pi_nhds.mp
    ((t.metric.tendsto.matrix_inv t.sliced.det_ne).matrix_mulVec t.covector_one.tendsto) 0

lemma fee_tendsto {ι : Type} {l' : Filter ι} {n : ι → ℕ} {q u : ι → V 4} {v : V 4}
    (hn : Tendsto n l' l) (hq : Tendsto q l' (𝓝 p)) (hu : Tendsto u l' (𝓝 v)) :
    Tendsto (fun i => (s (n i)).fee (q i) (u i)) l' (𝓝 (r.fee p v)) :=
  ((t.tendsto_lapse.comp (hn.prodMk hq)).div_const _).mul
    ((t.metric.tendsto.comp (hn.prodMk hq)).bil hu hu)

end TendsAt
end Stage
end

/-!
## Compact-uniform control from window convergence

We prove eventual control in a product filter: the conclusion holds for
all sufficiently large choices of the bounding constant, uniformly near
the limit stage.
-/

section

namespace Stage

variable {l : Filter ℕ} {s : ℕ → Stage} {r : Stage} {U : Set (V 4)}
variable (hU : IsCompact U) (h : ∀ p ∈ U, TendsAt l s r p)

lemma compact_screen : IsCompact screen := by
  have hc : IsCompact {u : V 4 | ‖u‖ = 1} := by
    simpa only [Metric.sphere, dist_zero_right] using isCompact_sphere (0 : V 4) 1
  exact hc.inter_right (isClosed_eq (continuous_apply 0) continuous_const)

lemma dominates {ι : Type} {l : Filter ι} {K f : ι → ℝ} {x : ℝ}
    (hK : Tendsto K l atTop) (hf : Tendsto f l (𝓝 x)) :
    ∀ᶠ i in l, f i ≤ K i :=
  ((hK.atTop_add hf.neg).eventually_ge_atTop 0).mono fun _ => sub_nonneg.mp

include hU h

lemma room :
    ∀ᶠ z in l ×ˢ atTop, ∀ p ∈ U, 1 ≤ z.2 * (s z.1).margin p := by
  apply hU.eventually_all
  intro p hp
  exact (tendsto_fst.snd.atTop_mul_pos (h p hp).room
    ((h p hp).tendsto_margin.comp (tendsto_fst.fst.prodMk tendsto_snd))).eventually_ge_atTop _

variable [SpeedAPI]

lemma amp :
    ∀ᶠ z in l ×ˢ atTop, ∀ p ∈ U, ‖(s z.1).response p‖ ≤ z.2 := by
  apply hU.eventually_all
  intro p hp
  have tend : Tendsto (fun z => (z.1.1, z.2)) ((l ×ˢ (atTop : Filter ℝ)) ×ˢ 𝓝 p) (l ×ˢ 𝓝 p) :=
    tendsto_fst.fst.prodMk tendsto_snd
  have hd := ((h p hp).response_one.tendsto.comp tend).norm
  exact dominates tendsto_fst.snd hd

lemma lip :
    ∀ᶠ z in l ×ˢ atTop, ∀ p ∈ U, ∀ q ∈ U,
      dist ((s z.1).response p) ((s z.1).response q) ≤ z.2 * dist p q := by
  have ht : TendsCOn 1 l (fun n => (s n).response) r.response U :=
    fun p hp => (h p hp).response_one
  have hl : LocallyLipschitzOn U r.response := by
    intro p hp
    obtain ⟨C, S, hs, hC⟩ := (ht p hp).contDiffAt.exists_lipschitzOnWith
    exact ⟨C, S, mem_nhdsWithin_of_mem_nhds hs, hC⟩
  obtain ⟨C, hc⟩ := hl.exists_lipschitzOnWith_of_compact hU
  filter_upwards [tendsto_fst.eventually (ht.eventually_dist_le hU le_rfl zero_lt_one),
    tendsto_snd.eventually_ge_atTop ((C : ℝ) + 1)] with z h₁ h₂ p hp q hq
  rarith [h₁ p hp q hq, hc.dist_le_mul p hp q hq, h₂ * dist_nonneg (x := p) (y := q)]

lemma elliptic :
    ∀ᶠ z in l ×ˢ atTop, ∀ x ∈ U ×ˢ screen,
      1 ≤ z.2 * (s z.1).fee x.1 x.2 ∧ (s z.1).fee x.1 x.2 ≤ z.2 := by
  apply (hU.prod compact_screen).eventually_all
  intro x hx
  have hp := h x.1 hx.1
  have hn : x.2 ≠ 0 := norm_ne_zero_iff.mp (hx.2.1.trans_ne one_ne_zero)
  have hpos := r.fee_pos hp.mem hp.sliced hx.2.2 hn
  let k := (l ×ˢ (atTop : Filter ℝ)) ×ˢ 𝓝 x
  have hf : Tendsto (fun z => (s z.1.1).fee z.2.1 z.2.2) k (𝓝 (r.fee x.1 x.2)) :=
    hp.fee_tendsto tendsto_fst.fst tendsto_snd.fst_nhds tendsto_snd.snd_nhds
  exact ((tendsto_fst.snd.atTop_mul_pos hpos hf).eventually_ge_atTop _).and
    (dominates tendsto_fst.snd hf)

lemma eventually_control : ∀ᶠ z in l ×ˢ atTop, (s z.1).Control U z.2 := by
  filter_upwards [tendsto_snd.eventually_ge_atTop (1 : ℝ), amp hU h, lip hU h, room hU h,
    elliptic hU h] with z h₁ ha hl hr he
  exact ⟨h₁, fun hp => ha _ hp, fun hp hq _ => hl _ hp _ hq, fun hp => hr _ hp,
    fun hp hu => he (_, _) ⟨hp, hu⟩⟩

end Stage
end

/-!
## To all windows
-/

section

variable {ρ : ℝ} {c : Core} (m : Market ρ c)

lemma compact_slab (c : Core) : IsCompact (slab c) :=
  ((txCLE 3).symm.toHomeomorph.isCompact_preimage (s := Icc (-c.T) 0 ×ˢ annulus)).mpr
    (isCompact_Icc.prod isCompact_annulus)

include m

lemma tend_single (n : ℕ) (p : V 4) (hp : p ∈ slab c) :
    Stage.TendsAt atTop (fun _ => window ρ c n) (window ρ c n) p := by
  have ht : seam c n + p 0 ≤ 0 :=
    add_nonpos (neg_nonpos.mpr (mul_nonneg (Nat.cast_nonneg _) m.pos.le)) hp.1.2
  have hg := m.reg (tx (seam c n) 0 + p) ht
  have hr := m.horizon.reg.cd ht (rad_angle (sp p))
  have hg' : ContDiffAt ℝ 2 (window ρ c n).g p :=
    (contDiffAt_const (c := (unit ρ c n ^ 2)⁻¹)).smul
      (hg.1.comp _ (contDiffAt_const.add contDiffAt_id))
  have hr' : ContDiffAt ℝ 2 (window ρ c n).h.r (RadGraph.base p) :=
    (hr.of_le (show (2 : ℕ∞ω) ≤ 3 by decide)).comp
      (f := fun q => (seam c n + q.1, q.2)) (RadGraph.base p)
      ((contDiffAt_const.add contDiffAt_fst).prodMk contDiffAt_snd)
  exact
    { mem := slab_sub c hp
      metric := hg'.tendsCAt
      sliced := hg.2.self_of_nhds.smul (shift_window ρ c n).pos
      radius := hr'.tendsCAt
      room := sub_pos.mpr (m.horizon.lower ht (rad_angle _)) }

lemma tend_end : ∃ s, ∀ p ∈ slab c, Stage.TendsAt atTop (window ρ c) s p := by
  obtain ⟨g, r, h⟩ := m.view
  refine ⟨⟨g, ⟨r⟩⟩, fun p hp => ?_⟩
  have ha : rad (RadGraph.base p).2 = 1 := rad_angle _
  exact ⟨slab_sub c hp, h.metric p hp.2, h.sliced p hp.2, h.radius _ ha,
    sub_pos.mpr (h.room _ ha).1⟩

omit m in
lemma assemble_windows {P : ℕ → ℝ → Prop}
    (h : ∀ n, ∀ᶠ K in atTop, P n K)
    (t : ∀ᶠ z in atTop ×ˢ atTop, P z.1 z.2) :
    ∀ᶠ K in atTop, ∀ n, P n K := by
  obtain ⟨_, ha, _, hb, he⟩ := eventually_prod_iff.mp t
  obtain ⟨N, hN⟩ := eventually_atTop.mp ha
  have hc := (eventually_all_finite (finite_Iio N)).mpr (fun n _ => h n)
  filter_upwards [hb, hc] with K hK hk n
  rcases lt_or_ge n N with hn | hn
  · exact hk n hn
  · exact he (hN _ hn) hK

public lemma uniform [SpeedAPI] : ∃ K, (actual c).Control eCoords K := by
  obtain ⟨s, hs⟩ := tend_end m
  have hu : ∀ᶠ K in atTop, ∀ n, (window ρ c n).Control (slab c) K := by
    apply assemble_windows _ (Stage.eventually_control (compact_slab c) hs)
    intro n
    obtain ⟨_, h⟩ := (Stage.eventually_control (compact_slab c) (tend_single m n)).curry.exists
    exact h
  obtain ⟨K, hK⟩ := hu.exists
  exact ⟨K, control_of_windows m.pos hK⟩

end

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Law.Chamber

module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Ferry.BridgeHarbor
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorSpace

/-!
# Early slab: geometry of sides and boundaries
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Ferry

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open SmoothBranching
open Set Filter
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise

/-!
## Inlet clock

On compact sets in the incoming lane we need strict clocks; x
improves the v clock on the kernel, so we can use a small multiple.
-/

section
open Kerr

variable {b : Ferry} {z : V 4}

variable {g : Lor (flat 4)} {v : V 4}

lemma Incoming.nonneg (h : Incoming g z) (hg : (g.cone z).Good)
    (hv : g.causal z v) : 0 ≤ v 0 := by
  obtain ⟨hi, L, hL, he⟩ := h
  have hh : -(L * v 0) ≤ 0 := (he v).ge.trans (hg.bil_causal hi hv)
  exact nonneg_of_mul_nonneg_right (neg_nonpos.mp hh) hL

lemma Incoming.weak (h : Incoming g z) (hg : (g.cone z).Good) :
    WeakAt g (fun z => z 0) z :=
  weak_flat cd_time (fun _ hv => by rw [deriv_time]; exact h.nonneg hg hv)
    (w := fun _ => 1) (by rw [deriv_time]; exact one_ne_zero)

lemma Incoming.deep (h : Incoming g z) (hg : (g.cone z).Good) (hx : x z < 2)
    (hv : g.causal z v) (hn : v ≠ 0) (he : v 0 = 0) : 0 < fderiv ℝ x z v := by
  obtain ⟨hi, L, -, hb⟩ := h
  have hh : bil (g.mat z) (inward z) v = 0 := by rw [hb, he, mul_zero, neg_zero]
  obtain ⟨c, hc, hv'⟩ := hg.eq_smul_pos hi (inward_ne hx) hv hn hh
  rwa [hv', map_smul, dx_inward hx, smul_eq_mul, mul_one]

lemma sharpen {K : Set (V 4)} (hk : IsCompact K)
    (hx : ∀ z ∈ K, x z < 2) (hg : ∀ z ∈ K, (g.cone z).Good)
    (hc : ∀ z ∈ K, ContinuousAt g.cone z)
    (hi : ∀ z ∈ K, Incoming g z) : ∃ f, g.TemporalOn f K := by
  have ev : ∀ᶠ ε in 𝓝 (0:ℝ), ∀ z ∈ K, ∀ v, g.causal z v → ‖v‖ = 1 →
      0 < fderiv ℝ x z v ∨ 0 < v 0 + ε * fderiv ℝ x z v := by
    refine eventually_forall_compact hk (fun z hz => ?_)
    rw [← nhds_prod_eq]
    refine Cone.eventually_forall_causal_unit ((hc z hz).tendsto.comp
      continuous_snd.continuousAt) (fun v hv hn => ?_)
    rw [← nhds_prod_eq]
    have hd : ContinuousAt (fun p : (ℝ × V 4) × V 4 =>
        fderiv ℝ x p.1.2 p.2) ((0, z), v) :=
      (((contDiffAt_x (hx z hz)).continuousAt_fderiv one_ne_zero).comp
        continuous_fst.snd.continuousAt).clm_apply continuous_snd.continuousAt
    rcases ((hi z hz).nonneg (hg z hz) hv).eq_or_lt with he|hp
    · exact (hd.eventually (lt_mem_nhds ((hi z hz).deep (hg z hz) (hx z hz)
        hv (ne_zero_of_norm_one hn) he.symm))).mono (fun _ h => .inl h)
    · have he' : ContinuousAt (fun p : (ℝ × V 4) × V 4 =>
          p.2 0 + p.1.1 * fderiv ℝ x p.1.2 p.2) ((0, z), v) :=
        (cont_time.comp continuous_snd).continuousAt.add
          (continuous_fst.fst.continuousAt.mul hd)
      exact (he'.eventually (lt_mem_nhds (show (0:ℝ) < _ by
        simpa only [zero_mul, add_zero]))).mono (fun _ h => .inr h)
  have hp : ∀ᶠ ε in 𝓝[>] (0:ℝ), 0 < ε := self_mem_nhdsWithin
  obtain ⟨ε, hε, he⟩ := (hp.and (ev.filter_mono nhdsWithin_le_nhds)).exists
  refine ⟨(fun z => z 0 + ε * x z), fun z hz => temporal_flat.mpr
    ⟨cd_time.add (contDiffAt_const.mul (contDiffAt_x (hx z hz))), fun v hv hn => ?_⟩⟩
  obtain ⟨c, hc, hv'⟩ := exists_pos_smul_unit hn
  have hh := Cone.causal.smul hv hc.le
  rw [← mul_pos_iff_of_pos_left hc, ← smul_eq_mul, ← map_smul]
  have hd := differentiableAt_x (hx z hz)
  rw [fderiv_fun_add (cd_time.differentiableAt one_ne_zero) (hd.const_mul ε),
    fderiv_const_mul hd, add_apply, deriv_time]
  exact (he z hz _ hh hv').elim
    (fun h => add_pos_of_nonneg_of_pos ((hi z hz).nonneg (hg z hz) hh) (mul_pos hε h))
    id

namespace Foot.Harbor

variable {X : Glue.Tab} {r : Foot b X} {d : ℝ} {p : X.N} (h : r.Harbor d)
include h

lemma regularP : b.hP.Regular 1 r.pp.source :=
  ((h.isoP.of_le (by decide)).maps (mapsTo_univ ..)).regular h.reg reg_flat

lemma goodP (hz : z ∈ b.earlyP) : (b.hP.cone z).Good :=
  h.regularP.good _ (h.srcP' hz)

lemma sharpenP {s : Set (V 4)} (hc : IsCompact s) (hs : s ⊆ b.laneP d) :
    ∃ f, b.hP.TemporalOn f s := by
  have ht := (Lor.goodOn_flat.mp h.regularP.toGoodOn).2
  exact sharpen hc (fun _ hz => (x_earlyP (hs hz).1).2.trans six_two)
    (fun _ hz => h.goodP (hs hz).1)
    (fun _ hz => ht.continuousAt (r.pp.open_source.mem_nhds (h.srcP' (hs hz).1)))
    (fun _ hz => h.inlet (hs hz))

lemma vP (hp : p ∈ r.pp '' b.laneP d) : WeakAt X.h r.v p := by
  obtain ⟨z, hz, rfl⟩ := hp
  exact sendWeak h.isoP (h.srcP' hz.1) ((h.inlet hz).weak (h.goodP hz.1))

end Foot.Harbor

end

/-!
## Footprint topology

Bottom, top and the horizon are each carried entirely by a single
chart. We use both charts near intersections to characterize the early
region via the defining functions of the sides present.
-/

section
open Kerr

variable {b : Ferry} {z : V 4}
namespace Foot.Harbor

variable {X : Glue.Tab} {r : Foot b X} {d : ℝ} {p : X.N} (h : r.Harbor d)
include h

lemma srcB : b.bottom ⊆ r.pp.source := h.bottom_sub.trans h.srcP'
lemma srcT : b.top ⊆ r.ff.source := h.top_sub.trans h.srcF'
lemma srcCH : b.ch ⊆ r.pp.source := fun _ hz => h.srcP' hz.1

lemma subB : r.B ⊆ r.S := (image_mono h.bottom_sub).trans subset_union_left
lemma subT : r.T ⊆ r.S := (image_mono h.top_sub).trans subset_union_right

lemma compactB : IsCompact r.B :=
  h.compact_bottom.image_of_continuousOn (r.pp.continuousOn.mono h.srcB)

lemma compactT : IsCompact r.T :=
  h.compact_top.image_of_continuousOn (r.ff.continuousOn.mono h.srcT)

lemma compactCH : IsCompact r.CH :=
  h.compact_ch.image_of_continuousOn (r.pp.continuousOn.mono h.srcCH)

lemma BD : Disjoint r.B r.D := by
  apply disjoint_left.mpr
  rintro _ ⟨z, hz, rfl⟩ hd
  obtain ⟨hs, hy⟩ := (h.dP (h.srcB hz)).mp hd
  exact (h.earlier hs).not_ge (hz.1.le.trans (h.start.le.trans hy.1))

lemma MD : Disjoint r.M r.D := by
  apply disjoint_right.mpr
  rintro _ ⟨z, hz, rfl⟩
  exact h.not_mF (h.srcD hz)

lemma omegaCH (hp : p ∈ r.CH) : 0 < X.Ω p := by
  obtain ⟨z, hz, rfl⟩ := hp
  rw [h.omegaP (h.srcCH hz)]
  exact div_pos (h.ch_strip hz).1 h.length

lemma interD : r.S ∩ r.D = r.T := by
  apply Subset.antisymm
  · rintro _ ⟨hs, z, hz, rfl⟩
    exact ⟨z, h.earlyF_deck ▸ show z ∈ b.earlyF ∩ deck from
      ⟨(h.sF (h.srcD hz)).mp hs, hz⟩, rfl⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact ⟨ff_mem (h.top_sub hz), z, hz.1, rfl⟩

lemma ch_interD : r.CH ∩ r.D = r.ff '' b.topCH := by
  apply Subset.antisymm
  · rintro _ ⟨⟨z, hz, rfl⟩, hd⟩
    obtain ⟨hs, hy⟩ := (h.dP (h.srcCH hz)).mp hd
    rw [h.pp_change hz.1 hs]
    exact mem_image_of_mem _ ((h.ch_top hy).mpr
      ⟨h.f_strip hs, (h.toP_toF hs).symm ▸ hz⟩)
  · rintro _ ⟨z, hz, rfl⟩
    obtain ⟨hs, hy⟩ := (h.ch_top hz.1).mp hz
    exact ⟨⟨_, hy, by rw [h.pp_change hy.1 (h.p_strip hs), h.toF_toP hs]⟩, z, hz.1, rfl⟩

lemma scri : {p ∈ r.K \ r.M | X.Ω p = 0} = r.ff '' face := by
  apply Subset.antisymm
  · rintro _ ⟨⟨hs|hd, hm⟩, he⟩
    · rcases h.split hs with ⟨z, hz, rfl⟩|⟨z, hz, rfl⟩
      · rw [h.omegaP (h.srcP' hz), div_eq_zero_iff, or_iff_left h.length.ne'] at he
        exact (hm ((h.mP_iff hz).mpr he)).elim
      · exact ⟨z, hz.2, rfl⟩
    · obtain ⟨z, hz, rfl⟩ := hd
      rw [h.omegaF (h.srcD hz), div_eq_zero_iff, or_iff_left h.length.ne'] at he
      exact ⟨z, he, rfl⟩
  · rintro _ ⟨z, hz, rfl⟩
    change x z = 0 at hz
    have hy := h.srcF (face_all hz)
    exact ⟨⟨ff_mem_K (face_all hz), h.not_mF hy⟩, by rw [h.omegaF hy, hz, zero_div]⟩

lemma near_deck (hp : p ∈ r.T) :
    ∀ᶠ q in 𝓝 p, q ∈ r.D ↔ 0 ≤ X.Ω q ∧ 0 ≤ r.t q := by
  obtain ⟨z, hz, rfl⟩ := hp
  rw [← r.ff.map_nhds_eq (h.srcT hz), eventually_map]
  filter_upwards [r.ff.open_source.mem_nhds (h.srcT hz),
    continuous_x.continuousAt.eventually (gt_mem_nhds (h.top_lt hz))] with y hy hx
  rw [h.dF hy, h.omegaF hy, le_div_iff₀ h.length, zero_mul, t, r.ff.left_inv hy]
  exact ⟨fun hd => ⟨hd.2.1, hd.1⟩, fun hd => ⟨hd.2, hd.1, hx.le⟩⟩

omit h in
private lemma dormant {f g : V 4 → ℝ} (hf : ContinuousAt f z) (hg : ContinuousAt g z)
    (hle : f z ≤ g z) :
    ∀ᶠ y in 𝓝 z, (f z = g z → f y ≤ g y) → f y ≤ g y := by
  rcases hle.eq_or_lt with he|hl
  · exact Eventually.of_forall fun _ h => h he
  · exact (hf.eventually_lt hg hl).mono fun _ hy _ => hy.le

private lemma near_below (hz : z ∈ b.earlyP) :
    ∀ᶠ y in 𝓝 z, y ∈ r.pp.source → x y ∈ Ico 0 0.6 →
      (r.pp z ∈ r.T → r.t (r.pp y) ≤ 0) → b.below y := by
  rcases (x_earlyP hz).1.eq_or_lt with he|hp
  · filter_upwards [eventually_nhdsWithin_iff.mp
      (h.retarded_lim he.symm (eventually_le_atBot 0))] with y hy _ hx _
    exact hx.1.eq_or_lt.elim (fun he => .inl he.symm) (fun hp => .inr (hy ⟨hp, hx.2⟩))
  have hs : z ∈ strip := ⟨hp, (x_earlyP hz).2⟩
  have hf := h.f_early hz hs
  have hc := (h.toF_cd hs).continuousAt
  have ht : ContinuousAt (fun y => b.toF y 0) z := cont_time.continuousAt.comp hc
  filter_upwards [open_strip.mem_nhds hs, hc (r.ff.open_source.mem_nhds (h.srcF' hf)),
    dormant ht continuousAt_const hf.1] with y hs' hf' hd hy _ hcond
  refine .inr (hd fun he => ?_)
  rw [h.pp_change hz hs, (h.overlap hy hf').mpr ⟨hs', rfl⟩, t,
    r.ff.left_inv hf'] at hcond
  exact hcond (mem_image_of_mem _ ((h.top_iff hf).mpr he))

private lemma sides_suff (hp : p ∈ r.S) :
    ∀ᶠ q in 𝓝 p, 0 ≤ X.Ω q → (p ∈ r.B → b.v0 ≤ r.v q) →
      (p ∈ r.T → r.t q ≤ 0) → (p ∈ r.CH → 0 ≤ r.lag q) → q ∈ r.S := by
  rcases h.split hp with ⟨z, hz, rfl⟩ | ⟨z, ⟨hz, he⟩, rfl⟩
  · have hu := h.srcP' hz
    rw [← r.pp.map_nhds_eq hu, eventually_map]
    have hl := h.lag hz.1 (hz.2.1.2.trans six_two)
    filter_upwards [r.pp.open_source.mem_nhds hu, continuous_x.continuousAt.eventually
        (gt_mem_nhds hz.2.1.2), dormant continuousAt_const cont_time.continuousAt hz.1,
      dormant continuousAt_const hl hz.2.2.1, h.near_below hz]
      with y hy hx hv hl' ht ho vb vt vl
    rw [h.omegaP hy, le_div_iff₀ h.length, zero_mul] at ho
    rw [v, r.pp.left_inv hy] at vb
    rw [lag, r.pp.left_inv hy] at vl
    exact pp_mem
      ⟨hv (fun e => vb ⟨z, (bottom_iff hz).mpr e.symm, rfl⟩), ⟨ho, hx⟩,
        hl' (fun e => vl ⟨z, ⟨hz, e.symm⟩, rfl⟩), ht hy ⟨ho, hx⟩ vt⟩
  · have hu := h.srcF' hz
    rw [← r.ff.map_nhds_eq hu, eventually_map]
    filter_upwards [r.ff.open_source.mem_nhds hu, h.face_near he,
      dormant cont_time.continuousAt continuousAt_const hz.1] with y hy hf ht ho _ vt _
    rw [h.omegaF hy, le_div_iff₀ h.length, zero_mul] at ho
    rw [t, r.ff.left_inv hy] at vt
    exact ff_mem (hf ho (ht (fun e => vt ⟨z, (h.top_iff hz).mpr e, rfl⟩)))

private lemma reqB (hp : p ∈ r.B) :
    ∀ᶠ q in 𝓝 p, q ∈ r.S → b.v0 ≤ r.v q ∧ (q ∈ r.B ↔ r.v q = b.v0) := by
  obtain ⟨z, hz, rfl⟩ := hp
  rw [← r.pp.map_nhds_eq (h.srcB hz), eventually_map]
  filter_upwards [r.pp.open_source.mem_nhds (h.srcB hz)] with y hy hs
  have he := (h.sP hy).mp hs
  rw [v, r.pp.left_inv hy]
  exact ⟨he.1, (r.pp.injOn.mem_image_iff h.srcB hy).trans (bottom_iff he)⟩

private lemma reqT (hp : p ∈ r.T) :
    ∀ᶠ q in 𝓝 p, q ∈ r.S → r.t q ≤ 0 ∧ (q ∈ r.T ↔ r.t q = 0) := by
  obtain ⟨z, hz, rfl⟩ := hp
  rw [← r.ff.map_nhds_eq (h.srcT hz), eventually_map]
  filter_upwards [r.ff.open_source.mem_nhds (h.srcT hz)] with y hy hs
  have he := (h.sF hy).mp hs
  rw [t, r.ff.left_inv hy]
  exact ⟨he.1, (r.ff.injOn.mem_image_iff h.srcT hy).trans (h.top_iff he)⟩

private lemma reqC (hp : p ∈ r.CH) :
    ∀ᶠ q in 𝓝 p, q ∈ r.S → 0 ≤ r.lag q ∧ (q ∈ r.CH ↔ r.lag q = 0) := by
  obtain ⟨z, hz, rfl⟩ := hp
  rw [← r.pp.map_nhds_eq (h.srcCH hz), eventually_map]
  filter_upwards [r.pp.open_source.mem_nhds (h.srcCH hz)] with y hy hs
  have he := (h.sP hy).mp hs
  rw [lag, r.pp.left_inv hy]
  exact ⟨he.2.2.1, (r.pp.injOn.mem_image_iff h.srcCH hy).trans
    ⟨fun hc => hc.2, fun hl => ⟨he, hl⟩⟩⟩

lemma sides (hp : p ∈ r.S) : ∀ᶠ q in 𝓝 p, r.Sides p q := by
  filter_upwards [h.sides_suff hp, eventually_imp_distrib_left.mpr (h.reqB (p := p)),
    eventually_imp_distrib_left.mpr (h.reqT (p := p)),
    eventually_imp_distrib_left.mpr (h.reqC (p := p)),
    eventually_imp_distrib_left.mpr (h.m_near (p := p))] with q hq hb ht hc hm
  refine ⟨⟨?_, fun H => hq H.1 H.2.1 H.2.2.1 H.2.2.2⟩,
    fun hp hs => (hb hp hs).2, fun hp hs => (ht hp hs).2,
    fun hp hs => (hc hp hs).2, hm⟩
  exact fun hs => ⟨h.omegaS hs, fun hp => (hb hp hs).1, fun hp => (ht hp hs).1,
    fun hp => (hc hp hs).1⟩

end Foot.Harbor

end

/-!
## Through null rays

On the Cauchy horizon, the lag function gives a reverse weak causal
clock since the normal corresponds to the future null generator.
-/

open Kerr

variable {b : Ferry} {z : V 4}
namespace Foot.Harbor

variable {X : Glue.Tab} {r : Foot b X} {d : ℝ} {p : X.N} (h : r.Harbor d)
include h

private lemma ray_causal {n s} (hn : rad n = 1) (hs : s ∈ Icc (0:ℝ) 1) :
    b.hP.causal (b.ray n s) (deriv (b.ray n) s) := by
  let u := deriv (b.ray n) s
  have hz : b.ray n s ∈ b.ch := h.ray_bij.mapsTo (x := (n, s)) ⟨hn, hs⟩
  obtain ⟨hp, hnull, -, c, -, hb⟩ := h.ray_normal hn hs
  have hh : bil (b.hP.mat (b.ray n s)) u u ≤ 0 := by rw [hb, hnull, mul_zero]
  have hg := h.goodP hz.1
  refine (hg.causal_or_neg hh).resolve_right (fun hv => ?_)
  exact hp.not_ge (neg_nonneg.mp ((h.inlet (h.ch_lane hz)).nonneg hg hv))

private lemma lag_weak (hz : z ∈ b.ch) : WeakAt b.hP.reverse b.lag z := by
  refine weak_flat ((h.lag_cd hz).of_le (by decide))
    (fun v hv => ?_) (w := inward z) (by rw [h.lag_inward hz]; norm_num)
  obtain ⟨⟨n, s⟩, ⟨hn, hs⟩, he⟩ := h.ray_bij.surjOn hz
  change b.ray n s = z at he
  subst z
  obtain ⟨-, -, -, c, hc, hb⟩ := h.ray_normal hn hs
  have hh : bil (b.hP.mat _) _ (-v) ≤ 0 :=
    (h.goodP hz.1).bil_causal (h.ray_causal hn hs) ((b.hP.reverse_causal _ _).mp hv)
  rw [hb, map_neg, mul_neg, neg_nonpos] at hh
  exact nonneg_of_mul_nonneg_right hh hc

lemma clockCH (hp : p ∈ r.CH) : WeakAt X.h.reverse r.lag p := by
  obtain ⟨z, hz, rfl⟩ := hp
  exact sendWeak h.isoP.reverse (h.srcP' hz.1) (h.lag_weak hz)

lemma clockB (hp : p ∈ r.B) : WeakAt X.h r.v p :=
  h.vP (image_mono h.bottom_lane hp)

variable [Lor.PathTheory]

lemma clockT (hp : p ∈ r.T) : X.h.TemporalAt r.t p := by
  obtain ⟨z, hz, rfl⟩ := hp
  exact sendTemporal h.isoF (h.srcD hz.1) (h.clock hz.1 hz.2.1)

private lemma t_advance (hz : z ∈ b.ch) (ht : b.toF z 0 = 0) :
    b.hP.TemporalAt (fun y => b.toF y 0) z := by
  have hs := h.ch_strip hz
  have hh := (h.top_iff (h.f_early hz.1 hs)).mpr ht
  have hp : r.pp z ∈ r.T := by
    rw [h.pp_change hz.1 hs]
    exact mem_image_of_mem _ hh
  have hu := h.srcP' hz.1
  refine temporal_congr (h.isoP.pull_temporalAt hu (h.clockT hp)) ?_
  filter_upwards [open_strip.mem_nhds hs, r.pp.open_source.mem_nhds hu,
    (h.toF_cd hs).continuousAt (r.ff.open_source.mem_nhds (h.srcD hh.1))]
    with y hy hp hf
  change _ = r.t (r.pp y)
  rw [(h.overlap hp hf).mpr ⟨hy, rfl⟩, t, r.ff.left_inv hf]

lemma shape : b.Shape where
  toChange := h.toChange
  toGuides := h.toGuides
  Rpos := h.length
  earlyF_deck := h.earlyF_deck
  ch_top := h.ch_top
  edge_val := h.edge
  bottom_sub := h.bottom_sub
  bottom_iff := bottom_iff
  bottom_compact := h.compact_bottom
  bottom_val := h.bottom_val
  bottom_inward hz := (h.inlet (h.bottom_lane hz)).1
  minus_sub := h.minus_sub
  minus_smooth := h.smooth
  minus_inward hz := (h.inlet (h.minus_lane hz)).1
  ch_strip := h.ch_strip
  ch_compact := h.compact_ch
  ray_path {n} hn := Lor.CausalOn.of_deriv
    (fun s hs => ((h.ray_cd hs hn).comp s
      ((contDiffAt_const (c := n)).prodMk contDiffAt_id)).differentiableAt (by decide))
    (fun _ hs => h.ray_causal hn hs)
  t_advance hz ht := (temporal_flat.mp (h.t_advance hz ht)).2

end Foot.Harbor

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Ferry

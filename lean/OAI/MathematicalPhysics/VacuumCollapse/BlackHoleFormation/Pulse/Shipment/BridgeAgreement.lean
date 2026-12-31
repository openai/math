module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Shipment.BridgePatch
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Shipment.BridgeCompactEnd
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorSpaceChart
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Scri.Basic
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.SystemCongr
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Scri.Transport

/-!
# Overlap: from old seam through the spliced region
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Shipment

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open SmoothBranching
open scoped VacuumCollapse.Extensions.Matrix
open Set Filter
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise

/-!
## The F geometry and far estimates
-/

section
open Kerr Ferry AP AP.Scri Handoff Physical
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed
sb_fix_matrix

namespace Hook

variable {s : Shipment} {p : Param} {z : V 4} {q : Pt}

variable {h : Lor (flat 4)} {K : ℝ} {g : V 4 → Mat 4 4} {d : Backdrop}
    (hk : s.Hook p h K g d)
include hk

lemma finale : Finale s.R d.cyl.g (s.ff p h) :=
  hk.spliced.finale _ hk.gs.length _ (fun _ => s.ff_late p h)

lemma clock (hz : z ∈ deck) :
    (s.ff p h).TemporalAt (fun y => y 0) z := by
  have hs : ∀ z ∈ d.cyl.dom, Sliced (d.cyl.g z) :=
    fun _ hz => (hk.finale.ambient hz).2.self_of_nhds
  exact temporal_of_cone (hk.finale.agree _ hz).eq_of_nhds
    (Lor.temporalOn_ofSlice hs z hz)

lemma base_port (hz : z ∈ {z | x z = 0} ∪ zone 0.0001 ∪ deck) : Port h z := by
  obtain ⟨U, sub, r, v⟩ := hk.spliced.regular
  have rc := (Lor.goodOn_flat.mp r.toGoodOn).2
  have rs := (Lor.regular_flat.mp r).2.2
  filter_upwards [r.isOpen.mem_nhds (sub hz)] with y hy
  have hn := r.isOpen.mem_nhds hy
  exact ⟨r.good _ hy, rc.continuousAt hn, rs.contDiffAt hn, fun h =>
    ⟨v.smooth _ ⟨hy, h⟩, v.ricci _ ⟨hy, h⟩⟩⟩

lemma late (hz : z ∈ deck ∨ x z = 0) : Port (s.ff p h) z :=
  (hk.base_port (hz.elim Or.inr fun h => .inl (.inl h))).congr (s.ff_late p _ hz.symm)

lemma rich (hz : z ∈ zone 0.0001) (hv : 5.2*s.A < advanced z) :
    Rich (s.ff p h) z K :=
  Rich.congr ⟨hk.base_port (.inl (.inr hz)), fun _ => hk.spliced.bound _ hz hv⟩
    (s.ff_open p _ hz.2.1.1 hz.2.2)

omit hk in
private lemma wind (ht : (s.ff p h).TemporalAt (Splice.tauF s.A) z) :
    (s.ff p h).reverse.TemporalAt (windF (4*s.A)) z := by
  obtain ⟨c, hp⟩ := temporal_flat.mp ht
  have e : windF (4*s.A) = fun y => 4*s.A - Splice.tauF s.A y := by
    funext y; rw [windF, Splice.tauF, ← sub_add]
  rw [e]
  refine temporal_flat.mpr ⟨contDiffAt_const.sub c, fun v hv hne => ?_⟩
  rw [fderiv_const_sub, neg_apply, ← map_neg]
  exact hp _ ((Lor.reverse_causal ..).mp hv) (neg_ne_zero.mpr hne)

lemma future (ht : z 0 ≤ 0)
    (hz : x z = 0 ∨ (z ∈ strip ∧ 1 ≤ seam (4*s.A) (radial s.spin z))) :
    (4*s.A-z 0)*x z < 2 ∧
      (s.ff p h).reverse.TemporalAt (windF (4*s.A)) z ∧
      (0 < x z → (s.ff p h).reverse.TemporalAt (vanF (4*s.A)) z) := by
  rcases hz with hz|⟨hz, hs⟩
  · exact ⟨by rw [hz, mul_zero]; norm_num,
      wind (temporal_of_cone (s.ff_at p _ (.inl hz.le))
        (hk.spliced.face _ (ht.trans_lt (by norm_num)) hz)),
      fun h => (h.not_ge hz.le).elim⟩
  · obtain ⟨hu, w⟩ := split_future hk.big hz ht hs
    obtain ⟨tau, phi⟩ := hk.spliced.future _ hu hs
    have e := s.ff_at p h (.inr hu.2.2)
    exact ⟨w, wind (temporal_of_cone e tau),
      fun _ => temporal_of_cone (g := h.reverse) (congrArg Cone.reverse e) phi⟩

end Hook

end

/-!
## Compatibility on the positive-depth overlap
-/

section
open Kerr Ferry AP AP.Scri Handoff Physical
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed
sb_fix_matrix

variable {s : Shipment} {p : Param} {z : V 4} {q : Pt}

section
variable [PhysicalAPI]

/-- Metric agreement on the compact overlap. -/
lemma Good.land {g} (gs : s.Good) (hp : p ∈ params)
    (m : Matches s.A 0.02 s.spin g (s.c p))
    (hv : z 0 ∈ Ioo 0.02 (5.5*s.A)) (hx : x z ∈ Ioo 0 0.62)
    (ht : cTime z < 0.0001) :
    back s.spin g z = s.skin p z ∧ Ink (s.skin p z) z ∧
      ∀ w, bil (s.skin p z) (depthVec z) w = -(w 0) := by
  have pos := (show (0:ℝ)<0.02 by norm_num).trans hv.1
  have ev := gs.neg.trans pos
  have hi : z 0 < s.Z :=
    hv.2.trans (by unfold Z; linarith only [gs.size])
  have hw := gs.runs.width ⟨le_trans (by norm_num) hv.1.le, hi.le⟩
  have ha : z ∈ s.atrium :=
    ⟨⟨ev, hi⟩, hx.2.trans_le (le_trans (by norm_num) hw)⟩
  have i := (gs.inside_color (gs.ready hp) ha hx.1.le).toInk
  have e := gs.runs.flat_end pos
  rw [skin_eq ev.le]
  exact ⟨(m.compact _ hv hx (ht.trans (by norm_num))).trans (cg_one e).symm, i,
    inside_affine i.domain e⟩

lemma Good.anchor {g} (gs : s.Good) (hp : p ∈ params)
    (m : Matches s.A 0.02 s.spin g (s.c p)) :
    Splice.Anchor s.A s.spin g := by
  intro z hv hx ht
  obtain ⟨eq, i, e⟩ := gs.land hp m hv hx ht
  rw [eq]
  exact ⟨i.lor, e⟩

end

namespace Hook

variable {h : Lor (flat 4)} {K : ℝ} {g : V 4 → Mat 4 4} {d : Backdrop}
    (hk : s.Hook p h K g d)
include hk

lemma clocks (hz : z ∈ pool) (hs : seam (4*s.A) z ≤ 1) :
    Splice.Pclocks s.A (Splice.incoming s.spin h) z :=
  hk.spliced.past _ hz.2.1 (narrow hz.1) hz.2.2 hs

variable [PhysicalAPI]

/-- Because the two wing metrics in P orient the depth vector the same
way, their cone agreement reduces to metric agreement. -/
lemma identify {m : V 4 → Mat 4 4}
    (hz : z ∈ pool) (hs : seam (4*s.A) z ≤ 1)
    (e : back s.spin g z = m z) (i : Ink (m z) z) :
    (Splice.incoming s.spin h).cone z = (oriented m).cone z := by
  have hu := pool_zone s.spin hz
  have hh := (hk.base_port (.inl (.inr hu))).self_of_nhds.good
  have em : pull (h.mat (radInv s.spin z))
      (jac (flat 4) (flat 4) (radInv s.spin) z) = m z := by
    rw [hk.spliced.match_ hu, ← jacmat_eq_jac]
    exact e
  have hi : ((Splice.incoming s.spin h).cone z).Good :=
    hh.pull_of_lorentz (em ▸ i.lor)
  exact hi.eq_of_causal i.good em (hk.clocks hz hs).inward i.incoming.1
    (inward_ne i.domain)

lemma raw_farther (hz : z ∈ strip) (hv : 0.02 < z 0) :
    (s.raw p h).cone z = (Splice.incoming s.spin h).cone z := by
  by_cases hc : z ∈ cold s.A
  · obtain ⟨e, i, -⟩ := hk.gs.land hk.param hk.matched
      ⟨hv, hc.2.1.trans (by linarith only [hk.gs.size])⟩ (narrow hz) hc.2.2
    have hs : seam (4*s.A) z ≤ 1 := le_of_not_gt fun hs =>
      (splitP hk.big hz hc.2.2 hs.le).not_gt hc.2.1
    exact (s.raw_cold p h hc).trans (hk.identify ⟨hz, hv, hc.2.2⟩ hs e i).symm
  · exact ite_eq_right hc

lemma agree (hz : z ∈ strip) :
    (s.pp p h).cone z =
      (Splice.incoming s.spin (s.ff p h)).cone z := by
  let a := s.spin
  let y := radInv a z
  let J := jac (flat 4) (flat 4) (radInv a) z
  change _ = ((s.ff p h).cone y).pull J
  have ey : advanced y = z 0 := strip_advanced a hz
  by_cases hv : 0.02 < z 0
  · rw [s.ff_at p h (.inr (hv.trans_eq ey.symm)), s.pp_pos p h hz.1]
    exact hk.raw_farther hz hv
  · have hy : ¬(x y ≤ 0 ∨ 0.02 < advanced y) := by
      rw [ey, x_radInv a (thin hz)]
      exact not_or.mpr ⟨hz.1.not_ge, hv⟩
    let L := jac (flat 4) (flat 4) (radial a) y
    have he : (s.ff p h).cone y = ((s.pp p h).cone (radial a y)).pull L :=
      ite_eq_right hy
    have hx : x z ∈ Ioo 0 2 := ⟨hz.1, thin hz⟩
    have ht : L * J = 1 :=
      jac_left_inv (M := flat 4) (N := flat 4) (f := radInv a) (h := radial a) (x := z)
        (cdAt_flat_iff.mpr ((contDiffAt_radInv a hx).of_le (by decide)))
        (cdAt_flat_iff.mpr ((contDiffAt_radial a ((transition a).map_target hx)).of_le (by decide)))
        ((transition a).eventually_right_inverse hx)
    rw [he, ← Cone.pull_mul, ht, Cone.pull_one, radial_radInv a (thin hz)]

lemma past (hz : z ∈ strip) (ht : cTime z ≤ 0)
    (hv : 5.2*s.A < z 0) (hs : seam (4*s.A) z ≤ 1) :
    Incoming (s.pp p h) z ∧
      (s.pp p h).TemporalAt (vanP (4*s.A)) z ∧
      (seam (4*s.A) z = 1 → (s.pp p h).TemporalAt (seam (4*s.A)) z) := by
  have hv' := far_pos hk.gs.size hv
  have c := hk.clocks ⟨hz, hv', ht.trans_lt (by norm_num)⟩ hs
  have e := (s.pp_pos p h hz.1).trans (hk.raw_farther hz hv')
  exact ⟨Incoming.congr ⟨c.inward, 1, zero_lt_one, fun w => by rw [one_mul]; exact c.affine w⟩ e,
    temporal_of_cone e (c.tail hv),
    fun he => temporal_of_cone e (c.seam he)⟩

end Hook

end

/-!
## AP across the past scri of P

For compact times the chosen AP solutions give the desired
smooth representatives. At late times the far/AP construction
likewise maintains smooth germs from the characteristic evolution.
On their positive-depth part the metric including time orientation
still agrees with the one used in the bridge.
-/

open Kerr Ferry AP AP.Scri Physical Handoff
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed
sb_fix_matrix

namespace Hook
variable {s : Shipment} {p : Param} {z : V 4} {q : Pt}

variable {h : Lor (flat 4)} {K : ℝ} {g : V 4 → Mat 4 4} {d : Backdrop}
    (hk : s.Hook p h K g d)
include hk

variable [PhysicalAPI]

lemma shiny_far (hu : q.u ≠ 0) (hw : q.w = 0) (hv : 5.2*s.A < q.v) :
    Shiny s.t.L (s.c p).S (s.raw p h) q := by
  have hx := hw.trans_lt (by norm_num : (0:ℝ)<2)
  have he := (x_event hu hx).trans hw
  obtain ⟨u, eu, tr, run⟩ := hk.matched.germ
  refine ⟨u, u, eu, eu, ?_⟩
  filter_upwards [parameters_near hu hx, (cont_event hu).eventually
    (pool_face hk.gs.size he hv), (cont_event hu).eventually (run _ hv he)]
    with q hu hp hm
  intro hw
  have ex := x_event hu.1 hu.2
  have hm' := hm.1 (ex ▸ hw) _ hu.1
  rw [ex] at hm'
  obtain ⟨c, f⟩ : ContDiffAt ℝ ∞ u q ∧ FullAt 1 1 u q := hm'
  have e := hk.gs.even (lt_trans (by norm_num) (far_pos hk.gs.size hp.1))
  have hl : lapse s.t.L =ᶠ[𝓝 q] 1 := lapse_eq_one e
  have f := f.congr (.refl ..) hl.symm
  refine ⟨⟨hu.1, hu.2, f, contDiffAt_const.congr_of_eventuallyEq hl, c.of_le (by decide)⟩,
    fun hz => ?_, fun hz => ?_, rfl, c⟩
  · unfold Encodes
    rw [Trace.emit_congr 1 e (.refl ..)]
    have t := tr q.v _ hp.1 hu.1
    rw [← hz] at t
    exact t
  · obtain ⟨pool, hs⟩ := hp.2 (ex ▸ hz)
    rw [hk.raw_farther pool.1 pool.2.1]
    refine hk.identify pool hs ((hm.2 (ex ▸ hz)).trans (cg_one e.eq_of_nhds).symm) ?_
    rw [cg_event hu.1 hu.2 (isInv_lapse _ q hu.1) (eu q hu.1)]
    exact ink_gmat hu.1 hu.2 f.good

variable [Tank.PerturbAPI]

lemma shimmer : Shimmer s.t.a s.t.L (s.c p).S (s.raw p h) where
  live := hk.gs.live hk.param
  shiny {q} hu hw hv := by
    rcases lt_or_ge (5.2*s.A) q.v with ht|ht
    · exact hk.shiny_far hu hw ht
    · have hs : Shiny s.t.L (s.c p).S (oriented (s.skin p)) q := by
        rcases hv.eq_or_lt with hz|hz
        · exact hk.gs.shiny_cut hk.param hu hw hz.symm
        · exact hk.gs.shiny hk.param hu hw
            ⟨hz, ht.trans_lt (by unfold Z; linarith only [hk.gs.size])⟩
      refine hs.congr hu ?_
      have he := (x_event hu (hw.trans_lt (by norm_num))).trans hw
      exact (cold_face hk.gs.size he ht).mono fun _ h hx => s.raw_cold p _ (h hx)

end Hook

variable {s : Shipment} {p : Param} {z : V 4} {q : Pt}

lemma Good.pp_seam [PhysicalAPI] [Tank.PerturbAPI] (gs : s.Good)
    (h : Lor (flat 4)) (hp : p ∈ params) (hz : Hem s z) (hx : x z < 0.6) :
    ∀ᶠ y in 𝓝 z, 0 ≤ x y → (s.pp p h).mat y = cg 1 s.e.u y := by
  have hv := hz.cut.trans_lt gs.neg
  have he : ∀ᶠ y in 𝓝 z, 0 < x y → (s.raw p h).mat y = s.old y := by
    filter_upwards [gs.seam_at hp hz,
      continuous_x.continuousAt.eventually (eventually_lt_nhds hx),
      cont_time.continuousAt.eventually (eventually_lt_nhds hv)]
      with y e hx hv
    intro hy
    have hs : y ∈ strip := ⟨hy, hx⟩
    have hc : y ∈ cold s.A :=
      ⟨hs, hv.trans (by linarith only [gs.size]),
        by unfold cTime; linarith only [hv, shift_min hs]⟩
    exact (congrArg Cone.g (s.raw_cold p h hc)).trans (e hy.le)
  filter_upwards [he.eventually_nhds, gs.old_near hz, gs.old_one hz.cut] with y e hc ho
  exact fun hy => (finish_eq hy (hc hy).2.continuousAt e).trans ho

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Shipment

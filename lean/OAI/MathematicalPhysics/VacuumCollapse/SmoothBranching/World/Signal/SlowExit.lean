module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.World.Signal.Motion
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.WorldFlashAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.GeometryTube
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSliced
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX

/-!
# Slow escape

The slow velocity clause of the room test gives chronological survival
in the narrow chamber for length `3*b`, here stated with flexible radius
buffer for chaining steps.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.World.Signal.SlowExit

set_option autoImplicit false

open Cone.Extensions SmoothBranching.Extensions

open _root_.Set _root_.Filter Bichar Geometry
open scoped _root_.ContDiff Topology Matrix.Norms.Elementwise

variable [Lor.PathTheory] [TubeAPI]

public lemma survive {g : Met} {s t b r : ℝ} {x : V 3}
    (h : SlowExit g s t b) (hb : 0 < b)
    (tubeOk : Tube g 0.135 0.184 (Icc s t)) (hst : s < t)
    (hr : 0.183 ≤ r) (hx : rad x ∈ Icc 0.135 r)
    (hd : r + 0.0002/b * (t-s) ≤ 0.184) :
    ∃ y, rad y ≤ r + 0.0002/b * (t-s) ∧
      (Lor.ofSlice g).Chron (tube 0.135 0.184 (Icc s t)) (tx s x) (tx t y) := by
  let B := tube 0.135 0.184 (Icc s t)
  let c := 0.0002/b
  let R (u : ℝ) := r + c * (u-s)
  have mono : Monotone R := fun _ _ hu => add_le_add le_rfl <|
    mul_le_mul_of_nonneg_left (sub_le_sub_right hu s) (by unfold c; positivity)
  have rs : R s = r := by simp [R]
  have cr : Continuous (fun p : V 4 => rad (sp p)) :=
    continuous_rad.comp (txCLE 3).symm.continuous.snd
  let K := {p : V 4 | rad (sp p) ≤ R (p 0)}
  have step (p : V 4) (hp : p ∈ B) (hk : p ∈ K) (ht : p 0 < t) :
      ∃ q ∈ K, p 0 < q 0 ∧ (Lor.ofSlice g).Chron B p q := by
    change rad (sp p) ≤ _ at hk
    have reg := tubeOk.reg p hp
    obtain ⟨v, hv, vv⟩ : ∃ v, (Cone.ofSlice (g p)).time v ∧
        (rad (sp p) = R (p 0) → rad (sp v) ≤ c * v 0) := by
      by_cases e : rad (sp p) = R (p 0)
      · have h₀ : 0.183 ≤ rad (sp p) := e.ge.trans' (hr.trans (rs.ge.trans (mono hp.1.1)))
        obtain ⟨w, hw, hl⟩ := h p ⟨hp.1, h₀, hp.2.2⟩
        exact ⟨_, hw, by simpa [c, e] using hl.le⟩
      · obtain ⟨v, hv⟩ := reg.sliced.good.exists_time
        exact ⟨v, hv, fun he => (e he).elim⟩
    have pos : 0 < v 0 := hv.2
    let f (d : ℝ) := p + d • v
    have f0 : f 0 = p := by simp [f]
    have lim : Tendsto f (𝓝 0) (𝓝 p) := f0 ▸ (show Continuous f by fun_prop).tendsto _
    have radlim := (cr.tendsto _).comp lim
    have timelim := ((continuous_apply 0).tendsto _).comp lim
    have upper : ∀ᶠ d in 𝓝 (0 : ℝ), 0 ≤ d → f d ∈ K := by
      rcases hk.lt_or_eq with hk' | e
      · have clim : Continuous R := by fun_prop
        exact (radlim.eventually_lt ((clim.tendsto _).comp timelim) hk').mono fun _ h _ => h.le
      refine .of_forall fun d hd => ?_
      change rad (sp (p + d • v)) ≤ R (p 0 + d * v 0)
      rw [sp_add, sp_smul]
      refine (rad_add_le ..).trans ?_
      rw [e, rad_smul, abs_of_nonneg hd]
      refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left (vv e) hd)).trans ?_
      apply le_of_eq
      unfold R
      ring
    have lower : ∀ᶠ d in 𝓝 (0 : ℝ), 0 ≤ d → 0.135 ≤ rad (sp (f d)) := by
      rcases hp.2.1.lt_or_eq with hl | e
      · exact (radlim.eventually (le_mem_nhds hl)).mono fun _ h _ => h
      have hp' : 0 < rad (sp p) := lt_of_lt_of_eq (by norm_num) e
      have dot := (tubeOk.inflow (by norm_num) p hp e.symm).dot_pos hp' reg hv
      refine .of_forall fun d hd => ?_
      rcases hd.eq_or_lt with rfl | hd
      · rw [f0, e]
      · exact e.le.trans (radial_step hp' dot hd).le
    have ev : ∀ᶠ d in 𝓝 (0 : ℝ), 0 ≤ d →
        f d ∈ K ∧ f d ∈ B ∧ (Lor.ofSlice g).time (f d) v := by
      have vl := reg.cd.continuousAt.tendsto.cone_ofSlice reg.sliced
        (reg.sliced_near.mono fun _ r => r.1.1)
      filter_upwards [upper, lower, timelim.eventually (ge_mem_nhds ht),
        lim.eventually (vl.eventually_time_const hv)] with d hi hl ht' hv' hd'
      refine ⟨hi hd', ⟨⟨?_, ht'⟩, hl hd', ?_⟩, hv'⟩
      · exact hp.1.1.trans (le_add_of_nonneg_right (mul_nonneg hd' pos.le))
      · exact le_trans (hi hd') ((mono ht').trans hd)
    obtain ⟨a, ha, good⟩ := mem_nhdsGE_iff_exists_Icc_subset.mp
      (mem_nhdsWithin_of_mem_nhds ev)
    refine ⟨f a, (good (right_mem_Icc.mpr ha.le) ha.le).1, ?_, ?_⟩
    · exact lt_add_of_pos_right _ (mul_pos ha pos)
    · rw [← f0]
      apply Lor.Chron.of_deriv ha (fun _ _ => by fun_prop)
        (fun _ hd => (good hd hd.1).2.1)
      intro d hd
      have hf : deriv f d = v := by
        apply HasDerivAt.deriv
        exact (ContinuousLinearMap.toSpanSingleton ℝ v).hasFDerivAt.const_add p
      rw [hf]
      exact (good hd hd.1).2.2
  -- After a first strict step, maximize time among causal arrivals inside K.
  have hxB : tx s x ∈ B := by
    refine ⟨?_, ?_⟩
    · simpa using hst.le
    · rw [sp_tx]
      exact ⟨hx.1, hx.2.trans (rs.ge.trans ((mono hst.le).trans hd))⟩
  obtain ⟨p, pk, -, px⟩ := step _ hxB (by simpa [K, rs] using hx.2) (by simpa)
  have pb := px.right_mem
  let J := {q | (Lor.ofSlice g).Causal B p q}
  have cj : IsCompact J := (isCompact_tube isCompact_Icc).of_isClosed_subset
    ((tubeOk.closed_causal isClosed_Icc).preimage (continuous_const.prodMk continuous_id))
    (fun _ (h : (Lor.ofSlice g).Causal B p _) => h.right_mem)
  have ck : IsClosed K := isClosed_le cr (by fun_prop)
  obtain ⟨q, ⟨pq, qk⟩, mx⟩ := (cj.inter_right ck).exists_isMaxOn
    ⟨p, (show (Lor.ofSlice g).Causal B p p from .refl pb), pk⟩
    (continuous_apply 0).continuousOn
  change (Lor.ofSlice g).Causal B p q at pq
  change rad (sp q) ≤ R (q 0) at qk
  have qt : q 0 = t := by
    rcases pq.right_mem.1.2.eq_or_lt with e | lt
    · exact e
    obtain ⟨q', hk, lt', path⟩ := step _ pq.right_mem qk lt
    exact (lt'.not_ge (mx ⟨pq.trans (path.causal tubeOk.good), hk⟩)).elim
  rw [qt] at qk
  refine ⟨sp q, qk, ?_⟩
  rw [show tx t (sp q) = q by rw [← qt, tx_sp]]
  exact (tubeOk.pushUp ordConnected_Icc).left px pq

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.World.Signal.SlowExit

module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Repinning.Prices

import OAI.Analysis.Harmonic.SolidHarmonic.VJet.ColReadDisc

/-! # Station sales proofs

Closedness and transaction laws backing `Purses` and `Sales`.
-/

open OAI.Analysis.AsymptoticField.AnalyticBall OAI.Analysis.AsymptoticField.AnalyticDisc
open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.Harmonic.SolidHarmonic
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace PressureFeedback.Repinning

open Analysis.AsymptoticField HarmonicTransfer Ports Set
open scoped FastCol Fast

section

open Tables
open TwoRegionControl Return MovingDomain AnalyticGauge Filter Topology

variable [Scale]

/-! ### Diagnostics -/

section Sound
open Metric

variable {I : Set 𝓡} {D : 𝓡 → Set AsymptoticVector3} {r A : ℝ} {v : Wind}

lemma wind_bound (h : Sound I D r A v) (ht : trimWind I D v = v) (ha : 0 ≤ A) :
    wind.B v A := by
  intro t y
  by_cases hy : t ∈ I ∧ y ∈ D t
  · exact (h.jet t hy.1 y hy.2).norm
  · change ‖_‖ ≤ _
    rw [← ht, trimWind_eq_zero hy, norm_zero]
    exact ha

/-- Pass soundness to the limit. In each fibre, all the spatial derivatives
converge too (by interpolation). -/
lemma wind_limit (ho : ∀ t ∈ I, IsOpen (D t)) (hr : 0 < r)
    (hs : ∀ t ∈ I, JetStep (D t) (closedBall 0 r))
    {u a} (hu : ∀ n, Sound I D r (a n) (u n)) (lim : wind.Lim u v)
    (cap : Tendsto a atTop (𝓝 A)) : Sound I D r A v := by
  obtain ⟨b, upper⟩ := cap.bddAbove_range
  have tu (t) : TendstoUniformlyOn (fun n => u n t) (v t) atTop (D t) :=
    uniform_of_lim fun _ he => (lim _ he).mono fun _ hn y _ => hn t y
  have extend (t) (ht : t ∈ I) := regularOn_limit_cjet (ho _ ht) (closedBall_mem_nhds _ hr) (hs _ ht)
    (fun n => (hu n).reg _ ht)
    (fun n y hy => ((hu n).jet _ ht y hy).mono (upper (mem_range_self n))) (tu t)
  exact {
    reg := fun _ ht => (extend _ ht).1
    jet := fun t ht y hy =>
      { (extend t ht).2.1 y hy with
        bound := fun vs hv => le_of_tendsto_of_tendsto' ((extend t ht).2.2 vs |>.tendsto_at hy).norm
          cap (fun n => ((hu n).jet t ht y hy).bound vs hv) }
    ni := niOn_of_tendstoUniformlyOn (fun n => (hu n).ni)
      (uniform_of_lim fun _ he => (lim _ he).mono fun _ hn p _ => hn p.1 p.2)
    div := fun t ht y hy => by
      have hd : Tendsto (fun n => cdiv univ (u n t) y) atTop (𝓝 (cdiv univ (v t) y)) :=
        tendsto_finsetSum _ fun i _ =>
          tendsto_pi_nhds.mp ((extend t ht).2.2 [asymptoticUnitVec i] |>.tendsto_at hy) i
      exact tendsto_nhds_unique hd
        (tendsto_const_nhds.congr fun n => ((hu n).div t ht y hy).symm)
  }

end Sound

variable [Params]

lemma clip_bound [Baseline] {c : Clip} {A} (h : Small c A) (t : c.trim = c) :
    clip.B c A :=
  ⟨wind_bound h.side (congrArg Prod.fst t) h.nonneg,
    wind_bound h.parent (congrArg (fun c => c.2.1) t) h.nonneg,
    wind_bound h.child (congrArg (fun c => c.2.2) t) h.nonneg⟩

lemma clip_limit [Baseline] {u a c A} (h : ∀ n, Small (u n) (a n)) (lim : clip.Lim u c)
    (cap : Tendsto a atTop (𝓝 A)) : Small c A where
  side := wind_limit (fun _ _ => Metric.isOpen_ball) one_pos (fun _ _ => sw_step)
    (fun n => (h n).side) (lim_prod lim).1 cap
  parent := wind_limit (fun _ _ => parentPad_open) pad_pos (fun _ _ => tube_step)
    (fun n => (h n).parent) (lim_prod (lim_prod lim).2).1 cap
  child := wind_limit (fun _ _ => childPad_open) pad_pos (fun _ _ => tube_step)
    (fun n => (h n).child) (lim_prod (lim_prod lim).2).2 cap

/-! ### Lines -/
variable {d : Dial}

lemma line_bound {r : Line} {A} (h : PathExtensionBound d.clock r A) (t : hours.indicator r = r) :
    line.B r A := by
  intro s
  by_cases hs : s ∈ hours
  · exact h.val.bound hs
  · change ‖_‖ ≤ _
    rw [← t, indicator_of_notMem hs, norm_zero]
    exact h.nonneg

lemma line_uniform {u x} (lim : line.Lim u x) : TendstoUniformlyOn u x atTop hours :=
  uniform_of_lim fun _ he => (lim _ he).mono fun _ hn t _ => hn t

/-- Pin fees are a closed restriction of line sup. -/
def pins (d : Dial) : AnalyticGauge Line := line.restrict (PinFee d)

theorem firm_pins [FarApart] (hd : d.OK) : (pins d).Firm := by
  refine firm_line.seal (.zero le_rfl) PinFee.mono
    (fun h k => (h.add k hd).mono (max_le le_rfl le_rfl)) PinFee.smul
    (fun _ _ h => line_bound h.hist.toPathExtensionBound h.repin.trim) ?_
  intro u x a A h lim cap
  refine ⟨?_, .close hd.clock (.of_forall fun n => (h n).hist) (line_uniform lim) cap⟩
  intro t nt
  by_contra ht
  exact nt (tendsto_nhds_unique (tendsto_pi_nhds.mp (firm_line.tends lim) t)
    (tendsto_const_nhds.congr fun n => (not_not.mp (fun hn => ht ((h n).repin hn))).symm))

/-! ### Bill and pack fees -/

variable [Baseline]

/-- The two-price bill purse. -/
def bills (d : Dial) (P D : ℝ) : AnalyticGauge Bill where
  B b r := Charge d b (P * r) (D * r)
  Plot := Bill.Plot

variable [FarApart] {P D : ℝ}

theorem firm_bills (hd : d.OK) (hp : 0 ≤ P) (hc : 0 ≤ D) : (bills d P D).Firm := by
  have g := firm_basis hp hc
  apply g.seal (b := fun b r => Charge d b (P * r) (D * r))
  · rw [mul_zero, mul_zero]
    exact .zero le_rfl le_rfl
  · exact fun h le => h.mono (by gcongr) (by gcongr)
  · exact fun h k => (h.add k hd).mono (max_le le_rfl le_rfl) (max_le le_rfl le_rfl)
  · intro _ _ h a
    rw [mul_left_comm P, mul_left_comm D]
    exact h.smul a
  · exact fun _ _ h => ⟨line_bound h.h (congrArg Prod.fst h.trim),
      line_bound h.j (congrArg (fun b => b.2.1) h.trim),
      clip_bound h.small (congrArg (fun b => b.2.2) h.trim)⟩
  · intro u b a A h lim cap
    have pt := g.tends lim
    rw [basis_eq] at lim
    obtain ⟨first, rest⟩ := lim_prod lim
    obtain ⟨second, rest⟩ := lim_prod rest
    have u₂ := line_uniform (second.undiscount firm_line.toLaws)
    exact {
      trim := tendsto_nhds_unique (Bill.continuous_trim.continuousAt.tendsto.comp pt)
        (pt.congr fun n => (h n).trim.symm)
      h := .close hd.clock (.of_forall fun n => (h n).h)
        (line_uniform (first.undiscount firm_line.toLaws)) (cap.const_mul P)
      j := .close hd.clock (.of_forall fun n => (h n).j)
        u₂ (cap.const_mul P)
      mute := fun t ht le => tendsto_nhds_unique (u₂.tendsto_at ht)
        (tendsto_const_nhds.congr fun n => ((h n).mute t ht le).symm)
      small := clip_limit (fun n => (h n).small) (rest.undiscount firm_clip.toLaws)
        (cap.const_mul D)
    }

theorem buildPurses : Purses where
  totalCash hd :=
    (firm_bills hd zero_le_one zero_le_one).repack
      (fun _ _ => by change Charge .. ↔ Charge ..; rw [one_mul])
      (fun _ => .rfl)
  totalPack hd _ _ _ hs hp hc :=
    (((firm_pins hd).discount hs).prod (firm_bills hd hp hc)).repack
      (fun _ _ => ⟨fun ⟨r, b⟩ => ⟨r, b⟩, fun ⟨r, b⟩ => ⟨r, b⟩⟩)
      (fun _ => ⟨fun ⟨r, b⟩ => ⟨r, b⟩, fun ⟨r, b⟩ => ⟨r, b⟩⟩)

end

public theorem purses : WStep (FarApart Return.Baseline) (: Purses) := by
  filter_upwards
  intros
  exact buildPurses

/-! ## Sales: commuting station business with limits and tangents

For emissions we do three parallel calculations: through the trim,
all contributions to the bill are localized to their specific watch
regions and to hours; one must still check NI or regularity for the
aperture inputs to invoke the reader calculus. Compare the last
section (unconditional CLM calculus for requests and incidence).
-/

section

variable [Scale] [p : Params]

open VJet TwoRegionControl Return Slot

/-! ### Emitting plots -/

section

omit [Params] in
theorem disc_indicator {ι Y : Type*} [NormedAddCommGroup Y] [NormedSpace 𝓡 Y] [IsUltrametricDist Y]
    {S : Set ι} {f : 𝓡 → ι → Y} {i} (h : i ∈ S → Disc (fun z => f z i)) :
    Disc (fun z => S.indicator (f z) i) := by
  by_cases hi : i ∈ S
  · simpa only [indicator_of_mem hi] using h hi
  · simp only [indicator_of_notMem hi]
    exact .const _

omit [Params] in
theorem disc_trimWind {I : Set 𝓡} {D : 𝓡 → Set AsymptoticVector3} {b : 𝓡 → Wind}
    (h : ∀ t ∈ I, ∀ y ∈ D t, Disc (fun z => b z t y)) (t y) :
    Disc (fun z => trimWind I D (b z) t y) := by
  by_cases hy : t ∈ I ∧ y ∈ D t
  · simp only [trimWind_eq hy.1 hy.2]
    exact h t hy.1 y hy.2
  · simp only [trimWind_eq_zero hy]
    exact .const _

variable [Baseline] [HarmFrame]

theorem emit_plot {b : 𝓡 → Wind} (h : Peered b) :
    Bill.Plot (fun z => emit (b z)) := by
  obtain ⟨hv, h⟩ := h
  refine ⟨fun s => disc_indicator fun hs => ?_, fun t => disc_indicator fun ht => ?_,
    disc_trimWind ?_, disc_trimWind ?_, disc_trimWind ?_⟩
  · have ht := mem_image_of_mem phi hs
    exact (Reader.ball.apply_disc _ (fun z hz => (hv z hz).receive _ ht)
      (fun _ hx => h _ (phi_hours hs) _ (watch_receive ht hx))).map receiveScale
  · exact (Reader.shell.apply_disc _ (fun z hz => (hv z hz).send _ ht)
      (fun _ hx => h t ht _ (watch_send hx))).map sendScale
  · exact fun t ht _ hy => Disc.smul (.const rSide⁻¹)
      (h t (swTime_hours ht) _ (watch_side ht hy))
  · exact fun t ht _ hy => h t (parentTimes_hours ht) _ (watch_parent ht hy)
  · exact fun _ _ _ _ => .const _

end

/-! ### Emitting regular tangents -/

section

open Filter Metric

omit [Params] in
theorem slope_indicator {ι Y : Type*} [AddCommGroup Y] [Module 𝓡 Y] [TopologicalSpace Y]
    {S : Set ι} {f : 𝓡 → ι → Y} {v}
    (h : ∀ i ∈ S, HasSlope (fun z => f z i) (v i)) :
    HasSlope (fun z => S.indicator (f z)) (S.indicator v) := by
  refine hasSlope_pi.mpr fun i => ?_
  by_cases hi : i ∈ S
  · simp only [indicator_of_mem hi]
    exact h i hi
  · simp only [indicator_of_notMem hi]
    exact hasSlope_const _

omit [Params] in
theorem slope_trim {I : Set 𝓡} {D : 𝓡 → Set AsymptoticVector3} {b : 𝓡 → Wind} {v : Wind}
    (h : ∀ t ∈ I, ∀ y ∈ D t, HasDerivAt (fun z => b z t y) (v t y) 0) :
    HasSlope (fun z => trimWind I D (b z)) (trimWind I D v) :=
  slope_indicator fun t ht => slope_indicator fun y hy => hasSlope_hasDerivAt.mpr (h t ht y hy)

variable [Baseline]

theorem emit_reg_tangent [HarmFrame] {b : 𝓡 → Wind} {v : Wind}
    (reg : ∀ t ∈ hours, RegularOn (fun p => b p.1 t p.2) (ball (0 : 𝓡) 1 ×ˢ univ))
    (tan : ∀ t ∈ hours, ∀ x ∈ watch t, HasDerivAt (fun z => b z t x) (v t x) 0) :
    HasSlope (fun z => emit (b z)) (emit v) := by
  simp only [hasSlope_prod]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine slope_indicator fun s hs => hasSlope_hasDerivAt.mpr ?_
    have hf : Reader.ball.Family (fun z => b z (phi s) ∘ receiveAt (phi s)) (ball 0 1) :=
      .mk isOpen_ball ((reg _ (phi_hours hs)).comp
        (f := fun p : 𝓡 × AsymptoticVector3 => (p.1, receiveAt (phi s) p.2))
          (by unfold receiveAt; fun_prop)
        (fun _ h => ⟨h.1, trivial⟩))
    exact receiveScale.hasFDerivAt.comp_hasDerivAt _
      (hf.hasDerivAt_apply _ (mem_ball_self one_pos)
        (fun _ hx => tan _ (phi_hours hs) _ (watch_receive (mem_image_of_mem phi hs) hx)))
  · refine slope_indicator fun t ht => hasSlope_hasDerivAt.mpr ?_
    have hf : Reader.shell.Family (fun z => b z t ∘ sendAt) (ball 0 1) :=
      .mk isOpen_ball ((reg t ht).comp
        (f := fun p : 𝓡 × AsymptoticVector3 => (p.1, sendAt p.2)) (by unfold sendAt; fun_prop)
        (fun _ h => ⟨h.1, trivial⟩))
    exact sendScale.hasFDerivAt.comp_hasDerivAt _
      (hf.hasDerivAt_apply _ (mem_ball_self one_pos)
        (fun _ hx => tan t ht _ (watch_send hx)))
  · exact slope_trim fun t ht _ hy =>
      (tan t (swTime_hours ht) _ (watch_side ht hy)).const_smul rSide⁻¹
  · exact slope_trim fun t ht _ hy =>
      tan t (parentTimes_hours ht) _ (watch_parent ht hy)
  · exact slope_trim fun _ _ _ _ => hasDerivAt_const ..

end

/-! ### Limits of emissions -/

section

open Filter Topology

variable {ι : Type*} {L : Filter ι}

omit [Scale] [Params] in
theorem tendsto_indicator {α Y : Type*} [Zero Y] [TopologicalSpace Y]
    {S : Set α} {f : ι → α → Y} {v}
    (h : ∀ i ∈ S, Tendsto (fun z => f z i) L (𝓝 (v i))) :
    Tendsto (fun z => S.indicator (f z)) L (𝓝 (S.indicator v)) := by
  refine tendsto_pi_nhds.mpr fun i => ?_
  by_cases hi : i ∈ S
  · simp only [indicator_of_mem hi]; exact h i hi
  · simp only [indicator_of_notMem hi]; exact tendsto_const_nhds

omit [Params] in
theorem tendsto_trimWind {I : Set 𝓡} {D : 𝓡 → Set AsymptoticVector3} {b : ι → Wind} {v}
    (h : ∀ t ∈ I, ∀ y ∈ D t, Tendsto (fun z => b z t y) L (𝓝 (v t y))) :
    Tendsto (fun z => trimWind I D (b z)) L (𝓝 (trimWind I D v)) :=
  tendsto_indicator (fun t ht => tendsto_indicator (h t ht))

omit [Params] in
theorem tendsto_reader [HarmFrame] (s : Reader) (d : ℕ)
    {f : ι → AsymptoticVector3 → AsymptoticVector3} {v}
    (hf : ∀ᶠ z in L, NearlyInternalOn (f z) s.domain)
    (hv : NearlyInternalOn v s.domain)
    (h : ∀ ε > 0, ∀ᶠ z in L, ∀ x ∈ s.domain, ‖f z x - v x‖ ≤ ε) :
    Tendsto (fun z => s.apply d (f z)) L (𝓝 (s.apply d v)) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  filter_upwards [hf, h _ (half_pos he)] with z hz gap
  rw [dist_eq_norm, ← s.apply_sub d hz hv]
  exact (s.norm_apply_le d (hz.sub hv) gap).trans_lt (half_lt_self he)

variable [Baseline] [HarmFrame]

theorem emit_limit_uniform {b : ι → Wind} {v : Wind}
    (vb : ∀ᶠ z in L, Visible (b z)) (vv : Visible v)
    (gap : ∀ t ∈ hours, ∀ ε > 0, ∀ᶠ z in L, ∀ x ∈ watch t, ‖b z t x - v t x‖ ≤ ε) :
    Tendsto (fun z => emit (b z)) L (𝓝 (emit v)) := by
  have h : ∀ t ∈ hours, ∀ x ∈ watch t, Tendsto (fun z => b z t x) L (𝓝 (v t x)) :=
    fun t ht x hx => Metric.tendsto_nhds.mpr fun _ he =>
      (gap t ht _ (half_pos he)).mono fun _ hg =>
        (dist_eq_norm ..).trans_lt ((hg x hx).trans_lt (half_lt_self he))

  simp only [Prod.tendsto_iff]
  refine ⟨tendsto_indicator ?_, tendsto_indicator ?_, ?_, ?_, ?_⟩
  · intro s hs
    let t := phi s
    have ht := mem_image_of_mem phi hs
    simp only [receive_eq]
    exact receiveScale.continuous.continuousAt.tendsto.comp (tendsto_reader Reader.ball _
      (vb.mono fun _ hv => hv.receive t ht)
      (vv.receive t ht) fun _ he =>
        (gap t (phi_hours.image_subset ht) _ he).mono fun _ hg _ hx =>
          hg _ (watch_receive ht hx))
  · intro t ht
    simp only [send_eq]
    exact sendScale.continuous.continuousAt.tendsto.comp (tendsto_reader Reader.shell _
      (vb.mono fun _ hv => hv.send t ht)
      (vv.send t ht) fun _ he =>
        (gap t ht _ he).mono fun _ hg _ hx => hg _ (watch_send hx))
  · exact tendsto_trimWind fun t ht _ hy =>
      (h t (swTime_hours ht) _ (watch_side ht hy)).const_smul rSide⁻¹
  · exact tendsto_trimWind fun t ht _ hy =>
      h t (parentTimes_hours ht) _ (watch_parent ht hy)
  · exact tendsto_const_nhds

end

/-! ### Requests and incidence on plots, limits and tangents -/

section

variable [VJet.ColFunctions]

omit [VJet.ColFunctions] in
theorem disc_child {j : 𝓡 → Line} (h : ∀ t, Disc (fun z => j z t)) (t) :
    Disc (fun z => child (j z) t) := by
  unfold child
  by_cases ht : 1 ≤ t
  · simp only [ite_eq_left ht]; exact h _
  · simp only [ite_eq_right ht]; exact .const _

theorem disc_regField {d : ℕ} {f : 𝓡 → Col (VJet d)} (h : Disc f) (y) :
    Disc (fun z => regField (f z) y) :=
  h.map (fieldApply regFieldLinear y)

theorem disc_exterior {j : 𝓡 → Line} (h : ∀ t, Disc (fun z => j z t)) (t y) :
    Disc (fun z => exterior (j z) t y) :=
  (disc_child h t).map (fieldApply (singFieldRLinear t) y)

variable {x : 𝓡 → Pack} {x' : Pack}

theorem Pack.Plot.incident (h : Pack.Plot x) (t y) :
    Disc (fun z => (x z).incident t y) :=
  (disc_regField ((h.bill.h t).sub (h.r t)) y).add (disc_exterior h.bill.j t y)

theorem ambient_tangent [Base] (h : HasSlope x x') (t y) :
    HasDerivAt (fun z => (x z).ambient t y) (x'.incident t y) 0 :=
  let L := Pack.incidentLinear
  let k := hasSlope_wind.mp (h.map L.toLinearMap L.continuous) t y
  (k.const_add ((Pack.ambient 0) t y)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ => congrArg (fun v => v t y) (Pack.ambient_eq _))

end

end

public theorem sales [HarmCol] [HarmFrame] :
    WStep (Return.Baseline) (: Sales) := by
  filter_upwards
  intros
  exact {
    request_continuous := requestLinear.continuous
    incident_continuous := Pack.incidentLinear.continuous
    emit_limit := emit_limit_uniform
    incident_plot := Pack.Plot.incident
    plot := emit_plot
    reg_tangent := emit_reg_tangent
    request_tangent h := h.map requestLinear.toLinearMap requestLinear.continuous
    ambient_tangent := ambient_tangent
  }

end PressureFeedback.Repinning

end

end OAI.MathematicalPhysics.NavierStokes

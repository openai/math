module

public import OAI.Analysis.AsymptoticField.AnalyticBall.Definition


open OAI.Analysis.AsymptoticField.AnalyticDisc
open scoped OAI.Analysis.NormEstimates

namespace OAI.Analysis.AsymptoticField

@[expose] public noncomputable section

open Filter Topology

namespace AnalyticBall

variable [Scale] {X Y : Type*} [AddCommGroup X] [Module 𝓡 X] [AddCommGroup Y] [Module 𝓡 Y]

namespace AnalyticGauge

variable {w : AnalyticGauge X} {v : AnalyticGauge Y} {x y : X} {r s C : ℝ}

open Finset

/-- Geometric control on steps of a power series. -/
theorem Laws.series {b : X → ℝ → Prop} (h : Laws b)
    {c : ℕ → X} (hc : ∀ k, b (c k) r) (z : 𝓡) (n : ℕ) :
    b ((∑ k ∈ range (n+1), z^k • c k) - ∑ k ∈ range n, z^k • c k) (‖z‖^n * r) := by
  rw [sum_range_succ, add_sub_cancel_left, ← norm_pow]
  exact h.smul (hc n) _

/-! ## Imposing closed conditions

Use `Sealed` to strengthen a budget by one or more additional
constraints, with no change to the plot test.
-/

variable {b d : X → ℝ → Prop} {w' : AnalyticGauge X}

omit [Module 𝓡 X] in
theorem lim_mono {u} (h : w.Lim u x) (hmap : ∀ ⦃x r⦄, w.B x r → w'.B x r) : w'.Lim u x :=
  fun _ he => (h _ he).mono fun _ hn => hmap hn

/-- An extra budget condition that passes to limits in
the ambient budget. It's enough to check on limit points in
the corresponding ambient ball. -/
structure Sealed (w : AnalyticGauge X) (b : X → ℝ → Prop) : Prop extends Laws b where
  lim : ∀ {u x r}, w.B x r → w.Lim u x → (∀ n, b (u n) r) → b x r

namespace Sealed

theorem iff (hb : Sealed w b) (e : ∀ x r, d x r ↔ b x r) : Sealed w d := by
  rwa [show d = b from funext₂ fun _ _ => propext (e _ _)]

theorem and (hb : Sealed w b) (hd : Sealed w d) : Sealed w (fun x r => b x r ∧ d x r) where
  zero := ⟨hb.zero, hd.zero⟩
  mono h hr := ⟨hb.mono h.1 hr, hd.mono h.2 hr⟩
  add h h' := ⟨hb.add h.1 h'.1, hd.add h.2 h'.2⟩
  smul h a := ⟨hb.smul h.1 a, hd.smul h.2 a⟩
  radial hr h := ⟨hb.radial hr fun _ hs => (h _ hs).1, hd.radial hr fun _ hs => (h _ hs).2⟩
  lim hx hl h := ⟨hb.lim hx hl fun n => (h n).1, hd.lim hx hl fun n => (h n).2⟩

theorem all {ι : Sort*} {b : X → ℝ → ι → Prop} (hb : ∀ i, Sealed w (fun x r => b x r i)) :
    Sealed w (fun x r => ∀ i, b x r i) where
  zero i := (hb i).zero
  mono h hr i := (hb i).mono (h i) hr
  add h h' i := (hb i).add (h i) (h' i)
  smul h a i := (hb i).smul (h i) a
  radial hr h i := (hb i).radial hr fun _ hs => h _ hs i
  lim hx hl h i := (hb i).lim hx hl fun n => h n i

theorem fst (hb : Sealed w b) : Sealed (w.prod v) (fun x => b x.1) where
  toLaws := Laws.pull (v := w.restrict b) hb.toLaws (LinearMap.fst 𝓡 X Y)
  lim hx hl := hb.lim hx.1 (lim_prod hl).1

/-- Impose a linear constraint. -/
theorem pred {P : X → Prop} (hz : P 0) (ha : ∀ ⦃x y⦄, P x → P y → P (x + y))
    (hs : ∀ ⦃x⦄, P x → ∀ a : 𝓡, P (a • x))
    (hl : ∀ ⦃u x r⦄, w.B x r → w.Lim u x → (∀ n, P (u n)) → P x) :
    Sealed w (fun x _ => P x) where
  zero := hz
  mono h _ := h
  add h := ha h
  smul h := hs h
  radial _ h := h _ (lt_add_one _)
  lim hx := hl hx

/-! ### The interpolation argument -/

open Matrix

private theorem closed (hb : Sealed w b) (hw : Laws w.B)
    (hx : w.B x r) (he : ∀ ε > 0, ∃ y, b y r ∧ w.B (x-y) ε) : b x r := by
  obtain ⟨_, _, he', he0⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  choose u hu hl using fun n => he _ (he' n)
  exact hb.lim hx (hw.lim he0 hl) hu

-- Along a chain of decaying steps, lift a tail estimate to the
-- stricter budget.
private theorem lock (hb : Sealed w b) (hw : Laws w.B)
    {s} (hs : DecayRate s) {u : ℕ → X}
    (hu : ∀ n, b (u (n+1) - u n) (s n))
    (hx : ∀ n, w.B (x - u n) (s n)) (n : ℕ) : b (x - u n) (s n) := by
  refine hb.closed hw (hx n) fun ε hε => ?_
  obtain ⟨m, hnm, hm⟩ := ((eventually_ge_atTop n).and (hs.tends.eventually (ge_mem_nhds hε))).exists
  refine ⟨_, hb.chain hs hu hnm, ?_⟩
  rw [sub_sub_sub_cancel_right]
  exact hw.mono (hx m) hm

-- Remove a power loss by taking the radius up to 1.
private theorem remove_power (hb : Laws b) (hr : 0 ≤ r) {k : ℕ}
    (inner : ∀ a : 𝓡, ‖a‖ < 1 → b (a^k • x) r) : b x r := by
  refine hb.radial hr fun s hs => ?_
  have ht : Tendsto (fun ρ : ℝ => (ρ^k)⁻¹ * r) (𝓝[<] 1) (𝓝 r) := by
    have h : Tendsto (fun ρ : ℝ => ρ) (𝓝[<] 1) (𝓝 1) := tendsto_id.mono_left nhdsWithin_le_nhds
    simpa only [one_pow, inv_one, one_mul] using
      ((h.pow k).inv₀ (pow_ne_zero _ one_ne_zero)).mul_const r
  have ht' : ∀ᶠ ρ : ℝ in 𝓝[<] 1, 0 < ρ ∧ ρ < 1 := Ioo_mem_nhdsLT one_pos
  obtain ⟨ρ, ⟨h0, h1⟩, hρ⟩ := (ht'.and (ht.eventually (ge_mem_nhds hs))).exists
  obtain ⟨a, ha⟩ := NormSurj.exists_eq (K := 𝓡) h0
  have ha0 := norm_pos_iff.mp (ha.symm ▸ h0)
  have h := hb.smul (inner a (ha.trans_lt h1)) ((a^k)⁻¹)
  rw [inv_smul_smul₀ (pow_ne_zero _ ha0), norm_inv, norm_pow, ha] at h
  exact hb.mono h hρ

-- Recover coefficients by interpolation on a subdisk.
private theorem coefficient (hb : Sealed w b) (hw : Laws w.B)
    {f : 𝓡 → X} {c : ℕ → X} (hr : 0 ≤ r)
    (hf : ∀ z, ‖z‖ < 1 → b (f z) r)
    (hc : ∀ k, w.B (c k) r)
    (he : ∀ z, ‖z‖ < 1 → ∀ n, w.B (f z - ∑ j ∈ range n, z^j • c j) (‖z‖^n * r))
    (k : ℕ) : b (c k) r := by
  refine remove_power hb.toLaws hr (k := k) fun a ha => ?_
  have hak : ‖a^k‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) ha.le
  refine hb.closed hw (hw.step hr (hc k) hak) fun ε hε => ?_
  -- Choose high enough interpolation order so tail error is below ε.
  have ht := (DecayRate.geom hr (norm_nonneg a) ha).tends
  obtain ⟨n, hn, hsmall⟩ := ((eventually_gt_atTop k).and (ht.eventually (ge_mem_nhds hε))).exists
  let u : Fin n → 𝓡 := fun i => i.val
  have hu : UnitNodes u := unitNodes_natCast.comp Fin.val_injective
  have hu' (i) : ‖u i * a‖ ≤ ‖a‖ := by
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hu.norm_le i)
  let l : Fin n := ⟨k, hn⟩
  refine ⟨∑ i, (vandermonde u)⁻¹ l i • f (u i * a), hb.sum hr (fun i _ => ?_), hw.symm ?_⟩
  · exact hb.step hr (hf _ ((hu' i).trans_lt ha)) (hu.norm_vandermonde_inv_le l i)
  · change w.B (_ - a^l.val • c l) ε
    rw [← hu.extract a c l, ← sum_sub_distrib]
    refine hw.sum hε.le fun i _ => ?_
    rw [← smul_sub]
    refine hw.step hε.le (hw.mono (he _ ((hu' i).trans_lt ha) n) ?_)
      (hu.norm_vandermonde_inv_le l i)
    exact (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) (hu' i) _) hr).trans hsmall

/-- Strengthening the budget. The plot test is unchanged. -/
theorem good (hw : w.Good) (hb : Sealed w b)
    (hi : ∀ ⦃x r⦄, b x r → w.B x r) : (w.restrict b).Good where
  toLaws := hb.toLaws
  plot_const := hw.plot_const
  plot_add := hw.plot_add
  plot_smul := hw.plot_smul
  plot_lim h hl := hw.plot_lim h fun z hz => lim_mono (hl z hz) hi
  complete {_} hd {_} h := by
    obtain ⟨x, hx⟩ := hw.complete hd (fun n => hi (h n))
    exact ⟨x, hb.lock hw.toLaws hd h hx⟩
  expand hr h h' := by
    obtain ⟨c, h0, hc, he⟩ := hw.expand hr h (fun z hz => hi (h' z hz))
    have hc' := hb.coefficient hw.toLaws hr h' hc he
    exact ⟨c, h0, hc', fun z hz =>
      hb.lock hw.toLaws (.geom hr (norm_nonneg z) hz) (hb.series hc' z) (he z hz)⟩

/-- Enhance a purse with the extra constraint. -/
theorem enhance (hw : w.Good) (hd : Sealed w d)
    (e : ∀ x r, b x r ↔ w.B x r ∧ d x r) : (w.restrict b).Good :=
  have h : Sealed w w.B := ⟨hw.toLaws, fun hx _ _ => hx⟩
  ((h.and hd).iff e).good hw fun _ _ hx => ((e _ _).mp hx).1

theorem upgrade (hw : w.Good) (hd : Sealed w d) (hC : 0 ≤ C)
    (e : ∀ x r, b x r ↔ w.B x (C*r) ∧ d x (C*r)) : (w.restrict b).Good :=
  repack ((hd.enhance hw (fun _ _ => Iff.rfl)).discount hC) e (fun _ => Iff.rfl)

end Sealed

omit [Scale] in
/-- Reading uniform convergence from a budget. -/
theorem uniform_of_lim {ι E : Type*} [NormedAddCommGroup E] {Ω : Set ι} {u : ℕ → ι → E} {x}
    (h : ∀ ε > 0, ∀ᶠ n in atTop, ∀ i ∈ Ω, ‖u n i - x i‖ ≤ ε) :
    TendstoUniformlyOn u x atTop Ω := by
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε he => ?_
  filter_upwards [h _ (half_pos he)] with n hn i hi
  rw [dist_comm, dist_eq_norm]
  exact (hn i hi).trans_lt (half_lt_self he)

/-! ## Ambient topology -/

variable [TopologicalSpace X] [TopologicalSpace Y]

/-- A good purse whose budget convergence implies ambient convergence.

E.g., for function spaces this is convenient when controlling
values everywhere (not for budgets ignoring off-domain values). -/
structure Firm (w : AnalyticGauge X) : Prop extends Good w where
  tends : ∀ ⦃u x⦄, w.Lim u x → Tendsto u atTop (𝓝 x)

theorem firm_std (E : Type*) [NormedAddCommGroup E] [NormedSpace 𝓡 E]
    [IsUltrametricDist E] [CompleteSpace E] : (std E).Firm :=
  ⟨good_std E, fun _ _ => std_lim.mp⟩

theorem Firm.prod (hw : w.Firm) (hv : v.Firm) : (w.prod v).Firm :=
  ⟨hw.toGood.prod hv.toGood, fun _ _ h =>
    (hw.tends (lim_prod h).1).prodMk_nhds (hv.tends (lim_prod h).2)⟩

theorem firm_pi {ι : Type*} {Z : ι → Type*} [∀ i, AddCommGroup (Z i)] [∀ i, Module 𝓡 (Z i)]
    [∀ i, TopologicalSpace (Z i)] {w : ∀ i, AnalyticGauge (Z i)} (hw : ∀ i, (w i).Firm) :
    (pi w).Firm :=
  ⟨good_pi fun i => (hw i).toGood, fun _ _ h =>
    tendsto_pi_nhds.mpr fun i => (hw i).tends fun _ he => (h _ he).mono fun _ hn => hn i⟩

theorem Firm.discount (hw : w.Firm) (hC : 0 ≤ C) : (w.discount C).Firm :=
  ⟨hw.toGood.discount hC, fun _ _ h => hw.tends (h.undiscount hw.toLaws)⟩

theorem Firm.restrict (hw : w.Firm) (hb : Sealed w b)
    (hi : ∀ ⦃x r⦄, b x r → w.B x r) : (w.restrict b).Firm :=
  ⟨hb.good hw.toGood hi, fun _ _ h => hw.tends (lim_mono h hi)⟩

theorem Firm.enhance (hw : w.Firm) (hd : Sealed w d)
    (e : ∀ x r, b x r ↔ w.B x r ∧ d x r) : (w.restrict b).Firm :=
  ⟨hd.enhance hw.toGood e, fun _ _ h => hw.tends (lim_mono h fun _ _ hx => ((e _ _).mp hx).1)⟩

/-- Upgrade a budget by a closed graph condition. In particular, the closure
check can allow varying radii and this takes care of the radial test. -/
theorem Firm.seal (hw : w.Firm)
    (zero : b 0 0)
    (mono : ∀ {x r s}, b x r → r ≤ s → b x s)
    (add : ∀ {x y r}, b x r → b y r → b (x + y) r)
    (smul : ∀ {x r}, b x r → ∀ a : 𝓡, b (a • x) (‖a‖ * r))
    (sub : ∀ ⦃x r⦄, b x r → w.B x r)
    (close : ∀ {u x t r}, (∀ n, b (u n) (t n)) → w.Lim u x → Tendsto t atTop (𝓝 r) → b x r) :
    (w.restrict b).Firm :=
  hw.restrict {
    zero, mono, add, smul
    radial {x r} _ h := by
      obtain ⟨t, _, gt, ht⟩ := exists_seq_strictAnti_tendsto r
      exact close (fun n => h _ (gt n)) (fun _ he =>
        .of_forall fun _ => hw.refl he.le) ht
    lim _ hl h := close h hl tendsto_const_nhds
  } sub

theorem Firm.repack (hw : w.Firm) (h : ∀ x r, w'.B x r ↔ w.B x r)
    (e : ∀ f, w'.Plot f ↔ w.Plot f) : w'.Firm :=
  (eq_of_iff h e).symm ▸ hw

end AnalyticGauge

/-! ## Slopes

Use an elementary one-variable notion that works uniformly
well for products and function spaces.
-/

variable [TopologicalSpace X] [TopologicalSpace Y]

/-- Derivative at zero, tested by difference quotients. -/
def HasSlope (f : 𝓡 → X) (v : X) : Prop :=
  Tendsto (slope f 0) (𝓝[≠] 0) (𝓝 v)

theorem hasSlope_hasDerivAt {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝓡 E]
    {f : 𝓡 → E} {v} : HasSlope f v ↔ HasDerivAt f v 0 :=
  hasDerivAt_iff_tendsto_slope.symm

theorem hasSlope_prod {f : 𝓡 → X × Y} {v} :
    HasSlope f v ↔ HasSlope (fun z => (f z).1) v.1 ∧ HasSlope (fun z => (f z).2) v.2 :=
  Prod.tendsto_iff ..

theorem hasSlope_pi {ι : Type*} {f : 𝓡 → ι → X} {v} :
    HasSlope f v ↔ ∀ i, HasSlope (fun z => f z i) (v i) :=
  tendsto_pi_nhds

variable {f g : 𝓡 → X} {v u : X}

theorem hasSlope_const (x : X) : HasSlope (fun _ => x) 0 := by
  refine tendsto_const_nhds.congr fun z => ?_
  rw [slope_def_module, sub_self, smul_zero]

theorem HasSlope.unique [T2Space X] (h : HasSlope f v) (k : HasSlope f u) : v = u :=
  tendsto_nhds_unique h k

theorem HasSlope.map (h : HasSlope f v)
    (L : X →ₗ[𝓡] Y) (hc : Continuous L) : HasSlope (fun z => L (f z)) (L v) :=
  (hc.continuousAt.tendsto.comp h).congr fun z => by
    simp only [Function.comp_apply, slope_def_module, map_smul, map_sub]

theorem HasSlope.congr (h : HasSlope f v) (e : g =ᶠ[𝓝 0] f) : HasSlope g v := by
  refine Tendsto.congr' ?_ h
  filter_upwards [e.filter_mono nhdsWithin_le_nhds] with z hz
  rw [slope_def_module, slope_def_module, hz, e.eq_of_nhds]

theorem hasSlope_smul (x : X) : HasSlope (fun z => z • x) x := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  rw [slope_def_module, zero_smul, sub_zero, sub_zero, inv_smul_smul₀ (show z ≠ 0 from hz)]

theorem HasSlope.add [ContinuousAdd X] (h : HasSlope f v) (k : HasSlope g u) :
    HasSlope (fun z => f z + g z) (v + u) :=
  (Tendsto.add h k).congr fun z => by
    rw [slope_def_module, slope_def_module, slope_def_module, ← smul_add, add_sub_add_comm]

theorem HasSlope.sub [IsTopologicalAddGroup X] (h : HasSlope f v) (k : HasSlope g u) :
    HasSlope (fun z => f z - g z) (v - u) :=
  (Tendsto.sub h k).congr fun z => by
    rw [slope_def_module, slope_def_module, slope_def_module, ← smul_sub, sub_sub_sub_comm]

theorem HasSlope.stretch [ContinuousConstSMul 𝓡 X] (h : HasSlope f v) (a : 𝓡) :
    HasSlope (fun z => f (z * a)) (a • v) := by
  by_cases ha : a = 0
  · simp only [ha, mul_zero, zero_smul]
    exact hasSlope_const _
  have h0 : Tendsto (fun z : 𝓡 => z) (𝓝[≠] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have ht : Tendsto (fun z => z * a) (𝓝[≠] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨by simpa only [zero_mul] using h0.mul_const a, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with z hz using mul_ne_zero hz ha
  refine ((Tendsto.comp h ht).const_smul a).congr fun z => ?_
  rw [Function.comp_apply, slope_def_module, slope_def_module, sub_zero, sub_zero,
    zero_mul, mul_inv_rev, mul_smul, smul_inv_smul₀ ha]

namespace AnalyticGauge.Firm

variable {w : AnalyticGauge X} {r : ℝ}

/-- Read a slope from a quadratic error estimate. -/
theorem slope (hw : w.Firm)
    (h : ∀ z : 𝓡, ‖z‖ < 1 → w.B (f z - f 0 - z • v) (‖z‖ ^ 2 * r)) :
    HasSlope f v := by
  refine tendsto_iff_seq_tendsto.mpr fun s hs => ?_
  have h₁ : Tendsto (fun n => ‖s n‖) atTop (𝓝 0) := by
    simpa only [norm_zero] using (hs.mono_right nhdsWithin_le_nhds).norm
  have h₂ := h₁.mul_const r
  rw [zero_mul] at h₂
  apply hw.tends
  intro ε he
  filter_upwards [hs.eventually self_mem_nhdsWithin, h₁.eventually (gt_mem_nhds one_pos),
    h₂.eventually (ge_mem_nhds he)] with n hn h' le
  change s n ≠ 0 at hn
  refine hw.mono ?_ le
  rw [Function.comp_apply, slope_def_module, sub_zero]
  have b := hw.smul (h _ h') (s n)⁻¹
  rwa [smul_sub, inv_smul_smul₀ hn, norm_inv, sq, mul_assoc, inv_mul_cancel_left₀
    (norm_ne_zero_iff.mpr hn)] at b

/-- The degree-one Cauchy estimate. A plot costing at most `r`
in differences has slope at cost `r` and quadratic remainder. -/
theorem linear (hw : w.Firm) (hr : 0 ≤ r) (hf : w.Plot f)
    (hb : ∀ z, ‖z‖ < 1 → w.B (f z - f 0) r) :
    ∃ v, HasSlope f v ∧ w.B v r ∧
      ∀ z : 𝓡, ‖z‖ < 1 → w.B (f z - f 0 - z • v) (‖z‖ ^ 2 * r) := by
  obtain ⟨v, hv, h⟩ := hw.linear_approx hr hf hb
  exact ⟨v, hw.slope h, hv, h⟩

end AnalyticGauge.Firm
end AnalyticBall

end

end OAI.Analysis.AsymptoticField

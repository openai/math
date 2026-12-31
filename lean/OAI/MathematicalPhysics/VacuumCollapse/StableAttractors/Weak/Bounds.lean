module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Weak.Valid
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Weak.Test
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.MicroCoords
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcParts
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobCBounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcHigher
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDivide
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcLineJet
import Mathlib.Data.Set.Finite.List
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobMassDiff
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Smooth action and uniform finite-order bounds

The uniform boundedness principle for tests supported in a fixed
compactum is proved here by reducing to the Banach space version.
Indeed any sequence of such tests sufficiently small (through increasing
orders) can be written as the image of unit vectors under a bounded linear
map from the space of bounded sequences. So if uniform estimates fail,
pick inputs this small witnessing failure (outputs unbounded), precompose
with the map, and contradict Banach-Steinhaus.

Differentiation of test actions is justified by these bounds; we also
obtain estimates for differentiated evaluations with finite order loss
on the test side, useful for tests depending on a large parameter.

For the parameter differentiation rule on moving tests:

* Differentiating with fixed tests gives a family satisfying the same
  properties. (For the action continuity, use uniform boundedness
  on the difference quotient.)
* We get continuity with moving tests directly by these estimates.
* Now justify the product rule along parameter lines: test difference
  quotient either side of zero fits in a single smooth family via divided
  differences of smooth functions. Use continuity with this family.
* Then bootstrap smoothness using continuous partials.

For integration of test families, we show a quadrature rule can approximate
simultaneously integration of test pairings and integration on the test
side (in as many derivatives as needed). Thus continuous functionals
commute with the integral.

See `Weak/Action` for user-facing API.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Weak

set_option autoImplicit false

open scoped Accelerate FastAdditive
open MeasureTheory
open scoped ContDiff

open Filter Topology

set_option linter.unusedSectionVars false -- finite dimensional setting throughout

variable {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FDReal E]
  [Axes E ι] [Fintype ι]
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FDReal V]
variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FDReal W]
variable {D S : Set E} {A : Type}

/-! ## Uniform boundedness -/

namespace Internal

section
variable {L : A → (E → V) → W}
open BoundedContinuousFunction

private theorem factor_tests (hc : IsCompact S) {f : ℕ → E → V} (t : ∀ n, Test S (f n))
    (h : ∀ n, CBd n (f n) ((1 / 2) ^ n)) :
    ∃ T : (ℕ →ᵇ ℝ) →ₗ[ℝ] (E → V),
      (∀ v, Test S (T v)) ∧
      (∀ m, ∃ C, ∀ v, CBd m (T v) (C * ‖v‖)) ∧
      ∀ n, ∃ v, ‖v‖ ≤ 1 ∧ T v = f n := by
  -- `v` maps to `∑' n, v n • f n`. This converges with finite-order bounds.
  have (m : ℕ) : ∃ b, Summable b ∧ ∀ n, CBd m (f n) (b n) := by
    choose r hr using fun n => (t n).cBd m
    refine ⟨fun n => if m ≤ n then (1 / 2) ^ n else r n, ?_, fun n => ?_⟩
    · exact (summable_congr_atTop ((eventually_ge_atTop m).mono fun _ hn => ite_eq_left hn)).mpr
        (summable_geometric_of_lt_one (by norm_num) (by norm_num))
    · dsimp only
      split
      · exact (h n).lower ‹_›
      · exact hr n
  choose b summ bd using this
  have scale (v : ℕ →ᵇ ℝ) m n :
      CBd m (fun x => v n • f n x) (‖v‖ * b m n) :=
    ((bd m n).const_smul (v n)).mono (mul_le_mul_of_nonneg_right
      (v.norm_coe_le_norm n) (bd m n).nonneg)
  have jet (v : ℕ →ᵇ ℝ) x : SumJet ⊤ (fun x n => v n • f n x) x :=
    sumJet_dominated univ_mem
      (fun n _ _ => ((t n).const_smul _).smooth.contDiffAt) (fun w _ =>
        ⟨_, (summ w.length).mul_left ‖v‖, fun n _ _ => (scale v _ n).bound w le_rfl _⟩)
  have summable (v : ℕ →ᵇ ℝ) x : Summable (fun n => v n • f n x) :=
    ((jet v x).abs [] le_top).of_norm
  let T : (ℕ →ᵇ ℝ) →ₗ[ℝ] (E → V) := {
    toFun := fun v x => ∑' n, v n • f n x
    map_add' v w := by
      funext x
      simp only [BoundedContinuousFunction.add_apply, add_smul, Pi.add_apply]
      exact (summable v x).tsum_add (summable w x)
    map_smul' r v := by
      funext x
      simp only [BoundedContinuousFunction.smul_apply, smul_assoc, Pi.smul_apply,
        RingHom.id_apply]
      exact (summable v x).tsum_const_smul _ }
  have reg v : ContDiff ℝ ∞ (T v) := contDiff_iff_contDiffAt.mpr fun x => (jet v x).reg
  refine ⟨T, ?_, ?_, ?_⟩
  · refine fun v => Test.of_supp (reg v) hc (Set.Subset.refl _) fun x hx => ?_
    by_contra hxs
    have z n : f n x = 0 := by_contra fun hne => hxs ((t n).mem hne)
    exact hx (by change (∑' n, v n • f n x) = 0; simp [z])
  · refine fun m => ⟨∑' n, b m n, fun v =>
      ⟨(reg v).of_le (WithTop.coe_le_coe.mpr le_top), fun w hw x => ?_⟩⟩
    change ‖pds w (fun x => ∑' n, v n • f n x) x‖ ≤ _
    rw [(jet v x).pds w le_top, mul_comm, ← tsum_mul_left]
    exact (norm_tsum_le_tsum_norm ((jet v x).abs w le_top)).trans
      (Summable.tsum_le_tsum (fun n => (scale v m n).bound w hw x)
        ((jet v x).abs w le_top) ((summ m).mul_left _))
  · intro n
    have hδ (k : ℕ) : ‖if k = n then (1 : ℝ) else 0‖ ≤ 1 := by split <;> simp
    refine ⟨ofNormedAddCommGroupDiscrete _ _ hδ,
      (BoundedContinuousFunction.norm_le zero_le_one).mpr hδ, ?_⟩
    funext x
    change (∑' k, (if k = n then (1 : ℝ) else 0) • f k x) = _
    simp

/-- Pointwise-bounded families of actions have uniform finite-order bounds. -/
theorem uniform_bound
    (h : ∀ a, Action D (L a))
    (hc : IsCompact S) (hs : S ⊆ D)
    (hb : ∀ ⦃φ⦄, Test S φ → ∃ C, ∀ a, ‖L a φ‖ ≤ C) :
    Equibounded S L := by
  by_contra hno
  unfold Equibounded at hno
  push Not at hno
  -- Failure of the conclusion gives arbitrarily small inputs with arbitrarily
  -- big outputs; pick a sequence of inputs to apply the factorization lemma.
  have big (n : ℕ) {δ M : ℝ} (hd : 0 < δ) (hm : 0 < M) :
      ∃ f, Test S f ∧ CBd n f δ ∧ ∃ a, M < ‖L a f‖ := by
    obtain ⟨φ, t, r, b, a, ha⟩ := hno n (M / δ) (by positivity)
    have hr : 0 < r := by
      by_contra! hle
      have : φ = 0 := funext fun x => norm_le_zero_iff.mp ((b.le x).trans hle)
      rw [this, (h a).toTestLinear.zero, norm_zero] at ha
      exact ha.not_ge (mul_nonneg (by positivity) b.nonneg)
    have d : 0 < δ / r := div_pos hd hr
    refine ⟨_, t.const_smul (δ / r), (b.const_smul _).mono ?_, a, ?_⟩
    · rw [Real.norm_eq_abs, abs_of_pos d, div_mul_cancel₀ _ hr.ne']
    · rw [(h a).smul (t.mono hs), norm_smul, Real.norm_eq_abs, abs_of_pos d]
      exact lt_of_eq_of_lt (by field_simp) (mul_lt_mul_of_pos_left ha d)
  choose f t b large using fun n => big n (δ := (1 / 2) ^ n) (M := n + 1)
    (by positivity) (by positivity)
  obtain ⟨T, ht, hbT, pulse⟩ := factor_tests hc t b
  -- Precompose with `T` and apply Banach-Steinhaus.
  let U (a : A) : (ℕ →ᵇ ℝ) →ₗ[ℝ] W := {
    toFun := fun v => L a (T v)
    map_add' v w := by rw [map_add, (h a).add ((ht v).mono hs) ((ht w).mono hs)]
    map_smul' r v := by rw [map_smul, (h a).smul ((ht v).mono hs)]; rfl }
  have bd (a : A) : ∃ K, ∀ v, ‖U a v‖ ≤ K * ‖v‖ := by
    obtain ⟨m, C, _, he⟩ := (h a).bd hc hs
    obtain ⟨B, hB⟩ := hbT m
    exact ⟨C * B, fun v => (he (ht v) (hB v) ()).trans_eq (mul_assoc ..).symm⟩
  let G (a : A) := (U a).mkContinuousOfExistsBound (bd a)
  obtain ⟨C, hC⟩ := banach_steinhaus (g := G) fun v => hb (ht v)
  obtain ⟨n, hn⟩ := exists_nat_gt C
  obtain ⟨v, hv, ev⟩ := pulse n
  obtain ⟨a, ha⟩ := large n
  rw [← ev] at ha
  exact (not_lt_of_ge ((G a).le_opNorm v)) <|
    calc ‖G a‖ * ‖v‖
      _ ≤ ‖G a‖ := mul_le_of_le_one_right (norm_nonneg (G a)) hv
      _ ≤ C := hC a
      _ < n + 1 := hn.trans (lt_add_one _)
      _ < ‖G a v‖ := ha

end

theorem limit_bound {F : ℕ → (E → V) → W} {T : (E → V) → W}
    (h : ∀ n, Action D (F n))
    (ht : ∀ ⦃φ⦄, Test D φ → Tendsto (fun n => F n φ) atTop (𝓝 (T φ))) :
    Action D T ∧ ∀ ⦃S⦄, IsCompact S → S ⊆ D → Equibounded S F := by
  have he ⦃S⦄ (hc : IsCompact S) (hs : S ⊆ D) : Equibounded S F :=
    uniform_bound h hc hs fun _ t => by
      obtain ⟨C, b⟩ := (ht (t.mono hs)).norm.bddAbove_range
      exact ⟨C, fun n => b ⟨n, rfl⟩⟩
  refine ⟨⟨TestLinear.limit (fun n => (h n).toTestLinear) ht, fun {S} hc hs => ?_⟩, he⟩
  obtain ⟨m, C, pos, b⟩ := he hc hs
  exact ⟨m, C, pos, fun _ t _ g _ => le_of_tendsto (ht (t.mono hs)).norm
    (Eventually.of_forall (b t g))⟩

end Internal
open Internal

/-! ## Action rules -/

variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FDReal Z]
section
variable {L M : (E → V) → W}

theorem Action.sub (h : Action D L) (g : Action D M) : Action D (fun φ => L φ - M φ) where
  add t t' := by rw [h.add t t', g.add t t']; abel
  smul t r := by rw [h.smul t r, g.smul t r, smul_sub]
  bd hc hs := by
    obtain ⟨m, C, ph, bh⟩ := h.bd hc hs
    obtain ⟨n, B, pg, bg⟩ := g.bd hc hs
    refine ⟨max m n, C + B, add_pos ph pg, fun _ t _ b _ => ?_⟩
    rw [add_mul]
    exact (norm_sub_le ..).trans (add_le_add
      (bh t (b.lower (le_max_left ..)) ()) (bg t (b.lower (le_max_right ..)) ()))

theorem Action.post (h : Action D L) (c : W →L[ℝ] Z) :
    Action D (fun φ => c (L φ)) where
  add t t' := by rw [h.add t t', map_add]
  smul t r := by rw [h.smul t r, map_smul]
  bd hc hs := by
    obtain ⟨m, C, p, b⟩ := h.bd hc hs
    refine ⟨m, (‖c‖ + 1) * C, by positivity, fun _ t _ bφ _ => ?_⟩
    rw [mul_assoc]
    exact (c.le_opNorm _).trans (mul_le_mul (le_add_of_nonneg_right zero_le_one)
      (b t bφ ()) (norm_nonneg _) (by positivity))

theorem Action.pull {T : (E → W) → Z} (h : Action D T) (c : V →L[ℝ] W) :
    Action D (fun f => T (fun y => c (f y))) where
  toTestLinear := h.toTestLinear.pull c
  bd hc hs := by
    obtain ⟨m, C, pos, b⟩ := h.bd hc hs
    refine ⟨m, C * (‖c‖ + 1), by positivity, fun _ t _ bd _ => ?_⟩
    rw [mul_assoc]
    exact (b (t.clm c) (bd.clm c) ()).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) bd.nonneg) pos.le)

variable [MeasureSpace E] [BorelSpace E] [IsAxesVolume E]

theorem Internal.action_opProbe {f : E → V} (h : COn ⊤ f D) :
    Action D (opProbe (W := W) f) where
  toTestLinear := opProbe_linear h
  bd {K} hc hs := by
    have := IsAxesVolume.haar E
    have cont : ContinuousOn f K := fun y hy => (h y (hs hy)).continuousAt.continuousWithinAt
    obtain ⟨C, b⟩ := hc.exists_bound_of_continuousOn cont
    refine ⟨0, max C 0 * volume.real K + 1, by positivity, fun θ t r bd _ => ?_⟩
    change ‖∫ y, θ y (f y)‖ ≤ _
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := K) (by
      intro y hy
      have z : θ y = 0 := by_contra fun ne => hy (t.mem ne)
      simp [z])]
    calc
      _ ≤ (r * max C 0) * volume.real K :=
        norm_setIntegral_le_of_norm_le_const hc.measure_lt_top (fun y hy =>
          ((θ y).le_opNorm _).trans (mul_le_mul (bd.le y)
            ((b y hy).trans (le_max_left ..)) (norm_nonneg _) bd.nonneg))
      _ = max C 0 * volume.real K * r := by rw [mul_assoc, mul_comm r]
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) bd.nonneg

end

/-! ## Differentiation on fixed tests -/

variable {P κ : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FDReal P]
  [Axes P κ] [Fintype κ]
variable {s R : Set P} {p : P}

theorem UniformOn.pd {f : A → P → W} (h : UniformOn s f) (i : κ) :
    UniformOn s (fun a => pd i (f a)) where
  smooth a := (h.smooth a).pd i le_top
  bd hc hs w := by
    obtain ⟨C, b⟩ := h.bd hc hs (w ++ [i])
    simp only [pds_append] at b
    exact ⟨C, b⟩

variable {L : A → P → (E → V) → W}

theorem ParamAction.bounded (h : ParamAction s D L)
    (hc : IsCompact R) (hs : R ⊆ s) (hS : IsCompact S) (hd : S ⊆ D) :
    Equibounded S (fun ap : A × R => L ap.1 ap.2) :=
  uniform_bound (fun ap => h.action ap.1 (hs ap.2.property)) hS hd fun _ t => by
    obtain ⟨C, b⟩ := (h.uniform (t.mono hd)).bd hc hs []
    exact ⟨C, fun ap => b ap.1 _ ap.2.property⟩

private theorem line_tendsto (p v : P) :
    Tendsto (fun t : ℝ => p + t • v) (𝓝 0) (𝓝 p) := by
  have c : Continuous (fun t : ℝ => p + t • v) :=
    continuous_const.add (continuous_id'.smul continuous_const)
  simpa using c.tendsto 0

/-- The derivative family (on fixed tests); same bounds hypothesis. -/
theorem ParamAction.pd (h : ParamAction s D L) (hs : IsOpen s) (i : κ) :
    ParamAction s D (fun a p φ => pd i (fun q => L a q φ) p) where
  uniform t := (h.uniform t).pd i
  action a {p} hp := by
    have ev : ∀ᶠ t : ℝ in 𝓝[≠] 0, p + t • axis P i ∈ s :=
      (line_tendsto p (axis P i)).mono_left nhdsWithin_le_nhds (hs.mem_nhds hp)
    obtain ⟨t, ht, ht'⟩ := exists_seq_forall_of_frequently ev.frequently
    refine (limit_bound (fun n =>
      ((h.action a (ht' n)).sub (h.action a hp)).post
        (ContinuousLinearMap.lsmul ℝ ℝ (t n)⁻¹)) (fun _ g => ?_)).1
    have d := ((h.uniform g).smooth a p hp).diff le_top
    exact (d.hasFDerivAt.hasLineDerivAt (axis P i)).tendsto_slope_zero.comp ht

/-! ## Moving tests -/

variable {φ : P × E → V}

theorem TestFamily.localize (h : TestFamily s D φ) :
    ∃ S, IsCompact S ∧ S ⊆ D ∧ TestFamily s S φ := by
  obtain ⟨S, c, d, e⟩ := h.supp
  exact ⟨S, c, d, h.smooth, S, c, Set.Subset.rfl, e⟩

theorem TestFamily.mono (h : TestFamily s D φ) (hs : D ⊆ S) : TestFamily s S φ := by
  obtain ⟨B, c, d, e⟩ := h.supp
  exact ⟨h.smooth, B, c, d.trans hs, e⟩

theorem Test.cb {f : E → V} (h : Test S f) {m : ℕ} {C : ℝ} (hC : 0 ≤ C)
    (b : ∀ w : List ι, w.length ≤ m → ∀ y ∈ S, ‖StableAttractors.pds w f y‖ ≤ C) :
    CBd m f C := by
  refine ⟨h.smooth.of_le ?_, fun w hw y => ?_⟩
  · exact_mod_cast (show (m : ℕ∞) ≤ ⊤ from le_top)
  · by_cases e : StableAttractors.pds w f y = 0
    · simpa only [e, norm_zero] using hC
    exact b w hw y ((h.pds w).mem e)

include κ in
theorem TestFamily.cb_zero (h : TestFamily s D φ) (hp : s ∈ 𝓝 p)
    (hz : (fun y => φ (p, y)) = 0) (m : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ q in 𝓝 p, CBd m (fun y => φ (q, y)) ε := by
  obtain ⟨S, c, -, hS⟩ := h.localize
  have rwSlice (w : List ι) {q : P} (hq : q ∈ s) (y : E) :=
    pds_right w ((h.smooth (q, y) ⟨hq, trivial⟩).lower le_top)
  have ev (w : List ι) :
      ∀ᶠ q in 𝓝 p, ∀ y ∈ S, ‖pds (w.map Sum.inr) φ (q, y)‖ ≤ ε := by
    refine c.eventually_forall_of_forall_eventually fun y _ => ?_
    have hps := mem_of_mem_nhds hp
    have d := ((h.smooth (p, y) ⟨hps, trivial⟩).pds (l := 0) (w.map Sum.inr) le_top).continuousAt
    have b : ‖pds (w.map Sum.inr) φ (p, y)‖ < ε := by
      rw [← rwSlice w hps, hz]
      change ‖pds w (fun _ : E => (0 : V)) y‖ < ε
      simpa [pds_zero]
    exact d.norm.tendsto.eventually (ge_mem_nhds b)
  filter_upwards [hp, (eventually_all_finite (List.finite_length_le ι m)).mpr
    (fun w _ => ev w)] with q hq b
  refine (hS.test hq).cb hε.le fun w hw y hy => ?_
  rw [rwSlice w hq]
  exact b w hw y hy

include κ in
theorem TestFamily.cb_sub (h : TestFamily s D φ) (hp : s ∈ 𝓝 p)
    (m : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ q in 𝓝 p, CBd m ((fun y => φ (q, y)) - (fun y => φ (p, y))) ε := by
  have hps := mem_of_mem_nhds hp
  have g : TestFamily s D (fun z => φ z - φ (p, z.2)) := by
    obtain ⟨S, c, d, e⟩ := h.supp
    refine ⟨fun z hz => (h.smooth z hz).sub ((h.test hps).smooth.contDiffAt.comp z
      contDiffAt_snd), S, c, d, fun q hq y hy => ?_⟩
    by_contra hn
    have z r (hr : r ∈ s) : φ (r, y) = 0 := by_contra fun hne => hn (e r hr y hne)
    exact hy (by simp [z p hps, z q hq])
  exact g.cb_zero hp (funext fun _ => sub_self _) m hε

private theorem ParamAction.eval_tendsto {Q τ : Type}
    [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FDReal Q]
    [Axes Q τ] [Fintype τ]
    (h : ParamAction s D L) (hp : s ∈ 𝓝 p)
    {ψ : Q × E → V} {t : Set Q} {q : Q} (g : TestFamily t D ψ) (hq : t ∈ 𝓝 q)
    (a : A) :
    ContinuousAt (fun z : P × Q => L a z.1 (fun y => ψ (z.2, y))) (p, q) := by
  let f r y := ψ (r, y)
  obtain ⟨S, c, d, g'⟩ := g.localize
  obtain ⟨K, k, hK, ks⟩ := exists_compact_subset isOpen_interior
    (mem_interior_iff_mem_nhds.mpr hp)
  replace hK := mem_interior_iff_mem_nhds.mp hK
  replace ks := ks.trans interior_subset
  obtain ⟨m, C, pos, b⟩ := h.bounded k ks c d
  have diff : Tendsto (fun z : P × Q => L a z.1 (f z.2 - f q)) (𝓝 (p, q)) (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨δ, hd, hd'⟩ := exists_between (div_pos hε pos)
    filter_upwards [continuousAt_fst hK, continuousAt_snd hq,
      continuousAt_snd.tendsto.eventually (g.cb_sub hq m hd)] with z hz ht bφ
    rw [dist_zero_right]
    have bound := b ((g'.test ht).sub (g'.test (mem_of_mem_nhds hq))) bφ (a, ⟨_, hz⟩)
    exact bound.trans_lt ((lt_div_iff₀' pos).mp hd')
  have base : Tendsto (fun z : P × Q => L a z.1 (f q)) (𝓝 (p, q)) (𝓝 (L a p (f q))) :=
    ((h.uniform (g.test (mem_of_mem_nhds hq))).smooth a p
      (mem_of_mem_nhds hp)).continuousAt.tendsto.comp continuousAt_fst
  have tot := diff.add base
  rw [zero_add] at tot
  refine tot.congr' ?_
  filter_upwards [continuousAt_fst hp, continuousAt_snd hq] with z hz ht
  change L a z.1 (f z.2 - f q) + _ = L a z.1 (f z.2)
  rw [(h.action a hz).toTestLinear.sub (g.test ht) (g.test (mem_of_mem_nhds hq)), sub_add_cancel]

/-- Smooth family for test difference quotient (along the `i`-axis). -/
private theorem TestFamily.line (h : TestFamily s D φ) (hs : IsOpen s)
    (hp : p ∈ s) (i : κ) :
    let v := axis P i
    let t := {r : ℝ | p + r • v ∈ s}
    ∃ ψ, TestFamily t D ψ ∧
      (∀ y, ψ (0, y) = StableAttractors.pd i (fun q => φ (q, y)) p) ∧
      ∀ r y, φ (p + r • v, y) - φ (p, y) = r • ψ (r, y) := by
  intro v t
  let ψ (z : ℝ × E) := slopeAt φ (p, z.2) (v, 0) z.1
  have shift (r : ℝ) (y : E) : (p, y) + r • (v, (0 : E)) = (p + r • v, y) := by
    simp [Prod.smul_mk, Prod.mk_add_mk]
  have zero y : ψ (0, y) = StableAttractors.pd i (fun q => φ (q, y)) p := by
    simp only [ψ, slopeAt_zero]
    exact (fderiv_left ((h.smooth (p, y) ⟨hp, trivial⟩).diff le_top) _).symm
  have e (r : ℝ) y : r • ψ (r, y) = φ (p + r • v, y) - φ (p, y) := by
    simp only [ψ, smul_slopeAt, shift]
  refine ⟨ψ, ⟨fun z hz => ?_, ?_⟩, zero, fun r y => (e r y).symm⟩
  · exact contDiffAt_slopeAt (contDiffAt_const.prodMk contDiffAt_snd)
      contDiffAt_const contDiffAt_fst
      ((h.smooth _ ⟨hp, trivial⟩).lower le_top)
      (by rw [shift]; exact (h.smooth (p + z.1 • v, z.2) ⟨hz.1, trivial⟩).lower le_top)
  · obtain ⟨S, c, d, g⟩ := h.localize
    refine ⟨S, c, d, fun r hr y hy => ?_⟩
    rcases eq_or_ne r 0 with rfl | hn
    · rw [zero] at hy
      exact ((g.pd hs i).test hp).mem hy
    have nd := smul_ne_zero hn hy
    rw [e] at nd
    exact ((g.test (show p + r • v ∈ s from hr)).sub (g.test hp)).mem nd

/-! ### The action on a moving test family -/

namespace Internal

def act (L : A → P → (E → V) → W) (φ : P × E → V) (a : A) (p : P) :=
  L a p (fun y => φ (p, y))

def actPd (L : A → P → (E → V) → W) (i : κ) (a : A) (p : P) (f : E → V) :=
  pd i (fun q => L a q f) p

def testPd (φ : P × E → V) (i : κ) (z : P × E) :=
  pd i (fun q => φ (q, z.2)) z.1

private theorem line_act (h : ParamAction s D L) (hs : IsOpen s)
    (g : TestFamily s D φ) (a : A) (hp : p ∈ s) (i : κ) :
    HasLineDerivAt ℝ (act L φ a)
      (act (actPd L i) φ a p + act L (testPd φ i) a p) p (axis P i) := by
  obtain ⟨ψ, t, z, e⟩ := g.line hs hp i
  let q (r : ℝ) := p + r • axis P i
  have ht := hs.mem_nhds hp
  have tq := line_tendsto p (axis P i)
  have mv : Tendsto (fun r => L a (q r) (fun y => ψ (r, y))) (𝓝[≠] 0)
      (𝓝 (act L (testPd φ i) a p)) := by
    have u := (h.eval_tendsto ht t (tq ht) a).tendsto.comp (tq.prodMk_nhds tendsto_id)
    simp only [z] at u
    exact u.mono_left nhdsWithin_le_nhds
  have df := ((h.uniform (g.test hp)).smooth a p hp).diff le_top
  refine hasLineDerivAt_iff_tendsto_slope_zero.mpr
    (((df.hasFDerivAt.hasLineDerivAt _).tendsto_slope_zero.add mv).congr' ?_)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (tq ht)] with r hn hr
  have exp : (fun y => φ (q r, y)) =
      (fun y => φ (p, y)) + r • (fun y => ψ (r, y)) :=
    funext fun y => sub_eq_iff_eq_add'.mp (e r y)
  change _ = r⁻¹ • (L a (q r) (fun y => φ (q r, y)) - _)
  have b := h.action a (show q r ∈ s from hr)
  rw [exp, b.add (g.test hp) ((t.test hr).const_smul _), b.smul (t.test hr),
    add_sub_right_comm, smul_add, inv_smul_smul₀ (show r ≠ 0 from hn)]
  rfl

private theorem cOn_of_lines {f : P → W} {d : κ → P → W} (hs : IsOpen s)
    (line : ∀ i p, p ∈ s → HasLineDerivAt ℝ f (d i p) p (axis P i))
    {n : ℕ} (h : ∀ i, COn n (d i) s) :
    COn (n + 1) f s := by
  let c (i : κ) := ContinuousLinearMap.smulRightL ℝ P W (Axes.coord i)
  have df p (hp : p ∈ s) : HasFDerivAt f (∑ i, c i (d i p)) p :=
    hasFDeriv_of_line (fun i => eventually_of_mem (hs.mem_nhds hp) (line i))
      (fun i => (h i p hp).continuousAt)
  intro p hp
  apply contDiffAt_succ_iff_hasFDerivAt.mpr
  exact ⟨_, ⟨_, hs.mem_nhds hp, df⟩, ContDiffAt.sum (fun i _ => (h i p hp).clm (c i))⟩

/-- Smooth action with moving tests. -/
theorem smooth_act (h : ParamAction s D L) (hs : IsOpen s) (g : TestFamily s D φ)
    (a : A) : COn ⊤ (act L φ a) s := by
  suffices ∀ n : ℕ, COn n (act L φ a) s by
    exact fun p hp => contDiffAt_infty.mpr fun n => this n p hp
  intro n
  induction n generalizing L φ with
  | zero =>
    have c : ContinuousOn (act L φ a) s := fun p hp =>
      ((h.eval_tendsto (hs.mem_nhds hp) g (hs.mem_nhds hp) a).tendsto.comp
        (tendsto_id.prodMk_nhds tendsto_id)).mono_left nhdsWithin_le_nhds
    exact fun p hp => contDiffAt_zero.mpr ⟨_, hs.mem_nhds hp, c⟩
  | succ n ih =>
    exact cOn_of_lines hs (fun i p hp => line_act h hs g a hp i) (fun i p hp =>
      (ih (h.pd hs i) g p hp).add (ih h (g.pd hs i) p hp))

/-- Product rule (full derivatives). -/
theorem pd_act (h : ParamAction s D L) (hs : IsOpen s) (g : TestFamily s D φ)
    (a : A) (hp : p ∈ s) (i : κ) :
    pd i (act L φ a) p = act (actPd L i) φ a p + act L (testPd φ i) a p :=
  (((smooth_act h hs g a p hp).diff le_top).hasFDerivAt.hasLineDerivAt
    (axis P i)).unique (line_act h hs g a hp i)

private theorem snoc_act (h : ParamAction s D L) (hs : IsOpen s) (g : TestFamily s D φ)
    (a : A) (hp : p ∈ s) (w : List κ) (i : κ) :
    pds (w ++ [i]) (act L φ a) p = pds w (act (actPd L i) φ a) p +
      pds w (act L (testPd φ i) a) p := by
  have left : ParamAction s D (actPd L i) := h.pd hs i
  have right : TestFamily s D (testPd φ i) := g.pd hs i
  rw [pds_append, ← pds_add w ((smooth_act left hs g a p hp).lower le_top)
    ((smooth_act h hs right a p hp).lower le_top)]
  exact pds_congr w (eventually_of_mem (hs.mem_nhds hp) fun _ hq => pd_act h hs g a hq i)

/-- Finite loss estimate at the current parameter, from the parameter jet
of the test through order `w.length`. -/
theorem act_bound (h : ParamAction s D L) (hs : IsOpen s)
    (hc : IsCompact R) (hr : R ⊆ s) (hS : IsCompact S) (hd : S ⊆ D) (w : List κ) :
    ∃ m C, 0 < C ∧ ∀ ⦃φ⦄, TestFamily s S φ →
      ∀ (a : A), ∀ p ∈ R, ∀ ⦃b⦄, (∀ v : List κ, v.length ≤ w.length → CBd m (cut φ v p) b) →
        ‖pds w (act L φ a) p‖ ≤ C * b := by
  induction w using List.reverseRecOn generalizing L with
  | nil =>
    obtain ⟨m, C, pos, bd⟩ := h.bounded hc hr hS hd
    exact ⟨m, C, pos, fun _ g a p hp _ b => bd (g.test (hr hp)) (b [] le_rfl) (a, ⟨p, hp⟩)⟩
  | append_singleton w i ih =>
    have left : ParamAction s D (actPd L i) := h.pd hs i
    obtain ⟨m, C, pC, bL⟩ := ih left
    obtain ⟨n, B, pB, bR⟩ := ih h
    refine ⟨max m n, C + B, add_pos pC pB, fun φ g a p hp r b => ?_⟩
    rw [snoc_act h hs (g.mono hd) a (hr hp), add_mul]
    have right : TestFamily s S (testPd φ i) := g.pd hs i
    refine (norm_add_le ..).trans (add_le_add (bL g a p hp ?_) (bR right a p hp ?_))
    · exact fun v hv => (b v (hv.trans (by simp))).lower (le_max_left ..)
    · intro v hv
      have e : cut φ (v ++ [i]) p = cut (testPd φ i) v p := by
        funext y
        rw [cut, pds_append]
        rfl
      rw [← e]
      exact (b _ (by simpa)).lower (le_max_right ..)

theorem simultaneous {I : Type} {P : I → ℝ → Prop} {s : Set I} (hs : s.Finite)
    (mono : ∀ i, Monotone (P i)) (h : ∀ i ∈ s, ∃ C, P i C) :
    ∃ C, 0 < C ∧ ∀ i ∈ s, P i C := by
  have : Finite s := hs
  choose C b using fun i : s => h i i.property
  obtain ⟨B, hi⟩ := (Set.finite_range C).bddAbove
  exact ⟨max B 1, lt_of_lt_of_le zero_lt_one (le_max_right ..), fun i hi' =>
    mono i ((hi (Set.mem_range_self _)).trans (le_max_left ..)) (b ⟨i, hi'⟩)⟩

end Internal

theorem uniform_fixed {f : P → V} (h : COn ⊤ f s) :
    UniformOn s (fun _ : A => f) where
  smooth _ := h
  bd {R} hc hs w := by
    have c : ContinuousOn (pds w f) R :=
      fun x hx => ((h x (hs hx)).pds (l := 0) w le_top).continuousAt.continuousWithinAt
    obtain ⟨C, b⟩ := hc.exists_bound_of_continuousOn c
    exact ⟨C, fun _ => b⟩

theorem UniformOn.bd_many {f : A → P → V} (h : UniformOn s f)
    (hc : IsCompact R) (hr : R ⊆ s) (m : ℕ) :
    ∃ C, 0 < C ∧ ∀ w : List κ, w.length ≤ m → ∀ a, ∀ p ∈ R, ‖pds w (f a) p‖ ≤ C :=
  simultaneous (List.finite_length_le κ m)
    (fun _ _ _ le b a p hp => (b a p hp).trans le) (fun w _ => h.bd hc hr w)

include κ in
theorem TestFamily.cb_bound (h : TestFamily s D φ)
    (hc : IsCompact R) (hr : R ⊆ s) (m : ℕ) :
    ∃ C, ∀ p ∈ R, CBd m (fun y => φ (p, y)) C := by
  obtain ⟨S, c, -, g⟩ := h.localize
  obtain ⟨C, pos, b⟩ := (uniform_fixed (A := Unit) h.smooth).bd_many (hc.prod c)
    (Set.prod_mono hr (Set.subset_univ _)) m
  refine ⟨C, fun p hp => (g.test (hr hp)).cb pos.le fun w hw y hy => ?_⟩
  rw [pds_right w ((h.smooth (p, y) ⟨hr hp, trivial⟩).lower le_top)]
  exact b _ (by simpa) () _ ⟨hp, hy⟩

theorem TestFamily.jet_bound (h : TestFamily s D φ) (hs : IsOpen s)
    (hc : IsCompact R) (hr : R ⊆ s) (m n : ℕ) :
    ∃ C, 0 < C ∧ ∀ v : List κ, v.length ≤ n → ∀ p ∈ R, CBd m (Weak.cut φ v p) C :=
  simultaneous (List.finite_length_le κ n)
    (fun _ _ _ le b p hp => (b p hp).mono le) (fun v _ => (h.cut hs v).cb_bound hc hr m)

theorem Action.constFamily {T : (E → V) → W} (h : Action D T) :
    ParamAction s D (fun _ : A => fun _ => T) where
  action _ _ _ := h
  uniform _ := uniform_fixed fun _ _ => CAt.const _

/-! ## Integration over a compact parameter set -/

section
variable [MeasurableSpace P] [BorelSpace P] {μ : Measure P} [IsFiniteMeasureOnCompacts μ]

/-- Error estimate for a quadrature rule built from a finite partition.
`L` will be either the action of interest, or a derivative evaluation. -/
private theorem quadrature {f : P → E → V} (hc : IsCompact R)
    (t : ∀ p ∈ R, Test S (f p))
    {s : Finset R} {χ : R → P → ℝ}
    (hχ : ∀ i, Continuous (χ i)) (hn : ∀ i p, 0 ≤ χ i p)
    (h1 : ∀ p ∈ R, ∑ i ∈ s, χ i p = 1)
    {L : (E → V) → W} (h : TestLinear S L)
    (hi : IntegrableOn (fun p => L (f p)) R μ) {ε : ℝ}
    (osc : ∀ i, ∀ p ∈ R, χ i p ≠ 0 → ‖L (f p - f i)‖ ≤ ε) :
    ‖(∫ p in R, L (f p) ∂μ) - L (∑ i ∈ s, (∫ p in R, χ i p ∂μ) • f i)‖ ≤ ε * μ.real R := by
  let g (i : R) p := χ i p • L (f i)
  have ig i : IntegrableOn (g i) R μ :=
    ((hχ i).smul continuous_const).continuousOn.integrableOn_compact hc
  have q : L (∑ i ∈ s, (∫ p in R, χ i p ∂μ) • f i) = ∫ p in R, ∑ i ∈ s, g i p ∂μ := by
    rw [h.sum (s := s) (f := fun i => (∫ p in R, χ i p ∂μ) • f i)
      (fun i _ => (t i i.property).const_smul _), integral_finsetSum s (fun i _ => ig i)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [h.smul (t i i.property), ← integral_smul_const]
  rw [q, ← integral_sub hi (integrable_finsetSum s (fun i _ => ig i))]
  refine norm_setIntegral_le_of_norm_le_const hc.measure_lt_top fun p hp => ?_
  have pf : L (f p) = ∑ i ∈ s, χ i p • L (f p) := by
    rw [← Finset.sum_smul, h1 p hp, one_smul]
  rw [pf, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ i ∈ s, χ i p * ε := by
      refine (norm_sum_le ..).trans (Finset.sum_le_sum fun i _ => ?_)
      dsimp only [g]
      rw [← smul_sub, ← h.sub (t p hp) (t i i.property), norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (hn i p)]
      by_cases z : χ i p = 0
      · simp [z]
      exact mul_le_mul_of_nonneg_left (osc i p hp z) (hn i p)
    _ = ε := by rw [← Finset.sum_mul, h1 p hp, one_mul]

theorem Test.at_order {f : E → V} (h : Test D f) {m : ℕ∞} {x} : CAt m f x :=
  CAt.lower h.smooth.contDiffAt le_top

theorem testLinear_pds (w : List ι) (x : E) :
    TestLinear S (fun f : E → V => pds w f x) where
  add h g := pds_add w h.at_order g.at_order
  smul h r := pds_clm (ContinuousLinearMap.lsmul ℝ ℝ r) w h.at_order

include κ in
/-- Integration in a parameter set commutes with test action. -/
theorem Action.integral_compact {T : (E → V) → W} (h : Action D T) (hs : IsOpen s)
    (g : TestFamily s D φ) (hc : IsCompact R) (hr : R ⊆ s) :
    (∫ p in R, T (fun y => φ (p, y)) ∂μ) = T (fun y => ∫ p in R, φ (p, y) ∂μ) := by
  let f p y := φ (p, y)
  let F y := ∫ p in R, f p y ∂μ
  obtain ⟨S, c, d, g'⟩ := g.localize
  -- `F`, like each `f p`, is a test on `S`.
  have t p (hp : p ∈ R) : Test S (f p) := g'.test (hr hp)
  have jet y : IntJet ⊤ (μ.restrict R) (fun y p => f p y) y :=
    intJet_compact hc (fun p hp => (g.smooth (p, y) ⟨hr hp, trivial⟩).comp (y, p)
      (contDiffAt_snd.prodMk contDiffAt_fst))
  have tF : Test S F := by
    refine Test.of_supp (contDiff_iff_contDiffAt.mpr fun y => (jet y).reg) c
      Set.Subset.rfl fun y hy => ?_
    by_contra hn
    have e p (hp : p ∈ R) : f p y = 0 := by_contra fun ne => hn ((t p hp).mem ne)
    exact hy ((setIntegral_congr_fun hc.measurableSet e).trans (integral_zero _ _))
  obtain ⟨m, C, _, b⟩ := h.bd c d
  let A := ∫ p in R, T (f p) ∂μ
  suffices ∀ ε : ℝ, 0 < ε → ‖A - T F‖ ≤ C * ε * μ.real R + C * (ε * μ.real R) by
    have l : Continuous (fun ε => C * ε * μ.real R + C * (ε * μ.real R)) := by fun_prop
    have k := ge_of_tendsto ((l.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0)))
      (eventually_of_mem self_mem_nhdsWithin this)
    simpa [sub_eq_zero, A, F, f] using k
  intro ε hp
  -- Quadrature `Q` with small variation even after differentiating
  -- in the test variables, through order `m` (the loss in `T`).
  let U (i : R) := {p | CBd m (f p - f i) ε}
  obtain ⟨l, χ, test, hn, -, one⟩ := partition_pos (U := U) hc
    fun p hrp => ⟨⟨p, hrp⟩, g.cb_sub (hs.mem_nhds (hr hrp)) m hp⟩
  have hχ i := (test i).smooth.continuous
  have h1 p h := (one p h).self_of_nhds
  let Q := ∑ i ∈ l, (∫ p in R, χ i p ∂μ) • f i
  have tQ : Test S Q := Test.sum fun i _ => (t i i.property).const_smul _
  have tl := h.toTestLinear.mono d
  -- Approximate both `A` and `T F` by `T Q`.
  refine (norm_sub_le_norm_sub_add_norm_sub A (T Q) (T F)).trans (add_le_add ?_ ?_)
  · have hf : ContinuousOn (fun p => T (f p)) R := fun p hpr =>
      (smooth_act (h.constFamily (A := Unit)) hs g () p
        (hr hpr)).continuousAt.continuousWithinAt
    exact quadrature hc t hχ hn h1 tl (hf.integrableOn_compact hc)
      (fun i p hpr hi => b ((t p hpr).sub (t i i.property)) ((test i).mem hi) ())
  · rw [norm_sub_rev, ← tl.sub tF tQ]
    refine b (tF.sub tQ) ((tF.sub tQ).cb (by positivity) (fun w hw y _ => ?_)) ()
    have sub : pds w (F - Q) y = pds w F y - pds w Q y :=
      (testLinear_pds w y).sub tF tQ
    have eq : pds w F y = ∫ p in R, pds w (f p) y ∂μ := (jet y).pds w le_top
    rw [sub, eq]
    exact quadrature hc t hχ hn h1 (testLinear_pds w y) ((jet y).int w le_top)
      (fun i p _ hi => ((test i).mem hi : CBd m (f p - f i) ε).bound w hw y)

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Weak

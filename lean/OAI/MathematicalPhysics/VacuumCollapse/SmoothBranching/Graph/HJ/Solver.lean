module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Graph.HJ.Problem
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Graph.HJ.Step
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManAscoli
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsCompact
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManSlow
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManFilterTools

/-!
# Solving the ancient scaled HJ equation

See the guide in `Problem`. It remains to invoke the step theorem, i.e.,
prove uniform estimates on the mixed maps for the blocks. For a finite
number of orders this is all open about the limiting model; the
estimates for smoothness are treated separately.

The finite-order lemma allows a different limit for each ultrafilter
(i.e. would support a compact family of limiting models).

`Problem.Valid.cd`, included for convenience in the geometric application,
is not needed here; the convergence supplies local regularity.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Graph.HJ

set_option autoImplicit false

noncomputable section

open Set Filter
open scoped Topology ContDiff

open Extensions
open Mixed Lift

/-! ## Helpers -/

section

variable {X Y E ι : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- If a function does not depend on the last variable, the partial
derivative vanishes. Used both for the triangular model and to derive
the outer freezing property. -/
private lemma constant_along {g : X → E} {x : X} (hg : DifferentiableAt ℝ g x)
    (ι : Y →L[ℝ] X) (h : ∀ y, g (x + ι y) = g x) :
    fderiv ℝ g x ∘L ι = 0 := by
  have h₁ := (ι.hasFDerivAt (x := 0)).const_add x
  have h₂ : HasFDerivAt (fun y => g (x + ι y)) (fderiv ℝ g x ∘L ι) 0 :=
    .comp 0 (by simpa using hg.hasFDerivAt) h₁
  rw [show (fun y => g (x + ι y)) = fun _ => g x from funext h] at h₂
  exact h₂.unique (hasFDerivAt_const ..)

private lemma vector_zero [FiniteDimensional ℝ X] : Char.vector 0 = (0 : X) := by
  unfold Char.vector
  exact map_zero _

/-- Freezing for a characteristic block. -/
public theorem Reg.frozen [FiniteDimensional ℝ X] {τ : ℝ} {H : ℝ × X × Fiber X → ℝ}
    (h : Reg τ H) : Frozen (char τ H) := by
  rintro ⟨t, x, z, p⟩ hx
  change -τ • Char.vector (fderiv ℝ H (t, x, z, p) ∘L Char.injP) = 0
  rw [constant_along (h.cd.differentiable one_ne_zero _), vector_zero, smul_zero]
  intro k
  change H (t + 0, x + 0, z + 0, p + k) = _
  rw [add_zero, add_zero, add_zero]
  exact (h.outer _ _ hx _ _).trans (h.outer _ _ hx _ _).symm

private lemma model_dy {v : ℝ × X × Y → X × Y} (hm : Model v) (q) :
    dy (mixX v) q = 0 := by
  apply constant_along (hm.smooth.differentiable one_ne_zero _)
  obtain ⟨t, x, y⟩ := q
  intro k
  change mixX v (t + 0, x + 0, y + k) = _
  rw [add_zero, add_zero]
  exact (hm.indep ..).trans (hm.indep ..).symm

variable {l : Filter ι}

/-- Partial-derivative norm convergence. -/
private lemma partial_conv {q : X} {F : ι → X → Y} {G : X → Y} {j : ℕ}
    (h : TendsCAt j l F G q) (hj : 1 ≤ j) (e : E →L[ℝ] X) :
    Tendsto (fun z : ι × X => ‖fderiv ℝ (F z.1) z.2 ∘L e‖) (l ×ˢ 𝓝 q)
      (𝓝 ‖fderiv ℝ G q ∘L e‖) := by
  have hj' : (0 : ℕ∞ω) + 1 ≤ j := by rw [zero_add]; exact_mod_cast hj
  let L := (ContinuousLinearMap.compL ℝ E X Y).flip e
  exact ((L.continuous.tendsto _).comp (h.fderiv_right hj').tendsto).norm

/-- Obtain a bound by considering all ultrafilters. -/
private lemma uniform {p : ι → ℝ → Prop} (hm : ∀ i, Monotone (p i))
    (h : ∀ u : Ultrafilter ι, ↑u ≤ l → ∃ B, ∀ᶠ i in u, p i B) :
    ∃ B ≥ 1, ∀ᶠ i in l, p i B := by
  have h' : ∀ᶠ z in atTop ×ˢ l, p z.2 z.1 := by
    refine ev_ultra fun u hu => ?_
    obtain ⟨B, hb⟩ := h (u.map Prod.snd) (tendsto_snd.mono_left hu)
    have hb' : ∀ᶠ z : ℝ × ι in u, p z.2 B := hb
    exact (hb'.and ((tendsto_fst.mono_left hu).eventually (eventually_ge_atTop B))).mono
      fun _ hz => hm _ hz.2 hz.1
  exact ((eventually_ge_atTop 1).and h'.curry).exists

end

/-! ## Finite-order estimates -/

namespace Step

variable {X ι : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
local notation "Y" => Fiber X
local notation "Q" => ℝ × X × Y

/-- A triangular model satisfying strict seam estimates. -/
public structure Test (L : ℕ) (T : ℝ) (cap : Set X) (v : Q → X × Y) : Prop where
  triangular : Model v
  bunch : ∀ x, ‖x‖ ≤ 10 → ∀ y, ‖y‖ ≤ 1 → ∀ j ∈ Icc 1 L,
    ‖dy (mixY v) (T, x, y)‖ * (2 * ‖dx (mixX v) (T, x, y)‖) ^ j < 1 / 4
  momentum : ∀ x, ‖x‖ ≤ 10 → ∀ y, ‖y‖ ≤ 1 → ‖(mixY v (T, x, y)).2‖ < 1
  pin : ∀ x ∈ cap, ∀ y, ‖y‖ ≤ 1 →
    mixX v (T, x, y) ∈ interior cap ∧ 2 * ‖dx (mixX v) (T, x, y)‖ < 1

variable {L : ℕ} {l : Filter ι} {T : ℝ} {cap : Set X}
  {v : ℝ × X × Fiber X → X × Fiber X} {w : ι → ℝ × X × Fiber X → X × Fiber X}

private lemma seam_open (h : Test L T cap v) (hL : 1 ≤ L) (hc : IsClosed cap)
    {q : Q} (ht : q.1 = T) (hx : ‖q.2.1‖ ≤ 10) (hy : ‖q.2.2‖ ≤ 1)
    (hf : TendsCAt L l (fun i => mixX (w i)) (mixX v) q)
    (hg : TendsCAt L l (fun i => mixY (w i)) (mixY v) q) :
    ∀ᶠ z in l ×ˢ 𝓝 q, Seam L cap (w z.1) z.2 := by
  subst T
  have a : Tendsto (fun z : ι × Q => 2 * ‖dx (mixX (w z.1)) z.2‖) (l ×ˢ 𝓝 q)
      (𝓝 (2 * ‖dx (mixX v) q‖)) :=
    tendsto_const_nhds.mul (partial_conv hf hL _)
  have b : Tendsto (fun z : ι × Q => ‖dy (mixY (w z.1)) z.2‖) (l ×ˢ 𝓝 q)
      (𝓝 ‖dy (mixY v) q‖) :=
    partial_conv hg hL _
  have bunch : ∀ᶠ z in l ×ˢ 𝓝 q, ∀ j ∈ Icc 1 L,
      ‖dy (mixY (w z.1)) z.2‖ * (2 * ‖dx (mixX (w z.1)) z.2‖) ^ j ≤ 1 / 4 :=
    (eventually_all_finite (finite_Icc ..)).mpr fun j hj =>
      (b.mul (a.pow j)).eventually (ge_mem_nhds (h.bunch _ hx _ hy j hj))
  have pin : ∀ᶠ z in l ×ˢ 𝓝 q, z.2.2.1 ∈ cap →
      mixX (w z.1) z.2 ∈ cap ∧ 2 * ‖dx (mixX (w z.1)) z.2‖ ≤ 1 := by
    by_cases hx' : q.2.1 ∈ cap
    · obtain ⟨h₁, h₂⟩ := h.pin _ hx' _ hy
      exact ((hf.tendsto.eventually (mem_interior_iff_mem_nhds.mp h₁)).and
        (a.eventually (ge_mem_nhds h₂))).mono fun _ hz _ => hz
    · have e : ∀ᶠ z in l ×ˢ 𝓝 q, z.2.2.1 ∉ cap :=
        tendsto_snd.snd_nhds.fst_nhds.eventually (hc.isOpen_compl.mem_nhds hx')
      exact e.mono fun _ hn hm => (hn hm).elim
  filter_upwards [bunch, pin,
    hg.tendsto.snd_nhds.norm.eventually (ge_mem_nhds (h.momentum _ hx _ hy))] with _ hb hp hm
  exact ⟨fun j hj hj' => hb j ⟨hj, hj'⟩, fun u => (hp u).2, hm, fun u => (hp u).1⟩

private lemma slab_open (hm : Model v) (hL : 1 ≤ L) {q : Q}
    (hf : TendsCAt L l (fun i => mixX (w i)) (mixX v) q)
    (hg : TendsCAt L l (fun i => mixY (w i)) (mixY v) q)
    (hv : ∀ᶠ z in l ×ˢ 𝓝 q, Valid (w z.1) z.2) (B : ℝ) :
    ∀ᶠ z in l ×ˢ 𝓝 q, Frozen (w z.1) → ‖z.2.2.1‖ < 10 →
      max (jnorm L (mixX (w z.1)) z.2) (jnorm L (mixY (w z.1)) z.2) ≤ B →
      Slab L B (w z.1) z.2 := by
  have a : Tendsto (fun z : ι × Q => 2 * B * ‖dy (mixX (w z.1)) z.2‖) (l ×ˢ 𝓝 q)
      (𝓝 (2 * B * ‖dy (mixX v) q‖)) :=
    tendsto_const_nhds.mul (partial_conv hf hL _)
  rw [model_dy hm, norm_zero, mul_zero] at a
  filter_upwards [hv, a.eventually (ge_mem_nhds (half_pos zero_lt_one)),
    hf.eventually_contDiffAt le_rfl (by simp),
    hg.eventually_contDiffAt le_rfl (by simp)] with _ hz ha hf' hg' hfr hx hB
  obtain ⟨h₁, h₂⟩ := max_le_iff.mp hB
  exact ⟨hz, hfr.norm_lt hz hx, hf', hg', h₁, h₂, ha⟩

variable [FiniteDimensional ℝ X]

/-- Finite-order perturbation lemma. We first uniformize the jet
bounds over all blocks. With this constant fixed (for the cross-derivative
smallness condition) we then check the remaining estimates. -/
public theorem blocks [Mixed.Contract] (hL : 1 ≤ L) (hc : IsClosed cap)
    (hf : ∀ᶠ i in l, Frozen (w i))
    (h : ∀ u : Ultrafilter ι, ↑u ≤ l →
      ∃ v, Test L T cap v ∧ ∀ q, TendsCAt L u w v q) :
    ∃ B ≥ 1, ∀ᶠ i in l, Block L B T cap (w i) := by
  have hlo : (1 : ℕ∞ω) ≤ L := by exact_mod_cast hL
  have hhi : (L : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
  let A := {x : X | ‖x‖ ≤ 10} ×ˢ {y : Y | ‖y‖ ≤ 1}
  let S := Icc (-T) (3 * T) ×ˢ A
  have hA : IsCompact A := by
    simpa only [A, Metric.closedBall, dist_zero_right] using
      (isCompact_closedBall (0 : X) 10).prod (isCompact_closedBall (0 : Y) 1)
  have hS : IsCompact S := isCompact_Icc.prod hA
  let bound (z : ι × Q) :=
    max (jnorm L (mixX (w z.1)) z.2) (jnorm L (mixY (w z.1)) z.2)
  obtain ⟨B, hB, hb⟩ : ∃ B ≥ 1, ∀ᶠ i in l, ∀ q ∈ S, bound (i, q) ≤ B := by
    refine uniform (fun _ _ _ hlt hmax _ hq => (hmax _ hq).trans hlt) fun u hu => ?_
    obtain ⟨v, hv, hw⟩ := h u hu
    have loc (q : Q) : ∃ b, ∀ᶠ z in u.toFilter ×ˢ 𝓝 q, bound z ≤ b := by
      obtain ⟨hx, hy, -⟩ := hv.triangular.stability hlo hhi hw (hf.filter_mono hu) q
      exact ((hx.tendsto_jnorm le_rfl).max (hy.tendsto_jnorm le_rfl)).isBoundedUnder_le
    obtain ⟨b, hb⟩ := hS.exists_uniform_le (fun q _ => loc q)
    exact ⟨b, hb.all_of_nhdsSet⟩
  refine ⟨B, hB, ev_ultra fun u hu => ?_⟩
  obtain ⟨v, hv, hw⟩ := h u hu
  have hst := hv.triangular.stability hlo hhi hw (hf.filter_mono hu)
  have slab : ∀ᶠ i in u, ∀ q ∈ S, Frozen (w i) → ‖q.2.1‖ < 10 →
      bound (i, q) ≤ B → Slab L B (w i) q :=
    hS.eventually_all fun q _ =>
      slab_open hv.triangular hL (hst q).1 (hst q).2.1 (hst q).2.2.1 B
  have seam : ∀ᶠ i in u, ∀ q ∈ ({T} : Set ℝ) ×ˢ A, Seam L cap (w i) q :=
    (isCompact_singleton.prod hA).eventually_all fun q hq =>
      seam_open hv hL hc hq.1 hq.2.1 hq.2.2 (hst q).1 (hst q).2.1
  filter_upwards [hb.filter_mono hu, hf.filter_mono hu, slab, seam] with i hi hfi hs hm
  constructor
  · intro t ht x hx y hy
    have mem : (t, x, y) ∈ S := ⟨Ioo_subset_Icc_self ht, hx.le, hy⟩
    exact hs _ mem hfi hx (hi _ mem)
  · intro x hx y hy
    exact hm (T, x, y) ⟨rfl, hx.le, hy⟩

end Step

/-! ## High jets -/

/-- Take a slow majorant for the jets on a compact set. Importantly
the eventual bounds are simultaneous in the order of differentiation. -/
private lemma majorant {X Y ι : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {K : Set X} {l : Filter ι}
    {t : ι → ℝ} {f : ι → X → Y}
    (hK : IsCompact K) (h : ∀ x ∈ K, SlowCAt l t f x) :
    ∃ C : ℕ → ι → ℝ, (∀ j, Slow l t (C j)) ∧ ∀ᶠ i in l, ∀ x ∈ K,
      ContDiffAt ℝ ∞ (f i) x ∧ ∀ j, jnorm j (f i) x ≤ C j i := by
  rcases K.eq_empty_or_nonempty with rfl | hn
  · exact ⟨fun _ _ => 0, fun _ => slow_const _, .of_forall fun _ _ hx => hx.elim⟩
  let good i := ∀ x ∈ K, ContDiffAt ℝ ∞ (f i) x
  have hg : ∀ᶠ i in l, good i := hK.eventually_all fun x hx => (h x hx).smooth
  let F j i x := ‖iteratedFDeriv ℝ j (f i) x‖
  have ex (j : ℕ) (i) : ∃ x ∈ K, good i → IsMaxOn (F j i) K x := by
    by_cases hi : good i
    · have hj : (j : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
      obtain ⟨x, hx, hm⟩ := hK.exists_isMaxOn hn (f := F j i) fun x hx =>
        ((hi x hx).continuousAt_iteratedFDeriv hj).norm.continuousWithinAt
      exact ⟨x, hx, fun _ => hm⟩
    · exact hn.imp fun _ hx => ⟨hx, fun hi' => (hi hi').elim⟩
  choose x hx hm using ex
  let B j i := F j i (x j i)
  have hb j : Slow l t (B j) := by
    have hx' : Tendsto (x j) l (𝓝ˢ K) := fun _ hu =>
      mem_map.mpr (mem_of_superset univ_mem fun i _ => subset_of_mem_nhdsSet hu (hx j i))
    have e := (SlowCAt.compact hK h j).norm.comp (tendsto_id.prodMk hx')
    exact e
  refine ⟨fun j i => ∑ k ∈ Finset.Iic j, B k i, fun j => slow_sum fun k _ => hb k,
    hg.mono fun i hi y hy => ⟨hi y hy, fun j => jnorm_le_iff.mpr fun k hk => ?_⟩⟩
  calc
    _ ≤ B k i := hm k i hi hy
    _ ≤ _ := Finset.single_le_sum (f := fun k => B k i) (fun _ _ => norm_nonneg _)
      (Finset.mem_Iic.mpr hk)

/-- High jets on the cap from the gate smoothness hypothesis. -/
private lemma high [Mixed.Contract] {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] {p : Problem X} (h : p.Valid) :
    ∀ᶠ i in atTop, ∃ C : ℕ → ℕ → ℝ, (∀ j, Slow atTop Nat.cast (C j)) ∧
      ∀ᶠ k in atTop, ∀ x ∈ p.cap, ∀ y, ‖y‖ ≤ 1 →
        Step.High (C · k) (p.block i k) (p.T, x, y) := by
  filter_upwards [h.reg, h.tail, h.gate] with i hi ht hg
  let K := ({p.T} : Set ℝ) ×ˢ (p.cap ×ˢ {y : Fiber X | ‖y‖ ≤ 1})
  have hc : IsCompact {y : Fiber X | ‖y‖ ≤ 1} := by
    simpa only [Metric.closedBall, dist_zero_right] using isCompact_closedBall (0 : Fiber X) 1
  have hK : IsCompact K := isCompact_singleton.prod (h.compact.prod hc)
  have hs : ∀ q ∈ K,
      SlowCAt atTop Nat.cast (fun k => mixX (p.block i k)) q ∧
      SlowCAt atTop Nat.cast (fun k => mixY (p.block i k)) q := by
    rintro ⟨t, x, y⟩ ⟨ht', hx, hy⟩
    change t = p.T at ht'
    subst t
    have lo : (1 : ℕ∞ω) ≤ (p.J + 1 : ℕ) := by exact_mod_cast Nat.succ_pos _
    have hi' : ((p.J + 1 : ℕ) : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
    have hf : ∀ᶠ k in atTop, Frozen (p.block i k) := .of_forall fun k q =>
      hi.frozen (seam p.T k + q.1, q.2)
    refine (h.triangular.stability lo hi' ht hf _).2.2.2 _ fun s hs => hg x hx y hy s ?_
    rwa [← uIcc_of_le h.pos.le]
  obtain ⟨Xb, sx, hx⟩ := majorant hK fun q hq => (hs q hq).1
  obtain ⟨Yb, sy, hy⟩ := majorant hK fun q hq => (hs q hq).2
  refine ⟨fun j k => Xb j k + Yb j k, fun j => (sx j).add (sy j), ?_⟩
  filter_upwards [hx, hy] with k hxk hyk x hx' y hy'
  have hq : (p.T, x, y) ∈ K := ⟨rfl, hx', hy'⟩
  obtain ⟨dx, bx⟩ := hxk _ hq
  obtain ⟨dy, by'⟩ := hyk _ hq
  exact ⟨dx, dy,
    fun j => le_add_of_le_of_nonneg (bx j) ((jnorm_nonneg ..).trans (by' j)),
    fun j => le_add_of_nonneg_of_le ((jnorm_nonneg ..).trans (bx j)) (by' j)⟩

/-- Solver theorem. -/
public theorem solver [Mixed.Contract] [Steps] : Solver where
  solve {X} _ _ _ {p} h := by
    -- Finite-order estimates for all blocks.
    have hf : ∀ᶠ ik : ℕ × ℕ in atTop ×ˢ ⊤, Frozen (p.block ik.1 ik.2) :=
      (tendsto_fst.eventually h.reg).mono fun ik hi q =>
        hi.frozen (seam p.T ik.2 + q.1, q.2)
    have test : Step.Test (p.J + 1) p.T p.cap p.model :=
      ⟨h.triangular, h.bunch, h.momentum, h.pin⟩
    obtain ⟨B, hB, hb⟩ := Step.blocks (Nat.succ_pos p.J) h.compact.isClosed hf fun u hu =>
      ⟨p.model, test, fun q => (h.tends q).reindex (tendsto_id.mono_left hu)⟩
    -- Run the iteration.
    obtain ⟨K, hK, hk⟩ := Steps.solve p.J hB
    refine ⟨K, hK, ?_⟩
    filter_upwards [h.reg, h.barriers K hK, hb.curry, high h] with i hreg ha hbi hi
    obtain ⟨_, ha⟩ := ha
    obtain ⟨C, hC, hc⟩ := hi
    exact hk hreg h.one_le h.pos h.small ha (eventually_top.mp hbi) C hC hc

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Graph.HJ.solver

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Graph.HJ

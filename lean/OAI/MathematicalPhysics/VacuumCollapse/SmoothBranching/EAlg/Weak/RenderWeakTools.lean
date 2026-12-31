module

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EAlg.Weak.Weak
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances.FastInstances
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Tube.RenderPush
import Mathlib.Algebra.Order.Star.Real
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManJNormBounds
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Compact test functions

Some calculus of families with uniformly bounded derivatives, either
locally or with uniform compact support inside a given set. We use these
for the amplitude construction in elliptic regularity and when testing
distributions of finite order.

Also: finite-order approximation by smooth tests; a localization principle.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EAlg.Weak

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open _root_.Set MeasureTheory _root_.Matrix
open scoped _root_.ContDiff Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise

sb_fix_matrix

local notation "X" => V 4
local notation "G" => Ten ℝ

variable {m n : ℕ} {U : Set X} {ι : Type}

open _root_.Filter
open scoped Topology

variable {E F H : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

theorem Reg.lower_nat {f : X → E} (hf : Reg n U f) (h : m ≤ n) :
    Reg m U f := hf.of_le (by exact_mod_cast h)

theorem Healthy.lower_nat {g} (hg : Healthy n U g) (h : m ≤ n) :
    Healthy m U g := hg.of_le (by exact_mod_cast h)

structure Test (k : ℕ∞ω) (U : Set X) (f : X → E) : Prop where
  cd : ContDiff ℝ k f
  inside : Inside U f

namespace Test
variable {k l : ℕ∞ω} {f g : X → E}

theorem reg (hf : Test k U f) : Reg k U f := fun _ _ => hf.cd.contDiffAt

theorem mono (hf : Test k U f) {W} (h : U ⊆ W) : Test k W f :=
  ⟨hf.cd, hf.inside.1, hf.inside.2.trans h⟩

theorem lower (hf : Test k U f) (h : l ≤ k) : Test l U f :=
  ⟨hf.cd.of_le h, hf.inside⟩

theorem lower_nat (hf : Test n U f) (h : m ≤ n) : Test m U f :=
  hf.lower (by exact_mod_cast h)

theorem finite (hf : Test ∞ U f) (n : ℕ) : Test n U f :=
  hf.lower (WithTop.coe_le_coe.mpr le_top)

theorem zero : Test k U (0 : X → E) :=
  ⟨contDiff_const, by simp [Inside, HasCompactSupport]⟩

theorem add (hf : Test k U f) (hg : Test k U g) : Test k U (f+g) :=
  ⟨hf.cd.add hg.cd, hf.inside.1.add hg.inside.1,
    (tsupport_add ..).trans (union_subset hf.inside.2 hg.inside.2)⟩

theorem sub (hf : Test k U f) (hg : Test k U g) : Test k U (f-g) :=
  ⟨hf.cd.sub hg.cd, hf.inside.1.sub hg.inside.1,
    (tsupport_sub ..).trans (union_subset hf.inside.2 hg.inside.2)⟩

theorem smul (hf : Test k U f) (a : ℝ) : Test k U (a • f) :=
  ⟨contDiff_const.smul hf.cd, hf.inside.post (fun _ h => by simp [h])⟩

theorem clm (hf : Test k U f) (L : E →L[ℝ] F) :
    Test k U (fun x => L (f x)) :=
  ⟨L.contDiff.comp hf.cd, hf.inside.post (fun _ h => by simp [h])⟩

end Test

theorem cutoff {x : X} (hx : U ∈ 𝓝 x) :
    ∃ χ, Test ∞ U χ ∧ χ =ᶠ[𝓝 x] (1 : X → ℝ) := by
  obtain ⟨r, hr, h⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hx
  let b : ContDiffBump x := ⟨r/2, r, half_pos hr, half_lt_self hr⟩
  exact ⟨_, ⟨b.contDiff, b.hasCompactSupport, by rw [b.tsupport_eq]; exact h⟩,
    b.eventuallyEq_one⟩

theorem partition {S : Set X} (hs : IsCompact S) (W : ι → Set X)
    (h : ∀ x ∈ S, ∃ i, W i ∈ 𝓝 x) :
    ∃ (I : Type) (_ : Fintype I) (χ : I → X → ℝ),
      (∀ j, ∃ i, Test ∞ (W i) (χ j)) ∧ ∀ x ∈ S, ∑ j, χ j x = 1 := by
  refine hs.induction_on ?_ ?_ ?_ ?_
  · exact ⟨Empty, inferInstance, 0, fun j => (nomatch j), fun _ hx => (notMem_empty _ hx).elim⟩
  · rintro _ _ hst ⟨I, _, χ, hχ, e⟩
    exact ⟨I, inferInstance, χ, hχ, fun x hx => e x (hst hx)⟩
  · rintro s t ⟨I, _, χ, hχ, e⟩ ⟨J, _, ψ, hψ, f⟩
    let r (x) := 1 - ∑ j, χ j x
    refine ⟨I ⊕ J, inferInstance, Sum.elim χ (fun j x => ψ j x * r x), ?_, ?_⟩
    · rintro (j|j)
      · exact hχ j
      obtain ⟨i, ht⟩ := hψ j
      have hr : ContDiff ℝ ∞ r :=
        contDiff_const.sub (ContDiff.sum fun k _ => (hχ k).choose_spec.cd)
      exact ⟨i, ht.cd.mul hr, ht.inside.post (fun _ hx => by simp [hx])⟩
    · intro x hx
      rw [Fintype.sum_sum_type]
      simp only [Sum.elim_inl, Sum.elim_inr, r, ← Finset.sum_mul]
      rcases hx with hx|hx
      · rw [e _ hx, sub_self, mul_zero, add_zero]
      · rw [f _ hx, one_mul, add_sub_cancel]
  · intro x hx
    obtain ⟨i, hi⟩ := h x hx
    obtain ⟨χ, hχ, e⟩ := cutoff hi
    refine ⟨{y | χ y = 1}, mem_nhdsWithin_of_mem_nhds e,
      Unit, inferInstance, fun _ => χ, fun _ => ⟨i, hχ⟩, fun y hy => ?_⟩
    simpa using show χ y = 1 from hy

theorem test_local {k : ℕ∞ω} (hk : k ≤ ∞) {p : (X → E) → Prop}
    (hz : p 0) (ha : ∀ f g, Test k U f → Test k U g → p f → p g → p (f+g))
    (hl : ∀ x ∈ U, ∃ W ∈ 𝓝 x, ∀ f, Test k W f → p f)
    (f) (hf : Test k U f) : p f := by
  classical
  choose W hW hw using fun x : U => hl x x.2
  obtain ⟨I, _, χ, hχ, e⟩ := partition hf.inside.1 W
    (fun x hx => ⟨_, hW ⟨x, hf.inside.2 hx⟩⟩)
  let g i x := χ i x • f x
  have eq : ∑ i, g i = f := by
    funext x
    simp only [Finset.sum_apply, g, ← Finset.sum_smul]
    by_cases hx : x ∈ tsupport f
    · rw [e x hx, one_smul]
    rw [image_eq_zero_of_notMem_tsupport hx, smul_zero]
  suffices ∀ s : Finset I, Test k U (∑ i ∈ s, g i) ∧ p (∑ i ∈ s, g i) by
    rw [← eq]
    exact (this _).2
  intro s
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact ⟨.zero, hz⟩
  | @insert i s hi ih =>
    obtain ⟨x, hx⟩ := hχ i
    have c : ContDiff ℝ k (g i) := (hx.cd.of_le hk).smul hf.cd
    have t : Test k U (g i) := ⟨c, hf.inside.post (fun _ h => by simp [g, h])⟩
    have h := hw x _ ⟨c, hx.inside.post (fun _ h => by simp [g, h])⟩
    rw [Finset.sum_insert hi]
    exact ⟨t.add ih.1, ha _ _ t ih.1 h ih.2⟩

/-! ## Local bounds -/

theorem Reg.constant {g : X → E} (hg : Reg n U g) :
    LocalBounded n U (fun _ : ι => g) := by
  refine ⟨fun _ => hg, fun A hA hs => ?_⟩
  obtain ⟨C, h⟩ := hA.bddAbove_image (fun x hx =>
    (hg x (hs hx)).continuousAt_jnorm.continuousWithinAt)
  exact ⟨C, fun _ x hx => h ⟨x, hx, rfl⟩⟩

namespace LocalBounded
variable {f : ι → X → E}

theorem lower (hf : LocalBounded n U f) (hle : m ≤ n) :
    LocalBounded m U f := by
  refine ⟨fun i => (hf.1 i).lower_nat hle, fun A hA hs => ?_⟩
  obtain ⟨C, h⟩ := hf.2 A hA hs
  exact ⟨C, fun i x hx => (jnorm_mono hle).trans (h i x hx)⟩

theorem pull (hf : LocalBounded n U f) {ι' : Type} (p : ι' → ι) :
    LocalBounded n U (fun i => f (p i)) :=
  ⟨fun i => hf.1 (p i), fun A hA hs =>
    (hf.2 A hA hs).imp fun _ h i => h (p i)⟩

theorem param {u : ι → E} {C : ℝ} (hu : ∀ i, ‖u i‖ ≤ C) :
    LocalBounded n U (fun i _ => u i) :=
  ⟨fun _ _ _ => contDiffAt_const, fun _ _ _ =>
    ⟨C, fun i x _ => (jnorm_const _ _ x).trans_le (hu i)⟩⟩

theorem prod {g : ι → X → F} (hf : LocalBounded n U f) (hg : LocalBounded n U g) :
    LocalBounded n U (fun i x => (f i x, g i x)) := by
  refine ⟨fun i x hx => (hf.1 i x hx).prodMk (hg.1 i x hx), fun A hA hs => ?_⟩
  obtain ⟨C, hc⟩ := hf.2 A hA hs
  obtain ⟨D, hd⟩ := hg.2 A hA hs
  refine ⟨max C D, fun i x hx => ?_⟩
  rw [jnorm_prodMk (hf.1 i x (hs hx)) (hg.1 i x (hs hx))]
  exact max_le_max (hc i x hx) (hd i x hx)

protected theorem pd (hf : LocalBounded (n+1) U f) (j : Fin 4) :
    LocalBounded n U (fun i => pd j (f i)) := by
  have c (i x) (hx : x ∈ U) : ContDiffAt ℝ (n+1) (f i) x := by
    simpa using hf.1 i x hx
  refine ⟨fun i x hx => (c i x hx).pd j le_rfl, fun A hA hs => ?_⟩
  obtain ⟨C, h⟩ := hf.2 A hA hs
  exact ⟨C, fun i x hx => (jnorm_pd (c i x (hs hx)) j).trans (h i x hx)⟩

theorem pi {α : Type} [Fintype α] {g : ι → X → α → E}
    (hg : ∀ a, LocalBounded n U (fun i x => g i x a)) :
    LocalBounded n U g := by
  have c (i) : Reg n U (g i) := fun x hx =>
    contDiffAt_pi.mpr (fun a => (hg a).1 i x hx)
  refine ⟨c, fun A hA hs => ?_⟩
  choose C hC using fun a => (hg a).2 A hA hs
  obtain ⟨D, hD⟩ := (finite_range C).bddAbove
  exact ⟨max 0 D, fun i x hx => (jnorm_pi_le_iff (c i x (hs hx)) (le_max_left ..)).mpr
    fun a => (hC a i x hx).trans ((hD (mem_range_self a)).trans (le_max_right ..))⟩

theorem map_clean (hf : LocalBounded n U f) (φ : E → F)
    (hφ : ∀ A, IsCompact A → A ⊆ U →
      ∃ B, IsCompact B ∧ (∀ y ∈ B, ContDiffAt ℝ n φ y) ∧ ∀ i, MapsTo (f i) A B) :
    LocalBounded n U (fun i x => φ (f i x)) := by
  constructor
  · intro i x hx
    obtain ⟨_, _, hc, h⟩ := hφ _ isCompact_singleton (singleton_subset_iff.mpr hx)
    exact (hc _ (h i rfl)).comp x (hf.1 i x hx)
  intro A hA hs
  obtain ⟨B, hB, hc, h⟩ := hφ A hA hs
  obtain ⟨C, hC⟩ := hB.bddAbove_image (fun y hy =>
    (hc y hy).continuousAt_jnorm.continuousWithinAt)
  obtain ⟨D, hD⟩ := hf.2 A hA hs
  refine ⟨n.factorial * C * max 1 D ^ n, fun i x hx =>
    (jnorm_comp (hc _ (h i hx)) (hf.1 i x (hs hx))).trans ?_⟩
  have hφ' := hC ⟨_, h i hx, rfl⟩
  have := (jnorm_nonneg ..).trans hφ'
  have := hD i x hx
  gcongr

theorem map [FiniteDimensional ℝ E] (hf : LocalBounded n U f) (φ : E → F)
    (hφ : ContDiff ℝ n φ) :
    LocalBounded n U (fun i x => φ (f i x)) := by
  refine hf.map_clean φ (fun A hA hs => ?_)
  obtain ⟨C, hC⟩ := hf.2 A hA hs
  refine ⟨_, isCompact_closedBall (0:E) C, fun _ _ => hφ.contDiffAt, fun i x hx => ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  exact (norm_le_jnorm ..).trans (hC i x hx)

theorem of_local (h : ∀ x ∈ U, ∃ W ∈ 𝓝 x, ∃ g, LocalBounded n W g ∧
    ∀ i, EqOn (f i) (g i) W) : LocalBounded n U f := by
  constructor
  · intro i x hx
    obtain ⟨W, hW, g, hg, e⟩ := h x hx
    exact (hg.1 i x (mem_of_mem_nhds hW)).congr_of_eventuallyEq
      (mem_of_superset hW (fun _ hy => e i hy))
  intro A hA hs
  refine hA.induction_on ?_ ?_ ?_ ?_
  · simp
  · exact fun _ _ ht h => h.imp (fun _ hb i x hx => hb i x (ht hx))
  · rintro _ _ ⟨C, hC⟩ ⟨D, hD⟩
    exact ⟨max C D, fun i x hx => hx.elim
      (fun hy => (hC i x hy).trans (le_max_left ..))
      (fun hy => (hD i x hy).trans (le_max_right ..))⟩
  · intro x hx
    obtain ⟨W, hW, g, hg, e⟩ := h x (hs hx)
    obtain ⟨B, hB, hBx, hsub⟩ := exists_compact_subset isOpen_interior
      (mem_interior_iff_mem_nhds.mpr hW)
    obtain ⟨C, hC⟩ := hg.2 B hB (hsub.trans interior_subset)
    refine ⟨B, mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp hBx), C, fun i y hy =>
      (jnorm_congr ?_).trans_le (hC i y hy)⟩
    exact mem_of_superset (mem_interior_iff_mem_nhds.mp (hsub hy))
      (fun _ hz => e i hz)

end LocalBounded

/-- Uniformly compact family with bounded `C^n` norms. -/
structure Packet (n : ℕ) (U : Set X) (f : ι → X → E) : Prop where
  loc : LocalBounded n U f
  supp : ∃ A, IsCompact A ∧ A ⊆ U ∧ ∀ i, tsupport (f i) ⊆ A

theorem Test.packet {f : X → E} (hf : Test n U f) : Packet n U (fun _ : ι => f) :=
  ⟨hf.reg.constant, _, hf.inside.1, hf.inside.2, fun _ => Subset.rfl⟩

namespace Packet
variable {f : ι → X → E}

theorem test (hf : Packet n U f) (i) : Test n U (f i) := by
  obtain ⟨A, hA, hs, h⟩ := hf.supp
  have hi : Inside U (f i) :=
    ⟨hA.of_isClosed_subset (isClosed_tsupport _) (h i), (h i).trans hs⟩
  exact ⟨hi.contDiff (hf.loc.1 i), hi⟩

theorem bound (hf : Packet n U f) :
    ∃ C ≥ 0, ∀ i x, jnorm n (f i) x ≤ C := by
  obtain ⟨A, hA, hs, h⟩ := hf.supp
  obtain ⟨C, hC⟩ := hf.loc.2 A hA hs
  refine ⟨max 0 C, le_max_left .., fun i x => ?_⟩
  by_cases hx : x ∈ tsupport (f i)
  · exact (hC i x (h i hx)).trans (le_max_right ..)
  rw [jnorm_congr (notMem_tsupport_iff_eventuallyEq.mp hx), jnorm_zero_fun]
  exact le_max_left ..

theorem lower (hf : Packet n U f) (h : m ≤ n) : Packet m U f :=
  ⟨hf.loc.lower h, hf.supp⟩

theorem follow (hf : Packet n U f) {g : ι → X → F}
    (hg : LocalBounded m U g) (hsupp : ∀ i x, f i =ᶠ[𝓝 x] 0 → g i x = 0) :
    Packet m U g := by
  obtain ⟨A, hA, hs, h⟩ := hf.supp
  refine ⟨hg, A, hA, hs, fun i => closure_minimal ?_ hA.isClosed⟩
  intro x hx
  by_contra hn
  exact hx (hsupp i x (notMem_tsupport_iff_eventuallyEq.mp (fun hy => hn (h i hy))))

theorem post (hf : Packet n U f) {g : ι → X → F}
    (hg : LocalBounded m U g) (h : ∀ i x, f i x = 0 → g i x = 0) :
    Packet m U g :=
  hf.follow hg fun i x hx => h i x hx.self_of_nhds

theorem integral (hf : Packet n U f) :
    ∃ C, ∀ i, ‖∫ x, f i x‖ ≤ C := by
  obtain ⟨A, hA, _, h⟩ := hf.supp
  obtain ⟨C, _, hC⟩ := hf.bound
  refine ⟨C * volume.real A, fun i => ?_⟩
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := A)]
  · exact norm_setIntegral_le_of_norm_le_const hA.measure_lt_top
      (fun x _ => (norm_le_jnorm ..).trans (hC i x))
  · exact fun _ hx => image_eq_zero_of_notMem_tsupport (fun hy => hx (h i hy))

end Packet

/-! ## Approximation and order -/

theorem Test.approx [CompleteSpace E] {f : X → E} (hf : Test n U f) (ho : IsOpen U) :
    ∃ g : ℕ → X → E, (∀ j, Test ∞ U (g j)) ∧
    Packet n U (fun j : ℕ => (j:ℝ) • (g j - f)) := by
  obtain ⟨A, hA, hfA, hs⟩ := exists_compact_between hf.inside.1 ho hf.inside.2
  obtain ⟨a, ha, _⟩ := Tube.Kernel.exists_mass (n := 4) isOpen_univ univ_nonempty
  have hf' : Test n A f := ⟨hf.cd, hf.inside.1, hfA.trans interior_subset⟩
  have step (j : ℕ) : ∃ g, Test ∞ A g ∧
      ∀ x, jnorm n ((j:ℝ) • (g-f)) x ≤ 1 := by
    have h : 0 < 1 / ((j:ℝ) + 1) := by positivity

    have hp : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
    obtain ⟨t, ht, hg, hj⟩ := (hp.and
      (((a.tsupp_eventually hf.inside.1 isOpen_interior hfA).and
        (a.error hf.cd ha hA h)).filter_mono nhdsWithin_le_nhds)).exists
    have hg' : Test ∞ A (a.push t f) :=
      ⟨a.smoothing hf.cd.continuous ht.ne',
       hA.of_isClosed_subset (isClosed_tsupport _) (hg.trans interior_subset),
       hg.trans interior_subset⟩
    refine ⟨_, hg', fun x => ?_⟩
    have diff := (hg'.finite n).sub hf'
    by_cases hx : x ∈ A
    · rw [jnorm_const_smul _ diff.cd.contDiffAt, Real.norm_of_nonneg (by positivity)]
      exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
        (jnorm_nonneg ..)).trans ((le_div_iff₀' (by positivity)).mp (hj x hx))
    rw [jnorm_congr ((diff.smul _).inside.off hx), jnorm_zero_fun]
    exact zero_le_one
  choose g hg h using step
  have hw (j : ℕ) := (((hg j).finite n).sub hf').smul j
  exact ⟨g, fun j => (hg j).mono hs,
    ⟨fun j => ((hw j).mono hs).reg, fun _ _ _ => ⟨1, fun j x _ => h j x⟩⟩,
    A, hA, hs, fun j => (hw j).inside.2⟩

/-- Finite order, uniformly over a family. We state this in terms of
bounded sets: on each fixed compact support we have uniform bounds on
the test-function unit ball. The functionals themselves are taken
total-linear; only their values on tests matter. -/
def Order (m : ℕ) (U : Set X) (L : ι → (X → E) →ₗ[ℝ] ℝ) : Prop :=
  ∀ {σ : Type} (p : σ → ι) (u : σ → X → E),
    Packet m U u → ∃ C : ℝ, ∀ i, |L (p i) (u i)| ≤ C

variable {L M : ι → (X → E) →ₗ[ℝ] ℝ}

theorem Order.weaken (h : Order m U L) (hm : m ≤ n) : Order n U L :=
  fun p u hu => h p u (hu.lower hm)

theorem Order.ext_test [CompleteSpace E] (ho : IsOpen U)
    (hL : Order n U L) (hM : Order n U M) (i)
    (he : ∀ u, Test ∞ U u → L i u = M i u)
    (u) (hu : Test n U u) : L i u = M i u := by
  obtain ⟨g, hg, h⟩ := hu.approx ho
  obtain ⟨C, hC⟩ := hL (fun _ => i) _ h
  obtain ⟨D, hD⟩ := hM (fun _ => i) _ h
  by_contra hn
  have hp := abs_pos.mpr (sub_ne_zero.mpr hn)
  obtain ⟨j, hj⟩ := exists_nat_gt ((C+D) / |L i u - M i u|)
  apply ((div_lt_iff₀ hp).mp hj).not_ge
  specialize hC j
  specialize hD j
  rw [map_smul, map_sub, he _ (hg j), smul_eq_mul, abs_mul,
    abs_of_nonneg (Nat.cast_nonneg j), abs_sub_comm] at hC
  rw [map_smul, map_sub, smul_eq_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg j)] at hD
  refine (mul_le_mul_of_nonneg_left (abs_sub_le _ (M i (g j)) _) (by positivity)).trans ?_
  rw [mul_add]
  exact add_le_add hC hD

/-! ## Pairing -/

section
variable {I : Type} [Fintype I]

local notation "Y" => (I → ℝ)

def pairing (y : X → Y) : (X → Y) →ₗ[ℝ] ℝ where
  toFun u := Tube.hamInt volume (fun x => u x ⬝ᵥ y x)
  map_add' u v := by
    rw [← map_add]
    congr 1
    funext
    rw [Pi.add_apply, add_dotProduct]
    rfl
  map_smul' c u := by
    rw [RingHom.id_apply, ← map_smul]
    congr 1
    funext
    rw [Pi.smul_apply, smul_dotProduct]
    rfl

variable {k l : ℕ∞ω} {y : X → I → ℝ}

theorem pairing_eq {u : X → Y} (hu : Test k U u) (hy : Reg l U y) :
    pairing y u = ∫ x, u x ⬝ᵥ y x := by
  have hi : Inside U (fun x => u x ⬝ᵥ y x) := hu.inside.post fun _ h => by simp [h]
  exact Tube.hamInt_of_integrable _ (hi.integrable (n := 0) fun x hx =>
    ((hu.reg x hx).of_le (by simp)).dotProduct ((hy x hx).of_le (by simp)))

theorem Packet.dot {u y : ι → X → Y} (hu : Packet n U u)
    (hy : LocalBounded n U y) :
    Packet n U (fun i x => u i x ⬝ᵥ y i x) :=
  hu.post ((hu.loc.prod hy).map (fun p => p.1 ⬝ᵥ p.2) (contDiff_fst.dotProduct contDiff_snd))
    (fun _ _ h => by simp [h])

theorem order_pairing {y : ι → X → Y} (hy : LocalBounded n U y) (m : ℕ) :
    Order m U (fun i => pairing (y i)) := by
  intro σ p u hu
  obtain ⟨C, h⟩ := ((hu.lower (Nat.zero_le _)).dot ((hy.pull p).lower (Nat.zero_le _))).integral
  refine ⟨C, fun i => ?_⟩
  change |pairing (y (p i)) (u i)| ≤ _
  rw [pairing_eq (hu.test i) (hy.1 _)]
  exact h i

theorem pairing_congr {u z : X → Y} (hu : Inside U u) (he : EqOn y z U) :
    pairing y u = pairing z u := by
  change Tube.hamInt _ _ = Tube.hamInt _ _
  congr 1
  funext x
  by_cases hx : x ∈ U
  · rw [he hx]
  · simp [hu.off_eq hx]

theorem pairing_sub (y z u : X → Y) :
    pairing (y-z) u = pairing y u - pairing z u := by
  change Tube.hamInt _ _ = Tube.hamInt _ _ - Tube.hamInt _ _
  rw [← map_sub]
  congr 1
  exact funext fun _ => dotProduct_sub ..

theorem pairing_zero (u : X → Y) : pairing 0 u = 0 := by
  simpa using pairing_sub 0 0 u

theorem eq_of_pairing (ho : IsOpen U) {z : X → Y}
    (hy : Reg k U y) (hz : Reg l U z)
    (he : ∀ u, Test ∞ U u → pairing y u = pairing z u) :
    EqOn y z U := by
  intro x hx
  by_contra hn
  let v := y x - z x
  have hp : 0 < v ⬝ᵥ v := by
    refine lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => mul_self_nonneg _) (Ne.symm ?_)
    simpa using show v ≠ 0 from sub_ne_zero.mpr hn
  have hw : Reg 0 U (y-z) := fun x hx =>
    ((hy x hx).of_le (by simp)).sub ((hz x hx).of_le (by simp))
  obtain ⟨χ, hχ, e⟩ := cutoff (x := x) (inter_mem (ho.mem_nhds hx)
    ((contDiffAt_const.dotProduct (hw x hx)).continuousAt.eventually_const_lt hp))
  let u (t) := (χ t)^2 • v
  have hu : Test ∞ U u :=
    ⟨(hχ.cd.pow 2).smul contDiff_const, (hχ.mono inter_subset_left).inside.post
      (fun _ h => by simp [u, h])⟩
  have hi : Test 0 U (fun t => u t ⬝ᵥ (y-z) t) := by
    have h0 := hu.inside.post (g := fun t => u t ⬝ᵥ (y-z) t) (fun _ h => by simp [h])
    exact ⟨h0.contDiff (fun t ht => ((hu.reg t ht).of_le (by simp)).dotProduct (hw t ht)), h0⟩
  have : 0 < pairing (y-z) u := by
    rw [pairing_eq hu hw]
    refine integral_pos_of_integrable_nonneg_nonzero (x := x)
      hi.cd.continuous (hi.inside.integrable hi.reg) (fun t => ?_) ?_
    · by_cases ht : χ t = 0
      · simp [u, ht]
      change 0 ≤ _ ⬝ᵥ _
      unfold u
      rw [smul_dotProduct]
      exact mul_nonneg (sq_nonneg _) (hχ.inside.2 (subset_closure ht)).2.le
    · change u x ⬝ᵥ v ≠ 0
      unfold u
      rw [e.self_of_nhds, Pi.one_apply, one_pow, one_smul]
      exact hp.ne'
  rw [pairing_sub, he u hu, sub_self] at this
  exact lt_irrefl _ this

end

/-! ## Formal adjoints

For functional-analytic use we work with total-linear versions.
They agree at points of differentiability. -/

open WJ

theorem pdL_exists (x : X) (i : Ix) :
    ∃ L : (X → E) →ₗ[ℝ] E, ∀ u, DifferentiableAt ℝ u x → L u = pd i u x := by
  let S : Submodule ℝ (X → E) :=
    { carrier := {u | DifferentiableAt ℝ u x}
      zero_mem' := differentiableAt_const _
      add_mem' := fun h h' => DifferentiableAt.add h h'
      smul_mem' := fun c _ h => DifferentiableAt.const_smul h c }
  let T : S →ₗ[ℝ] E :=
    { toFun := fun u => pd i u.val x
      map_add' := fun u v => pd_add u.property v.property
      map_smul' := fun c _ => pd_const_smul c }
  obtain ⟨L, h⟩ := T.exists_extend
  exact ⟨L, fun u hu => LinearMap.congr_fun h ⟨u, hu⟩⟩

def pdL (i : Ix) : (X → E) →ₗ[ℝ] (X → E) :=
  LinearMap.pi fun x => (pdL_exists x i).choose

theorem pdL_eq {x} {u : X → E} (hu : DifferentiableAt ℝ u x) (i) :
    pdL i u x = pd i u x := (pdL_exists x i).choose_spec _ hu

local notation "BField" => X → Mat 10 10

def conn (g : X → G) (x) := chr (j1 g x)

/-- Lower order coefficient of the divergence. -/
abbrev Connection := V 4 → Mat 4 10

def divOp (g : Connection) (s : X → G) (x : X) :=
  g x *ᵥ s x + ∑ i, q i *ᵥ pd i s x

def killOp (g : Connection) (v : X → X) (x : X) :=
  (g x)ᵀ *ᵥ v x - ∑ i, (q i)ᵀ *ᵥ pd i v x

def dOp (g : Connection) : (X → G) →ₗ[ℝ] (X → X) where
  toFun s x := g x *ᵥ s x + ∑ i, q i *ᵥ pdL i s x
  map_add' u v := by
    funext x
    simp only [map_add, Pi.add_apply, mulVec_add, Finset.sum_add_distrib]
    exact add_add_add_comm ..
  map_smul' c u := by
    funext x
    simp only [map_smul, Pi.smul_apply, mulVec_smul, RingHom.id_apply, smul_add, Finset.smul_sum]

def kOp (g : Connection) : (X → X) →ₗ[ℝ] (X → G) where
  toFun v x := (g x)ᵀ *ᵥ v x - ∑ i, (q i)ᵀ *ᵥ pdL i v x
  map_add' u v := by
    funext x
    simp only [map_add, Pi.add_apply, mulVec_add, Finset.sum_add_distrib]
    exact add_sub_add_comm ..
  map_smul' c u := by
    funext x
    simp only [map_smul, Pi.smul_apply, mulVec_smul, RingHom.id_apply, smul_sub, Finset.smul_sum]

def matOp (B : BField) : (X → G) →ₗ[ℝ] (X → G) where
  toFun s x := B x *ᵥ s x
  map_add' _ _ := funext fun _ => mulVec_add ..
  map_smul' c u := funext fun x => mulVec_smul (B x) c (u x)

def elliptic (g : Connection) (B : BField) : (X → X) →ₗ[ℝ] (X → X) :=
  dOp g ∘ₗ matOp B ∘ₗ kOp g

variable {a : X → G} {g : Connection} {s : X → G} {v : X → X} {x : X} {B : BField}

theorem dOp_eq (hs : DifferentiableAt ℝ s x) : dOp g s x = divOp g s x := by
  change _ + ∑ i, q i *ᵥ pdL i s x = _
  simp only [pdL_eq hs]
  rfl

theorem kOp_eq (hv : DifferentiableAt ℝ v x) : kOp g v x = killOp g v x := by
  change _ - ∑ i, (q i)ᵀ *ᵥ pdL i v x = _
  simp only [pdL_eq hv]
  rfl

theorem dOp_conn (hs : DifferentiableAt ℝ s x) : dOp (conn a) s x = D a s x := dOp_eq hs

theorem kOp_conn (hv : DifferentiableAt ℝ v x) : kOp (conn a) v x = K a v x := kOp_eq hv

theorem dOp_zero (hs : s =ᶠ[𝓝 x] 0) : dOp g s x = 0 := by
  rw [dOp_eq ((differentiableAt_const _).congr_of_eventuallyEq hs), divOp]
  simp [hs.pd_eq, hs.eq_of_nhds]
  simp [pd]

theorem kOp_zero (hv : v =ᶠ[𝓝 x] 0) : kOp g v x = 0 := by
  rw [kOp_eq ((differentiableAt_const _).congr_of_eventuallyEq hv), killOp]
  simp [hv.pd_eq, hv.eq_of_nhds]
  simp [pd]

theorem Healthy.conn (hg : Healthy ((n+1 : ℕ)) U a) : Reg n U (conn a) :=
  fun x hx => chr_cd (j1_cd (hg.1 x hx) (by simp)) (hg.2 x hx)

theorem LocalBounded.pdL_bound {u : ι → X → E} (hu : LocalBounded (n+1) U u) (j) :
    LocalBounded n U (fun i => pdL j (u i)) := by
  have e (i x) (hx : x ∈ U) : pdL j (u i) =ᶠ[𝓝 x] pd j (u i) :=
    ((hu.1 i x hx).eventually (by simp)).mono fun _ c => pdL_eq (c.differentiableAt (by simp)) j
  have h := hu.pd j
  refine ⟨fun i x hx => (h.1 i x hx).congr_of_eventuallyEq (e i x hx), fun A hA hs => ?_⟩
  obtain ⟨C, hC⟩ := h.2 A hA hs
  exact ⟨C, fun i x hx => (jnorm_congr (e i x (hs hx))).trans_le (hC i x hx)⟩

theorem LocalBounded.dOp_bound {u : ι → X → G} (hu : LocalBounded (n+1) U u)
    {g : ι → Connection} (hg : LocalBounded n U g) : LocalBounded n U (fun j => dOp (g j) (u j)) := by
  have hpd : LocalBounded n U (fun j x i => pdL i (u j) x) :=
    LocalBounded.pi (hu.pdL_bound)
  exact (hg.prod ((hu.lower n.le_succ).prod hpd)).map
    (fun z => z.1 *ᵥ z.2.1 + ∑ i, q i *ᵥ z.2.2 i)
    ((contDiff_fst.matrix_mulVec contDiff_snd.fst).add (ContDiff.sum fun i _ =>
      contDiff_const.matrix_mulVec (contDiff_pi.mp contDiff_snd.snd i)))

theorem LocalBounded.kOp_bound {u : ι → X → X} (hu : LocalBounded (n+1) U u)
    {g : ι → Connection} (hg : LocalBounded n U g) : LocalBounded n U (fun j => kOp (g j) (u j)) := by
  have hpd : LocalBounded n U (fun j x i => pdL i (u j) x) :=
    LocalBounded.pi (hu.pdL_bound)
  exact (hg.prod ((hu.lower n.le_succ).prod hpd)).map
    (fun z => z.1ᵀ *ᵥ z.2.1 - ∑ i, (q i)ᵀ *ᵥ z.2.2 i)
    ((contDiff_fst.matrix_transpose.matrix_mulVec contDiff_snd.fst).sub (ContDiff.sum fun i _ =>
      contDiff_const.matrix_mulVec (contDiff_pi.mp contDiff_snd.snd i)))

theorem LocalBounded.matOp_bound {u : ι → X → G} (hu : LocalBounded n U u)
    {B : ι → BField} (hb : LocalBounded n U B) : LocalBounded n U (fun j => matOp (B j) (u j)) :=
  (hb.prod hu).map (fun z => z.1 *ᵥ z.2) (contDiff_fst.matrix_mulVec contDiff_snd)

theorem Packet.d {u : ι → X → G} (hu : Packet (n+1:ℕ) U u)
    {g : ι → Connection} (hg : LocalBounded n U g) : Packet n U (fun j => dOp (g j) (u j)) :=
  hu.follow (hu.loc.dOp_bound hg) (fun _ _ => dOp_zero)

theorem Test.d (hu : Test (n+1:ℕ) U s) (hg : Reg n U g) :
    Test n U (dOp g s) :=
  (hu.packet.d hg.constant).test ()

theorem Reg.d (hu : Reg (n+1:ℕ) U s) (hg : Reg n U g) :
    Reg n U (dOp g s) :=
  (hu.constant.dOp_bound hg.constant).1 ()

theorem Packet.k {u : ι → X → X} (hu : Packet (n+1:ℕ) U u)
    {g : ι → Connection} (hg : LocalBounded n U g) : Packet n U (fun j => kOp (g j) (u j)) :=
  hu.follow (hu.loc.kOp_bound hg) (fun _ _ => kOp_zero)

theorem Test.k (hu : Test (n+1:ℕ) U v) (hg : Reg n U g) :
    Test n U (kOp g v) :=
  (hu.packet.k hg.constant).test ()

theorem Reg.k (hu : Reg (n+1:ℕ) U v) (hg : Reg n U g) :
    Reg n U (kOp g v) :=
  (hu.constant.kOp_bound hg.constant).1 ()

theorem Packet.mat {u : ι → X → G} (hu : Packet n U u)
    {B : ι → BField} (hb : LocalBounded n U B) : Packet n U (fun j => matOp (B j) (u j)) :=
  hu.post (hu.loc.matOp_bound hb) (fun j x h => by change B j x *ᵥ u j x = _; simp [h])

theorem Test.mat (hu : Test n U s) (hb : Reg n U B) :
    Test n U (matOp B s) :=
  (hu.packet.mat hb.constant).test ()

theorem Reg.mat (hu : Reg n U s) (hb : Reg n U B) :
    Reg n U (matOp B s) :=
  (hu.constant.matOp_bound hb.constant).1 ()

structure Coeff (n : ℕ) (U : Set X) (g : Connection) (B : BField) : Prop where
  con : Reg (n-1 : ℕ) U g
  mat : Reg n U B
  pos : ∀ x ∈ U, (B x).PosDef

theorem Coeff.lower (hc : Coeff n U g B) (h : m ≤ n) : Coeff m U g B :=
  ⟨hc.con.lower_nat (by omega), hc.mat.lower_nat h, hc.pos⟩

/-- Local uniform bounds on elliptic coefficients and compact positivity. -/
structure FieldCoeff (n : ℕ) (U : Set X) (g : ι → Connection) (B : ι → BField) : Prop where
  con : LocalBounded (n-1) U g
  mat : LocalBounded n U B
  clean (A : Set X) : IsCompact A → A ⊆ U →
    ∃ K, IsCompact K ∧ (∀ b ∈ K, b.PosDef) ∧ ∀ i, MapsTo (B i) A K

section

variable {g : ι → Connection} {B : ι → BField}

theorem FieldCoeff.lower (hc : FieldCoeff n U g B) (h : m ≤ n) : FieldCoeff m U g B :=
  ⟨hc.con.lower (by omega), hc.mat.lower h, hc.clean⟩

theorem FieldCoeff.coeff (hc : FieldCoeff n U g B) (i) : Coeff n U (g i) (B i) := by
  refine ⟨hc.con.1 i, hc.mat.1 i, fun x hx => ?_⟩
  obtain ⟨_, _, h, hm⟩ := hc.clean {x} isCompact_singleton (singleton_subset_iff.mpr hx)
  exact h _ (hm i rfl)

theorem FieldCoeff.pull (hc : FieldCoeff n U g B) {σ : Type} (p : σ → ι) :
    FieldCoeff n U (g ∘ p) (B ∘ p) :=
  ⟨hc.con.pull p, hc.mat.pull p, fun A k s =>
    let ⟨_, k', h, hm⟩ := hc.clean A k s
    ⟨_, k', h, fun _ => hm _⟩⟩

end

theorem Coeff.constant (hc : Coeff n U g B) :
    FieldCoeff n U (fun _ : ι => g) (fun _ => B) :=
  ⟨hc.con.constant, hc.mat.constant, fun A k s =>
    ⟨B '' A, k.image_of_continuousOn fun x hx =>
      (hc.mat x (s hx)).continuousAt.continuousWithinAt,
      forall_mem_image.mpr fun x hx => hc.pos x (s hx),
      fun _ _ hx => mem_image_of_mem _ hx⟩⟩

theorem Reg.ell (hv : Reg (n+2:ℕ) U v)
    (hc : Coeff (n+2) U g B) : Reg n U (elliptic g B v) := by
  have hc' := hc.lower (Nat.le_succ _)
  exact ((hv.k hc.con).mat hc'.mat).d hc'.con

theorem Test.ell (hv : Test (n+2:ℕ) U v)
    (hc : Coeff (n+2) U g B) : Test n U (elliptic g B v) := by
  have hc' := hc.lower (Nat.le_succ _)
  exact ((hv.k hc.con).mat hc'.mat).d hc'.con

theorem Packet.ell {g : ι → Connection} {B : ι → BField} {v : ι → X → X} (hv : Packet (n+2:ℕ) U v)
    (hc : FieldCoeff (n+2) U g B) : Packet n U (fun i => elliptic (g i) (B i) (v i)) := by
  have hc' := hc.lower (Nat.le_succ _)
  exact ((hv.k hc.con).mat hc'.mat).d hc'.con

theorem current_div (g : Connection) (hs : DifferentiableAt ℝ s x)
    (hv : DifferentiableAt ℝ v x) :
    divOp g s x ⬝ᵥ v x - s x ⬝ᵥ killOp g v x =
      ∑ i, pd i (fun y => (q i *ᵥ s y) ⬝ᵥ v y) x := by
  have e := current_D 0 hs hv
  change divOp (conn 0) s x ⬝ᵥ v x - s x ⬝ᵥ killOp (conn 0) v x = _ at e
  rw [← e]
  simp only [divOp, killOp, add_dotProduct, dotProduct_sub, mv_dot]
  abel

theorem pairing_comm {I : Type} [Fintype I] (f h : X → I → ℝ) :
    pairing f h = pairing h f :=
  congr_arg (Tube.hamInt volume) (funext fun _ => dotProduct_comm ..)

private theorem pair (g : Connection) (hs : Reg 1 U s) (hv : Reg 1 U v)
    (ht : Met U s v) :
    pairing v (dOp g s) = pairing (kOp g v) s := by
  let w i x := q i *ᵥ s x ⬝ᵥ v x
  have hw i : Inside U (w i) := ht.inside
    (fun _ h => by simp [w, h.self_of_nhds]) (fun _ h => by simp [w, h.self_of_nhds])
  have cw i : Reg 1 U (w i) := fun x hx =>
    (contDiffAt_const.matrix_mulVec (hs x hx)).dotProduct (hv x hx)
  have h₁ : Inside U (fun x => dOp g s x ⬝ᵥ v x) := ht.inside
    (fun _ h => by rw [dOp_zero h, zero_dotProduct])
    (fun _ h => by simp [h.self_of_nhds])

  have h₂ : Inside U (fun x => s x ⬝ᵥ kOp g v x) := ht.inside
    (fun _ h => by simp [h.self_of_nhds])
    (fun _ h => by rw [kOp_zero h, dotProduct_zero])
  have eq : (fun x => dOp g s x ⬝ᵥ v x) - (fun x => s x ⬝ᵥ kOp g v x) =
      ∑ i, pd i (w i) := by
    funext x
    rw [Pi.sub_apply, Finset.sum_apply]
    by_cases hx : x ∈ U
    · have ds := (hs x hx).differentiableAt one_ne_zero
      have dv := (hv x hx).differentiableAt one_ne_zero
      rw [dOp_eq ds, kOp_eq dv]
      exact current_div g ds dv
    rw [h₁.off_eq hx, h₂.off_eq hx, sub_self]
    exact (Finset.sum_eq_zero fun i _ => ((hw i).pd i).off_eq hx).symm
  change Tube.hamInt _ _ = Tube.hamInt _ _
  rw [← sub_eq_zero, ← map_sub, eq, map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  have hi : Integrable (pd i (w i)) :=
    ((hw i).pd i).integrable (n := 0) fun x hx => (cw i x hx).pd i (by decide)
  rw [Tube.hamInt_of_integrable _ hi]
  exact integral_pd ((hw i).contDiff (cw i)) (hw i).1 i

theorem pair_d (g : Connection) (hs : Test 1 U s) (hv : Reg 1 U v) :
    pairing v (dOp g s) = pairing (kOp g v) s :=
  pair g hs.reg hv (Met.of_left hs.inside)

theorem pair_k (g : Connection) (hs : Reg 1 U s) (hv : Test 1 U v) :
    pairing s (kOp g v) = pairing (dOp g s) v := by
  rw [pairing_comm, ← pair g hs hv.reg (Met.of_right hv.inside), pairing_comm]

theorem pair_mat (hp : ∀ x ∈ U, (B x).PosDef) (hs : Inside U s) (w : X → G) :
    pairing w (matOp B s) = pairing (matOp B w) s := by
  change Tube.hamInt _ _ = Tube.hamInt _ _
  congr 1
  funext x
  change (B x *ᵥ s x) ⬝ᵥ w x = s x ⬝ᵥ (B x *ᵥ w x)
  rw [mv_dot]
  by_cases hx : x ∈ U
  · rw [show (B x)ᵀ = B x by simpa using (hp x hx).isHermitian.eq]
  simp [hs.off_eq hx]

theorem pair_ell (hc : Coeff 2 U g B) (hv : Test 2 U v) {w : X → X}
    (hw : Reg 2 U w) :
    pairing w (elliptic g B v) = pairing (elliptic g B w) v := by
  have h := hc.lower (Nat.le_succ 1)
  have hk := hv.k (n := 1) hc.con
  change pairing w (dOp g (matOp B (kOp g v))) = _
  rw [pair_d g (hk.mat h.mat) (hw.of_le (by decide)), pair_mat hc.pos hk.inside]
  exact pair_k g ((hw.k (n := 1) hc.con).mat h.mat) (hv.lower (by decide))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EAlg.Weak

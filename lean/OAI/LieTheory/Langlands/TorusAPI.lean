module

public import OAI.LieTheory.Langlands.SubTor.Torus
public import Mathlib.Algebra.Module.ZLattice.Basic

/-!
# API: tori in compact Lie groups

Assume `[TorusTheory.{u}]` where `G : Type u`. This assumption to be discharged
in closure. See also `RootAPI` for roots and Weyl integration, which uses this file.
-/

@[expose] public section

noncomputable section

open Function MeasureTheory
open scoped RealInnerProductSpace Real
open Complex (I)

universe u

namespace OAI.LieTheory.Langlands

open MeasureTheory.Langlands NumberTheory.Langlands

class TorusTheory.For (G : Type*) [Group G] [TopologicalSpace G] : Prop where
  -- Exponential
  coe_exp [IsCompactLie G] (T : SubTor G) (x : T.h) : (T.exp x : G) = LieAlg.exp x.val
  exp_add [IsCompactLie G] (T : SubTor G) (x y : T.h) : T.exp (x + y) = T.exp x * T.exp y
  continuous_exp [IsCompactLie G] (T : SubTor G) : Continuous T.exp
  isOpenMap_exp [IsCompactLie G] (T : SubTor G) : IsOpenMap T.exp
  exp_surjective [IsCompactLie G] (T : SubTor G) : Surjective T.exp
  -- Lattices
  mem_X [IsCompactLie G] (T : SubTor G) {m : T.h} :
    m ∈ T.X ↔ ∀ y ∈ T.Y, ∃ n : ℤ, ⟪m, y⟫ = n
  mem_Y [IsCompactLie G] (T : SubTor G) {y : T.h} :
    y ∈ T.Y ↔ T.exp ((2 * π) • y) = 1
  mem_Y_dual [IsCompactLie G] (T : SubTor G) {y : T.h} :
    y ∈ T.Y ↔ ∀ m ∈ T.X, ∃ n : ℤ, ⟪m, y⟫ = n
  discreteTopology_X [IsCompactLie G] (T : SubTor G) : DiscreteTopology T.X
  discreteTopology_Y [IsCompactLie G] (T : SubTor G) : DiscreteTopology T.Y
  span_X [IsCompactLie G] (T : SubTor G) : Submodule.span ℝ (T.X : Set T.h) = ⊤
  span_Y [IsCompactLie G] (T : SubTor G) : Submodule.span ℝ (T.Y : Set T.h) = ⊤
  -- Characters
  char_exp [IsCompactLie G] (T : SubTor G) {m} (hm : m ∈ T.X)
    (x : T.h) : T.char m (T.exp x) = Complex.exp (⟪m, x⟫ * I)
  bijective_char [IsCompactLie G] (T : SubTor G) : Bijective (fun m : T.X ↦ T.char m.val)
  dense_zpow_iff [IsCompactLie G] (T : SubTor G) (t : T.S) :
    DenseRange (fun n : ℤ ↦ t ^ n) ↔ ∀ m ∈ T.X, m ≠ 0 → T.char m t ≠ 1
  ae_dense_zpow [IsCompactLie G] (T : SubTor G) [MeasurableSpace G] [BorelSpace G] :
    ∀ᵐ t ∂haarProb T.S, DenseRange (fun n : ℤ ↦ t ^ n)
  -- Weyl group
  finite_W [IsCompactLie G] (T : SubTor G) : Finite T.W
  mem_W [IsCompactLie G] (T : SubTor G) {w : T.h ≃ₗᵢ[ℝ] T.h} :
    w ∈ T.W ↔ ∃ g, T.Represents g w
  mem_normalizer [IsCompactLie G] (T : SubTor G) {g} :
    g ∈ Subgroup.normalizer T.S ↔ ∃ w : T.W, T.Represents g w.val
  coe_onS [IsCompactLie G] (T : SubTor G) {g} (w : T.W) (hg : T.Represents g w.val)
    (s : T.S) : (T.onS w s : G) = g * s * g⁻¹
  onS_exp [IsCompactLie G] (T : SubTor G) (w : T.W) (x : T.h) :
    T.onS w (T.exp x) = T.exp (w.val x)
  -- Maximal tori
  exists_isMax' [IsCompactLie G] : ∃ T : SubTor G, T.IsMax
  exists_max_extension [IsCompactLie G] (T : SubTor G) : ∃ T' : SubTor G, T'.IsMax ∧ T.S ≤ T'.S
  connected_centralizer [IsCompactLie G] [ConnectedSpace G] (T : SubTor G) :
    ConnectedSpace (Subgroup.centralizer (T.S : Set G))
  exists_conj [IsCompactLie G] {T : SubTor G} (hT : T.IsMax) (T' : SubTor G) :
    ∃ g : G, ∀ t ∈ T'.S, g * t * g⁻¹ ∈ T.S
  exists_conj_Ad [IsCompactLie G] {T : SubTor G} (hT : T.IsMax) (x : LieAlg G) :
    ∃ g : G, LieAlg.Ad g x ∈ T.h
  centralizer_eq [IsCompactLie G] [ConnectedSpace G] {T : SubTor G} (hT : T.IsMax) :
    Subgroup.centralizer (T.S : Set G) = T.S
  exists_isConj [IsCompactLie G] [ConnectedSpace G] {T : SubTor G} (hT : T.IsMax) (g : G) :
    ∃ t : T.S, IsConj g t.val
  isConj_iff [IsCompactLie G] {T : SubTor G} (hT : T.IsMax) (s t : T.S) :
    IsConj s.val t.val ↔ ∃ w : T.W, T.onS w s = t

class TorusTheory : Prop where
  instTorusTheory (G : Type u) [Group G] [TopologicalSpace G] : TorusTheory.For G

attribute [instance] TorusTheory.instTorusTheory

namespace SubTor

export TorusTheory.For (
  coe_exp exp_add continuous_exp isOpenMap_exp exp_surjective mem_X mem_Y mem_Y_dual
  discreteTopology_X discreteTopology_Y span_X span_Y char_exp bijective_char dense_zpow_iff
  ae_dense_zpow finite_W mem_W mem_normalizer coe_onS onS_exp exists_max_extension
  connected_centralizer
)

end SubTor

namespace SubTor.IsMax

export TorusTheory.For (
  exists_conj exists_conj_Ad centralizer_eq exists_isConj isConj_iff
)

end SubTor.IsMax

attribute [instance] TorusTheory.For.finite_W
  TorusTheory.For.discreteTopology_X TorusTheory.For.discreteTopology_Y

namespace SubTor

variable {G : Type*} [Group G] [TopologicalSpace G] [IsCompactLie G] [TorusTheory.For G]
    (T : SubTor G)

lemma exists_isMax (G : Type*) [Group G] [TopologicalSpace G] [IsCompactLie G]
    [TorusTheory.For G] : ∃ T : SubTor G, T.IsMax :=
  TorusTheory.For.exists_isMax'

instance : IsZLattice ℝ T.X := ⟨T.span_X⟩

instance : IsZLattice ℝ T.Y := ⟨T.span_Y⟩

@[simp] lemma exp_zero : T.exp 0 = 1 :=
  mul_left_cancel (by simpa using (T.exp_add 0 0).symm
    : T.exp 0 * T.exp 0 = T.exp 0 * 1)

@[simp] lemma exp_neg (x) : T.exp (-x) = (T.exp x)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← T.exp_add, neg_add_cancel, T.exp_zero])

@[simp] lemma char_zero (s : T.S) : T.char 0 s = 1 := by
  obtain ⟨x, rfl⟩ := T.exp_surjective s
  rw [T.char_exp T.X.zero_mem, inner_zero_left, Complex.ofReal_zero, zero_mul, Complex.exp_zero]

lemma char_add {m n} (hm : m ∈ T.X) (hn : n ∈ T.X) (s : T.S) :
    T.char (m + n) s = T.char m s * T.char n s := by
  obtain ⟨x, rfl⟩ := T.exp_surjective s
  rw [T.char_exp (T.X.add_mem hm hn), T.char_exp hm, T.char_exp hn, inner_add_left,
    Complex.ofReal_add, add_mul, Complex.exp_add]

lemma char_neg {m} (hm : m ∈ T.X) (s : T.S) :
    T.char (-m) s = (T.char m s)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by
    rw [← T.char_add (T.X.neg_mem hm) hm, neg_add_cancel, T.char_zero])

lemma norm_char {m} (hm : m ∈ T.X) (s : T.S) : ‖T.char m s‖ = 1 := by
  obtain ⟨x, rfl⟩ := T.exp_surjective s
  rw [T.char_exp hm, Complex.norm_exp_ofReal_mul_I]

lemma char_inj {m n} (hm : m ∈ T.X) (hn : n ∈ T.X) (h : T.char m = T.char n) : m = n :=
  congrArg Subtype.val (show (⟨m, hm⟩ : T.X) = ⟨n, hn⟩ from T.bijective_char.injective h)

@[simp] lemma onS_one (s : T.S) : T.onS 1 s = s := by
  obtain ⟨x, rfl⟩ := T.exp_surjective s
  rw [T.onS_exp]
  rfl

lemma onS_mul (w w' : T.W) (s : T.S) : T.onS (w * w') s = T.onS w (T.onS w' s) := by
  obtain ⟨x, rfl⟩ := T.exp_surjective s
  rw [T.onS_exp, T.onS_exp w', T.onS_exp]
  rfl

lemma w_mem_Y (w : T.W) {y} (hy : y ∈ T.Y) : w.val y ∈ T.Y := by
  rw [T.mem_Y, ← map_smul, ← T.onS_exp, T.mem_Y.mp hy, map_one]

lemma w_mem_X (w : T.W) {m} (hm : m ∈ T.X) : w.val m ∈ T.X := by
  rw [T.mem_X]
  intro y hy
  obtain ⟨n, hn⟩ := T.mem_X.mp hm _ (T.w_mem_Y w⁻¹ hy)
  refine ⟨n, ?_⟩
  rw [← hn, ← w.val.inner_map_map m]
  change _ = ⟪_, w.val (w.val.symm y)⟫
  rw [LinearIsometryEquiv.apply_symm_apply]

lemma char_onS (w : T.W) {m} (hm : m ∈ T.X) (s : T.S) :
    T.char (w.val m) (T.onS w s) = T.char m s := by
  obtain ⟨x, rfl⟩ := T.exp_surjective s
  rw [T.onS_exp, T.char_exp (T.w_mem_X w hm), T.char_exp hm, w.val.inner_map_map]

lemma exists_represents (w : T.W) : ∃ g, T.Represents g w.val :=
  T.mem_W.mp w.property

end SubTor

end OAI.LieTheory.Langlands

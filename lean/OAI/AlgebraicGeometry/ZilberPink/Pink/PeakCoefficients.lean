module

public import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.FlagLineBasic
import OAI.NumberTheory.Transcendence.Groups.Affine.Euclidean
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Peaks: the coefficient
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Pink

open OAI.NumberTheory.Transcendence Groups Matrix Set OAI.NumberTheory.Transcendence.MumfordTate PurePeriod Filter Topology

open scoped InnerProductSpace

variable {s : PureDomain} {L : FlagLine s}

structure Peak (L : FlagLine s) where
  c : (L.m → ℂ) →ₗ[ℂ] ℂ
  one : c L.baseGenerator = 1
  le (g : s.G) : 1 ≤ ‖c (L.R (s.r g) *ᵥ L.baseGenerator)‖
  strict (g : s.G) : g • s.o ≠ s.o → 1 < ‖c (L.R (s.r g) *ᵥ L.baseGenerator)‖
  growth : ∃ (C : ℝ) (d : ℕ), 0 ≤ C ∧ ∀ g, s.size g ≤ C * ‖c (L.R (s.r g) *ᵥ L.baseGenerator)‖^d

abbrev travel (L : FlagLine s) (g : s.G) : (L.m → ℂ) →ₗ[ℂ] (L.m → ℂ) :=
  (L.R (s.r g)).mulVecLin

abbrev spark (L : FlagLine s) (g : s.G) := travel L g L.baseGenerator

lemma travel_one (L : FlagLine s) (v) : travel L 1 v = v := by simp [travel]

lemma travel_mul (L : FlagLine s) (g h) (v) :
    travel L (g*h) v = travel L g (travel L h v) := by
  simp [travel]

lemma spark_one (L : FlagLine s) : spark L 1 = L.baseGenerator := travel_one L _

lemma spark_mul (L : FlagLine s) (g h) : spark L (g*h) = travel L g (spark L h) :=
  travel_mul L _ _ _

lemma spark_mem (L : FlagLine s) (g) : spark L g ∈ L.line (g • s.o) :=
  (L.mem_smul_iff ..).mpr L.baseGenerator_mem

lemma spark_ne (L : FlagLine s) (g) : spark L g ≠ 0 := by
  intro h
  exact L.baseGenerator_ne (by rw [← spark_one L, ← inv_mul_cancel g,spark_mul,h,map_zero])

lemma spark_continuous (L : FlagLine s) : Continuous (spark L) :=
  (L.regular.continuous_euclidean.comp s.continuous).matrix_mulVec continuous_const

def turn {G : Type} [Group G] (j g : G) : G := j * g⁻¹ * j

structure PeakCoefficients (L : FlagLine s) where
  inj : Function.Injective s.F
  j : s.G
  sq : j * j = 1
  fix : j • s.o = s.o
  unit {g} : g • s.o = s.o → turn j g = g⁻¹
  rays (x : s.D) : ∃ u : ℕ → s.G, u 0 • s.o = x ∧
    Tendsto u atTop (𝓝 1) ∧
    (∀ n, u (n+1) * u (n+1) = u n) ∧ (∀ n, turn j (u n) = u n)
  W : (L.m → ℂ) →ₗ[ℂ] EuclideanSpace ℂ L.m
  injects : Function.Injective W
  adj (g v w) :
    ⟪W (travel L g v),W w⟫_ℂ = ⟪W v,W (travel L (turn j g) w)⟫_ℂ
  norm : ‖W L.baseGenerator‖ = 1

namespace PeakCoefficients
variable (p : PeakCoefficients L)

def c : (L.m → ℂ) →ₗ[ℂ] ℂ where
  toFun v := ⟪p.W L.baseGenerator,p.W v⟫_ℂ
  map_add' := by intros; rw [map_add,inner_add_right]
  map_smul' := by intros; rw [map_smul,inner_smul_right]; rfl

lemma one : p.c L.baseGenerator = 1 := by
  show ⟪p.W L.baseGenerator,p.W L.baseGenerator⟫_ℂ = 1
  rw [inner_self_eq_norm_sq_to_K,p.norm]; simp

abbrev height (g) := ‖p.c (spark L g)‖

lemma height_cont : Continuous p.height :=
  (p.c.continuous_of_finiteDimensional.comp (spark_continuous L)).norm

lemma gram (g h) :
    ⟪p.W (spark L g),p.W (spark L h)⟫_ℂ = p.c (spark L (turn p.j g * h)) := by
  rw [spark_mul]
  exact p.adj ..

lemma turn_inv (g) : turn p.j g⁻¹ = (turn p.j g)⁻¹ := by
  simp [turn,mul_assoc,inv_eq_of_mul_eq_one_right p.sq]

lemma height_turn (g) : p.height (turn p.j g) = p.height g := by
  rw [height,height]
  have e := p.gram g 1
  rw [spark_one,mul_one] at e
  rw [← e]
  exact norm_inner_symm ..

lemma right (g) {k : s.G} (h : k • s.o = s.o) : p.height (g*k) = p.height g := by
  have m := spark_mem L k
  rw [h] at m
  obtain ⟨z,e⟩ := L.line_mul L.baseGenerator_mem L.baseGenerator_ne m
  have hn := congrArg Norm.norm (p.gram k k)
  rw [p.unit h,inv_mul_cancel,spark_one,p.one,← e,map_smul,inner_self_eq_norm_sq_to_K] at hn
  simp [norm_smul,p.norm] at hn
  have : ‖z‖ = 1 := by rcases hn with h|h <;> linarith [norm_nonneg z]
  rw [height,spark_mul, ← e,map_smul,map_smul,norm_smul,this,one_mul]

lemma height_inv (g) : p.height g⁻¹ = p.height g := by
  -- turn(g⁻¹ * j) = g * j
  rw [← p.right _ p.fix, ← p.height_turn]
  rw [turn,_root_.mul_inv_rev,inv_inv, mul_inv_cancel_left]
  exact p.right _ p.fix

lemma height_eq {g h : s.G} (e : g • s.o = h • s.o) :
    p.height g = p.height h := by
  simpa using p.right h (k := h⁻¹*g) (by rw [mul_smul,e,inv_smul_smul])

lemma height_square {g} (h : turn p.j g = g) :
    p.height (g*g) = ‖p.W (spark L g)‖^2 := by
  have e := congrArg Norm.norm (p.gram g g)
  rw [h,inner_self_eq_norm_sq_to_K] at e
  simpa [height] using e.symm

lemma doubles {g} (h : turn p.j g = g) :
    p.height g ^2 ≤ p.height (g*g) := by
  rw [p.height_square h]
  refine pow_le_pow_left₀ (norm_nonneg _) ?_ _
  simpa only [p.norm,one_mul] using!  norm_inner_le_norm (𝕜 := ℂ) (p.W L.baseGenerator) (p.W (spark L g))

lemma bound (g : s.G) :
    1 ≤ p.height g ∧ (g • s.o ≠ s.o → 1 < p.height g) := by
  obtain ⟨y,e,-,sq,sym⟩ := p.rays (g • s.o)
  let k := y (0+1)
  have h : turn p.j k = k := sym _
  have a : (k*k) • s.o = g • s.o := (sq 0).symm ▸ e
  rw [← p.height_eq a,← a]
  have eq := norm_sub_sq (𝕜 := ℂ) (p.W (spark L k)) (p.W (spark L k⁻¹))
  rw [p.gram,h,mul_inv_cancel,spark_one,p.one,RCLike.one_re,← p.height_square h,
    ← p.height_square (show turn p.j k⁻¹ = k⁻¹ by rw [p.turn_inv,h]),
    ← _root_.mul_inv_rev,p.height_inv] at eq
  refine ⟨?_,fun n => ?_⟩
  · linarith [sq_nonneg ‖p.W (spark L k) - p.W (spark L k⁻¹)‖]
  · have ne : p.W (spark L k) - p.W (spark L k⁻¹) ≠ 0 := by
      rw [sub_ne_zero, Ne, p.injects.eq_iff]
      intro he
      have e' : k • s.o = k⁻¹ • s.o :=
        p.inj (L.flag_eq (s.color _) (s.color _) (spark_ne L k) (spark_mem L k)
          (by rw [he]; exact spark_mem ..))
      apply n
      rw [mul_smul,e',smul_inv_smul]
    linarith [pow_pos (norm_pos_iff.mpr ne) 2]

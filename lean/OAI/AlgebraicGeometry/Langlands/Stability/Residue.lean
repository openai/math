module

public import OAI.AlgebraicGeometry.Langlands.Stability.Cartesian
public import Mathlib.RingTheory.Valuation.ValuationSubring
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic

/-! Residue fields and relational notation for lifting their elements. -/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.Stability

open IntermediateField Module

open IsLocalRing NNReal

section
variable (F : Type) [NormedField F] [IsUltrametricDist F]

def valNorm : Valuation F ℝ≥0 where
  toFun := nnnorm
  map_zero' := by simp
  map_one' := by simp
  map_mul' := nnnorm_mul
  map_add_le_max' := IsUltrametricDist.nnnorm_add_le_max

def ballRing : ValuationSubring F := (valNorm F).valuationSubring

abbrev Res := ResidueField (ballRing F)

variable {F}

def Lifts (x : F) (a : Res F) : Prop :=
  ∃ h : ‖x‖ ≤ 1, residue (ballRing F) ⟨x, h⟩ = a

lemma lifts_of_mem {x : F} (h : ‖x‖ ≤ 1) : ∃ a, Lifts x a := ⟨_, h, rfl⟩

lemma exists_lift (a : Res F) : ∃ x, Lifts x a := by
  obtain ⟨x, hx⟩ := residue_surjective a
  exact ⟨x.1, x.2, hx⟩

lemma residue_zero (x : ballRing F) :
    residue _ x = 0 ↔ ‖(x : F)‖ < 1 :=
  (residue_eq_zero_iff x).trans ((valNorm F).mem_maximalIdeal_iff)

namespace Lifts

variable {x y : F} {a b : Res F}

lemma of_ball (z : ballRing F) (hz : residue _ z = a) : Lifts (z : F) a :=
  ⟨z.2, hz⟩

lemma zero : Lifts (0 : F) 0 := of_ball 0 (map_zero _)

lemma one : Lifts (1 : F) 1 := of_ball 1 (map_one _)

lemma nat (n : ℕ) : Lifts (n : F) n :=
  of_ball (n : ballRing F) (map_natCast _ n)

lemma add (h : Lifts x a) (g : Lifts y b) : Lifts (x + y) (a + b) := by
  obtain ⟨hx, rfl⟩ := h
  obtain ⟨hy, rfl⟩ := g
  exact of_ball (F := F) _ (map_add _ ⟨x, hx⟩ ⟨y, hy⟩)

lemma mul (h : Lifts x a) (g : Lifts y b) : Lifts (x * y) (a * b) := by
  obtain ⟨hx, rfl⟩ := h
  obtain ⟨hy, rfl⟩ := g
  exact of_ball (F := F) _ (map_mul _ ⟨x, hx⟩ ⟨y, hy⟩)

lemma sub (h : Lifts x a) (g : Lifts y b) : Lifts (x - y) (a - b) := by
  obtain ⟨hx, rfl⟩ := h
  obtain ⟨hy, rfl⟩ := g
  exact of_ball (F := F) _ (map_sub _ ⟨x, hx⟩ ⟨y, hy⟩)

lemma pow (h : Lifts x a) (n : ℕ) : Lifts (x ^ n) (a ^ n) := by
  obtain ⟨hx, rfl⟩ := h
  exact of_ball (F := F) _ (map_pow _ ⟨x, hx⟩ n)

lemma sum {ι : Type*} {s : Finset ι} {x : ι → F} {a : ι → Res F}
    (h : ∀ i ∈ s, Lifts (x i) (a i)) : Lifts (∑ i ∈ s, x i) (∑ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (zero (F := F))
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h i (by simp)).add (ih fun j hj ↦ h j (by simp [hj]))

lemma le (h : Lifts x a) : ‖x‖ ≤ 1 :=
  h.choose

lemma eq_zero (h : Lifts x a) : a = 0 ↔ ‖x‖ < 1 := by
  obtain ⟨hx, rfl⟩ := h
  exact residue_zero _

lemma unit (h : Lifts x a) : a ≠ 0 ↔ ‖x‖ = 1 := by
  rw [Ne, h.eq_zero, not_lt, le_antisymm_iff]
  simp [h.le]

lemma eq_iff (h : Lifts x a) (g : Lifts y b) : a = b ↔ ‖x - y‖ < 1 :=
  sub_eq_zero.symm.trans (h.sub g).eq_zero

lemma unique (h : Lifts x a) (g : Lifts x b) : a = b :=
  (h.eq_iff g).mpr (by simp)

lemma replace (h : Lifts x a) (hy : ‖x - y‖ < 1) : Lifts y a := by
  have : ‖y‖ ≤ 1 := by simpa using nsub h.le hy.le
  obtain ⟨b, g⟩ := lifts_of_mem this
  exact (h.eq_iff g).mpr hy ▸ g

end Lifts

end

variable (F L : Type) [NormedField F] [IsUltrametricDist F] [NormedField L]
  [IsUltrametricDist L] [NormedAlgebra F L]

def ballMap : ballRing F →+* ballRing L where
  toFun x := ⟨algebraMap F L x, by
    change ‖algebraMap F L x‖ ≤ 1
    rw [norm_algebraMap']
    exact x.2⟩
  map_one' := Subtype.ext (map_one (algebraMap F L))
  map_zero' := Subtype.ext (map_zero (algebraMap F L))
  map_add' x y := Subtype.ext (map_add (algebraMap F L) _ _)
  map_mul' x y := Subtype.ext (map_mul (algebraMap F L) _ _)

instance : IsLocalHom (ballMap F L) := by
  constructor
  intro x
  rw [← residue_ne_zero_iff_isUnit, ← residue_ne_zero_iff_isUnit, Ne, Ne, residue_zero,
    residue_zero]
  change (¬ ‖algebraMap F L x‖ < 1) → _
  rw [norm_algebraMap']
  exact id

scoped instance (priority := 100) : Algebra (Res F) (Res L) :=
  (ResidueField.map (ballMap F L)).toAlgebra

variable {F}

lemma Lifts.map {x : F} {a : Res F} (h : Lifts x a) :
    Lifts (algebraMap F L x) (algebraMap (Res F) (Res L) a) := by
  obtain ⟨hx, rfl⟩ := h
  exact of_ball (ballMap F L ⟨x, hx⟩) (ResidueField.map_residue _ _).symm

variable {L}

lemma Lifts.smul {x : F} {a : Res F} {y : L} {b : Res L} (h : Lifts x a) (g : Lifts y b) :
    Lifts (x • y) (a • b) := by
  rw [Algebra.smul_def, Algebra.smul_def]
  exact (h.map L).mul g

lemma Lifts.mem_bot (F : Type) [NormedField F] [IsUltrametricDist F] [NormedAlgebra F L]
    {y : L} {b : Res L} (h : Lifts y b) :
    b ∈ (⊥ : IntermediateField (Res F) (Res L)) ↔ ∃ x : F, ‖y - algebraMap F L x‖ < 1 := by
  constructor
  · rintro ⟨a, rfl⟩
    obtain ⟨x, hx⟩ := exists_lift a
    exact ⟨x, (h.eq_iff (hx.map L)).mp rfl⟩
  · rintro ⟨x, hx⟩
    have g := h.replace hx
    obtain ⟨a, ha⟩ := lifts_of_mem (x := x) (by simpa using g.le)
    exact ⟨a, (ha.map L).unique g⟩

variable (F L)

scoped instance (priority := 100) (K : Type) [NormedField K] [IsUltrametricDist K]
    [NormedAlgebra K F] [NormedAlgebra K L] [IsScalarTower K F L] :
    IsScalarTower (Res K) (Res F) (Res L) := by
  refine .of_algebraMap_eq fun a ↦ ?_
  obtain ⟨x, h⟩ := exists_lift a
  have g := h.map L
  rw [IsScalarTower.algebraMap_apply K F L] at g
  exact g.unique ((h.map F).map L)

lemma charP_res (p : ℕ) [Fact p.Prime] [CharP F p] : CharP (Res F) p := by
  have hz : (p : Res F) = 0 := (Lifts.nat p).eq_zero.mpr (by simp [CharP.cast_eq_zero])
  exact (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).mpr hz

variable {F L} {ι : Type} {a : ι → Res L} {x : ι → L}

lemma norm_lift_sum [Fintype ι] (ha : LinearIndependent (Res F) a)
    (hx : ∀ i, Lifts (x i) (a i)) (c : ι → F) (i) :
    ‖c i‖ ≤ ‖∑ j, c j • x j‖ := by
  obtain ⟨k, _, hk⟩ := Finset.univ.exists_max_image (fun j ↦ ‖c j‖) ⟨i, Finset.mem_univ i⟩
  apply (hk i (Finset.mem_univ _)).trans
  by_contra! h
  have hp := (norm_nonneg _).trans_lt h
  have hb (j) : ‖(c k)⁻¹ * c j‖ ≤ 1 := by
    rw [norm_mul, norm_inv, inv_mul_le_iff₀ hp, mul_one]
    exact hk j (Finset.mem_univ _)
  choose b g using fun j ↦ lifts_of_mem (hb j)
  have hs : Lifts ((c k)⁻¹ • ∑ j, c j • x j) (∑ j, b j • a j) := by
    simp only [Finset.smul_sum, smul_smul]
    exact Lifts.sum fun j _ ↦ (g j).smul (hx j)
  have hz : (∑ j, b j • a j) = 0 := by
    rwa [hs.eq_zero, norm_smul, norm_inv, inv_mul_lt_iff₀ hp, mul_one]
  have hlt := (g k).eq_zero.mp (Fintype.linearIndependent_iff.mp ha b hz k)
  rw [inv_mul_cancel₀ (norm_pos_iff.mp hp), norm_one] at hlt
  exact lt_irrefl _ hlt

lemma orth_lifts [Fintype ι] (ha : LinearIndependent (Res F) a)
    (hx : ∀ i, Lifts (x i) (a i)) : Orth F x := by
  have he (i) := (hx i).unit.mp (ha.ne_zero i)
  refine ⟨fun i ↦ norm_ne_zero_iff.mp (by simp [he]), fun c i ↦ ?_⟩
  rw [norm_smul, he, mul_one]
  exact norm_lift_sum ha hx c i

lemma lin_lifts (ha : LinearIndependent (Res F) a)
    (hx : ∀ i, Lifts (x i) (a i)) : LinearIndependent F x :=
  linearIndependent_iff_finset_linearIndependent.mpr fun s ↦
    (orth_lifts (linearIndependent_iff_finset_linearIndependent.mp ha s)
      (x := x ∘ Subtype.val) (fun i ↦ hx i)).lin

variable [FiniteDimensional F L]

lemma cartesian_of_residue [Fintype ι] (ha : LinearIndependent (Res F) a)
    (h : finrank F L ≤ Fintype.card ι) : Cartesian F L := by
  have : Nonempty ι := Fintype.card_pos_iff.mp (finrank_pos.trans_le h)
  choose x hx using fun i ↦ exists_lift (a i)
  have o := orth_lifts ha hx
  obtain ⟨b, rfl⟩ := o.basis h
  exact o.cartesian

variable (F L)

lemma finite_res : FiniteDimensional (Res F) (Res L) := by
  let b := Module.Free.chooseBasis (Res F) (Res L)
  choose x hx using fun i ↦ exists_lift (b i)
  have := (lin_lifts b.linearIndependent hx).finite
  exact Module.Finite.of_basis b

end OAI.AlgebraicGeometry.Langlands.Stability

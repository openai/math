module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Hol.Bridge
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.API
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pencil.FitGeo

/-!
# Bridge-projector algebra

Masks give orthogonal decompositions of 1 (idempotents) in a unary motion ring.
They need not commute between different tables, so order in a word matters.

A player specifies where we evaluate a given bridge: realization, axis,
and pencil tag.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Hol.Bridge

open BSD.P2

variable (L : Bridge)

lemma fit : L.P.Fit := L.geom.fit

lemma fee_nonneg : 0 ≤ L.fee := L.admB.nonneg

structure Player (L : Bridge) (R : Realization) (x : ℝ) where
  tag : ℕ

namespace Player

variable {L} {R : Realization} {x : ℝ} (p : L.Player R x)

abbrev slot : PencilSlot := L.slot p.tag

lemma fit : p.slot.P.Fit := L.fit

variable [R.World]

local notation "Op" => SharedCat.Motion (R.sWire x) (R.sWire x)

def a (σ : Bool) (i : L.I σ) : Op := R.mask x p.slot (L.A σ) {i}
def b (j : L.J) : Op := R.mask x p.slot L.B {j}
def c (σ : Bool) : Op := R.mask x p.slot L.C {k | L.select k = σ}

lemma a_admits (σ i) : (p.a σ i).Admits L.fee :=
  R.mask_admits x p.slot p.fit (L.admA σ) _

lemma b_admits (j) : (p.b j).Admits L.fee :=
  R.mask_admits x p.slot p.fit L.admB _

lemma c_admits (σ) : (p.c σ).Admits L.fee :=
  R.mask_admits x p.slot p.fit L.admC _

lemma sum_a_mask (σ) (s : Finset (L.I σ)) :
    ∑ i ∈ s, p.a σ i = R.mask x p.slot (L.A σ) s :=
  R.mask_sum x p.slot p.fit (L.admA σ).valid s

lemma sum_b_mask (s : Finset L.J) :
    ∑ j ∈ s, p.b j = R.mask x p.slot L.B s :=
  R.mask_sum x p.slot p.fit L.admB.valid s

lemma sum_a (σ) : ∑ i, p.a σ i = 1 :=
  R.mask_sum_eq_one x p.slot p.fit (L.admA σ).valid

lemma sum_b : ∑ j, p.b j = 1 :=
  R.mask_sum_eq_one x p.slot p.fit L.admB.valid

lemma sum_c : ∑ σ, p.c σ = 1 := by
  have h : Pairwise fun σ τ => Disjoint {k | L.select k = σ} {k | L.select k = τ} :=
    fun _ _ h => Set.disjoint_left.mpr fun _ h₁ h₂ => h (h₁.symm.trans h₂)
  have u : (⋃ σ, {k | L.select k = σ}) = Set.univ := by ext; simp
  rw [← R.mask_univ x p.slot p.fit L.admC.valid, ← u]
  exact (R.mask_iUnion x p.slot p.fit L.admC.valid _ h).symm

lemma a_mul_a (σ i j) :
    p.a σ i * p.a σ j = if i = j then p.a σ i else 0 := by
  split
  · subst j
    exact R.mask_mul_subset x p.slot p.fit (L.admA σ).valid .rfl
  · exact R.mask_mul_of_disjoint x p.slot p.fit (L.admA σ).valid
      (Set.disjoint_singleton.mpr ‹_›)

lemma b_mul_b (i j) : p.b i * p.b j = if i = j then p.b i else 0 := by
  split
  · subst j
    exact R.mask_mul_subset x p.slot p.fit L.admB.valid .rfl
  · exact R.mask_mul_of_disjoint x p.slot p.fit L.admB.valid
      (Set.disjoint_singleton.mpr ‹_›)

lemma c_mul_c (σ τ) : p.c σ * p.c τ = if σ = τ then p.c σ else 0 := by
  split
  · subst τ
    exact R.mask_mul_subset x p.slot p.fit L.admC.valid .rfl
  · rename_i h
    exact R.mask_mul_of_disjoint x p.slot p.fit L.admC.valid
      (Set.disjoint_left.mpr fun _ h₁ h₂ => h (h₁.symm.trans h₂))

lemma a_mul_c_zero {σ i} (hi : i ∉ L.eligible σ) : p.a σ i * p.c σ = 0 := by
  refine R.mask_mul_zero x p.slot p.fit (L.admA σ).valid L.admC.valid ?_
  rintro _ rfl
  obtain ⟨k,h₁,h₂,h₃⟩ := L.kill σ _ hi
  exact ⟨k,h₃,h₁.symm,h₂.symm.le⟩

lemma sum_a_c_eq_c (σ) :
    ∑ i : L.E σ, p.a σ i.val * p.c σ = p.c σ := by
  calc
    _ = ∑ i, p.a σ i * p.c σ :=
      Fintype.sum_of_injective (fun i : L.E σ => i.val) Subtype.val_injective _ _
        (fun i hi => p.a_mul_c_zero (fun h => hi ⟨⟨i,h⟩,rfl⟩)) (fun _ => rfl)
    _ = _ := by rw [← Finset.sum_mul, p.sum_a, one_mul]

lemma sum_a_c : ∑ σ, ∑ i : L.E σ, p.a σ i.val * p.c σ = 1 := by
  simp_rw [sum_a_c_eq_c]
  exact p.sum_c

lemma sum_a_b_c : ∑ σ, ∑ i : L.E σ, ∑ j, p.a σ i.val * p.b j * p.c σ = 1 := by
  simp_rw [← Finset.sum_mul, ← Finset.mul_sum, p.sum_b, mul_one]
  simpa [← Finset.sum_mul] using p.sum_a_c

lemma sum_b_a_c : ∑ σ, ∑ i : L.E σ, ∑ j, p.b j * p.a σ i.val * p.c σ = 1 := by
  simp_rw [← Finset.sum_mul, p.sum_b, one_mul]
  simpa [← Finset.sum_mul] using p.sum_a_c

lemma sum_a_emb {ι : Type*} [Fintype ι] (σ) (f : ι → L.I σ) (hf : Function.Injective f) :
    ∑ i, p.a σ (f i) = R.mask x p.slot (L.A σ) (Set.range f) := by
  rw [← Set.iUnion_singleton_eq_range]
  exact (R.mask_iUnion x p.slot p.fit (L.admA σ).valid _
    (fun _ _ h => Set.disjoint_singleton.mpr (hf.ne h))).symm

lemma sum_b_emb {ι : Type*} [Fintype ι] (f : ι → L.J) (hf : Function.Injective f) :
    ∑ i, p.b (f i) = R.mask x p.slot L.B (Set.range f) := by
  rw [← Set.iUnion_singleton_eq_range]
  exact (R.mask_iUnion x p.slot p.fit L.admB.valid _
    (fun _ _ h => Set.disjoint_singleton.mpr (hf.ne h))).symm

/-! ## Combination for bit cost

When restricting the sum to eligible i's, take the eligibility mask on
the left of both terms in the difference of masks.
-/

lemma sum_a_eligible (σ) :
    ∑ i : L.E σ, p.a σ i.val = R.mask x p.slot (L.A σ) (L.eligible σ) := by
  rw [p.sum_a_emb σ (fun i : L.E σ => i.val) Subtype.val_injective]
  exact congrArg _ (Subtype.range_val (s := L.eligible σ))

lemma sum_a_subtype (σ) (s : Set (L.I σ)) [Fintype s] :
    ∑ i : s, p.a σ i.val = R.mask x p.slot (L.A σ) s := by
  rw [p.sum_a_emb σ _ Subtype.val_injective, Subtype.range_val]

lemma sum_b_subtype (s : Set L.J) [Fintype s] :
    ∑ i : s, p.b i.val = R.mask x p.slot L.B s := by
  rw [p.sum_b_emb _ Subtype.val_injective, Subtype.range_val]

lemma a_mul_weight (σ i) (f : L.I σ → ℤ) :
    p.a σ i * ∑ k, f k • p.a σ k = f i • p.a σ i := by
  rw [Finset.mul_sum]
  simp only [mul_smul_comm, a_mul_a, smul_ite, smul_zero, Finset.sum_ite_eq,
    Finset.mem_univ, _root_.ite_true]

lemma b_mul_weight (i) (f : L.J → ℤ) :
    p.b i * ∑ k, f k • p.b k = f i • p.b i := by
  rw [Finset.mul_sum]
  simp only [mul_smul_comm, b_mul_b, smul_ite, smul_zero, Finset.sum_ite_eq,
    Finset.mem_univ, _root_.ite_true]

lemma weight_diff_row (σ i) (f : L.I σ → ℤ) (g : L.J → ℤ) :
    ∑ j, (g j - f i) • (p.a σ i * p.b j) =
      p.a σ i * ((∑ j, g j • p.b j) - ∑ k, f k • p.a σ k) := by
  rw [mul_sub, p.a_mul_weight, Finset.mul_sum]
  simp only [mul_smul_comm, sub_smul, Finset.sum_sub_distrib]
  rw [← Finset.smul_sum, ← Finset.mul_sum, p.sum_b, mul_one]

lemma weight_diff (σ) (f : L.I σ → ℤ) (g : L.J → ℤ) :
    ∑ i : L.E σ, ∑ j, (g j - f i.val) • (p.a σ i.val * p.b j) =
      R.mask x p.slot (L.A σ) (L.eligible σ) * ((∑ j, g j • p.b j) - ∑ k, f k • p.a σ k) := by
  simp_rw [p.weight_diff_row]
  rw [← Finset.sum_mul, p.sum_a_eligible]

lemma bit_a (σ) (f : L.I σ → Bool) :
    ∑ i, ((f i).toNat : ℤ) • p.a σ i = R.mask x p.slot (L.A σ) {i | f i} := by
  rw [← p.sum_a_subtype]
  symm
  refine Fintype.sum_of_injective Subtype.val Subtype.val_injective _ _ ?_ ?_
  · intro i hi
    have : f i = false := Bool.eq_false_iff.mpr fun h => hi ⟨⟨i,h⟩,rfl⟩
    simp [this]
  · intro i
    simp [show f i.val = true from i.property]

lemma bit_b (g : L.J → Bool) :
    ∑ j, ((g j).toNat : ℤ) • p.b j = R.mask x p.slot L.B {j | g j} := by
  rw [← p.sum_b_subtype]
  symm
  refine Fintype.sum_of_injective Subtype.val Subtype.val_injective _ _ ?_ ?_
  · intro j hj
    have : g j = false := Bool.eq_false_iff.mpr fun h => hj ⟨⟨j,h⟩,rfl⟩
    simp [this]
  · intro j
    simp [show g j.val = true from j.property]

lemma bit_diff (σ) (f : L.I σ → Bool) (g : L.J → Bool) :
    ∑ i : L.E σ, ∑ j, (((g j).toNat : ℤ) - (f i.val).toNat) •
      (p.a σ i.val * p.b j * p.c σ) =
      R.mask x p.slot (L.A σ) (L.eligible σ) *
        (R.mask x p.slot L.B {j | g j} - R.mask x p.slot (L.A σ) {i | f i}) * p.c σ := by
  rw [← p.bit_b, ← p.bit_a, ← p.weight_diff]
  simp only [Finset.sum_mul, smul_mul_assoc]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Hol.Bridge.Player

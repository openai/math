module

public import OAI.NumberTheory.BSD.C02.Packet.Input

/-!
# Integral boxes for packet data
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C02.Packet

open RankCircuits NumberField
open scoped Classical

namespace Basis

variable {F : NF} (b : Basis F)

lemma card_I : Fintype.card b.I = F.deg := by
  rw [NF.deg, ← RingOfIntegers.rank, Module.finrank_eq_card_basis b.basis]

def cube (N : ℕ+) : Finset (𝓞 F) :=
  (Fintype.piFinset fun _ : b.I => Finset.Ico 0 (N : ℤ)).map
    b.basis.equivFun.symm.toEquiv.toEmbedding

variable {N : ℕ+} {x : 𝓞 F}

lemma mem_cube :
    x ∈ b.cube N ↔ ∀ i, b.basis.repr x i ∈ Set.Ico 0 (N : ℤ) := by
  rw [cube, Finset.mem_map]
  constructor
  · rintro ⟨y, hy, rfl⟩ i
    change b.basis.equivFun (b.basis.equivFun.symm y) i ∈ _
    rw [LinearEquiv.apply_symm_apply]
    exact Finset.mem_Ico.mp (Fintype.mem_piFinset.mp hy i)
  · exact fun h => ⟨_, Fintype.mem_piFinset.mpr fun i => Finset.mem_Ico.mpr (h i),
      b.basis.equivFun.symm_apply_apply x⟩

lemma card_cube (N : ℕ+) : (b.cube N).card = N.val ^ F.deg := by
  rw [cube, Finset.card_map, Fintype.card_piFinset]
  simp [b.card_I]

lemma nonempty_cube (N : ℕ+) : (b.cube N).Nonempty :=
  Finset.card_pos.mp ((b.card_cube _).symm ▸ pow_pos N.pos _)

lemma log_card_cube (N : ℕ+) :
    Real.log (b.cube N).card = F.deg * Real.log N :=
  by rw [card_cube, Nat.cast_pow, Real.log_pow]

def archSize : ℝ := ∑ σ : Arch F, ∑ i, ‖σ (b.basis i)‖

lemma archSize_nonneg : 0 ≤ b.archSize := by unfold archSize; positivity

lemma norm_image_le (σ : Arch F) (hx : x ∈ b.cube N) :
    ‖σ x‖ ≤ N * b.archSize := by
  let f := σ.comp (algebraMap (𝓞 F) F)
  calc
    _ = ‖∑ i, b.basis.repr x i • f (b.basis i)‖ := by
      simp only [← map_zsmul, ← map_sum, b.basis.sum_repr]
      rfl
    _ ≤ N * ∑ i, ‖σ (b.basis i)‖ := by
      rw [Finset.mul_sum]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      obtain ⟨hl, hu⟩ := b.mem_cube.mp hx i
      rw [zsmul_eq_mul, norm_mul, Complex.norm_intCast,
        abs_of_nonneg (show 0 ≤ (b.basis.repr x i : ℝ) by exact_mod_cast hl)]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hu.le) (norm_nonneg _)
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (f := fun z : Arch F => ∑ i, ‖z (b.basis i)‖)
        (fun _ _ => by positivity) (Finset.mem_univ σ)) (by positivity)

lemma cushion {I : Type} [Fintype I] (hx : x ∈ b.cube N)
    {y : I → 𝓞 F} (hy : ∀ i, y i ∈ b.cube N) :
    x + ∑ i, y i ∈ b.cube (⟨Fintype.card I + 1, Nat.succ_pos _⟩ * N) := by
  rw [b.mem_cube]
  intro j
  rw [map_add, map_sum, Finsupp.add_apply, Finsupp.finsetSum_apply]
  obtain ⟨l,u⟩ := b.mem_cube.mp hx j
  have m (i) := b.mem_cube.mp (hy i) j
  refine ⟨add_nonneg l (Finset.sum_nonneg fun i _ => (m i).1), ?_⟩
  refine (add_lt_add_of_lt_of_le u (Finset.sum_le_sum fun i _ => (m i).2.le)).trans_eq ?_
  change _ = (↑((Fintype.card I + 1) * N.val) : ℤ)
  simp [add_mul, add_comm]

end Basis

namespace Request

variable {K : NF} (r : Request K)

abbrev brick : Finset (𝓞 r.F) := r.basis.cube r.side

lemma mem_brick {x : 𝓞 r.F} : x ∈ r.brick ↔ x ∈ r.box := r.basis.mem_cube

end Request

end OAI.NumberTheory.BSD.C02.Packet

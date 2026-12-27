module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.LatticeNTors
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.BettiConj
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.ExpSeq

/-!
# Components at a real place
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

namespace BSD.Common.GS

section

variable (G : GS ℝ) [G.IsSmooth] [G.GeomConnected]

/-- The range of exp consists exactly of doubles. -/
lemma exp_range_real :
    G.exp.range = (nsmulAddMonoidHom 2).range := by
  ext p
  constructor
  · rintro ⟨x,rfl⟩
    refine ⟨G.exp ((2 : ℝ)⁻¹ • x), ?_⟩
    rw [nsmulAddMonoidHom_apply, ← map_nsmul, ← Nat.cast_smul_eq_nsmul ℝ,
      Nat.cast_ofNat, smul_inv_smul₀ (by norm_num : (2 : ℝ) ≠ 0)]
  · rintro ⟨y,rfl⟩
    let f := QuotientAddGroup.mk' (G.expOver ℝ).range
    obtain ⟨x, h⟩ := G.surjective_expSeq (f y)
    change f (G.coPoint x) = _ at h
    refine (QuotientAddGroup.eq_zero_iff _).mp ?_
    change f ((2 : ℕ) • y) = 0
    rw [map_nsmul, ← h, ← map_nsmul, two_coPoint, map_zero]

lemma finite_ntors_real {n : ℕ} (hn : n ≠ 0) :
    Finite (ntors (G.pts ℝ) n) := by
  have : Finite (ntors (G.pts ℂ) n) :=
    (G.bc (algebraMap ℝ ℂ)).finite_ntors_complex hn
  exact Finite.of_injective (ntors.map n (G.extend ℝ ℂ))
    (fun _ _ h => Subtype.ext (G.extend_injective ℝ ℂ (congrArg Subtype.val h)))

lemma surjective_ntors_real :
    Function.Surjective
      (fun x : ntors (G.pt (.id ℝ)) 2 => (x.val : G.pt (.id ℝ) ⧸ G.exp.range)) := by
  intro c
  obtain ⟨x, h⟩ := G.surjective_expSeq c
  exact ⟨⟨G.coPoint x, G.two_coPoint x⟩, h⟩

lemma numComponents_real_pos : 0 < G.numComponents := by
  have : Finite (ntors (G.pt (.id ℝ)) 2) := G.finite_ntors_real (by decide)
  have := Finite.of_surjective _ G.surjective_ntors_real
  exact Nat.card_pos

end

variable {R : Type} [CommRing R] [Algebra R ℝ]
  (G : GS R) [G.IsSmooth] [G.GeomConnected]

lemma range_expOver_real :
    (G.expOver ℝ).range = (nsmulAddMonoidHom 2).range :=
  (G.bc (algebraMap R ℝ)).exp_range_real

lemma realComponents_eq_index_two :
    G.realComponents = (nsmulAddMonoidHom (α := G.pts ℝ) 2).range.index := by
  rw [realComponents_eq_index, range_expOver_real]

lemma realComponents_pos : 0 < G.realComponents :=
  (G.bc (algebraMap R ℝ)).numComponents_real_pos

lemma finiteIndex_expOver_real : (G.expOver ℝ).range.FiniteIndex :=
  ⟨G.realComponents_pos.ne'⟩

lemma finiteIndex_two_real :
    (nsmulAddMonoidHom (α := G.pts ℝ) 2).range.FiniteIndex := by
  rw [← G.range_expOver_real]
  exact G.finiteIndex_expOver_real

lemma realComponents_two_power : ∃ k : ℕ, G.realComponents = 2 ^ k := by
  have := G.finiteIndex_two_real
  let Q := G.pts ℝ ⧸ (nsmulAddMonoidHom 2).range
  have h : IsPGroup 2 (Multiplicative Q) := by
    intro q
    obtain ⟨x,rfl⟩ := QuotientAddGroup.mk_surjective q.toAdd
    refine ⟨1,?_⟩
    rw [pow_one]
    change (2 : ℕ) • (x : Q) = 0
    exact (QuotientAddGroup.eq_zero_iff _).mpr ⟨x,rfl⟩
  rw [realComponents_eq_index_two]
  exact h.exists_card_eq

lemma range_two_le_real {n : ℕ} (hn : n ≠ 0) :
    (nsmulAddMonoidHom (α := G.pts ℝ) 2).range ≤ (nsmulAddMonoidHom n).range := by
  rw [← G.range_expOver_real]
  rintro _ ⟨x,rfl⟩
  refine ⟨G.expOver ℝ ((n : ℝ)⁻¹ • x),?_⟩
  rw [nsmulAddMonoidHom_apply, ← map_nsmul, ← Nat.cast_smul_eq_nsmul ℝ,
    smul_inv_smul₀ (Nat.cast_ne_zero.mpr hn)]

lemma range_nsmul_real_even {n : ℕ} (hn : n ≠ 0) (he : Even n) :
    (nsmulAddMonoidHom (α := G.pts ℝ) n).range = (nsmulAddMonoidHom 2).range := by
  refine le_antisymm ?_ (G.range_two_le_real hn)
  rintro _ ⟨x,rfl⟩
  obtain ⟨k,rfl⟩ := he
  exact ⟨k • x, by simp [two_smul, add_smul]⟩

lemma surjective_nsmul_real_odd {n : ℕ} (ho : Odd n) :
    Function.Surjective (fun x : G.pts ℝ => n • x) := by
  intro x
  obtain ⟨y,hy⟩ := G.range_two_le_real ho.pos.ne' (show (2 : ℕ) • x ∈ _ from ⟨x,rfl⟩)
  rw [nsmulAddMonoidHom_apply] at hy
  obtain ⟨k,hk⟩ := ho
  refine ⟨x - k • y, ?_⟩
  dsimp only
  rw [smul_sub, smul_comm n k, hy, hk, add_smul,
    one_smul, mul_comm 2 k, mul_smul, add_sub_cancel_left]

end BSD.Common.GS

end OAI.NumberTheory.BirchSwinnertonDyer

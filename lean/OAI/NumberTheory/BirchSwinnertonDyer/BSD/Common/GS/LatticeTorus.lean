module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.ExpElementary
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.LatticeProduct
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Lattice of a split torus
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory
open scoped Real

namespace BSD.Common.GS

variable {R : Type} [CommRing R]

namespace Gm

lemma val_eq_iff {T : Type} [CommRing T] {f : R →+* T} {x y : (Gm R).pt f} :
    x.toMul.val = y.toMul.val ↔ x = y :=
  Units.val_inj.trans ((@Additive.toMul Tˣ).injective.eq_iff)

lemma surjective_exp_complex : Function.Surjective (Gm ℂ).exp := by
  intro y
  refine ⟨(dlog ℂ).symm (Complex.log y.toMul.val), Additive.toMul.injective (Units.ext ?_)⟩
  rw [exp_complex, LinearEquiv.apply_symm_apply, Complex.exp_log y.toMul.ne_zero]

lemma mem_lattice_complex (x : (Gm ℂ).Lie) :
    x ∈ (Gm ℂ).lattice ↔ ∃ n : ℤ, dlog ℂ x = n * (2 * π * Complex.I) := by
  rw [mem_lattice, ← val_eq_iff, exp_complex]
  exact Complex.exp_eq_one_iff

lemma period_ne_zero : 2 * π * Complex.I ≠ 0 :=
  mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
    Complex.I_ne_zero

def period : (Gm ℂ).lattice :=
  ⟨(dlog ℂ).symm (2 * π * Complex.I), (mem_lattice_complex _).mpr ⟨1,by simp⟩⟩

@[simp] lemma dlog_period : dlog ℂ period = 2 * π * Complex.I :=
  (dlog ℂ).apply_symm_apply _

lemma dlog_zsmul_period (n : ℤ) :
    dlog ℂ ((n • period : (Gm ℂ).lattice) : (Gm ℂ).Lie) = n * (2 * π * Complex.I) := by
  simp

def periodEquiv : ℤ ≃ₗ[ℤ] (Gm ℂ).lattice :=
  LinearEquiv.ofBijective (LinearMap.toSpanSingleton _ _ period) (by
    constructor
    · intro n m h
      have e := congrArg (fun x : (Gm ℂ).lattice => dlog ℂ x) h
      simpa only [LinearMap.toSpanSingleton_apply, dlog_zsmul_period,
        mul_left_inj' period_ne_zero, Int.cast_inj] using e
    · intro x
      obtain ⟨n,hn⟩ := (mem_lattice_complex _).mp x.property
      exact ⟨n,Subtype.ext ((dlog ℂ).injective ((dlog_zsmul_period n).trans hn.symm))⟩)

@[simp] lemma periodEquiv_apply (n : ℤ) : periodEquiv n = n • period := rfl

abbrev bettiPeriod (R : Type) [CommRing R] [Algebra R ℂ] : (Gm R).betti :=
  period

abbrev bettiPeriodEquiv (R : Type) [CommRing R] [Algebra R ℂ] : ℤ ≃ₗ[ℤ] (Gm R).betti :=
  periodEquiv

lemma lattice_real : (Gm ℝ).lattice = ⊥ := by
  ext x
  rw [mem_lattice, ← val_eq_iff, exp_real, Submodule.mem_bot]
  change Real.exp _ = 1 ↔ _
  rw [Real.exp_eq_one_iff, EmbeddingLike.map_eq_zero_iff]

lemma mem_range_real (y : (Gm ℝ).pt (.id ℝ)) :
    y ∈ (Gm ℝ).exp.range ↔ 0 < y.toMul.val := by
  constructor
  · rintro ⟨x,rfl⟩
    rw [exp_real]
    exact Real.exp_pos _
  · intro h
    refine ⟨(dlog ℝ).symm (Real.log y.toMul.val), val_eq_iff.mp ?_⟩
    rw [exp_real, LinearEquiv.apply_symm_apply, Real.exp_log h]

lemma numComponents_real : (Gm ℝ).numComponents = 2 := by
  rw [numComponents, AddSubgroup.index_eq_two_iff]
  refine ⟨Additive.ofMul (-1 : ℝˣ), fun y => ?_⟩
  rw [mem_range_real, mem_range_real]
  change Xor (0 < y.toMul.val * -1) _
  rw [mul_neg_one, neg_pos]
  rw [xor_iff_or_and_not_and]
  exact ⟨lt_or_gt_of_ne y.toMul.ne_zero, fun h => lt_asymm h.1 h.2⟩

end Gm

@[simp] lemma realLattice_Gm [Algebra R ℝ] : (Gm R).realLattice = ⊥ :=
  Gm.lattice_real

@[simp] lemma realComponents_Gm [Algebra R ℝ] : (Gm R).realComponents = 2 :=
  Gm.numComponents_real

variable {ι : Type} [Finite ι]

@[simp] lemma realComponents_splitTorus [Algebra R ℝ] :
    (splitTorus R ι).realComponents = 2 ^ Nat.card ι := by
  cases nonempty_fintype ι
  simp [splitTorus, Nat.card_eq_fintype_card]

@[simp] lemma realLattice_splitTorus [Algebra R ℝ] :
    (splitTorus R ι).realLattice = ⊥ := by
  ext x
  let J (_ : ι) := Gm R
  rw [mem_realLattice_pi J, Submodule.mem_bot,
    ← (lieOverPi J ℝ).injective.eq_iff, map_zero, funext_iff]
  exact forall_congr' fun i => by rw [realLattice_Gm]; rfl

lemma lattice_bot_iff_iso {K : Type} [RCLike K] {G H : GS K}
    [G.IsSmooth] [H.IsSmooth] (e : G ≅ H) :
    G.lattice = ⊥ ↔ H.lattice = ⊥ := by
  rw [← Submodule.subsingleton_iff_eq_bot, ← Submodule.subsingleton_iff_eq_bot]
  exact (latticeEquiv e).toEquiv.subsingleton_congr

lemma lattice_real_torus (G : GS ℝ) [h : G.IsSplitTorus] : G.lattice = ⊥ := by
  obtain ⟨n,⟨e⟩⟩ := h.split
  exact (lattice_bot_iff_iso e).mpr (realLattice_splitTorus (R := ℝ) (ι := Fin n))

instance (G : GS ℝ) [G.IsSplitTorus] : Subsingleton G.lattice :=
  Submodule.subsingleton_iff_eq_bot.mpr (lattice_real_torus G)

lemma realLattice_torus {K : Type} [Field K] [Algebra K ℝ]
    (G : GS K) [G.IsSplitTorus] : G.realLattice = ⊥ :=
  lattice_real_torus (G.bc (algebraMap K ℝ))

lemma surjective_exp_complex_torus (G : GS ℂ) [h : G.IsTorus] :
    Function.Surjective G.exp := by
  have hs : G.Split := h.geometric_split (.id ℂ)
  obtain ⟨n,⟨e⟩⟩ := hs
  rw [← numComponents_eq_one, numComponents_iso e, splitTorus, numComponents_pi]
  simp [(numComponents_eq_one _).mpr Gm.surjective_exp_complex]

end BSD.Common.GS

end OAI.NumberTheory.BirchSwinnertonDyer

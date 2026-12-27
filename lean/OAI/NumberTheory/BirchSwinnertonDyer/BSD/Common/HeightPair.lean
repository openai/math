module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.Rank
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.MW.Pairing
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Height
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Polarization
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Isogeny
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.HeightAPI
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.PolarizationIsogeny


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

open CategoryTheory
open scoped TensorProduct

section isogeny

variable {R T : Type} [CommRing R] [CommRing T] {G H : GS R}
  (i : R →+* T) (S : Type*) [CommRing S] [Algebra ℚ S]

private theorem iso_comp_bijective {u : G ⟶ H} {v : H ⟶ G} {n : ℕ}
    (hn : 0 < n) (h : u ≫ v = n • 𝟙 G) :
    Function.Bijective (((v.app i).toIntLinearMap.baseChange S).comp
      ((u.app i).toIntLinearMap.baseChange S)) := by
  have hc : (v.app i).toIntLinearMap.comp (u.app i).toIntLinearMap =
      n • LinearMap.id :=
    LinearMap.ext fun x => congr($(h).app i x)
  rw [← LinearMap.baseChange_comp, hc]
  rw [← Nat.cast_smul_eq_nsmul ℤ, LinearMap.baseChange_smul, LinearMap.baseChange_id,
    Nat.cast_smul_eq_nsmul, ← Nat.cast_smul_eq_nsmul S]
  have hq : IsUnit (n : ℚ) := isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr hn.ne')
  have hs := hq.map (algebraMap ℚ S)
  rw [map_natCast] at hs
  exact hs.smul_bijective

theorem GS.NatHom.IsIsogeny.bijective_baseChange_app {u : G ⟶ H} (hu : u.IsIsogeny) :
    Function.Bijective ((u.app i).toIntLinearMap.baseChange S) := by
  obtain ⟨n, hn, v, h, h'⟩ := hu
  exact ⟨Function.Injective.of_comp (iso_comp_bijective i S hn h).injective,
    Function.Surjective.of_comp (iso_comp_bijective i S hn h').surjective⟩

theorem GS.Isogenous.finrank_pt_eq
    [Module.Finite ℤ (G.pt i)] [Module.Finite ℤ (H.pt i)] (h : G.Isogenous H) :
    Module.finrank ℤ (G.pt i) = Module.finrank ℤ (H.pt i) := by
  obtain ⟨u, hu⟩ := h
  rw [← finrank_baseChange_int ℚ, ← finrank_baseChange_int ℚ (M := H.pt i)]
  exact (LinearEquiv.ofBijective _ (hu.bijective_baseChange_app i ℚ)).finrank_eq

end isogeny

namespace AV

attribute [local instance] fg

variable {K L : Type} [Field K] [Field L]

theorem rank_isogenous [NumberField K] {A B : AV K} (h : A.toGS.Isogenous B.toGS) :
    A.rank = B.rank :=
  h.finrank_pt_eq _

variable (A : AV K)

-- Re-export the height results we need.
private theorem polar_isogeny [CharZero K] :
    ∃ f : A.Hom A.dual, IsPolarization f ∧ f.IsIsogeny := by
    obtain ⟨f, h⟩ := A.exists_isPolarization
    exact ⟨f, h, h.isIsogeny⟩

theorem rank_dual [NumberField K] : A.dual.rank = A.rank := by
  obtain ⟨_, -, h⟩ := polar_isogeny A
  exact (rank_isogenous h.isogenous).symm

section pairing

variable [NumberField L] [Places L] (i : K →+* L)

theorem height_biadditive :
    (∀ x y z, A.height i (x + y) z = A.height i x z + A.height i y z) ∧
    (∀ x y z, A.height i x (y + z) = A.height i x y + A.height i x z) := by
  have := i.charZero
  exact ⟨A.height_add_left i, A.height_add_right i⟩

private theorem northcottHeight {f : A.Hom A.dual} (h : IsPolarization f) (c : ℝ) :
    {x | A.height i x (f.app i x) ≤ c}.Finite := by
  have := i.charZero
  exact h.finite_height_le i c

/-- Height as a bilinear map. -/
def heightBilin : A.pt i →ₗ[ℤ] A.dual.pt i →ₗ[ℤ] ℝ :=
  (AddMonoidHom.mk' (fun x =>
      (AddMonoidHom.mk' (A.height i x) ((A.height_biadditive i).2 x)).toIntLinearMap)
    (fun x y => LinearMap.ext ((A.height_biadditive i).1 x y))).toIntLinearMap

theorem heightBilin_apply (x y) : A.heightBilin i x y = A.height i x y := rfl

variable (S : Type*) [CommRing S] [Algebra ℝ S]

/-- Height pairing extended over a real algebra. -/
def heightPair : S ⊗[ℤ] A.pt i →ₗ[S] S ⊗[ℤ] A.dual.pt i →ₗ[S] S :=
  MW.extend S (A.heightBilin i)

theorem heightPair_tmul_tmul (s t : S) (x y) :
    A.heightPair i S (s ⊗ₜ x) (t ⊗ₜ y) = s * (t * algebraMap ℝ S (A.height i x y)) :=
  MW.extend_tmul_tmul S (A.heightBilin i) s t x y

theorem heightPair_pos {f : A.Hom A.dual} (h : IsPolarization f)
    {x : ℝ ⊗[ℤ] A.pt i} (hx : x ≠ 0) :
    0 < A.heightPair i ℝ x ((f.app i).toIntLinearMap.baseChange ℝ x) :=
  MW.polar_pos (A.heightBilin i) (f.app i).toIntLinearMap (northcottHeight A i h) hx

instance heightPair_perfect : (A.heightPair i S).IsPerfPair := by
  have := i.charZero
  obtain ⟨f, hf, hf'⟩ := polar_isogeny A
  exact MW.perfect_of_polar (A.heightBilin i) (f.app i).toIntLinearMap
    (northcottHeight A i hf) (hf'.isogenous.finrank_pt_eq i) S

end pairing

variable [NumberField K]

/-- Chosen Mordell–Weil basis of A. -/
def mwP : Fin A.rank → A.pts K := Classical.epsilon IsMWBasis

/-- Chosen Mordell–Weil basis of the dual. -/
def mwQ : Fin A.rank → A.dual.pts K := Classical.epsilon IsMWBasis

theorem isMWBasis_mwP : IsMWBasis A.mwP :=
  Classical.epsilon_spec A.exists_isMWBasis

theorem isMWBasis_mwQ : IsMWBasis A.mwQ :=
  Classical.epsilon_spec (A.dual.exists_isMWBasis_of_rank A.rank_dual)

variable [Places K]

/-- BSD regulator: absolute determinant of the Néron–Tate pairing between
the free parts of A(K) and Aᵛ(K); heights not divided by the degree. -/
def regulator : ℝ := MW.regulator (A.height (algebraMap K K))

theorem regulator_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : ι → A.pts K} {Q : ι → A.dual.pts K} (hP : IsMWBasis P) (hQ : IsMWBasis Q) :
    A.regulator = |(Matrix.of fun i j => A.height (algebraMap K K) (P i) (Q j)).det| :=
  MW.regulator_eq (A.heightBilin (algebraMap K K)) hP hQ

theorem regulator_pos : 0 < A.regulator :=
  (MW.regulator_pos_iff (A.heightBilin (algebraMap K K))
    A.isMWBasis_mwP A.isMWBasis_mwQ).mpr (A.heightPair_perfect _ ℝ)

end AV

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

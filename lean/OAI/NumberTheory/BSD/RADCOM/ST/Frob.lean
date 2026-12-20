module
public import OAI.NumberTheory.BSD.RADCOM.C03.Lit.Sector
public import OAI.NumberTheory.RankCircuits.Place.Frobenius
import OAI.NumberTheory.RankCircuits.Place.Inertia
import Mathlib.FieldTheory.Galois.Profinite

/-!
# Arithmetic Frobenius for sectors

This also covers the full algebraic closure. Restriction to unramified
finite Galois subextensions commutes with our choice.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Function Filter Topology Set

namespace OAI.NumberTheory.BSD.RADCOM

open OAI.NumberTheory.RankCircuits

namespace AV
variable {p : Nat.Primes}

section General
variable {K : Type*} [Field K] [CharZero K]

/-- Arithmetic Frobenius lift. -/
def IsFrob (v : AV K (some p)) (g : Gal(K/ℚ)) : Prop :=
  ∀ x, v.abs x ≤ 1 → v.abs (g x - x ^ p.val) < 1

/-- A choice of arithmetic Frobenius lift. -/
def frob (v : AV K (some p)) : Gal(K/ℚ) :=
  Classical.epsilon v.IsFrob

end General

section Finite
variable {K : Type*} [Field K] [NumberField K]

lemma isFrob_av (σ : Emb K (some p)) (g : Gal(K/ℚ)) :
    σ.av.IsFrob g ↔ IsFrobenius σ g := by
  simp only [IsFrob, Emb.abs_av, map_sub, map_pow]
  rfl

@[simp] lemma frob_av (σ : Emb K (some p)) :
    σ.av.frob = frobeniusAt σ :=
  congrArg Classical.epsilon (funext fun _ ↦ propext (isFrob_av σ _))

private lemma exists_isFrob_finite [IsGalois ℚ K] (v : AV K (some p)) :
    ∃ g, v.IsFrob g := by
  obtain ⟨σ,rfl⟩ := Emb.av_surjective v
  exact ⟨_, (isFrob_av ..).mpr (pad_frob_spec σ)⟩

lemma IsFrob.unique [IsGalois ℚ K] {v : AV K (some p)} {g : Gal(K/ℚ)}
    (hg : v.IsFrob g) (hu : Unram K p) : g = v.frob := by
  obtain ⟨σ,rfl⟩ := Emb.av_surjective v
  rw [frob_av]
  exact pad_frob_unique hu ((isFrob_av ..).mp hg)

end Finite

variable {K : Type*} [Field K] [CharZero K]

open FiniteGaloisIntermediateField in
lemma exists_isFrob [IsGalois ℚ K] (v : AV K (some p)) :
    ∃ g, v.IsFrob g := by
  let S (x : K) := {g : Gal(K/ℚ) | v.abs x ≤ 1 → v.abs (g x - x ^ p.val) < 1}
  suffices h : (univ ∩ ⋂ x, S x).Nonempty by
    obtain ⟨g,_,hg⟩ := h
    exact ⟨g, fun x ↦ mem_iInter.mp hg x⟩
  apply isCompact_univ.inter_iInter_nonempty
  · intro x
    let F := (adjoin ℚ {x}).toIntermediateField
    have : IsGalois ℚ F := (adjoin ℚ {x}).isGalois
    let y : F := ⟨x, subset_adjoin ℚ {x} rfl⟩
    let s := {g : Gal(F/ℚ) | v.abs x ≤ 1 → v.abs ((g y : K) - x ^ p.val) < 1}
    have heq : S x = AlgEquiv.restrictNormalHom F ⁻¹' s := by
      ext g
      simp only [S, s, mem_ofPred, mem_preimage]
      erw [AlgEquiv.restrictNormalHom_apply F g y]
    rw [heq]
    exact (finite_univ.subset (subset_univ s)).isClosed.preimage
      (InfiniteGalois.restrictNormalHom_continuous F)
  · intro t
    let F := (adjoin ℚ (t : Set K)).toIntermediateField
    have : IsGalois ℚ F := (adjoin ℚ (t : Set K)).isGalois
    have : NumberField F := {}
    obtain ⟨f,hf⟩ := exists_isFrob_finite (v.comp (algebraMap F K))
    obtain ⟨g,rfl⟩ := AlgEquiv.restrictNormalHom_surjective K f
    refine ⟨g, trivial, mem_iInter₂.mpr fun x hx hx' ↦ ?_⟩
    let y : F := ⟨x, subset_adjoin ℚ (t : Set K) hx⟩
    have hy := hf y hx'
    rw [abs_comp, map_sub, map_pow] at hy
    change v.abs ((((AlgEquiv.restrictNormalHom F) g) y : K) - x ^ p.val) < 1 at hy
    erw [AlgEquiv.restrictNormalHom_apply F g y] at hy
    exact hy

lemma isFrob_frob [IsGalois ℚ K] (v : AV K (some p)) : v.IsFrob v.frob :=
  Classical.epsilon_spec v.exists_isFrob

lemma IsFrob.restrict {v : AV K (some p)} {g : Gal(K/ℚ)} (hg : v.IsFrob g)
    (E : Type*) [Field E] [CharZero E] [Algebra E K] [Normal ℚ E] :
    (v.comp (algebraMap E K)).IsFrob (g.restrictNormal E) := by
  intro x hx
  rw [abs_comp, map_sub, map_pow, AlgEquiv.restrictNormal_commutes]
  exact hg _ hx

lemma IsFrob.commutes {v : AV K (some p)} {g : Gal(K/ℚ)} (hg : v.IsFrob g)
    {E : Type*} [Field E] [NumberField E] [IsGalois ℚ E]
    (i : E →+* K) (hu : Unram E p) (x : E) :
    g (i x) = i ((v.comp i).frob x) := by
  let := i.toAlgebra
  calc g (i x)
    _ = i ((g.restrictNormal E) x) := (g.restrictNormal_commutes E x).symm
    _ = _ := by rw [(hg.restrict E).unique hu]; rfl

lemma frob_down {F G : NF} [IsGalois ℚ F] [IsGalois ℚ G] (v : Sector G (some p))
    (h : F ≤ G) (hu : Unram F p) (x : F) :
    v.frob (NF.incl h x) = NF.incl h ((v.down h).frob x) :=
  v.isFrob_frob.commutes (NF.incl h).toRingHom hu x

lemma frob_restr (v : Abs (some p)) {F : NF} [IsGalois ℚ F] (hu : Unram F p) (x : F) :
    v.frob x = (v.restr F).frob x :=
  v.isFrob_frob.commutes (algebraMap F KB) hu x

private lemma IsFrob.abs_finite {F : Type*} [Field F] [NumberField F]
    {v : AV F (some p)} {g : Gal(F/ℚ)} (hg : v.IsFrob g) (x : F) :
    v.abs (g x) = v.abs x := by
  obtain ⟨σ,rfl⟩ := Emb.av_surjective v
  exact DFunLike.congr_fun ((isFrob_av ..).mp hg).av x

open FiniteGaloisIntermediateField in
lemma IsFrob.abs [IsGalois ℚ K]
    {v : AV K (some p)} {g : Gal(K/ℚ)} (hg : v.IsFrob g) (x : K) :
    v.abs (g x) = v.abs x := by
  let F := (adjoin ℚ {x}).toIntermediateField
  have : IsGalois ℚ F := (adjoin ℚ {x}).isGalois
  have : NumberField F := {}
  let y : F := ⟨x, subset_adjoin ℚ {x} rfl⟩
  have hy := (hg.restrict F).abs_finite y
  rw [abs_comp, abs_comp, AlgEquiv.restrictNormal_commutes] at hy
  exact hy

@[simp] lemma abs_frob [IsGalois ℚ K] (v : AV K (some p)) (x : K) :
    v.abs (v.frob x) = v.abs x :=
  v.isFrob_frob.abs x

end AV
end OAI.NumberTheory.BSD.RADCOM

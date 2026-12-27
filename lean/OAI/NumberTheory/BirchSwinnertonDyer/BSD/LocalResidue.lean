module
public import Mathlib.RingTheory.Invariant.Defs
public import Mathlib.RingTheory.Valuation.LocalSubring
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ClosureNorm
import Mathlib.RingTheory.Invariant.Profinite
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalInt
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.RamificationLocal

/-!
# Residue field and its Galois action

The residue extension for a local field's algebraic closure is again
an algebraic closure, with surjective reduction on Galois groups.
Here we also get the integral-closure property for the ring of integers
in normed algebraic extensions.

`open scoped LocalNorm` activates instances for extension to the algebraic closure:

* Algebra on integers (compatible with `open scoped LocalIntAlgebra`).
* Galois action on integers (via `galIntAction`) and on residue field.
* Continuity of Galois action on closure and its integers.

The action on the residue field is continuous for the discrete topology;
we leave setting a topology to the user.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD

open Topology Filter IsLocalRing Polynomial

section
variable (E : Type*) [NormedField E] [IsUltrametricDist E]

instance [IsAlgClosed E] : IsAlgClosed (LocalRes E) := by
  apply IsAlgClosed.of_exists_root
  intro p hp h
  have hl : p ∈ lifts (residue (LocalInt E)) := Polynomial.map_surjective _ residue_surjective _
  obtain ⟨q,rfl,d,hq⟩ := lifts_and_degree_eq_and_monic hl hp
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_aeval_eq_zero E q (by rw [d]; exact h.degree_pos.ne')
  have : IsIntegral (LocalInt E) x := ⟨q,hq,hx⟩
  obtain ⟨y,rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp this
  refine ⟨residue _ y, ?_⟩
  rw [aeval_algebraMap_apply_eq_algebraMap_eval, map_eq_zero_iff _
    (FaithfulSMul.algebraMap_injective _ _)] at hx
  rw [eval_map_apply, hx, map_zero]

lemma card_localRes_padic (p : ℕ) [Fact p.Prime] :
    Nat.card (LocalRes ℚ_[p]) = p := by
  let e : LocalRes ℚ_[p] ≃+* ZMod p := PadicInt.residueField
  rw [Nat.card_congr e.toEquiv, Nat.card_eq_fintype_card, ZMod.card]

open scoped LocalIntAlgebra in
lemma charP_localRes (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] E] :
    CharP (LocalRes E) p :=
  let e : LocalRes ℚ_[p] ≃+* ZMod p := PadicInt.residueField
  CharP.of_ringHom_of_ne_zero ((algebraMap _ _).comp e.symm.toRingHom) p
    (Fact.out (p := p.Prime)).ne_zero

end

variable (F : Type*) [NontriviallyNormedField F] [LocalFld F]

namespace LocalFld

/-- Residue characteristic of a local field. -/
def p : Nat.Primes := ⟨ringChar (LocalRes F), CharP.prime_ringChar _⟩

lemma charP : CharP (LocalRes F) (p F) :=
  ringChar.charP _

lemma p_eq (ℓ : ℕ) [Fact ℓ.Prime] [NormedAlgebra ℚ_[ℓ] F] : (p F : ℕ) = ℓ :=
  ringChar.eq_iff.mpr (charP_localRes F ℓ)

end LocalFld

namespace LocalNorm

scoped instance : Algebra (LocalInt F) (LocalInt (AlgebraicClosure F)) :=
  LocalInt.alg ..

scoped instance : IsScalarTower (LocalInt F) (LocalInt (AlgebraicClosure F)) (AlgebraicClosure F) :=
  LocalInt.scalarTower ..

scoped instance : MulSemiringAction (GalAbs F) (LocalInt (AlgebraicClosure F)) :=
  galIntAction ..

scoped instance : SMulCommClass (GalAbs F) (LocalInt F) (LocalInt (AlgebraicClosure F)) where
  smul_comm σ x y := Subtype.ext (σ.toLinearMap.map_smul (x : F) y.val)

scoped instance : SMulCommClass (GalAbs F) (LocalRes F) (LocalRes (AlgebraicClosure F)) where
  smul_comm σ x y := by
    obtain ⟨x,rfl⟩ := residue_surjective x
    obtain ⟨y,rfl⟩ := residue_surjective y
    have h := congrArg (residue _) (smul_comm σ x y)
    rw [Algebra.smul_def, Algebra.smul_def] at h ⊢
    exact h


scoped instance : Algebra.IsInvariant (LocalInt F) (LocalInt (AlgebraicClosure F)) (GalAbs F) where
  isInvariant x h := by
    have h' : ∀ σ : GalAbs F, σ x.val = x.val := fun σ => congrArg Subtype.val (h σ)
    obtain ⟨y,hy⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr h'
    have hy' : ‖y‖ ≤ 1 := by
      rw [← norm_algebraMap' (AlgebraicClosure F), hy]
      exact x.property
    exact ⟨⟨y,hy'⟩,Subtype.ext hy⟩

private lemma contDiscrete
    [TopologicalSpace (LocalInt (AlgebraicClosure F))]
    [DiscreteTopology (LocalInt (AlgebraicClosure F))] :
    ContinuousSMul (GalAbs F) (LocalInt (AlgebraicClosure F)) := by
  apply continuousSMul_iff_stabilizer_isOpen.mpr
  intro x
  apply Subgroup.isOpen_of_mem_nhds
  exact (gal_eventually_one x.val).mono fun σ h => Subtype.ext h

scoped instance : Algebra.IsIntegral (LocalInt F) (LocalInt (AlgebraicClosure F)) := by
  let : TopologicalSpace (LocalInt (AlgebraicClosure F)) := ⊥
  have : DiscreteTopology (LocalInt (AlgebraicClosure F)) := ⟨rfl⟩
  have := contDiscrete F
  exact Algebra.IsInvariant.isIntegral_of_profinite (G := GalAbs F)

scoped instance : Algebra.IsAlgebraic (LocalRes F) (LocalRes (AlgebraicClosure F)) where
  isAlgebraic x := by
    obtain ⟨x,rfl⟩ := residue_surjective x
    exact (IsIntegral.map_of_comp_eq (residue _) _ (by ext; rfl)
      (Algebra.IsIntegral.isIntegral (R := LocalInt F) x)).isAlgebraic

scoped instance : IsAlgClosure (LocalRes F) (LocalRes (AlgebraicClosure F)) :=
  ⟨inferInstance,inferInstance⟩

end LocalNorm

open scoped LocalNorm

variable {F} in
lemma LocalInt.coe_smul (σ : GalAbs F) (x : LocalInt (AlgebraicClosure F)) :
    (σ • x).val = σ x := rfl

variable {F} in
lemma LocalInt.residue_smul (σ : GalAbs F) (x : LocalInt (AlgebraicClosure F)) :
    residue _ (σ • x) = σ • residue _ x := rfl

local notation "kbar" => LocalRes (AlgebraicClosure F)

/-- Reduction action. -/
def residueGal : GalAbs F →ₜ* Gal(kbar/LocalRes F) :=
  let g : GalAbs F →* Gal(kbar/LocalRes F) :=
    { toFun := MulSemiringAction.toAlgEquiv _ _
      map_one' := DFunLike.ext _ _ fun x => one_smul (GalAbs F) x
      map_mul' := fun σ τ => DFunLike.ext _ _ fun x => mul_smul σ τ x }
  ⟨g, continuous_of_continuousAt_one g (by
    rw [ContinuousAt, map_one]
    apply tendsto_gal_one
    intro x
    obtain ⟨x,rfl⟩ := residue_surjective x
    filter_upwards [gal_eventually_one (K := F) x.val] with σ h
    exact congrArg (residue _) (show σ • x = x from Subtype.ext h))⟩

lemma residueGal_apply (σ : GalAbs F) (x : kbar) : residueGal F σ x = σ • x := rfl

lemma ker_residueGal : (residueGal F).ker = localInertia F := by
  ext σ
  change residueGal F σ = 1 ↔ _
  constructor
  · intro h x hx
    have := DFunLike.congr_fun h (residue _ ⟨x,hx⟩)
    rw [residueGal_apply, AlgEquiv.one_apply, ← LocalInt.residue_smul, LocalInt.residue_eq] at this
    exact this
  · intro h
    apply DFunLike.ext _ _
    intro x
    obtain ⟨x,rfl⟩ := residue_surjective x
    rw [residueGal_apply, AlgEquiv.one_apply, ← LocalInt.residue_smul]
    exact LocalInt.residue_eq.mpr (h x x.property)

lemma isLocalArithFrob_iff_residue (σ : GalAbs F) :
    IsLocalArithFrob F σ ↔ ∀ x : kbar, σ • x = x ^ Nat.card (LocalRes F) := by
  constructor
  · intro h x
    obtain ⟨x,rfl⟩ := residue_surjective x
    rw [← LocalInt.residue_smul, ← map_pow, LocalInt.residue_eq]
    exact h x x.property
  · intro h x hx
    specialize h (residue _ ⟨x,hx⟩)
    rw [← LocalInt.residue_smul, ← map_pow, LocalInt.residue_eq] at h
    exact h

lemma residueGal_surjective : Function.Surjective (residueGal F) := by
  let : TopologicalSpace (LocalInt (AlgebraicClosure F)) := ⊥
  have : DiscreteTopology (LocalInt (AlgebraicClosure F)) := ⟨rfl⟩
  have := LocalNorm.contDiscrete F
  intro τ
  obtain ⟨σ,hσ⟩ := Ideal.Quotient.stabilizerHom_surjective_of_profinite (G := GalAbs F)
    (maximalIdeal (LocalInt F)) (maximalIdeal (LocalInt (AlgebraicClosure F))) τ
  refine ⟨σ,DFunLike.ext _ _ fun x => ?_⟩
  obtain ⟨x,rfl⟩ := residue_surjective x
  rw [residueGal_apply, ← LocalInt.residue_smul]
  exact DFunLike.congr_fun hσ (residue _ x)

section
variable (E : Type*) [NormedField E] [NormedAlgebra F E] [Algebra.IsAlgebraic F E]

lemma LocalInt.isIntegral_iff (x : E) : IsIntegral (LocalInt F) x ↔ ‖x‖ ≤ 1 := by
  let M := LocalInt (AlgebraicClosure F)
  let i : E →ₐ[F] AlgebraicClosure F := IsAlgClosed.lift
  rw [← isIntegral_algHom_iff (i.restrictScalars (LocalInt F)) i.injective,
    ← norm_algHom i x]
  constructor
  · intro hx
    obtain ⟨y,hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp (hx.tower_top (A := M))
    exact hy ▸ y.property
  · intro hx
    let y : M := ⟨_,hx⟩
    exact (Algebra.IsIntegral.isIntegral (R := LocalInt F) y).map
      (IsScalarTower.toAlgHom (LocalInt F) M _)

instance [IsUltrametricDist E] :
    IsIntegralClosure (LocalInt E) (LocalInt F) E where
  algebraMap_injective := Subtype.val_injective
  isIntegral_iff := by
    intro x
    rw [LocalInt.isIntegral_iff]
    exact ⟨fun h => ⟨⟨_,h⟩,rfl⟩, by rintro ⟨x,rfl⟩; exact x.property⟩
end

lemma LocalRes.isOpen_stabilizer (x : kbar) :
    IsOpen (MulAction.stabilizer (GalAbs F) x : Set (GalAbs F)) :=
  (stabilizer_isOpen_of_isIntegral x).preimage (residueGal F).continuous

lemma LocalRes.continuousSMul [TopologicalSpace kbar] [DiscreteTopology kbar] :
    ContinuousSMul (GalAbs F) kbar :=
  continuousSMul_iff_stabilizer_isOpen.mpr (LocalRes.isOpen_stabilizer F)

namespace LocalNorm

scoped instance : ContinuousSMul (GalAbs F) (AlgebraicClosure F) where
  continuous_smul := by
    apply continuous_iff_continuousAt.mpr
    rintro ⟨σ,x⟩
    have h : Tendsto (fun p : GalAbs F × AlgebraicClosure F => σ⁻¹ * p.1)
        (𝓝 (σ,x)) (𝓝 1) := by
      simpa using (continuous_fst.tendsto (σ,x)).const_mul σ⁻¹
    rw [ContinuousAt, Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [h.eventually (gal_eventually_one x),
      Metric.tendsto_nhds.mp (continuous_snd.tendsto (σ,x)) ε hε] with ⟨τ,y⟩ he hd
    change σ⁻¹ (τ x) = x at he
    have hx := congrArg σ he
    simp at hx
    change dist (τ y) (σ x) < ε
    rw [← hx, dist_eq_norm, ← map_sub, GalAbs.norm_apply, ← dist_eq_norm]
    exact hd

scoped instance : ContinuousSMul (GalAbs F) (LocalInt (AlgebraicClosure F)) :=
  (LocalInt.isOpenEmbedding_coe _).isInducing.continuousSMul (continuous_id (X := GalAbs F)) rfl

end LocalNorm
end OAI.NumberTheory.BirchSwinnertonDyer.BSD

module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.BDR

/-!
# Local base fields for period modules
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge

/-- Maximal unramified extension, as an intermediate field. -/
def maxUnr (p : Nat.Primes) : IntermediateField ℚ_[p] (PadicAlgCl p) :=
  IntermediateField.fixedField (localInertia ℚ_[p])

/-- Finite extension with embedding into ℚ_p-bar. -/
structure Embedded (p : Nat.Primes) where
  carrier : Type
  [field : NontriviallyNormedField carrier]
  [localFld : LocalFld carrier]
  [alg : NormedAlgebra ℚ_[p] carrier]
  [fin : FiniteDimensional ℚ_[p] carrier]
  [algCl : NormedAlgebra carrier (PadicAlgCl p)]
  [tower : IsScalarTower ℚ_[p] carrier (PadicAlgCl p)]
  [algCp : NormedAlgebra carrier (Cp p)]
  [towerCp : IsScalarTower carrier (PadicAlgCl p) (Cp p)]

attribute [instance] Embedded.field Embedded.localFld Embedded.alg Embedded.fin
  Embedded.algCl Embedded.tower Embedded.algCp Embedded.towerCp

variable {p : Nat.Primes}

instance : CoeSort (Embedded p) Type := ⟨Embedded.carrier⟩

namespace Embedded

variable (K L : Embedded p)

instance : Algebra K (BDR p) :=
  Algebra.compHom _ (algebraMap K (PadicAlgCl p))

instance : IsScalarTower K (PadicAlgCl p) (BDR p) :=
  .of_algebraMap_eq (fun _ => rfl)

instance : IsScalarTower ℚ_[p] K (BDR p) :=
  .to₁₂₄ _ _ (PadicAlgCl p) _

instance : IsScalarTower ℚ_[p] K (Cp p) :=
  .to₁₂₄ _ _ (PadicAlgCl p) _

instance : Algebra K (BDRPlus p) :=
  Algebra.compHom _ (algebraMap K (PadicAlgCl p))

instance : IsScalarTower K (PadicAlgCl p) (BDRPlus p) :=
  .of_algebraMap_eq (fun _ => rfl)

instance : IsScalarTower K (BDRPlus p) (BDR p) :=
  .to₁₃₄ _ (PadicAlgCl p) _ _

def range : IntermediateField ℚ_[p] (PadicAlgCl p) :=
  (IsScalarTower.toAlgHom ℚ_[p] K (PadicAlgCl p)).fieldRange

lemma mem_range (x : PadicAlgCl p) : x ∈ K.range ↔ ∃ y : K, algebraMap _ _ y = x :=
  Iff.rfl

lemma algebraMap_mem_range (x : K) : algebraMap _ (PadicAlgCl p) x ∈ K.range :=
  ⟨x, rfl⟩

instance : Preorder (Embedded p) := .lift range

section
variable [Algebra K L] [IsScalarTower K L (PadicAlgCl p)]

lemma le : K ≤ L := by
  rintro _ ⟨x, rfl⟩
  exact ⟨_, (IsScalarTower.algebraMap_apply K L (PadicAlgCl p) x).symm⟩

lemma tower₂ : IsScalarTower ℚ_[p] K L := by
  refine .of_algebraMap_eq fun x => (algebraMap L (PadicAlgCl p)).injective ?_
  simp only [← IsScalarTower.algebraMap_apply]

instance : IsScalarTower K L (Cp p) :=
  .to₁₂₄ _ _ (PadicAlgCl p) _

instance : IsScalarTower K L (BDR p) :=
  .to₁₂₄ _ _ (PadicAlgCl p) _

end
end Embedded

/-- Local base field with choices: embedded closure, compatible embedded
unramified part. `iota` identifies its absolute Galois group with the open
subgroup of `Gp p` fixing `range`. -/
structure Base (p : Nat.Primes) extends Embedded p where
  clos : AlgebraicClosure carrier ≃ₐ[carrier] PadicAlgCl p
  iota : GalAbs carrier →ₜ* Gp p
  iota_apply (g : GalAbs carrier) (x) : iota g (clos x) = clos (g x)
  unr : Embedded p
  unr_range : unr.range = toEmbedded.range ⊓ maxUnr p
  [unrAlg : NormedAlgebra unr carrier]
  [unrTower : IsScalarTower unr carrier (PadicAlgCl p)]

attribute [instance] Base.unrAlg Base.unrTower

instance : CoeSort (Base p) Type := ⟨fun K => K.carrier⟩

instance : Preorder (Base p) := .lift Base.toEmbedded

abbrev embedded (p : Nat.Primes) : Embedded p where
  carrier := ℚ_[p]

lemma embedded_range (p : Nat.Primes) : (embedded p).range = ⊥ := by
  ext x
  exact Iff.rfl

/-- Canonical base ℚ_p, `iota` and `clos` identity, `unr` also ℚ_p,
all definitionally. -/
abbrev base (p : Nat.Primes) : Base p where
  toEmbedded := embedded p
  clos := AlgEquiv.refl
  iota := .id _
  iota_apply _ _ := rfl
  unr := embedded p
  unr_range := by rw [embedded_range, bot_inf_eq]

namespace Base
variable (K : Base p)

instance : IsScalarTower ℚ_[p] K.unr K :=
  K.unr.tower₂ K.toEmbedded

lemma iota_injective : Function.Injective K.iota := by
  intro g h e
  ext x
  apply K.clos.injective
  rw [← iota_apply, ← iota_apply, e]

lemma iota_algebraMap (g : GalAbs K) (x : K) :
    K.iota g (algebraMap _ _ x) = algebraMap _ _ x := by
  rw [← K.clos.commutes x, iota_apply, g.commutes]

lemma smul_algebraMap_cp (g : GalAbs K) (x : K) :
    K.iota g • algebraMap _ (Cp p) x = algebraMap _ (Cp p) x := by
  rw [IsScalarTower.algebraMap_apply _ (PadicAlgCl p), Cp.smul_algebraMap, iota_algebraMap]

lemma smul_algebraMap (g : GalAbs K) (x : K) :
    K.iota g • algebraMap _ (BDR p) x = algebraMap _ (BDR p) x := by
  rw [IsScalarTower.algebraMap_apply _ (PadicAlgCl p), BDR.smul_algebraMap, iota_algebraMap]

lemma smul_comm (g : GalAbs K) (x : K) (y : BDR p) :
    K.iota g • x • y = x • K.iota g • y := by
  rw [Algebra.smul_def, Algebra.smul_def x, smul_mul', smul_algebraMap]

lemma iota_range : K.iota.toMonoidHom.range = K.range.fixingSubgroup := by
  ext g
  rw [IntermediateField.mem_fixingSubgroup_iff]
  constructor
  · rintro ⟨g, rfl⟩ _ ⟨x, rfl⟩
    exact iota_algebraMap _ _ _
  · intro hg
    let g' : Gal(PadicAlgCl p/K) :=
      { g with commutes' := fun x => hg _ ⟨x, rfl⟩ }
    refine ⟨K.clos.trans (g'.trans K.clos.symm), ?_⟩
    change K.iota _ = _
    ext x
    obtain ⟨x, rfl⟩ := K.clos.surjective x
    rw [iota_apply, AlgEquiv.trans_apply, AlgEquiv.trans_apply, AlgEquiv.apply_symm_apply]
    rfl

lemma iota_mem (g : GalAbs K) : K.iota g ∈ K.range.fixingSubgroup := by
  rw [← iota_range]
  exact ⟨g, rfl⟩

lemma le (L : Base p) [Algebra K L] [IsScalarTower K L (PadicAlgCl p)] :
    K ≤ L :=
  K.toEmbedded.le L.toEmbedded

lemma base_le : base p ≤ K := (base p).le K

private lemma exists_res (L : Base p) (h : K ≤ L) :
    ∃ f : GalAbs L →ₜ* GalAbs K, ∀ g, K.iota (f g) = L.iota g := by
  have he (g : GalAbs L) : ∃ g', K.iota g' = L.iota g := by
    change L.iota g ∈ K.iota.toMonoidHom.range
    rw [iota_range, IntermediateField.mem_fixingSubgroup_iff]
    intro x hx
    exact (L.range.mem_fixingSubgroup_iff _).mp (L.iota_mem g) x (h hx)
  choose f hf using he
  have hc : Continuous f := by
    rw [((map_continuous K.iota).isClosedEmbedding K.iota_injective).isEmbedding.continuous_iff,
        show K.iota ∘ f = L.iota from funext hf]
    exact L.iota.continuous
  exact ⟨{
    toFun := f
    map_one' := K.iota_injective (by simp [hf])
    map_mul' _ _ := K.iota_injective (by simp [hf])
    continuous_toFun := hc
  }, hf⟩

/-- Restriction hom for an extension (w.r.t. the embeddings). -/
@[no_expose]
def res (L : Base p) (h : K ≤ L) : GalAbs L →ₜ* GalAbs K :=
  (exists_res K L h).choose

lemma iota_res (L : Base p) (h : K ≤ L) (g : GalAbs L) :
    K.iota (K.res L h g) = L.iota g :=
  (exists_res K L h).choose_spec g

lemma res_base : (base p).res K K.base_le = K.iota :=
  DFunLike.ext _ _ (fun g => (base p).iota_res K _ g)

lemma res_trans (L M : Base p) (h₁ : K ≤ L) (h₂ : L ≤ M) :
    K.res M (h₁.trans h₂) = (K.res L h₁).comp (L.res M h₂) := by
  apply DFunLike.ext _ _ fun g => K.iota_injective ?_
  change _ = K.iota (K.res L h₁ (L.res M h₂ g))
  rw [iota_res, iota_res, iota_res]

lemma res_self : K.res K le_rfl = .id _ :=
  DFunLike.ext _ _ (fun g => K.iota_injective (K.iota_res K _ g))

end Base
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge

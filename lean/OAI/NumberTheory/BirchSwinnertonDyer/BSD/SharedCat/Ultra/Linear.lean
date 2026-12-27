module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Transport
public import OAI.NumberTheory.BirchSwinnertonDyer.Linear
import Mathlib.CategoryTheory.Localization.Linear

/-!
# Rank ultralimits: linearity
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Ultra

open _root_.CategoryTheory CategoryTheory Limits
open Filter
open scoped ENNReal Topology

universe w v u

variable {I : Type w} {C : I → Type u}
variable [∀ i, Category.{v} (C i)] [∀ i, Abelian (C i)]
variable (U : Ultra C)

section

variable (K : Type*) [Ring K] [∀ i, Linear K (C i)]

lemma exists_linear : ∃ _l : Linear K U.UL, U.Q.Linear K :=
  ⟨_, Localization.functor_linear K U.Q U.bddLen.null.isoModSerre⟩

lemma exists_rawLinear : ∃ _l : Linear K U.Raw, U.rawQ.Linear K :=
  ⟨_, Localization.functor_linear K U.rawQ U.piLen.null.isoModSerre⟩

/-- Linearity descends. We install the instance only for division rings,
to avoid diamonds at ℤ. -/
@[instance_reducible]
def linear : Linear K U.UL := (U.exists_linear K).choose

@[instance_reducible]
def rawLinear : Linear K U.Raw := (U.exists_rawLinear K).choose

lemma linear_Q :
    letI := U.linear K
    U.Q.Linear K :=
  (U.exists_linear K).choose_spec

lemma linear_rawQ :
    letI := U.rawLinear K
    U.rawQ.Linear K :=
  (U.exists_rawLinear K).choose_spec

end

variable (K : Type*) [DivisionRing K] [∀ i, Linear K (C i)]

instance : Linear K U.UL := U.linear K

instance : Linear K U.Raw := U.rawLinear K

instance : U.Q.Linear K := U.linear_Q K

instance : U.rawQ.Linear K := U.linear_rawQ K

instance : U.transport.IsLinear K := ⟨U.linear_Q K⟩

instance : U.rawTransport.IsLinear K :=
  ⟨inferInstanceAs (((⊤ : ObjectProperty (∀ i, C i)).ι ⋙ U.rawQ).Linear K)⟩

section

variable {D : Type*} [Category* D] [Preadditive D] [Linear K D]

instance (F : U.Bdd ⥤ D) [F.Linear K]
    (h : U.bddLen.null.isoModSerre.IsInvertedBy F) : (U.desc F h).Linear K := by
  rw [← Functor.linear_comp_iff_of_essSurj K U.Q, Q_desc]
  infer_instance

instance (F : (∀ i, C i) ⥤ D) [F.Linear K]
    (h : U.piLen.null.isoModSerre.IsInvertedBy F) : (U.rawDesc F h).Linear K := by
  rw [← Functor.linear_comp_iff_of_essSurj K U.rawQ, rawQ_rawDesc]
  infer_instance

end

instance : U.incl.Linear K := by
  rw [← Functor.linear_comp_iff_of_essSurj K U.Q, Q_incl]
  infer_instance

instance : U.toFin.Linear K :=
  (Functor.linear_comp_iff_of_faithful K _ (LengthInf.finite U.Raw).ι).mp
    (show U.incl.Linear K from inferInstance)

instance : U.fromFin.Linear K := by
  have : U.finEquivalence.functor.Linear K := inferInstanceAs (U.toFin.Linear K)
  exact inferInstanceAs (U.finEquivalence.inverse.Linear K)

instance : U.uniformInclusion.Linear K := by
  unfold uniformInclusion
  infer_instance

instance : U.uniformQ.Linear K := by
  unfold uniformQ
  infer_instance

variable {K}

lemma arrow_smul (X Y : U.UL) (r : K) (f : ∀ i, X.rep i ⟶ Y.rep i) :
    U.arrow X Y (fun i => r • f i) = r • U.arrow X Y f :=
  U.Q.map_smul r (show X.family ⟶ Y.family from ⟨f⟩)

lemma rawArrow_smul (X Y : U.Raw) (r : K) (f : ∀ i, X.rep i ⟶ Y.rep i) :
    U.rawArrow X Y (fun i => r • f i) = r • U.rawArrow X Y f :=
  U.rawQ.map_smul r f

variable (K)

def arrowLinear (X Y : U.UL) : (∀ i, X.rep i ⟶ Y.rep i) →ₗ[K] (X ⟶ Y) where
  __ := U.arrowAdd X Y
  map_smul' := U.arrow_smul X Y

def rawArrowLinear (X Y : U.Raw) : (∀ i, X.rep i ⟶ Y.rep i) →ₗ[K] (X ⟶ Y) where
  __ := U.rawArrowAdd X Y
  map_smul' := U.rawArrow_smul X Y

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Ultra

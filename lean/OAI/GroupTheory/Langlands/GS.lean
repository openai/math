module

public import OAI.NumberTheory.Langlands.PlacesGalois
public import OAI.NumberTheory.Langlands.LocalFieldDegree
public import OAI.GroupTheory.Langlands.GC.Kill

/-!
# The group G_S of restricted ramification
-/

@[expose] public section

noncomputable section

namespace OAI.GroupTheory.Langlands

open NumberTheory.Langlands

variable {K : Type} [Field K] [NumberField K] (S : Finset (Place K))

/-- Out-of-S inertia elements. -/
def GS.gens : Set (AbsGal K) :=
  {g | ∃ v : FinPlace K, v.toPlace ∉ S ∧
    ∃ τ ∈ AbsGal.inertia v.Comp, v.loc.galMap τ = g}

/-- Quotient of the absolute Galois group killing inertia at finite places outside S.
Archimedean places do not affect this definition. -/
abbrev GS := GC.Kill (GS.gens S)

namespace GS

/-- The quotient map. -/
def pi : AbsGal K →ₜ* GS S := GC.Kill.pi _

theorem surjective : Function.Surjective (pi S) := GC.Kill.surjective _

theorem openQuotient : IsOpenQuotientMap (pi S) := GC.Kill.openQuotient _

/-- Local-to-global. -/
abbrev loc (v : Place K) : AbsGal v.Comp →ₜ* GS S :=
  (pi S).comp v.loc.galMap

theorem loc_apply (v : Place K) (g) : loc S v g = pi S (v.loc.galMap g) := rfl

theorem loc_inertia (v : FinPlace K) (hv : v.toPlace ∉ S) {τ} (hτ : τ ∈ AbsGal.inertia v.Comp) :
    loc S v τ = 1 :=
  GC.Kill.kill (gens S) ⟨v,hv,τ,hτ,rfl⟩

variable {M : Type} [Monoid M] [TopologicalSpace M] [T1Space M]

/-- Universal property. -/
def lift (f : AbsGal K →ₜ* M)
    (hf : ∀ v : FinPlace K, v.toPlace ∉ S →
      ∀ τ ∈ AbsGal.inertia v.Comp, f (v.loc.galMap τ) = 1) :
    GS S →ₜ* M :=
  GC.Kill.lift _ f (by
    rintro _ ⟨v,hv,τ,hτ,rfl⟩
    exact hf v hv τ hτ)

@[simp] theorem lift_pi (f : AbsGal K →ₜ* M) (hf) (g) : lift S f hf (pi S g) = f g :=
  GC.Kill.lift_pi _ _ _ _

variable {S} {T : Finset (Place K)}

/-- Decreasing S. -/
def restrict (h : S ⊆ T) : GS T →ₜ* GS S :=
  lift T (pi S) (fun v hv _ hτ ↦ loc_inertia S v (fun h0 ↦ hv (h h0)) hτ)

@[simp] theorem restrict_pi (h : S ⊆ T) (g) :
    restrict h (pi T g) = pi S g := lift_pi _ _ _ _

@[simp] theorem restrict_loc (h : S ⊆ T) (v : Place K) (g) :
    restrict h (loc T v g) = loc S v g := restrict_pi _ _

theorem surjective_restrict (h : S ⊆ T) : Function.Surjective (restrict h) := by
  intro g
  obtain ⟨g,rfl⟩ := surjective S g
  exact ⟨_,restrict_pi h g⟩

end GS
end OAI.GroupTheory.Langlands

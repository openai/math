module

public import OAI.NumberTheory.BirchSwinnertonDyer.RepBasic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Rep

/-!
# Products of continuous representations
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep
open CategoryTheory

variable {R G : Type} [CommRing R] [Group G] [TopologicalSpace G]
variable {I : Type} (X : I → CRep R G)

/-- Product with the product topology. -/
abbrev pi : CRep R G :=
  of (Representation.pi fun i => (X i).ρ)
    (continuous_pi fun i => continuous_ρ continuous_fst
      ((continuous_apply i).comp continuous_snd))

namespace pi

theorem rho_apply (g : G) (x) (i) : (pi X).ρ g x i = (X i).ρ g (x i) := rfl

def π (i : I) : pi X ⟶ X i :=
  ⟨LinearMap.proj i, fun _ _ => rfl, continuous_apply i⟩

theorem π_apply (i : I) (x) : π X i x = x i := rfl

variable {X} {Z : CRep R G}

theorem hom_ext {f g : Z ⟶ pi X} (h : ∀ i, f ≫ π X i = g ≫ π X i) : f = g :=
  CRep.hom_ext fun z => funext fun i => congrArg (·.hom z) (h i)

def lift (f : ∀ i, Z ⟶ X i) : Z ⟶ pi X where
  hom := LinearMap.pi fun i => (f i).hom
  comm g z := funext fun i => (f i).comm g z
  cont := continuous_pi fun i => (f i).cont

theorem lift_apply (f : ∀ i, Z ⟶ X i) (z) (i) : lift f z i = f i z := rfl

@[reassoc (attr := simp)]
theorem lift_π (f : ∀ i, Z ⟶ X i) (i) : lift f ≫ π X i = f i := rfl

variable {Y : I → CRep R G}

def map (f : ∀ i, X i ⟶ Y i) : pi X ⟶ pi Y :=
  lift fun i => π X i ≫ f i

theorem map_apply (f : ∀ i, X i ⟶ Y i) (x) (i) : map f x i = f i (x i) := rfl

@[reassoc (attr := simp)]
theorem map_π (f : ∀ i, X i ⟶ Y i) (i) : map f ≫ π Y i = π X i ≫ f i := rfl

variable (X)

open Limits

abbrev fan : Fan X := Fan.mk _ (π X)

def isLimit : IsLimit (fan X) :=
  Fan.IsLimit.mk _ (fun s => lift s.proj) (fun _ _ => rfl) (fun _ _ h => hom_ext h)

open Classical in
def ι (i : I) : X i ⟶ pi X :=
  lift (fun j => if h : i = j then eqToHom (congrArg X h) else 0)

@[reassoc (attr := simp)]
lemma ι_π (i) : ι X i ≫ π X i = 𝟙 _ := by simp [ι]

@[reassoc (attr := simp)]
lemma ι_π_ne {i j} (h : i ≠ j) : ι X i ≫ π X j = 0 := by simp [ι, h]

lemma ι_apply (i) (x) : ι X i x i = x := congrArg (·.hom x) (ι_π X i)

lemma ι_apply_ne {i j} (h : i ≠ j) (x) : ι X i x j = 0 := congrArg (·.hom x) (ι_π_ne X h)

theorem total [Fintype I] : ∑ i, π X i ≫ ι X i = 𝟙 (pi X) := by
  refine hom_ext fun j => ?_
  rw [Preadditive.sum_comp, Finset.sum_eq_single j]
  · simp
  · intro i _ h
    simp [h]
  · simp

end pi
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep

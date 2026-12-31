module

public import OAI.NumberTheory.Langlands.FRep.Cocycles

/-!
# Functoriality of H¹
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FRep

variable {k G : Type} [Field k] [Group G] [TopologicalSpace k] [TopologicalSpace G]
  [IsTopologicalRing k]

variable {H : Type} [Group H] [TopologicalSpace H]
  {X : FRep k G} {Y : FRep k H}

-- Crossed group-and-coefficient map.
def mapZ1 (i : H →* G) (hi : Continuous i) (f : (X.comp i).Hom Y) :
    X.Z1 →ₗ[k] Y.Z1 where
  toFun c := .mk (fun h => f (c (i h)))
    (fun g h => by
      rw [map_mul, c.map_mul, map_add]
      congr 1
      exact f.isIntertwining _ _ g _)
    (fun l => (c.continuous (l ∘ₗ f.toLinearMap)).comp hi)
  map_add' := by intros; ext; simp
  map_smul' := by intros; ext; simp

@[simp] lemma mapZ1_apply (i : H →* G) (hi : Continuous i) (f : (X.comp i).Hom Y)
    (c : X.Z1) (h) : mapZ1 i hi f c h = f (c (i h)) := rfl

def mapH1 (i : H →* G) (hi : Continuous i) (f : (X.comp i).Hom Y) :
    X.H1 →ₗ[k] Y.H1 :=
  H1.lift (Y.mkH1 ∘ₗ mapZ1 i hi f) (by
    intro c x hx
    rw [LinearMap.comp_apply, mkH1_eq_zero]
    refine ⟨f x, fun g => ?_⟩
    rw [mapZ1_apply, hx, map_sub]
    congr 1
    exact f.isIntertwining _ _ g _)

@[simp] lemma mapH1_mkH1 (i : H →* G) (hi : Continuous i) (f : (X.comp i).Hom Y)
    (c : X.Z1) : mapH1 i hi f (X.mkH1 c) = Y.mkH1 (mapZ1 i hi f c) := rfl

section
variable (X)

/-- Restriction along a continuous homomorphism. -/
def resZ1 (i : H →* G) (hi : Continuous i) :
    X.Z1 →ₗ[k] (X.comp i).Z1 :=
  mapZ1 i hi (.id _)

def resH1 (i : H →* G) (hi : Continuous i) :
    X.H1 →ₗ[k] (X.comp i).H1 :=
  mapH1 i hi (.id _)

@[simp] lemma resZ1_apply (i : H →* G) (hi : Continuous i) (c) (h) :
    X.resZ1 i hi c h = c (i h) := rfl

@[simp] lemma resH1_mkH1 (i : H →* G) (hi : Continuous i) (c) :
    X.resH1 i hi (X.mkH1 c) = (X.comp i).mkH1 (X.resZ1 i hi c) := rfl

end

namespace Hom
variable {Y : FRep k G}

/-- Apply an intertwining map to cocycles. -/
def pushZ1 (f : X.Hom Y) : X.Z1 →ₗ[k] Y.Z1 :=
  mapZ1 (.id G) continuous_id f

def pushH1 (f : X.Hom Y) : X.H1 →ₗ[k] Y.H1 :=
  mapH1 (.id G) continuous_id f

@[simp] lemma pushZ1_apply (f : X.Hom Y) (c) (g) : f.pushZ1 c g = f (c g) := rfl

@[simp] lemma pushH1_mkH1 (f : X.Hom Y) (c) :
    f.pushH1 (X.mkH1 c) = Y.mkH1 (f.pushZ1 c) := rfl

end Hom

namespace Equiv
variable {Y : FRep k G}

def congrZ1 (e : X.Equiv Y) : X.Z1 ≃ₗ[k] Y.Z1 where
  __ := Hom.pushZ1 e.toIntertwiningMap
  invFun := Hom.pushZ1 e.symm.toIntertwiningMap
  left_inv c := Z1.ext _ _ (fun g => e.left_inv (c g))
  right_inv c := Z1.ext _ _ (fun g => e.right_inv (c g))

def congrH1 (e : X.Equiv Y) : X.H1 ≃ₗ[k] Y.H1 where
  __ := Hom.pushH1 e.toIntertwiningMap
  invFun := Hom.pushH1 e.symm.toIntertwiningMap
  left_inv := by
    rintro x
    induction x using H1.inductionOn with
    | mk c => exact congrArg X.mkH1 (e.congrZ1.left_inv c)
  right_inv := by
    rintro x
    induction x using H1.inductionOn with
    | mk c => exact congrArg Y.mkH1 (e.congrZ1.right_inv c)

@[simp] lemma congrZ1_apply (e : X.Equiv Y) (c) (g) : e.congrZ1 c g = e (c g) := rfl

@[simp] lemma congrH1_mkH1 (e : X.Equiv Y) (c) :
    e.congrH1 (X.mkH1 c) = Y.mkH1 (e.congrZ1 c) := rfl

end Equiv

end OAI.NumberTheory.Langlands.FRep

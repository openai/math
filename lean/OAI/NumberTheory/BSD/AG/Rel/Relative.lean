module
public import OAI.NumberTheory.BSD.AG.Rel.Sec

/-!
# Relative sections API

* `FibAPI` (gap): testing bundle maps at k fibers of good shapes.
* `Relative` (gap): section bundles exist when the section dimension on
  the fibers is constant. Moreover section bundles have finite jointly
  injective evaluation systems; bundle morphisms to them can be specified
  by components.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.C11.AuxGeom

open AG
open scoped AuxFast
local notation "k" => Kalg
local notation "𝕜" => LR.of k

variable {X Y : Shape}

open Function

/-- Testing bundle maps on k fibers, or on torsion for closed conditions. -/
class FibAPI : Prop where
  ext_tors {X : Shape} [Good X] {E F : VB X.sp} {f g : E ⟶ᵥ F}
    (h : ∀ t, fib f (X.pt t) = fib g (X.pt t)) : f = g
  inj {X : Shape} [Good X] {E F : VB X.sp} {f : E ⟶ᵥ F}
    (h : ∀ x, Injective (fib f x)) : f.Inj
  surj {X : Shape} [Good X] {E F : VB X.sp} {f : E ⟶ᵥ F}
    (h : ∀ x, Surjective (fib f x)) : f.Surj
  ses {X : Shape} [Good X] {E F G : VB X.sp} {f : E ⟶ᵥ F} {g : F ⟶ᵥ G}
    (i : ∀ x, Injective (fib f x)) (e : ∀ x, Exact (fib f x) (fib g x))
    (s : ∀ x, Surjective (fib g x)) : VB.SES f g
  /-- Image allows construction of kernels and cokernels as well. -/
  image {X : Shape} [Good X] {E F : VB X.sp} (f : E ⟶ᵥ F)
    (n : ℕ) (h : ∀ x, Module.finrank k (LinearMap.range (fib f x)) = n) :
    ∃ (G : VB X.sp) (i : G ⟶ᵥ F) (p : E ⟶ᵥ G), i.Inj ∧ p.Surj ∧ i.comp p = f
  lift_tors {X : Shape} [Good X] {E F G : VB X.sp} {i : F ⟶ᵥ G}
    (hi : i.Inj) (f : E ⟶ᵥ G)
    (h : ∀ t, LinearMap.range (fib f (X.pt t)) ≤ LinearMap.range (fib i (X.pt t))) :
    ∃ g, i.comp g = f
  desc_tors {X : Shape} [Good X] {E F G : VB X.sp} {p : E ⟶ᵥ F}
    (hp : p.Surj) (f : E ⟶ᵥ G)
    (h : ∀ t, LinearMap.ker (fib p (X.pt t)) ≤ LinearMap.ker (fib f (X.pt t))) :
    ∃ g : F ⟶ᵥ G, g.comp p = f

namespace FibAPI
variable [FibAPI] [Good X] {E F G : VB X.sp}

theorem ext {f g : E ⟶ᵥ F} (h : ∀ x, fib f x = fib g x) : f = g :=
  ext_tors fun _ => h _

theorem bij {f : E ⟶ᵥ F} (h : ∀ x, Bijective (fib f x)) : f.Bij := by
  have h₁ : f.Inj := inj fun x => (h x).1
  have h₂ : f.Surj := surj fun x => (h x).2
  exact fun _ => ⟨h₁ _,h₂ _⟩

theorem lift {i : F ⟶ᵥ G} (hi : i.Inj) (f : E ⟶ᵥ G)
    (h : ∀ x, LinearMap.range (fib f x) ≤ LinearMap.range (fib i x)) :
    ∃ g, i.comp g = f :=
  lift_tors hi f fun _ => h _

theorem desc {p : E ⟶ᵥ F} (hp : p.Surj) (f : E ⟶ᵥ G)
    (h : ∀ x, LinearMap.ker (fib p x) ≤ LinearMap.ker (fib f x)) :
    ∃ g : F ⟶ᵥ G, g.comp p = f :=
  desc_tors hp f fun _ => h _

end FibAPI

class Relative : Prop where
  isSec {X Y : Shape} [Good X] [Good Y] {L : Line (Y ×ₛ X).sp}
    (d : ℤ) (h : ∀ y, (Module.finrank k (Γ (fiber L y)) : ℤ) = d) : IsSec L
  finite {X Y : Shape} [Good X] [Good Y] (L : Line (Y ×ₛ X).sp) (h : IsSec L) :
    ∃ A : Finset X.T, ∀ (y : Y.K) {f}, f ∈ Γ (fiber L y) → (∀ t ∈ A, f t = 0) → f = 0
  /-- Lift to section bundle from components, checking at torsion. -/
  lift {X Y : Shape} [Good X] [Good Y] {L : Line (Y ×ₛ X).sp} (h : IsSec L)
    {E : VB Y.sp} (g : ∀ t : X.T, E ⟶ᵥ (atPt L t).vb)
    (hg : ∀ s v, (fun t => fib (g t) (Y.pt s) v ()) ∈ Γ (fiber L (Y.pt s))) :
    ∃ f, ∀ t, (secGet L t).comp f = g t
  /-- Lift to section bundle from components at k points. -/
  lift' {X Y : Shape} [Good X] [Good Y] {L : Line (Y ×ₛ X).sp} (h : IsSec L)
    {E : VB Y.sp} (g : ∀ x : X.K, E ⟶ᵥ (atPt' L x).vb)
    (hg : ∀ y v, (fun x => fib (g x) y v ()) ∈ Γ' (fiber L y)) :
    ∃ f, ∀ x, (secGet' L x).comp f = g x
  /-- Universal property. -/
  liftMap {X Y : Shape} [Good X] [Good Y] {L : Line (Y ×ₛ X).sp} (h : IsSec L)
    {E : VB Y.sp} (g : E.pull Map.fst.hom ⟶ᵥ L.vb) :
    ∃ f : E ⟶ᵥ sec L, (secMap L).comp (f.pull Map.fst.hom) = g
  /-- Base change. -/
  bc {X Y Z : Shape} [Good X] [Good Y] [Good Z] {L : Line (Y ×ₛ X).sp}
    (h : IsSec L) (φ : Map Z Y) :
    IsSec (L.pull (φ.prod .id).hom) ∧
    ∃ e : (sec L).pull φ.hom ≃ᵥ sec (L.pull (φ.prod .id).hom),
      ∀ z v, secRow' _ z (fib e.hom z v) = secRow' L (φ z) v

namespace IsSec

variable [Relative] [Good X] [Good Y] {L : Line (Y ×ₛ X).sp} {E : VB Y.sp}

theorem lift (h : IsSec L) (g : ∀ t : X.T, E ⟶ᵥ (atPt L t).vb)
    (hg : ∀ y v, (fun t => fib (g t) y v ()) ∈ Γ (fiber L y)) :
    ∃ f : E ⟶ᵥ sec L, ∀ y v t, secRow L y (fib f y v) t = fib (g t) y v () := by
  obtain ⟨f,e⟩ := Relative.lift h g fun _ => hg _
  refine ⟨f,fun y v t => ?_⟩
  rw [← e, fib_comp_apply,fib_secGet]

theorem lift' (h : IsSec L) (g : ∀ x : X.K, E ⟶ᵥ (atPt' L x).vb)
    (hg : ∀ y v, (fun x => fib (g x) y v ()) ∈ Γ' (fiber L y)) :
    ∃ f : E ⟶ᵥ sec L, ∀ y v x, secRow' L y (fib f y v) x = fib (g x) y v () := by
  obtain ⟨f,e⟩ := Relative.lift' h g hg
  refine ⟨f,fun y v x => ?_⟩
  rw [← e, fib_comp_apply,fib_secGet']

theorem liftMap (h : IsSec L) (g : E.pull Map.fst.hom ⟶ᵥ L.vb) :
    ∃ f : E ⟶ᵥ sec L, ∀ y v x, secRow' L y (fib f y v) x = fib g (y,x) v () := by
  obtain ⟨f,rfl⟩ := Relative.liftMap h g
  exact ⟨f,fun _ _ _ => rfl⟩

theorem mem_of_map (h : IsSec L) (g : E.pull Map.fst.hom ⟶ᵥ L.vb)
    (y : Y.K) (v : Fib E) :
    (fun x => fib g (y,x) v ()) ∈ Γ' (fiber L y) := by
  obtain ⟨f,rfl⟩ := Relative.liftMap h g
  exact h.mem' y (fib f y v)

end IsSec
end OAI.NumberTheory.BSD.C11.AuxGeom

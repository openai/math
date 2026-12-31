module

public import OAI.NumberTheory.Langlands.BlochKato.Price.PriceSite

/-!
# Gluing natural isomorphisms

General tool for constructing the coherence operations on a
stabilization. In an algebra with local units:
* `Glue`: a natural isomorphism given at idempotents determines
  a diagonal-arrow operation `Between` (also for multiple arguments).
* `Laws`: these operations inherit multilinearity.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.Price.Venue

variable {T A : Type} [Semigroup T] [Semigroup A]

/-- A local-unit cover, typically by idempotents. -/
structure Cover (T : Type) [Mul T] where
  I : Type
  e : I → T
  units (x : T) : ∃ i, e i * x = x ∧ x * e i = x

def Cover.prod {T S : Type} [Mul T] [Mul S]
    (a : Cover T) (b : Cover S) : Cover (T × S) where
  I := a.I × b.I
  e i := (a.e i.1, b.e i.2)
  units x := by
    obtain ⟨i, l, r⟩ := a.units x.1
    obtain ⟨j, l', r'⟩ := b.units x.2
    exact ⟨(i, j), Prod.ext l l', Prod.ext r r'⟩

/-- Natural isomorphism given at a cover. No need to assume m, n
themselves supported at the cover; only their values there matter. -/
structure Glue (C : Cover T) (F G : T → A) where
  mulF (x y) : F x * F y = F (x*y)
  mulG (x y) : G x * G y = G (x*y)
  m : C.I → A
  n : C.I → A
  nm (i) : n i * m i = F (C.e i)
  mn (i) : m i * n i = G (C.e i)
  natural (i j) (x) : C.e i * x = x → x * C.e j = x →
    m i * F x = G x * m j

namespace Glue
variable {C : Cover T} {F G : T → A} (g : Glue C F G)

def symm : Glue C G F where
  mulF := g.mulG
  mulG := g.mulF
  m := g.n
  n := g.m
  nm := g.mn
  mn := g.nm
  natural i j x l r := by
    have h : (g.n i * G x) * g.m j = F x := by
      rw [mul_assoc, ← g.natural i j x l r, ← mul_assoc, g.nm, g.mulF, l]
    rw [← h, mul_assoc _ (g.m _), g.mn, mul_assoc, g.mulG, r]

/-- Glued diagonal-arrow operation. -/
def diag (x : T) : A := g.m (C.units x).choose * F x

theorem right (x j) (h : x * C.e j = x) :
    g.diag x = G x * g.m j :=
  g.natural _ _ _ (C.units x).choose_spec.1 h

theorem left (x i) (h : C.e i * x = x) :
    g.diag x = g.m i * F x := by
  obtain ⟨j, -, r⟩ := C.units x
  rw [g.right x j r, g.natural i j x h r]

theorem fr (x y) : g.diag x * F y = g.diag (x*y) := by
  obtain ⟨i, l, -⟩ := C.units x
  rw [g.left x i l, mul_assoc, g.mulF]
  exact (g.left _ i (by rw [← mul_assoc, l])).symm

theorem fl (x y) : G x * g.diag y = g.diag (x*y) := by
  obtain ⟨j, -, r⟩ := C.units y
  rw [g.right y j r, ← mul_assoc, g.mulG]
  exact (g.right _ j (by rw [mul_assoc, r])).symm

theorem fg (x y) : g.diag x * g.symm.diag y = G (x*y) := by
  obtain ⟨j, -, r⟩ := C.units y
  have hr : x*y * C.e j = x*y := by rw [mul_assoc, r]
  rw [g.symm.right y j r, ← mul_assoc, g.fr, g.right _ j hr, mul_assoc]
  change G _ * (g.m j * g.n j) = _
  rw [g.mn, g.mulG, hr]

theorem between : Between F G g.diag g.symm.diag :=
  ⟨g.fr, g.fl, g.symm.fr, g.symm.fl, g.fg, g.symm.fg⟩

end Glue

namespace Laws

variable {O : Type} [CommRing O] {D : Draft O}

/-- Section through (a product of) algebras with local units:
any elements supported on a given left unit are sent to elements
supported on a common left unit. -/
def Shared {T : Type} [Mul T] (π : D.R → T) : Prop :=
  ∀ d : D.R, ∃ p, ∀ x, d * x = x → p * π x = π x

theorem same : Shared (D := D) id := fun d => ⟨d, fun _ h => h⟩

theorem fixed (c : D.R) : Shared (D := D) (fun _ => c) := by
  obtain ⟨u, -, ⟨l, -⟩, -⟩ := D.units c c
  exact fun _ => ⟨u, fun _ _ => l⟩

theorem Shared.prod {T S : Type} [Mul T] [Mul S] {π : D.R → T} {σ : D.R → S}
    (h : Shared π) (k : Shared σ) : Shared (fun x => (π x, σ x)) := by
  intro d
  obtain ⟨p, hp⟩ := h d
  obtain ⟨q, hq⟩ := k d
  exact ⟨(p, q), fun x hx => Prod.ext (hp x hx) (hq x hx)⟩

theorem inheritLinear {T : Type} [Mul T] {F f : T → D.R}
    (fr : ∀ x y, f x * F y = f (x*y))
    {π : D.R → T} (σ : Shared π)
    (L : IsLinearMap O (fun x => F (π x))) : IsLinearMap O (fun x => f (π x)) := by
  have localEq (d : D.R) : ∃ p, ∀ x, d * x = x → f (π x) = f p * F (π x) := by
    obtain ⟨p, hp⟩ := σ d
    exact ⟨p, fun x hx => by rw [fr, hp x hx]⟩
  constructor
  · intro x y
    obtain ⟨d, -, ⟨hx, -⟩, hy, -⟩ := D.units x y
    obtain ⟨p, h⟩ := localEq d
    rw [h x hx, h y hy, h (x+y) (by rw [mul_add, hx, hy]), L.map_add, mul_add]
  · intro a x
    obtain ⟨d, -, ⟨hx, -⟩, -⟩ := D.units x x
    obtain ⟨p, h⟩ := localEq d
    rw [h x hx, h (a • x) (by rw [mul_smul_comm, hx]), L.map_smul, mul_smul_comm]

def two {M : Type} [AddCommMonoid M] [Module O M] (f : D.R → D.R → M)
    (l : ∀ y, IsLinearMap O (fun x => f x y))
    (r : ∀ x, IsLinearMap O (f x)) : D.R →ₗ[O] D.R →ₗ[O] M :=
  LinearMap.mk₂ O f
    (fun _ _ y => (l y).map_add _ _)
    (fun _ _ y => (l y).map_smul _ _)
    (fun x => (r x).map_add)
    (fun a x => (r x).map_smul a)

def three (f : D.R → D.R → D.R → D.R)
    (l : ∀ y z, IsLinearMap O (fun x => f x y z))
    (m : ∀ x z, IsLinearMap O (fun y => f x y z))
    (r : ∀ x y, IsLinearMap O (f x y)) :
    D.R →ₗ[O] D.R →ₗ[O] D.R →ₗ[O] D.R :=
  two (fun x y => IsLinearMap.mk' _ (r x y))
    (fun y => ⟨fun _ _ => LinearMap.ext fun z => (l y z).map_add _ _,
      fun _ _ => LinearMap.ext fun z => (l y z).map_smul _ _⟩)
    (fun x => ⟨fun _ _ => LinearMap.ext fun z => (m x z).map_add _ _,
      fun _ _ => LinearMap.ext fun z => (m x z).map_smul _ _⟩)

end Laws

namespace Glue

open Laws

variable {O : Type} [CommRing O] {D : Draft O}

def diag₁ {C : Cover D.R} {F G : D.R → D.R} (g : Glue C F G)
    (h : IsLinearMap O F) : D.R →ₗ[O] D.R :=
  IsLinearMap.mk' g.diag (inheritLinear g.fr same h)

def diag₂ {C : Cover (D.R × D.R)} {F G : _ → D.R} (g : Glue C F G)
    (l : ∀ y, IsLinearMap O (fun x => F (x, y)))
    (r : ∀ x, IsLinearMap O (fun y => F (x, y))) :
    D.R →ₗ[O] D.R →ₗ[O] D.R :=
  two (fun x y => g.diag (x, y))
    (fun y => inheritLinear g.fr (same.prod (fixed y)) (l y))
    (fun x => inheritLinear g.fr ((fixed x).prod same) (r x))

def diag₃ {C : Cover (D.R × D.R × D.R)} {F G : _ → D.R} (g : Glue C F G)
    (l : ∀ y z, IsLinearMap O (fun x => F (x, y, z)))
    (m : ∀ x z, IsLinearMap O (fun y => F (x, y, z)))
    (r : ∀ x y, IsLinearMap O (fun z => F (x, y, z))) :
    D.R →ₗ[O] D.R →ₗ[O] D.R →ₗ[O] D.R :=
  three (fun x y z => g.diag (x, y, z))
    (fun y z => inheritLinear g.fr (same.prod ((fixed y).prod (fixed z))) (l y z))
    (fun x z => inheritLinear g.fr ((fixed x).prod (same.prod (fixed z))) (m x z))
    (fun x y => inheritLinear g.fr ((fixed x).prod ((fixed y).prod same)) (r x y))

end Glue

end OAI.NumberTheory.Langlands.BlochKato.Price.Venue

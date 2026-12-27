module
public import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Three-term cochain complexes in modules

This is a low-level format for use with the analytic part of the local
epsilon calculation. All our deformed cohomology complexes live in
degrees 0–2; so this format is sufficient. Use semilinear maps for
moving across the various coefficient rings.

* `Trio R`: complex with terms `X0 X1 X2` (`Type`), differentials
  `d0 d1`. Typically, combine into a `Trio` using an `abbrev` (so
  the projections, e.g. `X0`, reduce).
* `Trio.Map σ A B`, `Trio.Hom A B`: (semi)linear maps.
* `A.H0`: subtype of `X0`. `A.Z`: cocycles, submodule of `X1`.
* `A.H1`, `A.H2`: quotients. Use `A.q1` on `A.Z`, `A.q2` on `A.X2`,
  lemmas `q1_surjective`, `q1_eq_zero`, etc. Scalars: `H1` also
  inherits any `S`-module structure of `X1` forming a tower with `R`;
  likewise for `H0`, `H2`.
* `Map` induces `h0, h1, h2` (and `z` on cocycles). `f.Quasi`:
  bijectivity.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps

open LinearMap
open Function (Injective Surjective Bijective)

/-- Three-term complex of modules in degrees 0, 1, 2. -/
structure Trio (R : Type) [CommRing R] where
  X0 : Type
  X1 : Type
  X2 : Type
  [ag0 : AddCommGroup X0]
  [ag1 : AddCommGroup X1]
  [ag2 : AddCommGroup X2]
  [mo0 : Module R X0]
  [mo1 : Module R X1]
  [mo2 : Module R X2]
  d0 : X0 →ₗ[R] X1
  d1 : X1 →ₗ[R] X2
  sq (x) : d1 (d0 x) = 0

namespace Trio

attribute [instance] ag0 ag1 ag2 mo0 mo1 mo2
attribute [simp] sq
variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]

/-- Semilinear map of complexes. -/
@[ext] structure Map (σ : R →+* S) (A : Trio R) (B : Trio S) where
  f0 : A.X0 →ₛₗ[σ] B.X0
  f1 : A.X1 →ₛₗ[σ] B.X1
  f2 : A.X2 →ₛₗ[σ] B.X2
  comm0 (x) : B.d0 (f0 x) = f1 (A.d0 x)
  comm1 (x) : B.d1 (f1 x) = f2 (A.d1 x)

abbrev Hom (A B : Trio R) := Map (RingHom.id R) A B

protected def id (A : Trio R) : Hom A A where
  f0 := .id
  f1 := .id
  f2 := .id
  comm0 _ := rfl
  comm1 _ := rfl

@[simp] lemma id_f0 (A : Trio R) (x) : A.id.f0 x = x := rfl

@[simp] lemma id_f1 (A : Trio R) (x) : A.id.f1 x = x := rfl

@[simp] lemma id_f2 (A : Trio R) (x) : A.id.f2 x = x := rfl

variable {A : Trio R} {B : Trio S} {C : Trio T}
  {σ : R →+* S} {τ : S →+* T} {υ : R →+* T}
  [RingHomCompTriple σ τ υ]

namespace Map

variable (g : Map τ B C) (f : Map σ A B)

def comp : Map υ A C where
  f0 := g.f0.comp f.f0
  f1 := g.f1.comp f.f1
  f2 := g.f2.comp f.f2
  comm0 x := by rw [comp_apply, comp_apply, g.comm0, f.comm0]
  comm1 x := by rw [comp_apply, comp_apply, g.comm1, f.comm1]

@[simp] lemma comp_f0 (x) : (g.comp f : Map υ A C).f0 x = g.f0 (f.f0 x) := rfl

@[simp] lemma comp_f1 (x) : (g.comp f : Map υ A C).f1 x = g.f1 (f.f1 x) := rfl

@[simp] lemma comp_f2 (x) : (g.comp f : Map υ A C).f2 x = g.f2 (f.f2 x) := rfl

end Map

/-! ### Cohomology -/

section
variable (A)

abbrev H0 : Type := ker A.d0

abbrev Z : Submodule R A.X1 := ker A.d1

def d0' : A.X0 →ₗ[R] A.Z := A.d0.codRestrict _ A.sq

@[simp] lemma d0'_val (x) : (A.d0' x).val = A.d0 x := rfl

/-- Middle cohomology. Prefer to work with the API via `q1` rather than
unfolding this or using quotient-module lemmas directly:
there are instance wrappers here. -/
def H1 := A.Z ⧸ range A.d0'

/-- Top cohomology. Again prefer the API via `q2`. -/
def H2 := A.X2 ⧸ range A.d1

variable {D E : Type}

instance [SMul D R] [SMul D A.X1] [IsScalarTower D R A.X1] :
    SMul D A.H1 :=
  inferInstanceAs (SMul D (A.Z ⧸ range A.d0'))

instance : SMul R A.H1 :=
  inferInstance

instance : AddCommGroup A.H1 :=
  { (inferInstanceAs (AddCommGroup (A.Z ⧸ range A.d0')) : AddCommGroup A.H1) with
    nsmul := (· • ·), zsmul := (· • ·) }

instance [Semiring D] [SMul D R] [Module D A.X1] [IsScalarTower D R A.X1] :
    Module D A.H1 :=
  inferInstanceAs (Module D (A.Z ⧸ range A.d0'))

instance : Module R A.H1 :=
  inferInstance

instance [SMul D R] [SMul D A.X1] [IsScalarTower D R A.X1]
    [SMul E R] [SMul E A.X1] [IsScalarTower E R A.X1]
    [SMul D E] [IsScalarTower D E A.X1] :
    IsScalarTower D E A.H1 :=
  inferInstanceAs (IsScalarTower D E (A.Z ⧸ range A.d0'))

instance [SMul D R] [SMul D A.X2] [IsScalarTower D R A.X2] :
    SMul D A.H2 :=
  inferInstanceAs (SMul D (A.X2 ⧸ range A.d1))

instance : SMul R A.H2 :=
  inferInstance

instance : AddCommGroup A.H2 :=
  { (inferInstanceAs (AddCommGroup (A.X2 ⧸ range A.d1)) : AddCommGroup A.H2) with
    nsmul := (· • ·), zsmul := (· • ·) }

instance [Semiring D] [SMul D R] [Module D A.X2] [IsScalarTower D R A.X2] :
    Module D A.H2 :=
  inferInstanceAs (Module D (A.X2 ⧸ range A.d1))

instance : Module R A.H2 :=
  inferInstance

instance [SMul D R] [SMul D A.X2] [IsScalarTower D R A.X2]
    [SMul E R] [SMul E A.X2] [IsScalarTower E R A.X2]
    [SMul D E] [IsScalarTower D E A.X2] :
    IsScalarTower D E A.H2 :=
  inferInstanceAs (IsScalarTower D E (A.X2 ⧸ range A.d1))

/-- Cocycles to cohomology. -/
def q1 : A.Z →ₗ[R] A.H1 := (range A.d0').mkQ

def q2 : A.X2 →ₗ[R] A.H2 := (range A.d1).mkQ

lemma q1_surjective : Surjective A.q1 := (range A.d0').mkQ_surjective

lemma q2_surjective : Surjective A.q2 := (range A.d1).mkQ_surjective

lemma q1_eq_zero' {x} : A.q1 x = 0 ↔ ∃ y, A.d0' y = x :=
  Submodule.Quotient.mk_eq_zero (range A.d0')

lemma q1_eq_zero {x} : A.q1 x = 0 ↔ ∃ y, A.d0 y = x.val :=
  A.q1_eq_zero'.trans <| exists_congr fun _ => Subtype.ext_iff

lemma q2_eq_zero {x} : A.q2 x = 0 ↔ ∃ y, A.d1 y = x :=
  Submodule.Quotient.mk_eq_zero (range A.d1)

lemma q1_eq {x y} : A.q1 x = A.q1 y ↔ ∃ b, A.d0 b = x.val - y.val := by
  rw [← sub_eq_zero, ← map_sub, A.q1_eq_zero]; rfl

lemma q2_eq {x y} : A.q2 x = A.q2 y ↔ ∃ b, A.d1 b = x - y := by
  rw [← sub_eq_zero, ← map_sub, A.q2_eq_zero]

@[simp] lemma q1_d0' (x) : A.q1 (A.d0' x) = 0 := A.q1_eq_zero'.mpr ⟨_, rfl⟩

@[simp] lemma q2_d1 (x) : A.q2 (A.d1 x) = 0 := A.q2_eq_zero.mpr ⟨_, rfl⟩

variable {N : Type*} [AddCommGroup N] [Module S N]

def lift1 (f : A.Z →ₛₗ[σ] N) (h : ∀ x, f (A.d0' x) = 0) :
    A.H1 →ₛₗ[σ] N :=
  (range A.d0').liftQ f (by rintro _ ⟨x, rfl⟩; exact h x)

def lift2 (f : A.X2 →ₛₗ[σ] N) (h : ∀ x, f (A.d1 x) = 0) :
    A.H2 →ₛₗ[σ] N :=
  (range A.d1).liftQ f (by rintro _ ⟨x, rfl⟩; exact h x)

@[simp] lemma lift1_q1 (f : A.Z →ₛₗ[σ] N) (h) (x) :
    A.lift1 f h (A.q1 x) = f x := rfl

@[simp] lemma lift2_q2 (f : A.X2 →ₛₗ[σ] N) (h) (x) :
    A.lift2 f h (A.q2 x) = f x := rfl

lemma h0_subsingleton_iff : Subsingleton A.H0 ↔ Injective A.d0 := by
  rw [injective_iff_map_eq_zero]
  constructor
  · intro h x hx
    exact congrArg Subtype.val (Subsingleton.elim (⟨x, hx⟩ : A.H0) 0)
  · intro h
    exact ⟨fun x y => Subtype.ext ((h _ x.2).trans (h _ y.2).symm)⟩

lemma h2_subsingleton_iff : Subsingleton A.H2 ↔ Surjective A.d1 := by
  refine ⟨fun h y => A.q2_eq_zero.mp (Subsingleton.elim _ _), fun h => ⟨fun x y => ?_⟩⟩
  obtain ⟨x, rfl⟩ := A.q2_surjective x
  obtain ⟨y, rfl⟩ := A.q2_surjective y
  exact A.q2_eq.mpr (h _)

end

namespace Map

variable (g : Map τ B C) (f : Map σ A B)

def h0 : A.H0 →ₛₗ[σ] B.H0 :=
  f.f0.restrict (fun x hx => (f.comm0 x).trans <| by rw [(hx : A.d0 x = 0), map_zero])

def z : A.Z →ₛₗ[σ] B.Z :=
  f.f1.restrict (fun x hx => (f.comm1 x).trans <| by rw [(hx : A.d1 x = 0), map_zero])

@[simp] lemma h0_val (x) : (f.h0 x).val = f.f0 x := rfl

@[simp] lemma z_val (x) : (f.z x).val = f.f1 x := rfl

lemma comm0' (x) : B.d0' (f.f0 x) = f.z (A.d0' x) :=
  Subtype.ext (f.comm0 _)

def h1 : A.H1 →ₛₗ[σ] B.H1 :=
  A.lift1 (B.q1.comp f.z) (fun x => by rw [comp_apply, ← f.comm0', B.q1_d0'])

def h2 : A.H2 →ₛₗ[σ] B.H2 :=
  A.lift2 (B.q2.comp f.f2) (fun x => by rw [comp_apply, ← f.comm1, B.q2_d1])

@[simp] lemma h1_q1 (x) : f.h1 (A.q1 x) = B.q1 (f.z x) := rfl

@[simp] lemma h2_q2 (x) : f.h2 (A.q2 x) = B.q2 (f.f2 x) := rfl

@[simp] lemma comp_z (x) : (g.comp f : Map υ A C).z x = g.z (f.z x) := rfl

@[simp] lemma comp_h0 (x) : (g.comp f : Map υ A C).h0 x = g.h0 (f.h0 x) := rfl

@[simp] lemma comp_h1 (x) : (g.comp f : Map υ A C).h1 x = g.h1 (f.h1 x) := by
  obtain ⟨x, rfl⟩ := A.q1_surjective x
  rfl

@[simp] lemma comp_h2 (x) : (g.comp f : Map υ A C).h2 x = g.h2 (f.h2 x) := by
  obtain ⟨x, rfl⟩ := A.q2_surjective x
  rfl

/-- A quasi-isomorphism (bijective on the underlying cohomology groups). -/
structure Quasi : Prop where
  bij0 : Bijective f.h0
  bij1 : Bijective f.h1
  bij2 : Bijective f.h2

end Map

@[simp] lemma id_z (A : Trio R) (x) : A.id.z x = x := rfl

@[simp] lemma id_h0 (A : Trio R) (x) : A.id.h0 x = x := rfl

@[simp] lemma id_h1 (A : Trio R) (x) : A.id.h1 x = x := by
  obtain ⟨x, rfl⟩ := A.q1_surjective x
  rfl

@[simp] lemma id_h2 (A : Trio R) (x) : A.id.h2 x = x := by
  obtain ⟨x, rfl⟩ := A.q2_surjective x
  rfl

lemma id_quasi (A : Trio R) : A.id.Quasi where
  bij0 := by rw [show ⇑A.id.h0 = _root_.id from funext A.id_h0]; exact Function.bijective_id
  bij1 := by rw [show ⇑A.id.h1 = _root_.id from funext A.id_h1]; exact Function.bijective_id
  bij2 := by rw [show ⇑A.id.h2 = _root_.id from funext A.id_h2]; exact Function.bijective_id

namespace Map

lemma quasi_iff (f : Map σ A B) : f.Quasi ↔ Bijective f.h0 ∧ Bijective f.h1 ∧ Bijective f.h2 :=
  ⟨fun h => ⟨h.bij0, h.bij1, h.bij2⟩, fun h => ⟨h.1, h.2.1, h.2.2⟩⟩

variable {g : Map τ B C} {f : Map σ A B}

lemma comp_quasi_iff :
    (g.comp f : Map υ A C).Quasi ↔ Bijective (g.h0 ∘ f.h0) ∧
      Bijective (g.h1 ∘ f.h1) ∧ Bijective (g.h2 ∘ f.h2) := by
  have e0 : ⇑(g.comp f : Map υ A C).h0 = g.h0 ∘ f.h0 := funext (comp_h0 _ _)
  have e1 : ⇑(g.comp f : Map υ A C).h1 = g.h1 ∘ f.h1 := funext (comp_h1 _ _)
  have e2 : ⇑(g.comp f : Map υ A C).h2 = g.h2 ∘ f.h2 := funext (comp_h2 _ _)
  rw [quasi_iff, e0, e1, e2]

lemma comp_quasi_iff_left (h : f.Quasi) :
    (g.comp f : Map υ A C).Quasi ↔ g.Quasi := by
  rw [comp_quasi_iff, quasi_iff, h.bij0.of_comp_iff, h.bij1.of_comp_iff, h.bij2.of_comp_iff]

lemma comp_quasi_iff_right (h : g.Quasi) :
    (g.comp f : Map υ A C).Quasi ↔ f.Quasi := by
  rw [comp_quasi_iff, quasi_iff, h.bij0.of_comp_iff', h.bij1.of_comp_iff', h.bij2.of_comp_iff']

lemma Quasi.comp (hg : g.Quasi) (hf : f.Quasi) :
    (g.comp f : Map υ A C).Quasi :=
  (comp_quasi_iff_left hf).mpr hg

lemma h0_surjective (h0 : Surjective f.f0) (h1 : Injective f.f1) :
    Surjective f.h0 := by
  intro y
  obtain ⟨x, hx⟩ := h0 y
  have : A.d0 x = 0 := h1 (by rw [map_zero, ← f.comm0, hx]; exact y.2)
  exact ⟨⟨x, this⟩, Subtype.ext hx⟩

lemma z_surjective (h1 : Surjective f.f1) (h2 : Injective f.f2) :
    Surjective f.z := by
  intro y
  obtain ⟨x, hx⟩ := h1 y
  have : A.d1 x = 0 := h2 (by rw [map_zero, ← f.comm1, hx]; exact y.2)
  exact ⟨⟨x, this⟩, Subtype.ext hx⟩

lemma h1_injective (hs : Surjective f.f0) (hi : Injective f.f1) :
    Injective f.h1 := by
  rw [injective_iff_map_eq_zero]
  intro x
  obtain ⟨u, rfl⟩ := A.q1_surjective x
  rw [f.h1_q1, B.q1_eq_zero, A.q1_eq_zero]
  rintro ⟨v, hv⟩
  obtain ⟨w, rfl⟩ := hs v
  exact ⟨w, hi (by rw [← f.comm0]; exact hv)⟩

lemma h2_injective (hs : Surjective f.f1) (hi : Injective f.f2) :
    Injective f.h2 := by
  rw [injective_iff_map_eq_zero]
  intro x
  obtain ⟨u, rfl⟩ := A.q2_surjective x
  rw [f.h2_q2, B.q2_eq_zero, A.q2_eq_zero]
  rintro ⟨v, hv⟩
  obtain ⟨w, rfl⟩ := hs v
  exact ⟨w, hi (by rw [← f.comm1]; exact hv)⟩

lemma h0_injective (hi : Injective f.f0) : Injective f.h0 :=
  fun _ _ he => Subtype.ext (hi (congrArg Subtype.val he))

lemma z_injective (hi : Injective f.f1) : Injective f.z :=
  fun _ _ he => Subtype.ext (hi (congrArg Subtype.val he))

lemma h1_surjective (hs : Surjective f.z) : Surjective f.h1 := by
  intro x
  obtain ⟨u, rfl⟩ := B.q1_surjective x
  obtain ⟨y, rfl⟩ := hs u
  exact ⟨A.q1 y, f.h1_q1 _⟩

lemma h2_surjective (hs : Surjective f.f2) : Surjective f.h2 := by
  intro x
  obtain ⟨u, rfl⟩ := B.q2_surjective x
  obtain ⟨y, rfl⟩ := hs u
  exact ⟨A.q2 y, f.h2_q2 _⟩

lemma quasi_of_bijective (h0 : Bijective f.f0) (h1 : Bijective f.f1)
    (h2 : Bijective f.f2) : f.Quasi where
  bij0 := ⟨h0_injective h0.1, h0_surjective h0.2 h1.1⟩
  bij1 := ⟨h1_injective h0.2 h1.1, h1_surjective (z_surjective h1.2 h2.1)⟩
  bij2 := ⟨h2_injective h1.2 h2.1, h2_surjective h2.2⟩

end Map
end Trio
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps

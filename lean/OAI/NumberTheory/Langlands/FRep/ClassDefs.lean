module

public import OAI.NumberTheory.Langlands.FRep.Defs

/-!
# Isomorphism classes of finite-dimensional representations

`FRep.Class k G` lives in the universe of `G`. Operations in this file; their correctness
(`cl` computes them as expected) and semiring structure in further modules.
-/

public section

set_option autoImplicit false

universe u

noncomputable section

namespace OAI.NumberTheory.Langlands.FRep

variable {k l : Type} {G : Type u} {H : Type*} [Field k] [Field l] [Group G] [Group H]
  (X Y Z : FRep k G)

variable (k G) in
private abbrev Std := (n : ℕ) × Representation k G (Fin n → k)

private theorem std_exists : ∃ s : Std k G, X.Iso (of s.2) := by
  let e := (Module.finBasis k X).equivFun
  refine ⟨⟨_, e.conjRingEquiv.toRingHom.toMonoidHom.comp X.ρ⟩, ⟨.mk e fun g => ?_⟩⟩
  ext v : 1
  change e (X.ρ g v) = e (X.ρ g (e.symm (e v)))
  rw [e.symm_apply_apply]

variable (k G) in
private def stdIso : Setoid (Std k G) where
  r s t := (of s.2).Iso (of t.2)
  iseqv := ⟨fun _ => .refl _, Iso.symm, Iso.trans⟩

variable (k G) in
/-- Isomorphism classes of finite-dimensional representations. -/
def Class : Type u := Quotient (stdIso k G)

/-- The isomorphism class. -/
def cl : Class k G := Quotient.mk (stdIso k G) X.std_exists.choose

/-- A representative. -/
def Class.out (x : Class k G) : FRep k G := of (Quotient.out x).2

theorem cl_eq_iff {X Y : FRep k G} : X.cl = Y.cl ↔ X.Iso Y := by
  have hx := X.std_exists.choose_spec
  have hy := Y.std_exists.choose_spec
  exact ⟨fun h => hx.trans (.trans (Quotient.exact h) hy.symm),
    fun h => Quotient.sound (hx.symm.trans (h.trans hy))⟩

@[simp] theorem Class.cl_out (x : Class k G) : x.out.cl = x :=
  Eq.trans (Quotient.sound x.out.std_exists.choose_spec.symm) (Quotient.out_eq x)

theorem Iso.cl {X Y : FRep k G} (h : X.Iso Y) : X.cl = Y.cl := cl_eq_iff.mpr h

theorem out_cl : X.cl.out.Iso X := cl_eq_iff.mp X.cl.cl_out

@[elab_as_elim, cases_eliminator, induction_eliminator]
theorem Class.induction {motive : Class k G → Prop} (x : Class k G)
    (cl : ∀ X, motive (cl X)) : motive x :=
  x.cl_out ▸ cl x.out

@[expose] section

namespace Class

variable (x y : Class k G)

instance : Zero (Class k G) := ⟨(0 : FRep k G).cl⟩
instance : One (Class k G) := ⟨(1 : FRep k G).cl⟩
instance : Add (Class k G) := ⟨fun x y => (x.out.prod y.out).cl⟩
instance : Mul (Class k G) := ⟨fun x y => (x.out.tensor y.out).cl⟩

/-- Dimension. -/
def dim := x.out.dim

/-- Simple. -/
def Simple := x.out.Simple

/-- Semisimple. -/
def Semisimple := x.out.Semisimple

/-- Character. -/
def char := x.out.char

/-- Characteristic polynomials. -/
def charpoly := x.out.charpoly

/-- Reciprocal characteristic polynomials. -/
def euler := x.out.euler

/-- Multisets of eigenvalues. -/
def roots := x.out.roots

/-- Determinant. -/
def det := x.out.det

/-- Continuity. -/
def IsContinuous [TopologicalSpace k] [TopologicalSpace G] := x.out.IsContinuous

/-- Dimension of Hom. -/
def homDim := x.out.homDim y.out

/-- Restriction/pullback. -/
def comp (f : H →* G) := (x.out.comp f).cl

/-- Dual. -/
def dual := x.out.dual.cl

/-- Scalar extension. -/
def map (f : k →+* l) := (x.out.map f).cl

variable (l) in
/-- Scalar extension. -/
def baseChange [Algebra k l] := (x.out.baseChange l).cl

end Class

variable (k G) in
/-- Isomorphism classes of simples. -/
def Irr := {x : Class k G // x.Simple}

/-- The underlying class. -/
@[coe] def Irr.val (i : Irr k G) : Class k G := i.1

instance : Coe (Irr k G) (Class k G) := ⟨Irr.val⟩

theorem Irr.simple (i : Irr k G) : i.val.Simple := i.2

@[ext]
theorem Irr.ext {i j : Irr k G} : i.val = j.val → i = j :=
  Subtype.ext

end

end OAI.NumberTheory.Langlands.FRep

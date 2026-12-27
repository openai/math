module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Space
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Functions
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Pics
public import Mathlib.AlgebraicGeometry.Morphisms.Etale

/-!
Interface for the geometric lifting theorem on schemes finite over the projective line.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory AlgebraicGeometry

namespace BSD.Common.Sch

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]

/-- Admits a finite morphism to the projective line. -/
def FiniteP (X : Sch R) : Prop := ∃ u : X ⟶ PS R Bool, IsFinite u.scheme.left

variable (X : Sch R) {a : R →+* S} {b : R →+* T}

def specializePic (i : S →+* T) (h : i.comp a = b) :
    (X.bc a).Pics →+ (X.bc b).Pics :=
  h ▸ (X.bc a).bcCls i

def specializeFunc (i : S →+* T) (h : i.comp a = b) :
    (X.bc a).Func →+* (X.bc b).Func :=
  h ▸ (X.bc a).funcBc i

lemma specializePic_rfl (i : S →+* T) :
    X.specializePic i (a := a) rfl = (X.bc a).bcCls i := rfl

lemma specializeFunc_rfl (i : S →+* T) :
    X.specializeFunc i (a := a) rfl = (X.bc a).funcBc i := rfl

lemma FiniteP.bc {X : Sch R} (hf : FiniteP X) (i : R →+* S) : FiniteP (X.bc i) :=
  let ⟨u, hu⟩ := hf; ⟨u.bc i, Sch.prop_bc (@IsFinite) u hu i⟩

/-- The loom theorem. A geometric point goes to the base of a scheme finite over P¹.
We can lift

* the datum of a root in Pic of a fixed class,
* a clopen (in its characteristic function incarnation),

from the geometric fiber to an étale neighborhood.

Also records the power-divisibility of units over algebraically closed scalars.
-/
structure LoomTheorem : Prop where
  root {R k : Type} [CommRing R] [IsNoetherianRing R] [Field k] [IsAlgClosed k]
    {X : Sch R} (hf : FiniteP X) (f : R →+* k)
    (m : ℕ) (hm : IsUnit (m : k)) (L : X.Pics) (N : (X.bc f).Pics)
    (he : m • N = X.bcCls f L) :
    ∃ (T : Type) (_ : CommRing T) (a : R →+* T) (b : T →+* k) (h : b.comp a = f),
      Etale (spMap a) ∧
      ∃ M : (X.bc a).Pics, m • M = X.bcCls a L ∧ X.specializePic b h M = N
  idem {R k : Type} [CommRing R] [IsNoetherianRing R] [Field k] [IsAlgClosed k]
    {X : Sch R} (hf : FiniteP X) (f : R →+* k)
    (x : (X.bc f).Func) (hx : IsIdempotentElem x) :
    ∃ (T : Type) (_ : CommRing T) (a : R →+* T) (b : T →+* k) (h : b.comp a = f),
      Etale (spMap a) ∧
      ∃ y : (X.bc a).Func, IsIdempotentElem y ∧ X.specializeFunc b h y = x
  unit {k : Type} [Field k] [IsAlgClosed k] {X : Sch k} (hf : FiniteP X)
    (m : ℕ) (hm : IsUnit (m : k)) (x : X.Funcˣ) : ∃ y, y ^ m = x

end BSD.Common.Sch

end OAI.NumberTheory.BirchSwinnertonDyer

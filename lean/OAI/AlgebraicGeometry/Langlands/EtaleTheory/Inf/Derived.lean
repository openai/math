module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Coeff.Derived
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Concrete
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Inf.Coefficient

/-!
# Infinitesimal cohomology

Here means Zariski hypercohomology of these particular finite-order envelope
complexes.
-/

@[expose] public section

noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Inf

open CategoryTheory

variable {R : Type} [CommRing R] (s : R) (d : ℕ)
  {X Y : Spc} (u : X ⟶ spec R) (i : ℕ)

abbrev Z := ((coeff s d).extend).derived zariski

abbrev H : Ab := ((Z s d).val u).H i

abbrev mapH {u : X ⟶ spec R} {v : Y ⟶ spec R} (f : Y ⟶ X) (w : f ≫ u = v)
    (i : ℕ) : H s d u i →+ H s d v i :=
  ((Z s d).res f w).H i

abbrev dropH {s t : R} {d e : ℕ} (hs : t ∣ s) (hd : e ≤ d)
    (u : X ⟶ spec R) (i : ℕ) : H s d u i →+ H t e u i :=
  (((drop hs hd).extend.derived zariski).app u).H i

abbrev cupH {i j k : ℕ} (e : i + j = k) :
    H s d u i →+ H s d u j →+ H s d u k :=
  (((prod s d).extend.derived zariski).app u).H e

variable {A : Type} [CommRing A] (x : R →+* A)

def atAff : (box s d x).Hom ((Z s d).val (sp x)) :=
  (((coeff s d).extend.unit zariski).app (sp x)).comp ((coeff s d).inj x)

def atH (i : ℕ) : (box s d x).H i →+ H s d (sp x) i :=
  (atAff s d x).H i

/-- Affine acyclicity. -/
def AffineAPI : Prop :=
  ∀ {R A : Type} [CommRing R] [CommRing A] (s : R) (d : ℕ) (x : R →+* A),
    (atAff s d x).QI

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Inf

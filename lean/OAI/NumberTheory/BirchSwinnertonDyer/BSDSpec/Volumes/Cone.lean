module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Volumes.Forms
public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.Algebra.Homology.HomotopyCofiber


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Volumes

open CategoryTheory Limits Laurent
open scoped ENNReal

open HomologicalComplex Filter

/-! ### Determinants -/

variable {I : Type} [AddCommGroup I] [One I]

section
variable {R : Type*} [Category* R] [Abelian R] (K : CochainComplex R I) (i : I)

def Bounded : Prop := ∀ᶠ j in cofinite, IsZero (K.X j)

def Single : Prop := ∀ j, j ≠ i → IsZero (K.X j)

abbrev boundary := kernel (K.homologyπ i)

abbrev incl : boundary K i ⟶ K.cycles i := kernel.ι _

def proj : K.X i ⟶ boundary K (i+1) :=
  kernel.lift _ (K.toCycles i (i+1)) (K.toCycles_comp_homologyπ _ _)

variable [DecidableEq I] {K} {L : CochainComplex R I}

abbrev coneIn (f : K ⟶ L) (i : I) : L.X i ⟶ (homotopyCofiber f).X i :=
  homotopyCofiber.inrX f i

abbrev coneOut (f : K ⟶ L) (i : I) : (homotopyCofiber f).X i ⟶ K.X (i+1) :=
  homotopyCofiber.fstX f i (i+1) rfl

end

variable {S : TestSite} {D : Display S} {H : Haar D} {C : Context H}

/-- The two Haar line identifications at i, applied in the direction
from terms to cohomology + boundaries. Summing with alternating
signs gives the translation of determinant of cohomology in the
unshifted Haar coordinates. -/
def κ (v : Place) (K : CochainComplex C.Q I) (i : I) : ℝ :=
  let B := C.B v
  H.defect (B.map (K.iCycles i)) (B.map (proj K i)) +
    H.defect (B.map (incl K i)) (B.map (K.homologyπ i))

abbrev Family (K : CochainComplex C.Q I) := ∀ i, Model C (K.X i)

section
variable {K L : CochainComplex C.Q I}

/-- Use the zero model outside a finite set, as befits the determinant
of a bounded complex. Even at zero terms we allow nonzero models,
just not infinitely often. -/
def FiniteFamily (m : Family K) : Prop := ∀ᶠ i in cofinite, IsZero (m i).form

def contribution (v : Place) (f : K ⟶ L) (m : Family K) (n : Family L) (i : I) : ℝ :=
  (μ v (n i) + κ v L i) - (μ v (m i) + κ v K i) +
    H.logDet ((C.B v).map (homologyMap f i))

/-- Local change of volume. -/
def delta (ε : I → ℝ) (v : Place) (f : K ⟶ L) (m : Family K) (n : Family L) : ℝ :=
  ∑' i, ε i * contribution v f m n i

def LocalQuasi (v : Place) (f : K ⟶ L) : Prop :=
  QuasiIso (((C.B v).mapHomologicalComplex _).map f)

variable [DecidableEq I]

/-- Cone term-origin induced from K,L by direct sum. -/
def coneOrigin (v : Place) (f : K ⟶ L) (m : Family K) (n : Family L) (i : I) : ℝ :=
  μ v (n i) + μ v (m (i+1)) -
    H.defect ((C.B v).map (coneIn f i)) ((C.B v).map (coneOut f i))

/-- Read this length on any UD model of cone cohomology when locally
acyclic (see Realizations.ud_identifies). -/
def coneLength (f : K ⟶ L) (i : I) : ℝ :=
  (entropy (C.G.obj ((homotopyCofiber f).homology i))).toReal

end

/-! ### Results -/

/-- Use i ↦ (-1)^i over ℤ or its factorization over ℤ/n for n even. -/
def Signs (ε : I → ℝ) : Prop := ε 0 = 1 ∧ ∀ i, ε i ≠ 0 ∧ ε (i+1) = -ε i

variable [DecidableEq I]

/-- Conclusions under the one-place quasi-isomorphism hypothesis.
See Defect. -/
structure Formula (ε : I → ℝ) {K L : CochainComplex C.Q I}
    (f : K ⟶ L) (m : Family K) (n : Family L) : Prop where
  everywhere (v) : LocalQuasi v f
  realized_H (v i) : IsIso ((C.B v).map (homologyMap f i))
  cone_rank (i) : C.rank ((homotopyCofiber f).homology i) = 0
  finite_length : Function.HasFiniteSupport (coneLength f)
  finite (v) : Function.HasFiniteSupport (contribution v f m n)
  /-- The product formula with defect. -/
  sum : HasSum (fun v => delta ε v f m n) (∑' i, ε i * coneLength f i)
  torsion_finite (v) :
    Function.HasFiniteSupport
      (fun i => coneOrigin v f m n i + κ v (homotopyCofiber f) i)
  /-- The key local identity: delta as cone torsion. (Realized cone
  cohomology is zero by cone_rank.) -/
  torsion (v) : delta ε v f m n =
    ∑' i, ε i * (coneOrigin v f m n i + κ v (homotopyCofiber f) i)
  vanishing : QuasiIso f → ∑' v, delta ε v f m n = 0
  parity (c : ℝ) :
    (∀ i, ε i ≠ c → IsZero ((homotopyCofiber f).homology i)) →
      (∑' v, delta ε v f m n = 0 ↔ QuasiIso f)
  /-- In degree zero with lattice source (or any degree with ε=1). -/
  lattice_source (i) (hi : ε i = 1) (a : Single K i) (b : Single L i)
      (h : ∃ t : Model C (K.X i), C.Lattice t.form) :
    0 ≤ ∑' v, delta ε v f m n ∧ (∑' v, delta ε v f m n = 0 ↔ IsIso (f.f i))
  /-- Interpretation at a single degree. -/
  single (i v) (a : Single K i) (b : Single L i) :
    IsIso ((C.B v).map (f.f i)) ∧
    ((∀ j, j ≠ i → IsZero (m j).form ∧ IsZero (n j).form) →
     delta ε v f m n = ε i * changeOf v (f.f i) (m i) (n i))

abbrev ratComplex (C : Context H) (I : Type) [AddCommGroup I] [One I] :=
  C.rat.mapHomologicalComplex (ComplexShape.up I)

def liftModels {K : CochainComplex C.Q I} {P : CochainComplex C.A I}
    (e : (ratComplex C I).obj P ≅ K) : Family K :=
  fun i => ⟨P.X i, (HomologicalComplex.eval _ _ i).mapIso e⟩

abbrev coneGroup {C : Context H} {P Q : CochainComplex C.A I} (g : P ⟶ Q) (i : I) :=
  C.d.obj ((homotopyCofiber g).homology i)

structure IntegralFormula (ε : I → ℝ) {K L : CochainComplex C.Q I}
    (f : K ⟶ L) {P Q : CochainComplex C.A I} (g : P ⟶ Q)
    (a : (ratComplex C I).obj P ≅ K)
    (b : (ratComplex C I).obj Q ≅ L) : Prop where
  finite (i) : entropy (coneGroup g i) ≠ ⊤
  arch : delta ε none f (liftModels a) (liftModels b) =
    ∑' i, ε i * (entropy (coneGroup g i)).toReal
  adic (p) : ∃ W : ∀ i, Subobject (coneGroup g i),
    (∀ i, Primary p (W i) ∧ entropy (W i : D.Δ) ≠ ⊤) ∧
    delta ε (some p) f (liftModels a) (liftModels b) =
      -(∑' i, ε i * (entropy (W i : D.Δ)).toReal)

/-- Determinant setup and results at a given grading and signs. -/
structure DefectAt (C : Context H) (ε : I → ℝ) : Prop where
  cycles (v) (K : CochainComplex C.Q I) (i) :
    let B := C.B v
    LCSES (B.map (K.iCycles i)) (B.map (proj K i)) ∧
      LCSES (B.map (incl K i)) (B.map (K.homologyπ i))
  cone (v) {K L : CochainComplex C.Q I} (f : K ⟶ L) (i) :
    LCSES ((C.B v).map (coneIn f i)) ((C.B v).map (coneOut f i))
  models (K : CochainComplex C.Q I) : Bounded K → ∃ m : Family K, FiniteFamily m
  quasi (v) {K L : CochainComplex C.Q I} (f : K ⟶ L) : QuasiIso f → LocalQuasi v f
  single (v) {K L : CochainComplex C.Q I} (f : K ⟶ L) (i)
      (a : Single K i) (b : Single L i) :
    LocalQuasi v f ↔ IsIso ((C.B v).map (f.f i))

  /-- The main result, with arbitrary term models. -/
  formula {K L : CochainComplex C.Q I} (f : K ⟶ L) (m : Family K) (n : Family L) :
    Bounded K → Bounded L → FiniteFamily m → FiniteFamily n → (∃ v, LocalQuasi v f) →
      Formula ε f m n
  integral {K L : CochainComplex C.Q I} (f : K ⟶ L)
      {P Q : CochainComplex C.A I} (g : P ⟶ Q)
      (a : (ratComplex C I).obj P ≅ K)
      (b : (ratComplex C I).obj Q ≅ L) :
    Bounded P → Bounded Q → (∃ v, LocalQuasi v f) →
      a.hom ≫ f = (ratComplex C I).map g ≫ b.hom →
        IntegralFormula ε f g a b

structure Defect (C : Context H) : Prop extends ProductFormula C where
  any (I' : Type) [AddCommGroup I'] [One I'] [DecidableEq I'] (ε : I' → ℝ) :
    Signs ε → DefectAt C ε

def Statement : Prop :=
  ∀ S : TestSite, ∃ (D : Display S) (H : Haar D) (C : Context H), Defect C

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Volumes

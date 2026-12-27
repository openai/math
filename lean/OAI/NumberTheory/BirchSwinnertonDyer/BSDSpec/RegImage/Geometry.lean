module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Reader.Cup
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Operations

/-! # Geometric specifications for the Thom cone -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage

/-! ## The complement of zero -/

open Abelian

@[instance_reducible]
def spectrum (R : Type) [CommRing R] [Algebra ℚ R] : Space ℚ where
  pt {S} _ f := { i : R →+* S // i.comp (algebraMap ℚ R) = f }
  map j _ x := ⟨j.comp x.val, Subsingleton.elim _ _⟩

/-- A presentation of the puncture of E by Spec R, tested
on all affine points. -/
structure Puncture (E : Points ℚ) (R : Type) [CommRing R] [Algebra ℚ R] where
  good : (Space.ofPoints E).Nice
  ι : (spectrum R).Hom (Space.ofPoints E)
  injective {S : Type} [CommRing S] (f : ℚ →+* S) :
    Function.Injective (ι.app f)
  punctured {S : Type} [CommRing S] (f : ℚ →+* S) (x : E.pt f) :
    x ∈ Set.range (ι.app f) ↔
      ∀ {K : Type} [Field K] (k : S →+* K),
        E.map k (show k.comp f = k.comp f from rfl) x ≠ 0

/-! ## Indexing of terms and edges -/

namespace Slots

open Slat
variable {G : Type} [Group G] (B : Bank G)

/-- Source, then H terms, then Q terms. -/
abbrev I := Unit ⊕ (B.Cell ⊕ B.Cell)

def base : I B := .inl ()
def vertex : I B := .inr (.inr B.root)

@[instance_reducible]
def deg (d : ℕ) : I B → ℤ :=
  Sum.elim (fun _ => (0 + d) + 1)
    (Sum.elim (fun i => (i.val.len : ℤ) + 1) (fun i => i.val.len))

abbrev Face (i : B.Cell) := ↥(i.val.bord.support)

def shorter (i : B.Cell) (t : Face B i) : B.Cell :=
  ⟨t.val.core, B.closed _ i.property _ (Finsupp.mem_support_iff.mp t.property)⟩

/-- Arrows out of each term, with target `dst`:
* From the source: an insertion into each Q.
* From each H: the face arrows plus the inclusion into the corresponding Q.
* From each Q: just the faces.

Here "faces" uses the homogeneous boundary prior to
normalizing back to head 1; we combine contributions
when they have the *same* tuple.
-/
@[instance_reducible]
def Edges : I B → Type
  | .inl _ => B.Cell
  | .inr (.inl i) => Face B i ⊕ Unit
  | .inr (.inr i) => Face B i

@[instance_reducible]
def dst : (s : I B) → Edges B s → I B
  | .inl _, i => .inr (.inr i)
  | .inr (.inl i), .inl t => .inr (.inl (shorter B i t))
  | .inr (.inl i), .inr _ => .inr (.inr i)
  | .inr (.inr i), t => .inr (.inr (shorter B i t))

/-- Face transition. -/
def label : (s : I B) → Edges B s → G
  | .inl _, _ => 1
  | .inr (.inl _), .inl t => t.val.head
  | .inr (.inl _), .inr _ => 1
  | .inr (.inr _), t => t.val.head

/-- Integer coefficient of this arrow in the total differential. -/
def coeff (z : B.Cell → ℤ) : (s : I B) → Edges B s → ℤ
  | .inl _, i => z i
  | .inr (.inl i), .inl t => -i.val.bord t.val
  | .inr (.inl _), .inr _ => 1
  | .inr (.inr i), t => i.val.bord t.val

@[instance_reducible]
def fin : Fintype (I B) :=
  letI : Fintype B.Cell := B.fin.fintype
  inferInstance

@[instance_reducible]
def finiteEdges : (s : I B) → Fintype (Edges B s)
  | .inl _ => B.fin.fintype
  | .inr (.inl i) => inferInstanceAs (Fintype (Face B i ⊕ Unit))
  | .inr (.inr i) => inferInstanceAs (Fintype (Face B i))

end Slots

/-! ## Hyperplanes and their powers -/

open Reader

/-- Normalization on the projective line: evaluation 1 on a concrete
sphere. We use two smooth cubes with equal boundary in normalized chains.
The parameterization of the second cube has reversed angular coordinate;
the fundamental cycle uses *minus* this cube. -/
def SphereOne (S : Models) (j : Qbar →+* ℂ)
    (P : Space ℚ) (hP : P.Nice) (ps : P.PS (Fin 2))
    (h : ((S.rat j).objQ P hP).A) : Prop :=
  let τ : ℂ := (2 * (Real.pi : ℂ)) * Complex.I
  let disk (u : ℂ) (t : Box 2) : ℂ :=
    (t 0 : ℝ) * Complex.exp ((t 1 : ℝ) * u)
  let coords (x : (geo P).pt j) :=
    (ps.equiv (j.comp (algebraMap ℚ Qbar)) x).Coords
  let value := (S.singular j ℚ).eval (Geo P hP) 2 h
  ∃ a b : Box 2 → (geo P).pt j,
    (geo P).SmoothCube j a ∧ (geo P).SmoothCube j b ∧
    (∀ t, coords (a t) ![1,disk τ t]) ∧
    (∀ t, coords (b t) ![disk (-τ) t,1]) ∧
    value a - value b = 1

/-- Choose projective spaces with hyperplane cocycles. Here the
index d is the *number* of homogeneous coordinates.
Restriction down standard linear embeddings together with
normalization on the line pins all the classes. -/
structure Projectives (S : Models) (j : Qbar →+* ℂ) where
  cup : Cup (S.singular j ℚ)
  P : ℕ → Space ℚ
  nice (d) : (P d).Nice
  ps (d) : (P d).PS (Fin d)
  step (d) : (P d).Hom (P (d+1))
  step_coords (d) (a : ℚ →+* ℂ) (x : (P d).pt a) (v : Fin d → ℂ) :
    ((ps d).equiv a x).Coords v →
      ((ps (d+1)).equiv a ((step d).app a x)).Coords (Fin.snoc v 0)
  h (d) : ((S.rat j).objQ _ (nice d)).A
  cocycle (d) : ((S.rat j).objQ _ (nice d)).Cocycle 2 (h d)
  compatible (d) : ((S.rat j).objQ _ (nice d)).Boundary 2
    ((S.rat j).pullQ (nice d) (nice (d+1)) (step d) (h (d+1)) - h d)
  sphere : SphereOne S j (P 2) (nice 2) (ps 2) (h 2)

variable {S : Models} {j : Qbar →+* ℂ} (P : Projectives S j)

abbrev Projectives.Coords {d} {a : ℚ →+* ℂ} (x : (P.P d).pt a) :=
  ((P.ps d).equiv a x).Coords

def Projectives.hp (d k : ℕ) : ((S.rat j).objQ _ (P.nice d)).A :=
  P.cup.pow _ (P.h d) k

/-! ## Terms of the cone -/

open Slat Matrix

variable {R : Type} [CommRing R] [Algebra ℚ R]
  {G : Type} [Group G] (k r : ℕ) (B : Bank G)

/-- Incidence in the product of projective spaces, with
coordinates z and [x:t]. In all terms t is proportional to z.
* At H terms require additionally t = 0.
* At the source require additionally x = 0; i.e., the incidence
  is then just a copy of the z-space. -/
def Incidence (i : Slots.I B)
    (z : Fin (k+1) → ℂ) (x : Fin r → ℂ) (t : Fin (k+1) → ℂ) : Prop :=
  (∃ c : ℂ, t = c • z) ∧ match i with
    | .inl _ => x = 0
    | .inr (.inl _) => t = 0
    | .inr (.inr _) => True

/-- Coordinates for a term: identify it as the product
of Spec R with the indicated incidence variety.
Test this by the functor of points on smooth quasi-projectives. -/
structure Coordinates (i : Slots.I B) (X : Space ℚ) where
  point : X.Hom (spectrum R)
  fst : X.Hom (P.P (k+1))
  snd : X.Hom (P.P (r+(k+1)))
  injective (Y : Space ℚ) : Y.Nice → ∀ u v : Y.Hom X,
    point.comp u = point.comp v → fst.comp u = fst.comp v →
    snd.comp u = snd.comp v → u = v
  image (Y : Space ℚ) : Y.Nice →
    ∀ (p : Y.Hom (spectrum R)) (f : Y.Hom (P.P (k+1)))
       (g : Y.Hom (P.P (r+(k+1)))),
    ((∃ u : Y.Hom X, point.comp u = p ∧ fst.comp u = f ∧ snd.comp u = g) ↔
      ∀ (a : ℚ →+* ℂ) (y : Y.pt a) z x t,
        P.Coords (f.app a y) z → P.Coords (g.app a y) (Fin.append x t) →
          Incidence k r B i z x t)

def transform (g : SquareGL R r) (p : R →+* ℂ) (x : Fin r → ℂ) :
    Fin r → ℂ :=
  (((g⁻¹).val.transpose).map p) *ᵥ x

variable {P k r B}

/-- Action in coordinates, tested on complex points. -/
def Transition {X Y : Space ℚ} {i l : Slots.I B}
    (src : Coordinates P (R:=R) k r B i X)
    (tgt : Coordinates P (R:=R) k r B l Y) (g : SquareGL R r) (f : X.Hom Y) : Prop :=
  ∀ (a : ℚ →+* ℂ) (y : X.pt a),
    let y' := f.app a y
    let p := src.point.app a y
    tgt.point.app a y' = p ∧
    tgt.fst.app a y' = src.fst.app a y ∧
    ∀ x t, P.Coords (src.snd.app a y) (Fin.append x t) →
      P.Coords (tgt.snd.app a y') (Fin.append (transform _ g p.val x) t)

/-- Geometry of the cone, independent of the chosen cycle coefficients
(only `diagram` below takes these coefficients as input). -/
structure Cone (P : Projectives S j) (k r : ℕ) (B : Bank G)
    (Φ : G →* SquareGL R r) where
  X : Slots.I B → Space ℚ
  nice (i) : (X i).Nice
  coord (i) : Coordinates P (R:=R) k r B i (X i)
  arrow (i) (e : Slots.Edges B i) : (X i).Hom (X (Slots.dst B i e))
  acts (i e) : Transition (coord i) (coord _) (Φ (Slots.label B i e)) (arrow i e)

namespace Cone

variable {Φ : G →* SquareGL R r} (C : Cone P k r B Φ)

@[instance_reducible]
def diagram (d : ℕ) (z : B.Cell → ℤ) : Diagram where
  I := Slots.I B
  fin := Slots.fin B
  deg := Slots.deg B d
  X := C.X
  E := Slots.Edges B
  edges := Slots.finiteEdges B
  dst := Slots.dst B
  c := Slots.coeff B z
  arrow := C.arrow
  nice := C.nice

/-! ## Cohomological anchors of the extension -/

def topAt (i) (q : ℚ) : ((S.rat j).objQ _ (C.nice i)).A :=
  P.cup.mul _ (P.cup.cnst _ q)
    ((S.rat j).pullQ _ _ (C.coord i).snd (P.hp _ r))

variable {E : Points ℚ}

def fromE (π : Puncture E R)
    (e : ((S.rat j).objQ _ π.good).A) (i) :
    ((S.rat j).objQ _ (C.nice i)).A :=
  P.cup.mul _
    ((S.rat j).pullQ _ _ (π.ι.comp (C.coord i).point) e)
    ((S.rat j).pullQ _ _ (C.coord i).fst (P.hp _ k))

def fromSource (π : Puncture E R)
    (e : ((S.rat j).objQ _ π.good).A) :
    (i : Slots.I B) → ((S.rat j).objQ _ (C.nice i)).A
  | .inl _ => C.fromE π e _
  | .inr _ => 0

variable {d : ℕ} {z : B.Cell → ℤ} {t : ℤ} {U : Packet}
  (L : Reads S j (C.diagram d z) (2*r) t U)

/-- Restriction to the Q term at the vertex
is the indicated multiple of the r-th hyperplane power. -/
def Restricts (u : U.space) (q : ℚ) : Prop :=
  let i := Slots.vertex B
  ((S.rat j).objQ _ (C.nice i)).Boundary (2*r)
    (L.rep u i - C.topAt i q)

/-- Class equals e times the k-th hyperplane power, pushed
from the source term into the total complex. -/
def Source (π : Puncture E R)
    (e : ((S.rat j).objQ _ π.good).A) (u : U.space) : Prop :=
  (S.rat j).Boundary (C.diagram d z).geo (2*r)
    (L.rep u - C.fromSource π e)

end Cone
end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage

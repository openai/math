module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Points.Ops
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Arithmetic

/-!
# Specification: biextensions and polarizations

* `Line` presents a line bundle via its torsor of frames (bases).
* `BiLine` presents a biextension by Gₘ, i.e. a line bundle on a
  product endowed with the two laws (additive notation).
* Duality, polarization.

For the frame calculus conventions we follow the formalization's
internal FrameGrid library.
-/

set_option autoImplicit false
@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian

open CategoryTheory AlgebraicGeometry

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
variable {K : Type} [Field K]


namespace Line

theorem wh {U : Type} [CommRing U] (i : R →+* S)
    {f : S →+* T} {g : S →+* U} {j : T →+* U}
    (h : j.comp f = g) : j.comp (f.comp i) = g.comp i := by rw [← h]; rfl

end Line

/-- A line bundle on A (when A is represented). `E f` consists of
frames over points of A, on test algebras specified by `f`.

Requirement: a Gₘ-torsor (fpqc). The total space is represented,
also after base change for convenience. -/
structure Line (A : Points R) where
  E {S : Type} [CommRing S] : (R →+* S) → Type
  map {S T : Type} [CommRing S] [CommRing T] {f : R →+* S} {g : R →+* T} :
    (i : S →+* T) → i.comp f = g → E f → E g

  -- Representation of the total space, as in Points.Model
  model {S : Type} [CommRing S] (a : R →+* S) :
    ∃ (X : Over (Spec (.of S)))
      (e : ∀ {T : Type} [CommRing T] (f : S →+* T),
        E (f.comp a) ≃ (Points.affine f ⟶ X)),
    ∀ {T U : Type} [CommRing T] [CommRing U] {f : S →+* T} {g : S →+* U}
      (i : T →+* U) (hi : i.comp f = g) (x : E (f.comp a)),
      (e g (map i (Line.wh a hi) x)).left =
        Spec.map (CommRingCat.ofHom i) ≫ (e f x).left

  pt {S : Type} [CommRing S] {f : R →+* S} : E f → A.pt f
  [action {S : Type} [CommRing S] (f : R →+* S) : MulAction Sˣ (E f)]
  pt_map {S T : Type} [CommRing S] [CommRing T] {f : R →+* S} {g : R →+* T}
      (i : S →+* T) (hi : i.comp f = g) (x : E f) :
    pt (map i hi x) = A.map i hi (pt x)
  map_smul {S T : Type} [CommRing S] [CommRing T] {f : R →+* S} {g : R →+* T}
      (i : S →+* T) (hi : i.comp f = g) (r : Sˣ) (x : E f) :
    map i hi (r • x) = Units.map i.toMonoidHom r • map i hi x
  pt_smul {S : Type} [CommRing S] {f : R →+* S} (r : Sˣ) (x : E f) : pt (r • x) = pt x
  torsor {S : Type} [CommRing S] {f : R →+* S} (x y : E f) :
    pt x = pt y → ∃! r : Sˣ, r • y = x
  lifts {S : Type} [CommRing S] (f : R →+* S) (x : A.pt f) :
    ∃ (T : Type) (_ : CommRing T) (i : S →+* T), i.FaithfullyFlat ∧
      ∃ y : E (i.comp f), pt y = A.map i rfl x

namespace Line

attribute [instance] action

variable {A B : Points R}

@[instance_reducible]
def bc (L : Line A) (a : R →+* S) : Line (A.bc a) where
  E f := L.E (f.comp a)
  map i hi := L.map i (wh a hi)
  model b := L.model (b.comp a)
  pt := L.pt
  pt_map i hi := L.pt_map i (wh a hi)
  map_smul i hi := L.map_smul i (wh a hi)
  pt_smul := L.pt_smul
  torsor := L.torsor
  lifts f := L.lifts (f.comp a)

/-- A line bundle isomorphism L ≃ u* M. -/
structure Morphism (L : Line A) (M : Line B) (u : A ⟶ B) where
  app {S : Type} [CommRing S] (f : R →+* S) : L.E f → M.E f
  pt_app {S : Type} [CommRing S] (f : R →+* S) (x) : M.pt (app f x) = u.app f (L.pt x)
  app_smul {S : Type} [CommRing S] (f : R →+* S) (r : Sˣ) (x) :
    app f (r • x) = r • app f x
  naturality {S T : Type} [CommRing S] [CommRing T] {f : R →+* S} {g : R →+* T}
      (i : S →+* T) (hi : i.comp f = g) (x) :
    app g (L.map i hi x) = M.map i hi (app f x)

/-- Negation preserves the isomorphism class. -/
def Symmetric (L : Line A) : Prop :=
  Nonempty (L.Morphism L (-(𝟙 _)))

/-- Sections of L^n without common zero, separating points
(including infinitesimals). Evaluated relative to frames. -/
structure Coordinates (L : Line A) (n k : ℕ) where
  app {S : Type} [CommRing S] (f : R →+* S) (x : L.E f) : Fin k → S
  weight {S : Type} [CommRing S] (f : R →+* S) (r : Sˣ) (x j) :
    (r : S)^n * app f (r • x) j = app f x j
  naturality {S T : Type} [CommRing S] [CommRing T] {f : R →+* S} {g : R →+* T}
      (i : S →+* T) (hi : i.comp f = g) (x j) :
    app g (L.map i hi x) j = i (app f x j)
  basepointFree {k' : Type} [Field k'] (f : R →+* k') (x : L.E f) :
    ∃ j, app f x j ≠ 0
  separates {S : Type} [CommRing S] [IsLocalRing S] (f : R →+* S) (x y : L.E f) (r : Sˣ) :
    (∀ j, (r : S) * app f x j = app f y j) → L.pt x = L.pt y

/-- Ampleness (for A proper over a field): a positive power
gives a closed embedding. -/
def Ample (L : Line A) : Prop :=
  ∃ n : ℕ, 0 < n ∧ ∃ k : ℕ, Nonempty (L.Coordinates n k)

/-- Exchange factors. -/
@[instance_reducible]
def swap (L : Line (A.prod B)) : Line (B.prod A) where
  E := L.E
  map := L.map
  model := L.model
  pt x := (L.pt x).swap
  pt_map i hi x := congrArg Prod.swap (L.pt_map i hi x)
  map_smul := L.map_smul
  pt_smul r x := congrArg Prod.swap (L.pt_smul r x)
  torsor x y h := L.torsor x y (congrArg Prod.swap h)
  lifts f x := by
    obtain ⟨T, a, i, h, y, hy⟩ := L.lifts f x.swap
    exact ⟨T, a, i, h, y, congrArg Prod.swap hy⟩

abbrev fst (L : Line (A.prod B)) {f : R →+* S} (x : L.E f) : A.pt f := (L.pt x).1
abbrev snd (L : Line (A.prod B)) {f : R →+* S} (x : L.E f) : B.pt f := (L.pt x).2

end Line

namespace BiLine

/-- A commutative group law on each fibre of `index`, with `proj`
additive on each. Addition outside common fibres is junk. -/
structure Side {E I J : Type} [AddCommGroup J] (index : E → I) (proj : E → J) where
  add : E → E → E
  zero : I → E
  neg : E → E
  index_add {x y} : index x = index y → index (add x y) = index x
  index_zero i : index (zero i) = i
  index_neg x : index (neg x) = index x
  assoc {x y z} : index x = index y → index y = index z → add (add x y) z = add x (add y z)
  comm {x y} : index x = index y → add x y = add y x
  add_zero x : add x (zero (index x)) = x
  add_neg x : add x (neg x) = zero (index x)
  proj_add {x y} : index x = index y → proj (add x y) = proj x + proj y

variable {E I J : Type} [AddCommGroup J] {index : E → I} {proj : E → J} (s : Side index proj)

def Side.mul (n : ℤ) (x : E) : E :=
  let y := (fun z => s.add z x)^[n.natAbs] (s.zero (index x))
  if n < 0 then s.neg y else y

/-- Sum in a fibre; ignores terms lying outside it. -/
def Side.sum {ι : Type} [Fintype ι] (i : I) (x : ι → E) : E :=
  open Classical in
  Finset.univ.toList.foldr (fun j y => if index (x j) = i then s.add (x j) y else y) (s.zero i)

end BiLine

/-- Biextension of (A,B) by Gₘ.

Over a test algebra, `h` gives a horizontal law for each fixed second
coordinate; `v` a vertical law for each fixed first coordinate. -/
structure BiLine (A B : Points R) extends Line (A.prod B) where
  h {S : Type} [CommRing S] (f : R →+* S) :
    BiLine.Side (E := E f) toLine.snd toLine.fst
  v {S : Type} [CommRing S] (f : R →+* S) :
    BiLine.Side (E := E f) toLine.fst toLine.snd
  interchange {S : Type} [CommRing S] (f : R →+* S) {x y z w} :
    toLine.snd x = toLine.snd y → toLine.snd z = toLine.snd w →
    toLine.fst x = toLine.fst z → toLine.fst y = toLine.fst w →
    (v f).add ((h f).add x y) ((h f).add z w) = (h f).add ((v f).add x z) ((v f).add y w)
  smul_h {S : Type} [CommRing S] (f : R →+* S) (r : Sˣ) {x y} :
    toLine.snd x = toLine.snd y → r • (h f).add x y = (h f).add (r • x) y
  smul_v {S : Type} [CommRing S] (f : R →+* S) (r : Sˣ) {x y} :
    toLine.fst x = toLine.fst y → r • (v f).add x y = (v f).add (r • x) y
  map_h {S T : Type} [CommRing S] [CommRing T] {f : R →+* S} {g : R →+* T}
      (i : S →+* T) (hi : i.comp f = g) {x y} :
    toLine.snd x = toLine.snd y →
    map i hi ((h f).add x y) = (h g).add (map i hi x) (map i hi y)
  map_v {S T : Type} [CommRing S] [CommRing T] {f : R →+* S} {g : R →+* T}
      (i : S →+* T) (hi : i.comp f = g) {x y} :
    toLine.fst x = toLine.fst y →
    map i hi ((v f).add x y) = (v g).add (map i hi x) (map i hi y)

namespace BiLine
variable {A B C D : Points R}

@[instance_reducible]
def bc (P : BiLine A B) (a : R →+* S) : BiLine (A.bc a) (B.bc a) where
  toLine := P.toLine.bc a
  h f := P.h (f.comp a)
  v f := P.v (f.comp a)
  interchange f := P.interchange (f.comp a)
  smul_h f := P.smul_h (f.comp a)
  smul_v f := P.smul_v (f.comp a)
  map_h i hi := P.map_h i (Line.wh a hi)
  map_v i hi := P.map_v i (Line.wh a hi)

@[instance_reducible]
def flip (P : BiLine A B) : BiLine B A where
  toLine := P.toLine.swap
  h := P.v
  v := P.h
  interchange f _ _ _ _ h1 h2 h3 h4 := (P.interchange f h3 h4 h1 h2).symm
  smul_h := P.smul_v
  smul_v := P.smul_h
  map_h := P.map_v
  map_v := P.map_h

/-- Identification of P with pullback of Q along (a,b). -/
structure Morphism (P : BiLine A B) (Q : BiLine C D) (a : A ⟶ C) (b : B ⟶ D) where
  app {S : Type} [CommRing S] (f : R →+* S) : P.E f → Q.E f
  fst_app {S : Type} [CommRing S] (f : R →+* S) (x) : Q.fst (app f x) = a.app f (P.fst x)
  snd_app {S : Type} [CommRing S] (f : R →+* S) (x) : Q.snd (app f x) = b.app f (P.snd x)
  app_smul {S : Type} [CommRing S] (f : R →+* S) (r : Sˣ) (x) :
    app f (r • x) = r • app f x
  app_h {S : Type} [CommRing S] (f : R →+* S) {x y} :
    P.snd x = P.snd y → app f ((P.h f).add x y) = (Q.h f).add (app f x) (app f y)
  app_v {S : Type} [CommRing S] (f : R →+* S) {x y} :
    P.fst x = P.fst y → app f ((P.v f).add x y) = (Q.v f).add (app f x) (app f y)
  naturality {S T : Type} [CommRing S] [CommRing T] {f : R →+* S} {g : R →+* T}
      (i : S →+* T) (hi : i.comp f = g) (x) :
    app g (P.map i hi x) = Q.map i hi (app f x)

/-- The biextensions P(x, b y) and Q(a x, y) are isomorphic. -/
def IsAdjoint (P : BiLine A B) (Q : BiLine C D) (a : A ⟶ C) (b : D ⟶ B) : Prop :=
  ∃ M : BiLine A D, Nonempty (M.Morphism P (𝟙 _) b) ∧ Nonempty (M.Morphism Q a (𝟙 _))

/-- P(x, u y) ≃ P(y, u x). -/
def Symmetric (P : BiLine A B) (u : A ⟶ B) : Prop :=
  P.IsAdjoint P.flip u u

section
variable {X Y : Points K}

/-- Universal mapping property of the dual abelian variety.
Biextensions with first slot X are classified by maps of the second
abelian variety into Y; we also allow pulling back along X → C in
the first slot, and require this after every field extension. -/
def Universal (P : BiLine X Y) : Prop :=
  ∀ {L : Type} [Field L] (i : K →+* L)
    {C D : Points L}, C.IsAV → D.IsAV →
    ∀ (Q : BiLine C D) (a : X.bc i ⟶ C),
      ∃! b : D ⟶ Y.bc i, (P.bc i).IsAdjoint Q a b

def IsDuality (P : BiLine X Y) : Prop :=
  P.Universal ∧ P.flip.Universal

end

/-- A line bundle isomorphism

  L(x+y) / (L(x) ⊗ L(y)) ≃ P(x, u y),

presented on frames. `app s t h` gives the image of h / (s ⊗ t).
Only values at composable triples (s over x, t over y, h over
x+y) have meaning. -/
structure Cross (P : BiLine A B) (u : A ⟶ B) (L : Line A) where
  app {S : Type} [CommRing S] {f : R →+* S} : L.E f → L.E f → L.E f → P.E f
  pt_app {S : Type} [CommRing S] {f : R →+* S} {s t h : L.E f} :
    L.pt h = L.pt s + L.pt t →
    P.pt (app s t h) = (L.pt s, u.app f (L.pt t))
  weight {S : Type} [CommRing S] {f : R →+* S} {s t h : L.E f} (a b c : Sˣ) :
    L.pt h = L.pt s + L.pt t →
    app (a • s) (b • t) (c • h) = (c / (a * b)) • app s t h
  naturality {S T : Type} [CommRing S] [CommRing T] {f : R →+* S} {g : R →+* T}
      (i : S →+* T) (hi : i.comp f = g) {s t h : L.E f} :
    L.pt h = L.pt s + L.pt t →
    app (L.map i hi s) (L.map i hi t) (L.map i hi h) = P.map i hi (app s t h)

/-- The map induced by L via translation (argument x ↦ x+y). -/
def Induced (P : BiLine A B) (u : A ⟶ B) (L : Line A) : Prop :=
  Nonempty (P.Cross u L)

/-- Polarization (for P presenting the dual): after base change to
an algebraic closure, induced by an ample line bundle. -/
def IsPolarization {X Y : Points K} (P : BiLine X Y) (u : X ⟶ Y) : Prop :=
  let i := algebraMap K (AlgebraicClosure K)
  ∃ L : Line (X.bc i), L.Ample ∧ (P.bc i).Induced (u.bc i) L

end BiLine
end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian

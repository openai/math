module

public import Mathlib
public import OAI.AlgebraicGeometry.ZilberPink.Theorems
import OAI.AlgebraicGeometry.ZilberPink.AG.StalkCriterion
import OAI.AlgebraicGeometry.ZilberPink.Pink.ComplexCharts
import OAI.AlgebraicGeometry.ZilberPink.Pink.AlgebraPoints
import OAI.NumberTheory.Transcendence.Geo.An.StalkSmooth

/-!
# Effective Zilber–Pink in coordinates

The comparison below works in both directions. It identifies the finite adelic
groups by their rational equations, describes the analytic quotient by plots
and local holomorphic inverses, and reads projective coordinates on standard
opens. The final theorems apply the original bounds and listing algorithm.
-/

@[expose] public noncomputable section

attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance 100] InnerProductSpace.toNormedSpace
attribute [local instance 1500] Field.instIsLocalRing

namespace OAI.AlgebraicGeometry.ZilberPink.Effective

open CategoryTheory CategoryTheory.Limits _root_.AlgebraicGeometry Filter Topology
open OAI.NumberTheory.Transcendence Analytic Groups Modularity Matrix
open Pink (QGrp Hodge SDel iDel cc)

/-! ## Algebraic varieties and special closures -/

/-- The complex points of a reduced separated scheme of finite type. -/
class Variety (X : Type) where
  model : SchFT ℂ
  reduced : IsReduced model.X
  [topology : TopologicalSpace X]
  points : X ≃ₜ model.ratPt

attribute [implicit_reducible] Variety.topology
attribute [instance] Variety.topology

section
variable {X Y : Type} [a : Variety X] [b : Variety Y]

def Induces (f : X → Y) (g : SFT.Hom a.model b.model) : Prop :=
  ∀ x, g.hom.pt (a.points x).val = (b.points (f x)).val

def Morphism (f : X → Y) : Prop :=
  ∃ g, Induces f g

def Immersion (f : X → Y) : Prop :=
  ∃ g, Induces f g ∧ IsImmersion g.hom

def support (x : X) : a.model.X := (a.points x).val.support

@[implicit_reducible] def zariskiTopology (X : Type) [Variety X] : TopologicalSpace X :=
  .induced support inferInstance

/-- Zariski closed. -/
def ZC (s : Set X) : Prop := @IsClosed X (zariskiTopology X) s

/-- Zariski open. -/
def ZO (s : Set X) : Prop := @IsOpen X (zariskiTopology X) s

/-- Irreducible. -/
def ZI (s : Set X) : Prop := @IsIrreducible X (zariskiTopology X) s

/-- Zariski locally closed. -/
def ZLC (s : Set X) : Prop := @IsLocallyClosed X (zariskiTopology X) s

/-- Closure. -/
def zcl (s : Set X) : Set X := @closure X (zariskiTopology X) s

/-- Closure inside the scheme. -/
def schClosure (s : Set X) : Set a.model.X := closure (support '' s)

/-- Dimension of the closure, taken to be zero for the empty set. -/
def dimZ (s : Set X) : ℕ :=
  ((topologicalKrullDim (schClosure s)).unbotD 0).toNat

/-- Descent of the model to the algebraic numbers. -/
class Form (X : Type) [v : Variety X] where
  model : SchFT qbar
  baseChange : SFT.Cart (Sp.map (algebraMap qbar ℂ)) v.model model

variable [u : Form X] [v : Form Y]

def algebraicPoint (x : X) : u.model.X.pt ℂ :=
  u.baseChange.hom.pt (a.points x).val

def AlgebraicMap (f : X → Y) : Prop :=
  ∃ g : SFT.Hom u.model v.model, ∀ x, g.hom.pt (algebraicPoint x) = algebraicPoint (f x)

end

section
variable {S : Type} [Variety S]

variable (special : Set S → Prop)

/-- Special closure of `Z` (meeting its specification on irreducible inputs). -/
def specialClosure (Z : Set S) : Set S :=
  ⋂ W, ⋂ (_ : special W) (_ : zcl Z ⊆ W), W

/-- Special subvarieties are closed and irreducible. Each irreducible set
has a least special subvariety containing it. -/
structure SpecialSpec : Prop where
  irr : ∀ W, special W → ZI W
  closed : ∀ W, special W → ZC W
  least : ∀ Z, ZI Z →
    IsLeast {W | special W ∧ zcl Z ⊆ W} (specialClosure special Z)

def amplitude (Z : Set S) : ℕ :=
  dimZ (specialClosure special Z)

def defect (Z : Set S) : ℕ :=
  amplitude special Z - dimZ Z

/-- A relatively closed irreducible subset of Y is optimal if every strictly
larger such subset has greater defect. The comparison uses integer differences. -/
structure Optimal (Y Z : Set S) : Prop where
  irr : ZI Z
  closed : zcl Z ∩ Y = Z
  lt (W : Set S) : ZI W → zcl W ∩ Y = W → Z ⊂ W →
    (amplitude special Z : ℤ) - dimZ Z < (amplitude special W : ℤ) - dimZ W

end

/-! ## Mixed Shimura data -/

/-- Characters generate the coordinate ring of a torus. -/
def Torus {n : Type} [Fintype n] [DecidableEq n] (T : Subgroup (GL n ℂ)) : Prop :=
  ZClosed (T : Set (GL n ℂ)) ∧ ZConnected (T : Set (GL n ℂ)) ∧
    Algebra.adjoin ℂ ((fun χ : T →* ℂˣ => fun t => (χ t : ℂ)) '' {χ | Regular χ}) = coords T

namespace GroupsOverQ
variable (G : QGrp)

/-- ℚ-split torus (all characters are rational). -/
def SplitTorus : Prop :=
  Torus G.sub ∧
  ∀ χ : G →* ℂˣ, Regular χ → ∀ σ g, χ (G.gal σ g) = twist σ (χ g)

/-- Torus, almost direct product of split and compact. -/
def MixedTorus : Prop :=
  Torus G.sub ∧
  ∃ (S C : QGrp) (a : S.Hom G) (b : C.Hom G),
    SplitTorus S ∧ Torus C.sub ∧ C.CompactType ∧
    Function.Injective a ∧ Function.Injective b ∧
    (∀ g, ∃ s t, a s * b t = g) ∧ (Set.range a ∩ Set.range b).Finite

/-- The action of the center of the reductive quotient on N/K factors
through a mixed torus. Here q is the reductive quotient, j is the inclusion
of its center, ι identifies H with N and p presents the quotient N/K. -/
def Through (N K : Subgroup (GL G.n ℂ)) : Prop :=
  ∀ (R Z H B : QGrp)
    (q : G.Hom R) (j : Z.Hom R) (ι : H.Hom G) (p : H.Hom B),
    q.QuotientBy G.W →
    Function.Injective j → (∀ r, r ∈ Set.range j ↔ r ∈ Subgroup.center R.sub) →
    Function.Injective ι → (∀ g : G, g ∈ Set.range ι ↔ g.val ∈ N) →
    Function.Surjective p → (∀ h, p h = 1 ↔ (ι h).val ∈ K) →
    ∃ (T : QGrp) (α : Z.Hom T) (a : T.Acts B), MixedTorus T ∧
      ∀ z g, q g = j z → ∀ h h', g * ι h * g⁻¹ = ι h' →
        a.act (α z) (p h) = p h'

end GroupsOverQ

/-- The Lie algebra as matrices obtained by differentiating the entries at the identity. -/
def tangentSpace {n : Type} [Fintype n] [DecidableEq n] (G : Subgroup (GL n ℂ)) :
    Submodule ℂ (Matrix n n ℂ) :=
  Submodule.span ℂ (Set.range (fun D : ZTangent (1 : G) =>
    Matrix.of fun i j => D.eval fun g => g.val.val i j))

section
variable {G : QGrp} (h : Hodge G)

def adjEig (p q : ℤ) : Submodule ℂ G.Mat :=
  Submodule.span ℂ {A | A ∈ tangentSpace G.sub ∧ ∀ s,
    (h s).val.val * A * ((h s).val⁻¹).val = Pink.char p q s • A}

def adjW (n : ℤ) : Submodule ℂ G.Mat :=
  ⨆ p, ⨆ q, ⨆ (_ : p + q ≤ n), adjEig h p q

def adjF (j : ℤ) : Submodule ℂ G.Mat :=
  ⨆ p, ⨆ (_ : j ≤ p), ⨆ q, adjEig h p q

def Types : Prop :=
  ∀ p q, adjEig h p q ≠ ⊥ → -1 ≤ p ∧ -1 ≤ q ∧ p + q ≤ 0

def Weights (U : Subgroup (GL G.n ℂ)) : Prop :=
  ∀ n, adjW h n =
    if n < -2 then ⊥
    else if n = -2 then tangentSpace U
    else if n = -1 then tangentSpace G.W
    else tangentSpace G.sub

/-- The weight filtration is rational and the induced Hodge filtration
is opposed to its conjugate on each weight grade. -/
def MHS : Prop :=
  (∀ n, DefinedOver ℚ (adjW h n : Set G.Mat)) ∧
  ∀ n p : ℤ,
    let A := adjW h (n-1) ⊔ (adjW h n ⊓ adjF h p)
    let B := adjW h (n-1) ⊔ (adjW h n ⊓
      Submodule.span ℂ (twist cc '' (adjF h (n+1-p) : Set G.Mat)))
    A ⊔ B = adjW h n ∧ A ⊓ B = adjW h (n-1)

structure Good (h : Hodge G) (U : Subgroup (GL G.n ℂ)) : Prop where
  real_mod (s : SDel) :
    ((G.gal cc (h s))⁻¹ * h (twist cc s.swap)).val ∈ U
  central (g : G) (z : ℂˣ) :
    (h (z,z) * g * (h (z,z))⁻¹ * g⁻¹).val ∈ G.W
  mhs : MHS h
  types : Types h
  weights : Weights h U
  pure_adj (R A : QGrp) (q : G.Hom R) (a : R.Hom A) :
    q.QuotientBy G.W → a.Adjoint →
      A.Cartan (a (q (h iDel))) ∧ A.NoCompactFactor

end

/-- Pink mixed Shimura datum. -/
structure Datum where
  P : QGrp
  conn : P.Conn
  U : Subgroup (GL P.n ℂ)
  closedU : ZClosed (U : Set (GL P.n ℂ))
  ratU : DefinedOver ℚ (U : Set (GL P.n ℂ))
  normalU : P.sub ≤ Subgroup.normalizer (U : Set (GL P.n ℂ))
  leU : U ≤ P.W
  X : Type
  [act : MulAction (P.plus U) X]
  transitive (x y : X) : ∃ g : P.plus U, g • x = y
  h : X → Hodge P
  equivariant (g : P.plus U) (x : X) (s : SDel) :
    h (g • x) s = g.val * h x s * g.val⁻¹
  finite (y) : (h ⁻¹' {y}).Finite
  good : ∃ x, Good (h x) U
  throughU : GroupsOverQ.Through P U ⊥
  throughV : GroupsOverQ.Through P P.W U
  [top : TopologicalSpace X]
  quotient (x : X) : Topology.IsQuotientMap (fun g : P.plus U => g • x)

attribute [instance] Datum.act Datum.top

namespace Datum

abbrev plus (D : Datum) := D.P.plus D.U

/-- Pink morphism. -/
structure Hom (D E : Datum) where
  φ : D.P.Hom E.P
  plus_mem (g : D.plus) : φ g.val ∈ E.plus
  map : D.X → E.X
  equivariant (g : D.plus) (x : D.X) :
    map (g • x) = (⟨_, plus_mem g⟩ : E.plus) • map x
  compat (x) (s) : E.h (map x) s = φ (D.h x s)

def Hom.Emb {D E : Datum} (f : D.Hom E) : Prop :=
  Function.Injective f.φ ∧ Function.Injective f.map

end Datum

/-! ## Finite adeles

Specify the adelic group by its rational equations. The same polynomials
give a morphism's matrix entries on complex and finite adelic points.
-/

structure AdelicPoints where
  rational : ℚ →+* Af
  group (G : QGrp) : Subgroup (GL G.n Af)
  equations (G : QGrp) (x : GL G.n Af) :
    x ∈ group G ↔ ∀ p : MvPolynomial (Bool × G.n × G.n) ℚ,
      (∀ g : G, MvPolynomial.aeval (glEntries g.val) p = 0) →
        p.eval₂ rational (glEntries x) = 0
  diag (G : QGrp) : G.pts ℚ → group G
  diagonal (G : QGrp) (g : G.pts ℚ) (x : GL G.n ℚ) :
    GeneralLinearGroup.map (algebraMap ℚ ℂ) x = g.val.val →
      (diag G g).val = GeneralLinearGroup.map rational x
  map {G H : QGrp} : G.Hom H → group G → group H
  coordinates {G H : QGrp} (f : G.Hom H) (i : Bool × H.n × H.n) :
    ∃ p : MvPolynomial (Bool × G.n × G.n) ℚ,
      (∀ g : G, glEntries (f g).val i = MvPolynomial.aeval (glEntries g.val) p) ∧
      ∀ x : group G, glEntries (map f x).val i = p.eval₂ rational (glEntries x.val)

/-- Compact open subgroups of the finite adelic group. -/
def Level (A : AdelicPoints) (D : Datum) : Type :=
  {K : Subgroup (A.group D.P) // IsCompact (K : Set (A.group D.P)) ∧ IsOpen (K : Set (A.group D.P))}

/-! ## The analytic quotient -/

/-- The two kinds of plots used to test holomorphic maps. -/
abbrev TestPlots (X : Type) := Reg → {n : ℕ} → (Cn n → X) → Cn n → Prop

/-- Plots on the complex points of a variety, tested on regular functions. -/
def varietyPlots {S : Type} [v : Variety S] : TestPlots S :=
  fun k {_} p z =>
    let u := fun w => (v.points (p w)).val
    ∀ᶠ w in 𝓝 z, ContinuousAt (fun t => (u t).support) w ∧
      ∀ f : v.model.X.Raw, v.model.X.RegAt (u w).support f →
        ModelRegAt k (fun t => (u t).eval f) w

/-- Plots in the domain are locally represented by matrices moving a Hodge flag. -/
def domainPlots (D : Datum) : TestPlots D.X :=
  fun k {n} p z =>
    ContinuousAt p z ∧ ∃ g : Cn n → GL D.P.n ℂ, g z = 1 ∧
      (∀ i j, ModelRegAt k (fun t => (g t).val i j) z) ∧
      ∀ᶠ t in 𝓝 z, ∀ j v, v ∈ (D.h (p z)).F j ↔ (g t).val *ᵥ v ∈ (D.h (p t)).F j

def HolomorphicAt {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (p : TestPlots X) (q : TestPlots Y) (f : X → Y) (x : X) : Prop :=
  ∀ᶠ y in 𝓝 x, ContinuousAt f y ∧ ∀ k n (u : Cn n → X) t,
    u t = y → p k u t → q k (f ∘ u) t

/-- A normal quasi-projective algebraic model of the double quotient.
Where the projection is a local homeomorphism its image is smooth and
it has a local holomorphic inverse. -/
structure Space (A : AdelicPoints) (D : Datum) (K : Level A D) where
  carrier : Type
  [varInst : Variety carrier]
  normal : ∀ x, IsDomain (varInst.model.X.Os x) ∧ IsIntegrallyClosed (varInst.model.X.Os x)
  embedding : ∃ (ι : Type) (_ : Finite ι) (g : varInst.model.X ⟶ PSpace ι),
    IsImmersion (prod.lift varInst.model.π g)
  proj : A.group D.P → D.X → carrier
  quotient : IsQuotientMap (Function.uncurry proj)
  proj_eq (x y : D.X) (a b : A.group D.P) :
    proj a x = proj b y ↔
      ∃ (g : D.P.pts ℚ) (h : g.val ∈ D.plus),
        (⟨g.val, h⟩ : D.plus) • x = y ∧ b⁻¹ * A.diag D.P g * a ∈ K.val
  hol (a x) : HolomorphicAt (domainPlots D) varietyPlots (proj a) x
  local_iso (a x) : IsLocalHomeomorphOn (proj a) ({x} : Set D.X) →
    varInst.model.π.SmoothAt (support (proj a x)) ∧
    ∃ g, HolomorphicAt varietyPlots (domainPlots D) g (proj a x) ∧
      g ∘ proj a =ᶠ[𝓝 x] id ∧ proj a ∘ g =ᶠ[𝓝 (proj a x)] id

attribute [instance] Space.varInst
instance {A : AdelicPoints} {D : Datum} {K : Level A D} : CoeSort (Space A D K) Type :=
  ⟨Space.carrier⟩

/-- Compatibility of the algebraic models under Hecke translations and maps of data. -/
structure System (A : AdelicPoints) where
  S (D : Datum) (K : Level A D) : Space A D K
  hecke (D : Datum) (K L : Level A D) (r : A.group D.P)
    (h : ∀ k ∈ K.val, r⁻¹ * k * r ∈ L.val) :
    S D K → S D L
  morph_hecke (D : Datum) (K L : Level A D) (r : A.group D.P)
    (h : ∀ k ∈ K.val, r⁻¹ * k * r ∈ L.val) :
    Morphism (hecke D K L r h)
  hecke_proj (D : Datum) (K L : Level A D) (r : A.group D.P)
    (h : ∀ k ∈ K.val, r⁻¹ * k * r ∈ L.val) (a x) :
    hecke D K L r h ((S D K).proj a x) = (S D L).proj (a*r) x
  map {D E : Datum} (f : D.Hom E) (K : Level A D) (L : Level A E)
    (h : ∀ k ∈ K.val, A.map f.φ k ∈ L.val) :
    S D K → S E L
  morph_map {D E : Datum} (f : D.Hom E) (K : Level A D) (L : Level A E)
    (h : ∀ k ∈ K.val, A.map f.φ k ∈ L.val) : Morphism (map f K L h)
  map_proj {D E : Datum} (f : D.Hom E) (K : Level A D) (L : Level A E)
    (h : ∀ k ∈ K.val, A.map f.φ k ∈ L.val) (a x) :
    map f K L h ((S D K).proj a x) = (S E L).proj (A.map f.φ a) (f.map x)

/-- A map from a Shimura subdatum followed by a Hecke translation. -/
structure FromSub {A : AdelicPoints} (E : Datum) (L : Level A E) where
  D : Datum
  K : Level A D
  K' : Level A E
  f : D.Hom E
  emb : f.Emb
  r : A.group E.P
  hf : ∀ k ∈ K.val, A.map f.φ k ∈ K'.val
  hr : ∀ k ∈ K'.val, r⁻¹ * k * r ∈ L.val

variable {A : AdelicPoints}

def FromSub.map {E : Datum} {L : Level A E} (e : FromSub E L) (s : System A) :
    s.S e.D e.K → s.S E L :=
  s.hecke E e.K' L e.r e.hr ∘ s.map e.f e.K e.K' e.hf

/-- Special subvariety. -/
def System.Special (s : System A) (E : Datum) (L : Level A E) (Z : Set (s.S E L)) : Prop :=
  ∃ (e : FromSub E L) (z : s.S e.D e.K), Z = e.map s '' connectedComponent z

/-- Pink's canonical model condition over the algebraic numbers
(Definition 11.5). The torus clause allows a choice of model on the source. -/
structure Canonical (s : System A) (E : Datum) where
  form (L : Level A E) : Form (s.S E L)
  hecke (K L : Level A E) (r : A.group E.P) (h : ∀ k ∈ K.val, r⁻¹ * k * r ∈ L.val) :
    letI := form K
    letI := form L
    AlgebraicMap (s.hecke E K L r h)
  torus (D : Datum) (f : D.Hom E) (K : Level A D) (L : Level A E)
      (h : ∀ k ∈ K.val, A.map f.φ k ∈ L.val) :
    Torus D.P.sub → f.Emb →
      ∃ _form : Form (s.S D K),
        letI := form L
        AlgebraicMap (s.map f K L h)

/-- A union of connected components, with its special subvarieties. -/
def Mixed (S : Type) [Variety S] (special : Set S → Prop) : Prop :=
  ∃ (A : AdelicPoints) (s : System A) (D : Datum) (K : Level A D) (ι : S → s.S D K),
    Immersion ι ∧ ZC (Set.range ι) ∧ ZO (Set.range ι) ∧
    ∀ Z, special Z ↔ s.Special D K (ι '' Z)

/-- The corresponding requirement over the algebraic numbers. -/
def CanonicalModel (S : Type) [Variety S] [Form S] (special : Set S → Prop) : Prop :=
  ∃ (A : AdelicPoints) (s : System A) (D : Datum) (C : Canonical s D)
      (K : Level A D) (ι : S → s.S D K),
    letI := C.form K
    Immersion ι ∧ AlgebraicMap ι ∧ ZC (Set.range ι) ∧ ZO (Set.range ι) ∧
    ∀ Z, special Z ↔ s.Special D K (ι '' Z)

/-! ## Projective immersions, degrees and equations -/

section
variable {n : ℕ} {S : Type} [v : Variety S]

/-- A projective immersion over ℂ induces the indicated map of points. -/
def ProjectiveImmersion (j : S → CP (Fin n)) : Prop :=
  ∃ g : v.model.X ⟶ Sp ℂ ⨯ PSpace (Fin n), g ≫ prod.fst = v.model.π ∧ IsImmersion g ∧
    ∀ x, (g ≫ prod.snd).pt (v.points x).val = j x

def OverAlgebraicNumbers [u : Form S] (j : S → CP (Fin n)) : Prop :=
  ∃ g : u.model.X ⟶ Sp qbar ⨯ PSpace (Fin n), g ≫ prod.fst = u.model.π ∧
    ∀ x, (g ≫ prod.snd).pt (algebraicPoint x) = j x

attribute [local instance] MvPolynomial.gradedAlgebra
open MvPolynomial

local notation "𝒜" => homogeneousSubmodule (Fin n) ℤ

/-- The i-th standard open and its section Xⱼ/Xᵢ. -/
def ratioSection (i j : Fin n) : Σ U : (PSpace (Fin n)).Opens, Γ(PSpace (Fin n), U) :=
  ⟨Proj.basicOpen 𝒜 (X i), Proj.awayToSection 𝒜 (X i) (HomogeneousLocalization.mk
    ⟨1, ⟨X j, isHomogeneous_X _ _⟩, ⟨X i, isHomogeneous_X _ _⟩, Submonoid.mem_powers _⟩)⟩

def Represents (x : CP (Fin n)) (v : Fin n → ℂ) : Prop :=
  ∃ i, IsUnit (v i) ∧ ∀ j,
    let r := ratioSection i j
    ∃ h : ⊤ ≤ x.hom ⁻¹ᵁ r.1, v i * Sp.global.symm (x.hom.appLE _ _ h r.2) = v j

@[implicit_reducible] def projectiveTopology (n : ℕ) : TopologicalSpace (CP (Fin n)) :=
  .induced (fun x => (⟨prod.lift (Sp.pt (RingHom.id ℂ)).hom x.hom⟩ :
    (Sp ℂ ⨯ PSpace (Fin n)).pt ℂ).support) inferInstance

/-- Rank of restriction of degree-d forms to the affine cone over the closure. -/
def hilbert (s : Set (CP (Fin n))) (d : ℕ) : ℕ :=
  let cone := {v | ∃ x ∈ @closure _ (projectiveTopology n) s, Represents x v}
  let ev : MvPolynomial (Fin n) ℂ →ₗ[ℂ] (cone → ℂ) :=
    LinearMap.pi (fun v => (MvPolynomial.aeval v.val).toLinearMap)
  Module.finrank ℂ ((MvPolynomial.homogeneousSubmodule (Fin n) ℂ d).map ev)

def degree (s : Set (CP (Fin n))) : ℕ :=
  let p := Classical.epsilon fun p : Polynomial ℚ => ∀ᶠ d : ℕ in atTop, p.eval (d : ℚ) = hilbert s d
  ⌊p.leadingCoeff * p.natDegree.factorial⌋₊

/-- Read a Boolean combination of polynomial equations on normalized coordinates. -/
def decode (n : ℕ) (φ : FormulaCode) : Set (CP (Fin n)) :=
  {p | ∃ x ∈ φ.affine n, FormulaCode.Normalized x ∧ Represents p x}

def decodeList (n : ℕ) (l : ListCode) :
    List (Set (CP (Fin n)) × ℕ × Set (CP (Fin n))) :=
  l.map (fun (y, d, z) => (decode n y, d, decode n z))

end

/-! ## Comparison with the original Shimura data -/

attribute [local instance 100] LieRing.ofAssociativeRing

private theorem torus_iff {n : Type} [Fintype n] [DecidableEq n] (T : Subgroup (GL n ℂ)) :
    Torus T ↔ IsTorus T := by
  constructor
  · rintro ⟨hc, hcon, hd⟩
    exact ⟨hc, hcon, hd⟩
  · intro h
    exact ⟨h.closed, h.connected, h.diagonalizable⟩

private theorem through_iff (G : QGrp) (N K : Subgroup (GL G.n ℂ)) :
    GroupsOverQ.Through G N K ↔ G.Through N K := by
  simp only [GroupsOverQ.Through, GroupsOverQ.MixedTorus, GroupsOverQ.SplitTorus,
    torus_iff, QGrp.Through, QGrp.MixedTorus, QGrp.SplitTorus]

private theorem tangentSpace_eq {n : Type} [Fintype n] [DecidableEq n]
    (G : Subgroup (GL n ℂ)) : tangentSpace G = (lieOf G).toSubmodule := by
  have h : (fun D : ZTangent (1 : G) => Matrix.of fun i j => D.eval fun g => g.val.val i j) =
      (tangentMat (1 : G) : ZTangent (1 : G) → Matrix n n ℂ) :=
    funext fun D => Matrix.ext fun i j => (tangentMat_apply D i j).symm
  rw [tangentSpace, h]
  exact Submodule.span_eq (tangentMat (1 : G)).range

private theorem good_iff {G : QGrp} (h : Hodge G) (U : Subgroup (GL G.n ℂ)) :
    Good h U ↔ h.Good U := by
  have eig (p q) : adjEig h p q = h.adjEig p q := by
    rw [adjEig, tangentSpace_eq]
    rfl
  have mh : MHS h ↔ h.MHS := by
    simp only [MHS, adjW, adjF, eig, Hodge.MHS, Hodge.adjW, Hodge.adjF]
  have ht : Types h ↔ h.Types := by simp only [Types, eig, Hodge.Types]
  have hw : Weights h U ↔ h.Weights U := by
    simp only [Weights, adjW, eig, tangentSpace_eq, Hodge.Weights, Hodge.adjW]
  constructor
  · intro a
    exact ⟨a.real_mod, a.central, mh.mp a.mhs, ht.mp a.types, hw.mp a.weights, a.pure_adj⟩
  · intro a
    exact ⟨a.real_mod, a.central, mh.mpr a.mhs, ht.mpr a.types, hw.mpr a.weights, a.pure_adj⟩

private abbrev Datum.original (D : Datum) : Pink.Datum :=
  ⟨D.P, D.conn, D.U, D.closedU, D.ratU, D.normalU, D.leU, D.X, D.transitive, D.h,
    D.equivariant, D.finite, D.good.imp fun _ => (good_iff _ _).mp,
    (through_iff _ _ _).mp D.throughU, (through_iff _ _ _).mp D.throughV, D.quotient⟩

private abbrev datum (D : Pink.Datum) : Datum :=
  ⟨D.P, D.conn, D.U, D.closedU, D.ratU, D.normalU, D.leU, D.X, D.transitive, D.h,
    D.equivariant, D.finite, D.good.imp fun _ => (good_iff _ _).mpr,
    (through_iff _ _ _).mpr D.throughU, (through_iff _ _ _).mpr D.throughV, D.quotient⟩

private abbrev morphism {D E : Pink.Datum} (f : D.Hom E) : (datum D).Hom (datum E) :=
  ⟨f.φ, f.plus_mem, f.map, f.equivariant, f.compat⟩

/-! ## Finite adelic points and maps are determined by their coordinate laws -/

private abbrev adeles : AdelicPoints where
  rational := algebraMap ℚ Af
  group G := G.rational.afGroup
  equations G x := by
    change (∀ p ∈ GLRelations ℚ (G.sub : Set (GL G.n ℂ)),
      MvPolynomial.aeval (glEntries x) p = 0) ↔ _
    simp only [mem_GLRelations, Subtype.forall, MvPolynomial.aeval_def]
    rfl
  diag G := G.diag
  diagonal G g x hx := by
    have he : coordsLift G.sub ℚ g = x := by
      have eq := (map_coordsLift g).trans hx.symm
      exact Units.ext (Matrix.ext fun i j => (algebraMap ℚ ℂ).injective
        (congrArg (fun y : GL G.n ℂ => y.val i j) eq))
    rw [← he]
    rfl
  map f := f.af
  coordinates {G H} f i := by
    obtain ⟨p, hp⟩ := modelCoords.surjective_subst ℚ _ (G.rational.modelCoordsEquiv.symm
      (glEntries (f.reg.rcoordGL f.rat) i))
    have h {R : Type} [CommRing R] [Algebra ℚ R] (x : G.ptsOn R) :
        glEntries (f.reg.evalModel f.rat G.rational x) i =
          MvPolynomial.aeval (glEntries x.val) p := by
      simp only [Regular.evalModel, glEntries_map, Function.comp_apply]
      change modelPoints.eval x (G.rational.modelCoordsEquiv.symm
        (glEntries (f.reg.rcoordGL f.rat) i)) = _
      rw [← hp]
      exact modelPoints.eval_subst (s := (G.sub : Set (GL G.n ℂ))) x p
    refine ⟨p, ?_, fun x => h x⟩
    intro g
    have he := h (R := ℂ) (modelPoints.of ℚ g)
    rw [Regular.evalModel_of] at he
    exact he

private theorem AdelicPoints.unique (a b : AdelicPoints) : a = b := by
  obtain ⟨r, G, e, d, hd, m, hm⟩ := a
  obtain ⟨r', G', e', d', hd', m', hm'⟩ := b
  have hr : r = r' := Subsingleton.elim _ _
  subst r'
  have hg : G = G' := funext fun P => Subgroup.ext fun x => (e P x).trans (e' P x).symm
  subst G'
  have dd : d = d' := by
    funext P g
    obtain ⟨x, hx⟩ := g.property
    exact Subtype.ext ((hd P g x hx).trans (hd' P g x hx).symm)
  subst d'
  have mm : @m = @m' := by
    funext P Q f x
    apply Subtype.ext
    apply Units.ext
    refine Matrix.ext fun i j => ?_
    let k := (false, i, j)
    obtain ⟨p, hp, vp⟩ := hm f k
    obtain ⟨q, hq, vq⟩ := hm' f k
    have hz := (e P x.val).mp x.property (p - q) (fun g => by
      rw [_root_.map_sub, ← hp g, ← hq g, sub_self])
    rw [MvPolynomial.eval₂_sub] at hz
    exact (vp x).trans ((sub_eq_zero.mp hz).trans (vq x).symm)
  subst m'
  rfl

/-! ## Passing from plots to the analytic local rings -/

local instance Variety.original {S : Type} [v : Variety S] : AG.Var S where
  model := v.model
  model_reduced := v.reduced
  points := v.points.toEquiv
  topology := v.topology
  plots := Plots.induced v.points
  hol_points _ := regAt_induced v.points v.points.continuous
  hol_points_symm _ := by
    apply (regAt_induced_iff v.points v.points.isInducing).mpr
    exact regAt_id.congr (.of_forall fun _ => (v.points.apply_symm_apply _).symm)

local instance Form.original {S : Type} [Variety S] [u : Form S] : AG.QForm S :=
  ⟨u.model, u.baseChange⟩

open scoped AG

section
variable {X Y : Type} [v : Variety X] [w : Variety Y]

private theorem induces_iff (f : X → Y) (g : SFT.Hom v.model w.model) :
    Induces f g ↔ f = AG.onPts (X := X) (Y := Y) g := by
  constructor
  · intro h
    funext x
    exact (w.points.symm_apply_eq.mpr (Subtype.ext (h x))).symm
  · rintro rfl x
    exact congrArg Subtype.val (w.points.apply_symm_apply (SFT.Hom.pt g (v.points x))).symm

private theorem morphism_iff (f : X → Y) : Morphism f ↔ AG.Morph f := by
  simp only [Morphism, AG.Morph, induces_iff]
  rfl

private theorem immersion_iff (f : X → Y) : Immersion f ↔ AG.Imm f := by
  simp only [Immersion, AG.Imm, induces_iff]
  rfl

private theorem algebraicMap_iff [Form X] [Form Y] (f : X → Y) :
    AlgebraicMap f ↔ AG.QMorph f := by
  constructor
  · rintro ⟨g, h⟩
    exact ⟨g, fun x => Subtype.ext (h x)⟩
  · rintro ⟨g, h⟩
    exact ⟨g, fun x => congrArg Subtype.val (h x)⟩

private theorem varietyPlots_iff (k : Reg) {n : ℕ} (p : Cn n → X) (t : Cn n) :
    varietyPlots k p t ↔ PlotAt k p t := by
  rw [← regAt_cn, regAt_induced_iff v.points v.points.isInducing,
    regAt_subtype, regAt_cn]
  exact (interpretation.analyticPlots _ n _ t k).symm

end

private theorem holomorphic_iff {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [Plots X] [Plots Y] {p : TestPlots X} {q : TestPlots Y}
    (hp : ∀ k n (u : Cn n → X) t, p k u t ↔ PlotAt k u t)
    (hq : ∀ k n (u : Cn n → Y) t, q k u t ↔ PlotAt k u t) (f : X → Y) (x : X) :
    HolomorphicAt p q f x ↔ HolAt f x := by
  simp only [HolomorphicAt, hp, hq, RegAt, Reg.le_hol, forall_const]

private abbrev originalPlots (D : Pink.Datum) : Plots D.X := inferInstance

@[implicit_reducible] private def datumPlots (D : Datum) : Plots D.X :=
  originalPlots D.original

attribute [local instance] datumPlots

private theorem domainPlots_iff (D : Datum) (k : Reg) (n : ℕ) (p : Cn n → D.X) (z : Cn n) :
    domainPlots D k p z ↔ @PlotAt D.X D.top (datumPlots D) k n p z :=
  (interpretation.plots D.original k n p z).symm

private abbrev viewLevel {D : Pink.Datum} (K : D.Level) : Level adeles (datum D) := K

/-- On a Shimura domain, the local inverse criterion is equivalent to the original
isomorphism on analytic stalks. -/
private theorem stalk_iff {D : Pink.Datum} {S : Type} [AG.Var S] (f : D.X → S)
    (x : D.X) (hf : HolAt (AG.points S ∘ f) x) :
    Function.Bijective ((HolOs.pull _ hf).comp ((AG.model S).π.anHolOs _)) ↔
      AG.SmoothPt (f x) ∧ HolIsoAt f x := by
  constructor
  · have := D.manifold
    exact AG.smoothPt_of_bijective_stalk (f := f) (hasDim_cdim x) hf
  · rintro ⟨hs, hi⟩
    have hb := ((AG.holIsoAt_points (f x)).comp hi).bijective_pull
    exact hb.comp (Scheme.Hom.SmoothAt.bijective_anHolOs (x := AG.points S (f x)) hs)

private abbrev Space.original {D : Pink.Datum} {K : D.Level}
    (s : Space adeles (datum D) (viewLevel (D := D) K)) : Pink.Space D K where
  carrier := s.carrier
  varInst := inferInstanceAs (AG.Var s.carrier)
  normal := s.normal
  qp := ⟨s.embedding, inferInstance⟩
  proj := s.proj
  quotient := s.quotient
  proj_eq x y a b := by
    refine (s.proj_eq x y a b).trans ?_
    constructor
    · rintro ⟨g, _, hg⟩
      exact ⟨g, hg⟩
    · rintro ⟨g, hg⟩
      exact ⟨g, (D.rationalLift g).property, hg⟩
  hol a x := by
    have hh : HolAt (s.proj a : D.X → s.carrier) x :=
      (holomorphic_iff (domainPlots_iff (datum D))
        (fun k _ => varietyPlots_iff (X := s.carrier) k) _ _).mp (s.hol a x)
    exact (AG.Var.hol_points (X := s.carrier) _).comp hh
  stalk a x hx := by
    obtain ⟨hs, g, hg, h₁, h₂⟩ := s.local_iso a x hx
    have hh : HolAt (s.proj a : D.X → s.carrier) x :=
      (holomorphic_iff (domainPlots_iff (datum D))
        (fun k _ => varietyPlots_iff (X := s.carrier) k) _ _).mp (s.hol a x)
    have hi : HolIsoAt (s.proj a : D.X → s.carrier) x :=
      ⟨hh, g, (holomorphic_iff (fun k _ => varietyPlots_iff (X := s.carrier) k)
        (domainPlots_iff (datum D)) _ _).mp hg, h₁, h₂⟩
    exact (stalk_iff (D := D) (S := s.carrier) (s.proj a) x
      ((AG.Var.hol_points (X := s.carrier) _).comp hh)).mpr ⟨hs, hi⟩

private abbrev System.original (s : System adeles) : Pink.System where
  S D K := Space.original (D := D) (K := K) (s.S (datum D) (viewLevel (D := D) K))
  hecke D K L r h := s.hecke (datum D) K L r h
  morph_hecke D K L r h := (morphism_iff _).mp (s.morph_hecke (datum D) K L r h)
  hecke_proj D K L r h := s.hecke_proj (datum D) K L r h
  map f K L h := s.map (morphism f) K L h
  morph_map f K L h := (morphism_iff _).mp (s.morph_map (morphism f) K L h)
  map_proj f K L h := s.map_proj (morphism f) K L h

private def Canonical.original {s : System adeles} {D : Datum}
    (c : Canonical s D) : Pink.Canonical s.original D.original where
  form K := @Form.original _ _ (c.form K)
  hecke K L r h := by
    let _ := c.form K
    let _ := c.form L
    exact (algebraicMap_iff _).mp (c.hecke K L r h)
  torus E f K L h ht he := by
    obtain ⟨form, hf⟩ := c.torus (datum E) (morphism f) K L h
      ((torus_iff _).mpr ht) ⟨he.1, he.2⟩
    let _ := form
    let _ := c.form L
    exact ⟨@Form.original _ _ form, (algebraicMap_iff _).mp hf⟩

private theorem special_iff (s : System adeles) (D : Datum) (K : Level adeles D)
    (Z : Set (s.S D K)) :
    s.Special D K Z ↔ s.original.Special D.original K Z := by
  constructor
  · rintro ⟨e, z, hz⟩
    let f : e.D.original.Hom D.original :=
      ⟨e.f.φ, e.f.plus_mem, e.f.map, e.f.equivariant, e.f.compat⟩
    exact ⟨⟨e.D.original, e.K, e.K', f, ⟨e.emb.1, e.emb.2⟩, e.r, e.hf, e.hr⟩, z, hz⟩
  · rintro ⟨e, z, hz⟩
    exact ⟨⟨datum e.D, e.K, e.K', morphism e.f, ⟨e.emb.1, e.emb.2⟩, e.r, e.hf, e.hr⟩, z, hz⟩

/-! ## Recovering the shorter hypotheses from an original system -/

private abbrev variety (S : Type) [v : AG.Var S] : Variety S where
  model := v.model
  reduced := v.model_reduced
  topology := v.topology
  points := AG.pointsHomeo S

private abbrev form {S : Type} [AG.Var S] (q : AG.QForm S) : @Form S (variety S) :=
  @Form.mk S (variety S) q.qmodel q.qcart

private abbrev Datum.Hom.original {D E : Datum} (f : D.Hom E) : D.original.Hom E.original :=
  ⟨f.φ, f.plus_mem, f.map, f.equivariant, f.compat⟩

private abbrev originalLevel {D : Datum} (K : Level adeles D) : D.original.Level := K

private def space {D : Datum} {K : Level adeles D}
    (s : Pink.Space D.original (originalLevel (D := D) K)) : Space adeles D K := by
  let v := @variety s.carrier s.varInst
  letI : Plots s.carrier := Plots.induced v.points
  have hh (a x) : HolAt (s.proj a : D.X → s.carrier) x :=
    (regAt_induced_iff v.points v.points.isInducing).mpr (s.hol a x)
  refine { carrier := s.carrier
           varInst := v
           normal := s.normal
           embedding := s.qp.embedding
           proj := s.proj
           quotient := s.quotient
           proj_eq := ?_
           hol := ?_
           local_iso := ?_ }
  · intro x y a b
    refine (s.proj_eq x y a b).trans ?_
    constructor
    · rintro ⟨g, hg⟩
      exact ⟨g, (D.original.rationalLift g).property, hg⟩
    · rintro ⟨g, _, hg⟩
      exact ⟨g, hg⟩
  · intro a x
    exact (holomorphic_iff (domainPlots_iff D)
      (fun k _ => varietyPlots_iff (X := s.carrier) k) _ _).mpr (hh a x)
  · intro a x hx
    have hi := @stalk_iff D.original s.carrier (@Variety.original _ v) (s.proj a) x (s.hol a x)
    obtain ⟨hs, _, g, hg, h₁, h₂⟩ := hi.mp (s.stalk a x hx)
    exact ⟨hs, g, (holomorphic_iff (fun k _ => varietyPlots_iff (X := s.carrier) k)
      (domainPlots_iff D) _ _).mpr hg, h₁, h₂⟩

private def system (s : Pink.System) : System adeles where
  S D K := space (D := D) (K := K) (s.S D.original (originalLevel (D := D) K))
  hecke D K L r h := s.hecke D.original K L r h
  morph_hecke D K L r h := (morphism_iff _).mpr (s.morph_hecke D.original K L r h)
  hecke_proj D K L r h := s.hecke_proj D.original K L r h
  map f K L h := s.map f.original K L h
  morph_map f K L h := (morphism_iff _).mpr (s.morph_map f.original K L h)
  map_proj f K L h := s.map_proj f.original K L h

private def canonicalSystem {s : Pink.System} {D : Pink.Datum} (c : Pink.Canonical s D) :
    Canonical (system s) (datum D) where
  form K := @form _ (s.S D K).varInst (c.form K)
  hecke K L r h := by
    let _ : Form ((system s).S (datum D) K) := @form _ (s.S D K).varInst (c.form K)
    let _ : Form ((system s).S (datum D) L) := @form _ (s.S D L).varInst (c.form L)
    exact (algebraicMap_iff _).mpr (c.hecke K L r h)
  torus E f K L h ht he := by
    obtain ⟨q, hq⟩ := c.torus E.original f.original K L h
      ((torus_iff _).mp ht) ⟨he.1, he.2⟩
    let _ : Form ((system s).S E K) := @form _ (s.S E.original K).varInst q
    let _ : Form ((system s).S (datum D) L) := @form _ (s.S D L).varInst (c.form L)
    exact ⟨@form _ (s.S E.original K).varInst q, (algebraicMap_iff _).mpr hq⟩

private theorem mixed_iff {S : Type} [Variety S] {special : Set S → Prop} :
    Mixed S special ↔ ∃ cm, Pink.IsMixed S special cm := by
  constructor
  · intro h
    obtain ⟨A, s, D, K, ι, hi, hc, ho, hs⟩ := h
    obtain rfl := (A.unique adeles).symm
    exact ⟨_, s.original, D.original, K, ι, (immersion_iff _).mp hi, hc, ho,
      fun Z => (hs Z).trans (special_iff s D K _), rfl⟩
  · rintro ⟨cm, h⟩
    obtain ⟨s, D, K, ι, hi, hc, ho, hs, _⟩ := h
    refine ⟨adeles, system s, datum D, viewLevel (D := D) K, ι, (immersion_iff _).mpr hi, hc, ho, ?_⟩
    exact fun Z => (hs Z).trans (special_iff (system s) (datum D) K _).symm

private theorem canonical_iff {S : Type} [Variety S] [Form S] {special : Set S → Prop} :
    CanonicalModel S special ↔ Pink.IsCanonical S special := by
  constructor
  · intro h
    obtain ⟨A, s, D, C, K, ι, hi, hq, hc, ho, hs⟩ := h
    obtain rfl := (A.unique adeles).symm
    let _ := C.form K
    exact ⟨s.original, D.original, C.original, K, ι, (immersion_iff _).mp hi,
      (algebraicMap_iff _).mp hq, hc, ho, fun Z => (hs Z).trans (special_iff s D K _)⟩
  · intro h
    obtain ⟨s, D, c, K, ι, hi, hq, hc, ho, hs⟩ := h
    let _ := (canonicalSystem c).form (viewLevel (D := D) K)
    refine ⟨adeles, system s, datum D, canonicalSystem c, viewLevel (D := D) K, ι,
      (immersion_iff _).mpr hi, (algebraicMap_iff _).mpr hq, hc, ho, ?_⟩
    exact fun Z => (hs Z).trans (special_iff (system s) (datum D) K _).symm

/-! ## Relative projective space, coordinates and finite codes -/

open _root_.AlgebraicGeometry.PSpace

section
variable {n : ℕ} {S : Type} [v : Variety S]

private theorem relPt_qpoints (y : CP (Fin n)) : relPt (AG.qpoints _ y) = y := by
  change relPt ((relCart (Fin n) (Sp.map (algebraMap qbar ℂ))).ratEquiv
    (relPtLift (Sp.pt (RingHom.id ℂ)) y)) = y
  unfold relPt
  rw [SFT.Cart.ratEquiv_val, ← Scheme.pt.pt_comp]
  change ((prod.map _ (𝟙 _) ≫ prod.snd) : Sp ℂ ⨯ PSpace (Fin n) ⟶ _).pt _ = _
  rw [prod.map_snd, Category.comp_id]
  exact relPt_lift _ _

private theorem projectiveImmersion_iff {j : S → CP (Fin n)} :
    ProjectiveImmersion j ↔ AG.Imm j := by
  constructor
  · intro h
    obtain ⟨g, hg, hi, hj⟩ := h
    refine ⟨⟨g, hg⟩, ?_, hi⟩
    funext x
    exact (hj x).symm
  · intro h
    obtain ⟨g, rfl, hi⟩ := h
    exact ⟨g.hom, g.over, hi, fun _ => rfl⟩

private theorem overAlgebraic_iff [u : Form S] {j : S → CP (Fin n)} :
    OverAlgebraicNumbers j ↔ AG.QMorph j := by
  constructor
  · intro h
    obtain ⟨g, hg, hj⟩ := h
    refine ⟨⟨g, hg⟩, fun x => relPt_injective ?_⟩
    rw [relPt_qpoints]
    exact hj x
  · intro h
    obtain ⟨g, hg⟩ := h
    refine ⟨g.hom, g.over, fun x => ?_⟩
    exact (congrArg relPt (hg x)).trans (relPt_qpoints _)

private theorem ratio_eq (i j : Fin n) : ratioSection i j = ⟨chart i, ratio i j⟩ :=
  (eq_of_heq (Sigma.mk.inj (chart_ratio_eq_proj i j)).2).symm

private theorem represents_iff (x : CP (Fin n)) (v : Fin n → ℂ) : Represents x v ↔ Rep x v := by
  have eq : @ratioSection n = fun i j => ⟨chart i, ratio i j⟩ :=
    funext fun i => funext fun j => ratio_eq i j
  unfold Represents
  rw [eq]
  constructor
  · rintro ⟨i, hu, hv⟩
    have hi : InChart x i := (hv i).choose
    refine (InChart.rep_iff hi).mpr ⟨hu, fun j => ?_⟩
    rw [normVec, dite_eq_left hi]
    exact (hv j).choose_spec
  · intro h
    obtain ⟨i, hi⟩ := exists_inChart x
    obtain ⟨hu, hv⟩ := (InChart.rep_iff hi).mp h
    refine ⟨i, hu, fun j => ⟨hi, ?_⟩⟩
    have he := hv j
    rwa [normVec, dite_eq_left hi] at he

private theorem topology_eq (n : ℕ) : projectiveTopology n = AG.zar (CP (Fin n)) := by
  unfold projectiveTopology AG.zar
  congr 1
  funext x
  have h : (⟨prod.lift (Sp.pt (RingHom.id ℂ)).hom x.hom⟩ :
      (Sp ℂ ⨯ PSpace (Fin n)).pt ℂ) = (relPtLift (Sp.pt (RingHom.id ℂ)) x).val := by
    apply Scheme.pt.ext
    apply prod.hom_ext
    · rw [prod.lift_fst]
      exact (congrArg Scheme.pt.hom (relPtLift (Sp.pt (RingHom.id ℂ)) x).property).symm
    · rw [prod.lift_snd]
      exact (congrArg Scheme.pt.hom (relPt_lift (Sp.pt (RingHom.id ℂ)) x)).symm
  exact congrArg Scheme.pt.support h

private theorem degree_eq (s : Set (CP (Fin n))) : degree s = AG.projDegree s := by
  have eq : hilbert s = AG.projHilbert s := by
    funext d
    have hr : @Represents n = fun x v => Rep x v :=
      funext fun x => funext fun v => propext (represents_iff x v)
    rw [hilbert, topology_eq, hr]
    rfl
  unfold degree
  rw [eq]
  rfl

private theorem decode_eq (n : ℕ) (p : FormulaCode) : decode n p = p.projective n := by
  ext x
  simp only [decode, FormulaCode.projective, Set.mem_ofPred_eq, represents_iff]

private theorem decodeList_eq (n : ℕ) (l : ListCode) : decodeList n l = l.projective n := by
  simp only [decodeList, ListCode.projective, decode_eq]

end

private theorem specialSpec {S : Type} [Variety S] {special : Set S → Prop}
    (h : ZilberPink.SpecialSpec special) : SpecialSpec special :=
  ⟨h.irr, h.closed, h.least⟩

private theorem optimal_iff {S : Type} [Variety S] (special : Set S → Prop) (Y Z : Set S) :
    Optimal special Y Z ↔ ZilberPink.Optimal special Y Z :=
  ⟨fun h => ⟨h.irr, h.closed, h.lt⟩, fun h => ⟨h.irr, h.closed, h.lt⟩⟩

/-- Theorem 1.1. At each fixed immersion, bound the total degree of all optima. -/
theorem computable_degree_bound (S : Type) [Variety S] (special : Set S → Prop)
    (h : Mixed S special) :
    SpecialSpec special ∧
      ∀ {n : ℕ} (j : S → CP (Fin n)), ProjectiveImmersion j →
        ∃ F : ℕ → ℕ, Computable F ∧
          ∀ (d : ℕ) (Y : Set S), ZI Y → ZLC Y → degree (j '' Y) ≤ d →
            ∃ opt : Finset (Set S),
              (∀ Z, Z ∈ opt ↔ Optimal special Y Z) ∧
              ∑ Z ∈ opt, degree (j '' Z) ≤ F d := by
  obtain ⟨cm, hm⟩ := mixed_iff.mp h
  obtain ⟨hs, bound⟩ := ZilberPink.computable_degree_bound S special cm hm
  refine ⟨specialSpec hs, ?_⟩
  intro n j hj
  obtain ⟨F, hF, hbound⟩ := bound j (projectiveImmersion_iff.mp hj)
  refine ⟨F, hF, ?_⟩
  intro d Y hi hl hd
  rw [degree_eq] at hd
  obtain ⟨opt, he, hsum⟩ := hbound d Y hi hl hd
  refine ⟨opt, fun Z => (he Z).trans (optimal_iff special Y Z).symm, ?_⟩
  simpa only [degree_eq] using hsum

/-- Theorem 1.2. List all optima, defects and special closures without repetition. -/
theorem computable_optimal_listing (S : Type) [Variety S] [Form S] [ConnectedSpace S]
    (special : Set S → Prop) (h : CanonicalModel S special) :
    SpecialSpec special ∧
      ∀ {n : ℕ} (j : S → CP (Fin n)), ProjectiveImmersion j → OverAlgebraicNumbers j →
        ∃ f : FormulaCode → ListCode, Computable f ∧
          ∀ p : FormulaCode,
            let X := j ⁻¹' decode n p
            let output := decodeList n (f p)
            ZLC X → output.Nodup ∧
              ∀ t, t ∈ output ↔
                ∃ Z, Optimal special X Z ∧
                  t = (j '' Z, defect special Z, j '' (specialClosure special Z)) := by
  obtain ⟨hs, list⟩ := ZilberPink.computable_optimal_listing S special (canonical_iff.mp h)
  refine ⟨specialSpec hs, ?_⟩
  intro n j hj hq
  obtain ⟨f, hf, hlist⟩ :=
    list j (projectiveImmersion_iff.mp hj) (overAlgebraic_iff.mp hq)
  refine ⟨f, hf, ?_⟩
  intro p
  simp only [decode_eq, decodeList_eq, optimal_iff]
  exact hlist p

end OAI.AlgebraicGeometry.ZilberPink.Effective

module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Core
public import Mathlib.AlgebraicGeometry.Geometrically.Connected
public import Mathlib.AlgebraicGeometry.Geometrically.Integral
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.Basic
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.LinearAlgebra.Projection


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Samples

set_option autoImplicit false

open Laurent SAC Ports
open Filter Topology
open scoped Matrix

namespace PathTest

/-! ### Geometry

Schemes via functors of points, as in Abelian but without group law. -/

section
open AlgebraicGeometry CategoryTheory

structure Data (K : Type) [Field K] where
  pt {S : Type} [CommRing S] : (K →+* S) → Type
  map {S T : Type} [CommRing S] [CommRing T] {f : K →+* S} {g : K →+* T} :
    (i : S →+* T) → i.comp f = g → pt f → pt g

variable {K : Type} [Field K] {X Y : Data K}

abbrev affine {S : Type} [CommRing S] (f : K →+* S) : Over (Spec (.of K)) :=
  Over.mk (Spec.map (CommRingCat.ofHom f))

structure Model (X : Data K) where
  obj : Over (Spec (.of K))
  equiv {S : Type} [CommRing S] (f : K →+* S) : X.pt f ≃ (affine f ⟶ obj)
  natural {S T : Type} [CommRing S] [CommRing T] {f : K →+* S} {g : K →+* T}
      (i : S →+* T) (h : i.comp f = g) (x : X.pt f) :
    (equiv g (X.map i h x)).left = Spec.map (CommRingCat.ofHom i) ≫ (equiv f x).left

def Curve (X : Data K) : Prop :=
  ∃ m : Model X, IsAffineHom m.obj.hom ∧ SmoothOfRelativeDimension 1 m.obj.hom ∧
    GeometricallyConnected m.obj.hom

structure Hom (X Y : Data K) where
  app {S : Type} [CommRing S] (f : K →+* S) : X.pt f → Y.pt f
  natural {S T : Type} [CommRing S] [CommRing T] {f : K →+* S} {g : K →+* T}
      (i : S →+* T) (h : i.comp f = g) (x : X.pt f) :
    app g (X.map i h x) = Y.map i h (app f x)

/-- P holds on a model, i.e. on the scheme map. -/
def Has (P : MorphismProperty Scheme) (u : Hom X Y) : Prop :=
  ∃ (m : Model X) (n : Model Y) (f : m.obj ⟶ n.obj), P f.left ∧
    ∀ {S : Type} [CommRing S] (i : K →+* S) (x : X.pt i),
      m.equiv i x ≫ f = n.equiv i (u.app i x)

structure Cover (X : Data K) where
  Y : Data K
  f : Hom Y X
  ok : Has (fun _ _ g => IsFinite g ∧ Etale g) f

abbrev bc {L : Type} [Field L] (X : Data K) (i : K →+* L) : Data L where
  pt e := X.pt (e.comp i)
  map j h := X.map j (by rw [← h]; rfl)

abbrev pts (X : Data K) := X.pt (.id K)

abbrev extPt {L : Type} [Field L] (X : Data K) (e : K →+* L) (x : pts X) : X.pt e :=
  X.map e rfl x

/-- Topology tested by continuous plots. -/
@[instance_reducible] def plotTopology (X : Data K) (e : K →+* ℂ) :
    TopologicalSpace (X.pt e) where
  IsOpen U := ∀ (Z : Type) [TopologicalSpace Z]
      (x : X.pt ((algebraMap ℂ C(Z, ℂ)).comp e)),
    IsOpen ((fun z => X.map (ContinuousMap.evalAlgHom ℂ ℂ z).toRingHom (by rfl) x) ⁻¹' U)
  isOpen_univ := fun _ _ _ => isOpen_univ
  isOpen_inter _ _ h k := fun _ _ x => (h _ x).inter (k _ x)
  isOpen_sUnion s h := fun _ _ x => by
    rw [Set.preimage_sUnion]
    exact isOpen_biUnion fun _ hu => h _ hu _ x

def analyticRing (z : ℂ) : Subalgebra ℂ (ℂ → ℂ) where
  carrier := {f | AnalyticAt ℂ f z}
  algebraMap_mem' _ := analyticAt_const
  mul_mem' := AnalyticAt.mul
  add_mem' := AnalyticAt.add

def eval (z w : ℂ) : analyticRing z →+* ℂ :=
  (Pi.evalRingHom _ w).comp (analyticRing z).val.toRingHom

/-- Holomorphic plot germ. -/
def Hol (X : Data ℂ) (x : ℂ → pts X) (z : ℂ) : Prop :=
  ∃ p : X.pt (algebraMap ℂ (analyticRing z)),
    (fun w => X.map (eval z w) rfl p) =ᶠ[𝓝 z] x

def left : Set ℂ := {w | ‖Complex.exp w‖ < Real.exp 1}

/-- Algebraic cusp plot from logarithmic half-plane, via holomorphic
disk in a compactified probe curve. -/
def Cusp (X : Data ℂ) (x : ℂ → pts X) : Prop :=
  ∃ (C U : Data ℂ) (j : Hom U C) (f : Hom U X) (v : ℂ → pts C),
    (∃ m : Model C, SmoothOfRelativeDimension 1 m.obj.hom ∧
      IsProper m.obj.hom ∧ GeometricallyIntegral m.obj.hom) ∧
    Has @IsOpenImmersion j ∧
    (∀ z ∈ Metric.ball 0 (Real.exp 1), Hol C v z) ∧
    ∀ w ∈ left, ∃ t : pts U, j.app _ t = v (Complex.exp w) ∧ f.app _ t = x w

end

attribute [local instance] plotTopology

/-! ### Archimedean test in flat coordinates -/

section

variable {T : Type} [TopologicalSpace T] {x y : T} {d : ℕ}

/-- Arcs modulo homotopy rel endpoints. -/
abbrev Arc (x y : T) := Path.Homotopic.Quotient x y

def diff {M : Type} [AddCommGroup M] (f : Arc x y → M) :
    List (Arc x x) → Arc x y → M
  | [] => f
  | g :: l => diff (fun p => f (g.trans p) - f p) l

def relations (d : ℕ) (x y : T) : Submodule ℂ (Arc x y →₀ ℂ) :=
  Submodule.span ℂ {v | ∃ l : List (Arc x x), l.length = d + 1 ∧ ∃ p,
    v = diff (fun q => Finsupp.single q (1 : ℂ)) l p}

/-- Path module truncated by augmentation power d+1. -/
abbrev P (d : ℕ) (x y : T) := (Arc x y →₀ ℂ) ⧸ relations d x y

def δ (d : ℕ) (p : Arc x y) : P d x y :=
  (relations d x y).mkQ (Finsupp.single p 1)

/-- Length filtration by augmentation powers. -/
def W (d : ℕ) (x : T) (n : ℕ) : Submodule ℂ (P d x x) :=
  Submodule.span ℂ {v | ∃ l : List (Arc x x), l.length = n ∧ ∃ p, v = diff (δ d) l p}

/-- Flat path family. -/
def Flat (D : Set ℂ) (t : ℂ → T) (p : ∀ z, Arc x (t z)) : Prop :=
  ∃ h : ContinuousOn t D, ∀ (z w : D) (r : Arc z w),
    (p z).trans (r.map (⟨_, h.domRestrict⟩ : C(D, T))) = p w

structure Flag (d : ℕ) (x : T) where
  F (y : T) : Submodule ℂ (P d x y)
  move {y : T} (p : Arc x y) : P d x x →ₗ[ℂ] P d x y
  move_δ {y : T} (p : Arc x y) (q) : move p (δ d q) = δ d (q.trans p)

namespace Flag

variable (f : Flag d x)

/-- The flag step in flat coordinates. -/
def along (p : Arc x y) := (f.F y).comap (f.move p)

def Split (K : Submodule ℂ (P d x x)) : Prop :=
  Disjoint K (f.F x) ∧
  ∀ i, W d x i ≤ (K ⊓ W d x i) ⊔ (f.F x ⊓ W d x i)

open Classical in
/-- Projector onto K along f. -/
def proj (K : Submodule ℂ (P d x x)) (p : Arc x y) : Module.End ℂ (P d x x) :=
  if h : IsCompl K (f.along p) then K.projection (f.along p) h else 0

end Flag
end

/-- Holomorphic flag step with logarithmic cusp growth. -/
structure Good (X : Data ℂ) {x : pts X} {d : ℕ} (f : Flag d x) : Prop where
  unit : δ d (.refl x) ∈ f.F x
  graded (y) (p : Arc x y) (i) :
    (f.F x ⊓ W d x i) ⊔ W d x (i+1) = (f.along p ⊓ W d x i) ⊔ W d x (i+1)
  interior (D : Set ℂ) (hD : IsOpen D)
    (t : ℂ → pts X) (p : ∀ z, Arc x (t z)) (ht : ∀ z ∈ D, Hol X t z) (hp : Flat D t p) :
    ∀ K, f.Split K → ∀ z ∈ D, ∀ l : Module.Dual ℂ (Module.End ℂ (P d x x)),
      AnalyticAt ℂ (fun w => l (f.proj K (p w))) z
  cusp (t : ℂ → pts X) (p : ∀ z, Arc x (t z)) (ht : Cusp X t) (hp : Flat left t p) :
    ∀ K, f.Split K → ∀ l : Module.Dual ℂ (Module.End ℂ (P d x x)),
      ∃ n : ℕ, ∀ w : {z : ℂ // z.re ≤ 0},
        ‖l (f.proj K (p w.1))‖ ≤ max 2 ‖w.1‖ ^ n

/-! ### Galois via finite cover lifting -/

abbrev i (a : Atlas) : ℚ →+* ℂ :=
  a.j.toRingHom.comp (algebraMap ℚ Qbar)

abbrev cx (a : Atlas) {X : Data ℚ} (x : pts X) :=
  extPt X (i a) x

abbrev geom (X : Data ℚ) := bc X (algebraMap ℚ Qbar)

def ident (a : Atlas) (X : Data ℚ) (e : Qbar →+* ℂ) :
    X.pt (i a) → (geom X).pt e :=
  X.map (.id ℂ) (Subsingleton.elim _ _)

variable {X : Data ℚ} {x y : pts X}

abbrev fiber (D : Cover (geom X)) (z : pts X) :=
  {v : pts D.Y // D.f.app _ v = extPt X (algebraMap ℚ Qbar) z}

/-- Which endpoints lift the arc? Use homotopy classes; identify base points
inside the complex fiber at embedding e via the identity of ℂ. -/
def Lifts (a : Atlas) (D : Cover (geom X)) (e : Qbar →+* ℂ)
    (p : Arc (cx a x) (cx a y)) (v : fiber D x) (w : fiber D y) : Prop :=
  ∃ (h : Continuous (ident a X e)) (hf : Continuous (D.f.app e))
    (q : Arc (extPt D.Y e v.1) (extPt D.Y e w.1)), ∃ h₁ h₂,
    q.map ⟨_, hf⟩ = (p.map ⟨_, h⟩).cast h₁ h₂

/-- Approach g·p by agreeing with its transport in each finite étale cover. -/
def approach (a : Atlas) (g : G) (p : Arc (cx a x) (cx a y)) :
    Filter (Arc (cx a x) (cx a y)) :=
  ⨅ D : Cover (geom X), principal
    {q | Lifts a D a.j.toRingHom p = Lifts a D (a.j.comp g.toAlgHom).toRingHom q}

/-- Readout witness. t is a rational vector per arc factoring linearly
through truncation: this is already encoded by `period`, since constant
readouts also factor through truncation. -/
structure Backing (a : Atlas) {V : Profile} (m : Mark V) where
  X : Data ℚ
  curve : Curve X
  x : pts X
  y : pts X
  t : Arc (cx a x) (cx a y) → V.ι → ℚ
  d : ℕ
  f : Flag d (cx a x)
  good : Good (bc X (i a)) f
  period : ∃ k : P d (cx a x) (cx a y) →ₗ[ℂ] (V.ι → ℂ),
    (∀ p, k (δ d p) = (fun j => (t p j : ℂ)) + m.arch) ∧
    f.F (cx a y) ≤ LinearMap.ker k
  realizable (g p) : (approach a g (x := x) (y := y) p).NeBot
  galois (ℓ : Nat.Primes) (g p) :
    Tendsto (fun q j => (t q j : ℚ_[ℓ])) (approach a g p)
      (𝓝 (V.actQ ℓ g *ᵥ (fun j => (t p j : ℚ_[ℓ])) + m.z ℓ g))

end PathTest

/-- Geometric backing criterion on marks. -/
structure Backed (a : Atlas) {V : Profile} (m : Mark V) : Prop where
  arch_real : m.IsReal
  z_conj (p : Nat.Primes) : m.z p a.c = 0
  backing : Nonempty (PathTest.Backing a m)

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Samples

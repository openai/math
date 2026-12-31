module

public import Mathlib
public import OAI.NumberTheory.Langlands.WeightMonodromy.Charter.ReliableClosure
import OAI.NumberTheory.Langlands.WeightMonodromy.Main
import OAI.NumberTheory.Langlands.CoefficientComparison
import OAI.NumberTheory.Langlands.FRep.GlobalAPI
import OAI.NumberTheory.Langlands.FRep.GlobalBasic
import OAI.NumberTheory.Langlands.FinPlace.Residue
import OAI.NumberTheory.Langlands.GeoWeightsPurity
import OAI.NumberTheory.Langlands.LocalWD.Canonical.TheoryClosure
import OAI.NumberTheory.Langlands.GaloisReciprocity.Reciprocity

@[expose] public noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.Challenges.GaloisTheory

open Function Filter _root_.Topology _root_.NumberField
open scoped TensorProduct

/-- Algebraic closures with extensions of the norms of complete local fields.
The theorem supplies these choices. -/
class Closures where
  Ω (K : Type) [Field K] : Type
  [field (K : Type) [Field K] : Field (Ω K)]
  [alg (K : Type) [Field K] : Algebra K (Ω K)]
  [closed (K : Type) [Field K] : IsAlgClosure K (Ω K)]
  norm (K : Type) [NontriviallyNormedField K] [CompleteSpace K] [IsUltrametricDist K] :
    { w : AbsoluteValue (Ω K) ℝ // ∀ x, w (algebraMap K _ x) = ‖x‖ }

attribute [instance_reducible] Closures.field Closures.alg
attribute [instance] Closures.field Closures.alg Closures.closed

section
variable [Ω : Closures]

abbrev Closure (K : Type) [Field K] := Ω.Ω K
abbrev Galois (K : Type) [Field K] := Gal(Closure K/K)

instance (K : Type) [NontriviallyNormedField K] [CompleteSpace K] [IsUltrametricDist K] :
    NormedField (Closure K) := (Ω.norm K).1.toNormedField

instance (K : Type) [Field K] [CharZero K] : CharZero (Closure K) :=
  charZero_of_injective_algebraMap (algebraMap K (Closure K)).injective

abbrev Coeff (p : ℕ) [Fact p.Prime] := Closure ℚ_[p]
abbrev Gp (p : ℕ) [Fact p.Prime] := Galois ℚ_[p]

section
/-- Data of de Rham (B) and semistable (S) period rings. -/
structure Beaker (p : ℕ) [Fact p.Prime] where
  B : Type
  [field : Field B]
  [algebra : Algebra ℚ_[p] B]
  plus : Subalgebra ℚ_[p] B
  t : B
  const : Coeff p →ₐ[ℚ_[p]] B
  gal : Gp p →* (B →ₐ[ℚ_[p]] B)
  S : Type
  [ring : CommRing S]
  [base : Algebra ℚ_[p] S]
  inc : S →ₐ[ℚ_[p]] B
  φ : S →ₐ[ℚ_[p]] S
  N : S →ₗ[ℚ_[p]] S
  act : Gp p →* (S →ₐ[ℚ_[p]] S)

attribute [instance] Beaker.field Beaker.algebra Beaker.ring Beaker.base

variable {F : Type} [Field F] [NumberField F]

/-- Data of a completion, a localization embedding and
the Weil group (degrees for arithmetic Frobenius). -/
structure Site (v : FinPlace F) where
  K : Type
  [field : NontriviallyNormedField K]
  [ultra : IsUltrametricDist K]
  [complete : CompleteSpace K]
  inc : F →+* K
  bar : Closure F →+* Closure K
  gal : Galois K →* Galois F
  W : Type
  [group : Group W]
  send : W →* Galois K
  deg : W → ℤ
  frob : W

attribute [instance] Site.field Site.ultra Site.complete Site.group

end

structure Pair (k W : Type) [Field k] [Group W] where
  r : FRep k W
  N : Module.End k r

abbrev GaloisRep (p : ℕ) [Fact p.Prime] (K : Type) [Field K] :=
  FRep (Coeff p) (Galois K)

structure Vista (p : ℕ) [Fact p.Prime]
    {F : Type} [Field F] [NumberField F] {v : FinPlace F} (s : Site v) where
  good : GaloisRep p s.K → Prop

  wd : GaloisRep p s.K → Pair (Coeff p) s.W

section
variable {p : ℕ} [Fact p.Prime]

/-- Ingredients. -/
structure Recipe (b : Beaker p) where
  C : Type
  [field : NormedField C]
  [complete : CompleteSpace C]
  incl : Coeff p →+* C
  T : Type
  [tilt : CommRing T]
  val : T → ℕ → C
  ε : T
  flat : T
  ξ : WittVector p T
  Q : Type
  [laurent : CommRing Q]
  [awayAlg : Algebra (WittVector p T) Q]
  [away : IsLocalization.Away (p : WittVector p T) Q]
  F : Q →+* Q
  pd : Subring Q
  D : Type
  [plus : CommRing D]
  [base : Algebra ℚ_[p] D]
  θ : D →+* C
  t : D
  w : Q →+* D
  inB : D →ₐ[ℚ_[p]] b.B
  cris : Subalgebra ℚ_[p] b.B
  poly : Polynomial cris ≃+* b.S

attribute [instance] Recipe.field Recipe.complete Recipe.tilt Recipe.laurent
  Recipe.awayAlg Recipe.away Recipe.plus Recipe.base

namespace Recipe

variable {b : Beaker p} (r : Recipe b)

abbrev up := algebraMap (WittVector p r.T) r.Q
abbrev ofW := r.w.comp r.up
abbrev teich (x : r.T) := r.ofW (WittVector.teichmuller p x)

def Log (x z : r.D) : Prop :=
  ∀ n : ℕ, r.t ^ n ∣ z - ∑ i ∈ Finset.range n,
    -(Ring.inverse ((i+1 : ℕ) : r.D) * (1 - x) ^ (i+1))

structure DeRham : Prop where
  iso : Isometry r.incl
  dense : DenseRange r.incl

  -- T = tilt integers.
  inj : Injective r.val
  sequences (a) : a ∈ Set.range r.val ↔ ‖a 0‖ ≤ 1 ∧ ∀ i, a (i+1) ^ p = a i
  mul (x y n) : r.val (x * y) n = r.val x n * r.val y n
  add (x y n) :
    Tendsto (fun i => (r.val x (n+i) + r.val y (n+i)) ^ (p ^ i))
      atTop (𝓝 (r.val (x+y) n))
  primitive (i) : IsPrimitiveRoot (r.val r.ε i) (p ^ i)
  flat : r.val r.flat 0 = p

  -- Ainf, Q → D. Quotients Q/ξⁿ ≅ D/tⁿ.
  ainf : Injective r.ofW
  sharp (x) : r.θ (r.teich x) = r.val x 0
  integral (a) : ‖r.θ (r.ofW a)‖ ≤ 1
  kernel (a) : r.θ (r.ofW a) = 0 ↔ r.ξ ∣ a
  scalar : ∃ f : ℤ_[p] →+* WittVector p r.T,
    ∀ z, r.ofW (f z) = algebraMap ℚ_[p] r.D z
  adic (n : ℕ) (a) :
    r.t ^ n ∣ r.w a ↔ r.up r.ξ ^ n ∣ a
  approx (n : ℕ) (x) : ∃ a, r.t ^ n ∣ x - r.w a

  residue : Surjective r.θ
  uniformizer (x) : r.θ x = 0 ↔ r.t ∣ x
  complete (a : ℕ → r.D) :
    (∀ n m, n ≤ m → r.t ^ n ∣ a m - a n) → ∃! x, ∀ n : ℕ, r.t ^ n ∣ x - a n
  denom (n : ℕ) : IsUnit ((n+1 : ℕ) : r.D)
  log : r.Log (r.teich r.ε) r.t
  plus : r.inB.range = b.plus
  include_inj : Injective r.inB
  frac (x) : ∃ a b', b' ≠ 0 ∧ x * r.inB b' = r.inB a
  t : r.inB r.t = b.t
  t_ne : b.t ≠ 0
  const (z) : ∃ x, r.inB x = b.const z ∧ r.θ x = r.incl z

  stable (g x) : x ∈ b.plus → b.gal g x ∈ b.plus
  galois (g) : ∃ c : r.C →+* r.C, ∃ h : r.T →+* r.T,
    Continuous c ∧ (∀ z, c (r.incl z) = r.incl (g z)) ∧
    (∀ x i, r.val (h x) i = c (r.val x i)) ∧
    ∀ a, b.gal g (r.inB (r.ofW a)) = r.inB (r.ofW (WittVector.map h a))

/-- Element of the p-adic completion (representative). -/
def Compatible (a : ℕ → r.Q) : Prop :=
  (∀ n, a n ∈ r.pd) ∧
  ∀ n m, n ≤ m → ∃ x ∈ r.pd, a m - a n = (p:r.Q) ^ n * x

/-- Limit in B+; each finite jet uses the lattice image of Ainf. -/
def Limit (a : ℕ → r.Q) (x : r.D) : Prop :=
  ∀ d h : ℕ, ∀ᶠ n in atTop, ∃ y,
    r.t ^ d ∣ x - r.w (a n) - p ^ h * r.ofW y

abbrev constant (x : r.cris) := r.poly (Polynomial.C x)
abbrev variableX := r.poly Polynomial.X

structure Semistable : Prop where
  -- Divided-power subring; F Witt Frobenius
  factorial (n : ℕ) : IsUnit (n.factorial : r.Q)
  pd (R : Subring r.Q) :
    r.pd ≤ R ↔ (∀ a, r.up a ∈ R) ∧
      ∀ n : ℕ, Ring.inverse (n.factorial : r.Q) * r.up r.ξ ^ n ∈ R
  frobenius : ∃ h : r.T →+* r.T,
    (∀ x, h x = x ^ p) ∧ ∀ a, r.F (r.up a) = r.up (WittVector.map h a)
  stable (x) : x ∈ r.pd → r.F x ∈ r.pd

  completion (a) : r.Compatible a → ∃! x, r.Limit a x
  zero (a) : r.Compatible a →
    (r.Limit a 0 ↔ ∀ n, ∃ x ∈ r.pd, a n = p ^ n * x)
  contains : ∃ a, r.Compatible a ∧ ∃ n : ℕ, r.Limit a (p ^ n * r.t)
  crystalline (R : Subalgebra ℚ_[p] b.B) :
    r.cris ≤ R ↔ b.t⁻¹ ∈ R ∧ ∀ a, r.Compatible a → ∀ x, r.Limit a x → r.inB x ∈ R

  -- Semistable ring, operators.
  inj : Injective b.inc
  constants (x) : b.inc (r.constant x) = x
  log : ∃ x z, p * x = r.teich r.flat ∧ r.Log x z ∧ b.inc r.variableX = r.inB z
  φ (a) : r.Compatible a → ∃ x y, r.Limit a x ∧ r.Limit (r.F ∘ a) y ∧
    ∃ c : r.cris, ↑c = r.inB x ∧ b.inc (b.φ (r.constant c)) = r.inB y
  φX : b.φ r.variableX = p * r.variableX
  N (a) : b.N (r.poly a) = -r.poly (Polynomial.derivative a)
  action (g x) : b.inc (b.act g x) = b.gal g (b.inc x)

end Recipe

def Standard (b : Beaker p) : Prop :=
  ∃ r : Recipe b, r.DeRham ∧ r.Semistable

end

namespace Sound

variable {p : ℕ} [Fact p.Prime]

section

variable {G : Type} [Group G] (X : FRep (Coeff p) G)

abbrev scalars : Module ℚ_[p] X := Module.compHom X (algebraMap ℚ_[p] (Coeff p))

attribute [local instance] scalars

local instance tower : IsScalarTower ℚ_[p] (Coeff p) X :=
  ⟨fun a b x => by rw [Algebra.smul_def, mul_smul]; rfl⟩

variable {A B : Type} [AddCommGroup A] [Module ℚ_[p] A] [AddCommGroup B] [Module ℚ_[p] B]

variable (A) in
abbrev T := X ⊗[ℚ_[p]] A

abbrev tensor (Y : FRep (Coeff p) G) (f : X →ₗ[Coeff p] Y) (g : A →ₗ[ℚ_[p]] B) :
    T X A →ₗ[Coeff p] T Y B :=
  TensorProduct.AlgebraTensorModule.map f g

abbrev times {R : Type} [CommRing R] [Algebra ℚ_[p] R] (a : R) :=
  tensor X X LinearMap.id (LinearMap.mul ℚ_[p] R a)

end

attribute [local instance] scalars tower

variable {F : Type} [Field F] [NumberField F] {v : FinPlace F} {s : Site v}
variable (b : Beaker p) (u : Vista p s)

variable (p s) in
/-- Identify algebraic closures at p. -/
structure Lift where
  bar : Closure s.K ≃+* Coeff p
  isometry : Isometry (fun x => bar (algebraMap s.K _ x))
  gal : Galois s.K →* Gp p
  conjugate (g x) : bar (g x) = gal g (bar x)
  f : ℕ
  size : v.q = p ^ f

section
variable (c : Lift p s)

section

variable (X : GaloisRep p s.K)

/-- De Rham periods. -/
def DdR : Submodule (Coeff p) (T X b.B) :=
  ⨅ g, LinearMap.ker (tensor X X (X.ρ g) (b.gal (c.gal g)).toLinearMap - LinearMap.id)

/-- Invariants span over B (already stable under coefficient scalar action). -/
def DeRham : Prop :=
  Submodule.span (Coeff p) { y | ∃ a : b.B, ∃ x ∈ DdR b c X, times X a x = y } = ⊤

variable (H : OpenSubgroup (Galois s.K))

/-- Unramified part of fixed field. -/
def L₀ : IntermediateField ℚ_[p] (Coeff p) :=
  IntermediateField.fixedField (c.gal.comp H.toSubgroup.subtype).range ⊓
    IntermediateField.adjoin ℚ_[p] { z | ∃ n : ℕ, p.Coprime n ∧ z ^ n = 1 }

def descent (g : Galois s.K) :=
  tensor X X (X.ρ g) (b.act (c.gal g)).toLinearMap

/-- Semistable periods at H. -/
def D : Submodule (Coeff p) (T X b.S) :=
  ⨅ g : H, LinearMap.ker (descent b c X g - LinearMap.id)

def Semistable : Prop :=
  Module.finrank (Coeff p) (D b c X H) = Module.finrank ℚ_[p] (L₀ c H) * FRep.dim X

end

section

variable (H : OpenSubgroup (Galois s.K))
variable (τ : L₀ c H →ₐ[ℚ_[p]] Coeff p)

/-- Identification with the pair on any chosen component; we use H normal.
Statements on pairs only concern good objects semistable at H. -/
structure Fontaine where
  base : L₀ c H →ₐ[ℚ_[p]] b.S
  via (a) : b.inc (base a) = b.const a
  φ (X) : D b c X H ≃ₗ[Coeff p] D b c X H
  frobenius (X x) : (φ X x).val = tensor X X LinearMap.id b.φ.toLinearMap x
  t (X) : (u.wd X).r →ₗ[Coeff p] D b c X H
  identifies (X) : u.good X → Semistable b c X H →
    Injective (t X) ∧
    (∀ x : D b c X H, x ∈ Set.range (t X) ↔
      ∀ a, times X (base a) x = τ a • x.val) ∧
    (∀ x, (t X ((u.wd X).N x)).val = tensor X X LinearMap.id b.N (t X x)) ∧
    (∀ w x, (t X ((u.wd X).r.ρ w x)).val =
      descent b c X (s.send w) ((φ X ^ (-(s.deg w * c.f))) (t X x)))

end

structure AtP : Prop where
  good (X) : u.good X ↔ FRep.IsContinuous X ∧ DeRham b c X
  dde (X) : FiniteDimensional (Coeff p) (DdR b c X)
  base (H) : FiniteDimensional ℚ_[p] (L₀ c H)
  dst (X H) : FiniteDimensional (Coeff p) (D b c X H)
  enough (X) : u.good X → ∀ H, ∃ J : OpenSubgroup (Galois s.K), J ≤ H ∧
    J.toSubgroup.Normal ∧ ∀ H' ≤ J, Semistable b c X H'
  wd (H : OpenSubgroup (Galois s.K)) : H.toSubgroup.Normal →
    ∀ τ, Nonempty (Fontaine b u c H τ)

end

def exponential {V : Type} [AddCommGroup V] [Module (Coeff p) V]
    (A : Module.End (Coeff p) V) : Module.End (Coeff p) V :=
  letI := Module.compHom V (algebraMap ℚ (Coeff p))
  IsNilpotent.exp A

/-- Identification via Deligne's formula at a specified tame cocycle. -/
structure Deligne (c : s.W → Coeff p) where
  t (X) (h : u.good X) : (u.wd X).r ≃ₗ[Coeff p] X
  formula (X h w x) : X.ρ (s.send w) (t X h x) =
    t X h (exponential (c w • (u.wd X).N) ((u.wd X).r.ρ w x))

variable (p s) in
/-- Tame parameter via roots of uniformizer. -/
structure Tame where
  π : s.K
  uniformizer : π ≠ 0 ∧ ‖π‖ < 1 ∧ ∀ x : s.K, ‖x‖ < 1 → ‖x‖ ≤ ‖π‖
  root : ℕ → Closure s.K
  z : ℕ → Closure s.K
  val : root 0 = algebraMap _ _ π
  compat (n) : root (n+1) ^ p = root n ∧ z (n+1) ^ p = z n
  primitive (n) : IsPrimitiveRoot (z n) (p ^ n)
  exponent : s.W → ℤ_[p]
  kummer (w n) : s.send w (root n) =
    z n ^ (PadicInt.toZModPow n (exponent w)).val * root n
  c : s.W → Coeff p
  value (w) : c w = algebraMap ℚ_[p] (Coeff p) (exponent w)
  cocycle (w w') : c (w * w') = c w + (v.q : Coeff p) ^ (s.deg w) * c w'
  nonzero (U : Set (Galois s.K)) : IsOpen U → 1 ∈ U →
    ∃ w, s.send w ∈ U ∧ s.deg w = 0 ∧ c w ≠ 0

structure Away : Prop where
  good (X) : u.good X ↔ FRep.IsContinuous X
  -- All shifts (in particular can set to zero at a Frobenius), and basis scalings
  wd : ∃ t : Tame p s, ∀ d a : Coeff p, d ≠ 0 →
    Nonempty (Deligne u (fun w => d * (t.c w + a * ((v.q : Coeff p) ^ s.deg w - 1))))

end Sound

/-- Local prescriptions. -/
structure Sound {p : ℕ} [Fact p.Prime] (b : Beaker p)
    {F : Type} [Field F] [NumberField F] {v : FinPlace F} {s : Site v} (u : Vista p s) : Prop where
  here : v.p.val = p → ∃ c, Sound.AtP b u c
  away : v.p.val ≠ p → Sound.Away u

variable {p : ℕ} [Fact p.Prime]
variable {F : Type} [Field F] [NumberField F]

section
variable {v : FinPlace F}

/-- The site really is the normalized completion (and choice
of localization), and W really is the Weil group: degree-zero
identifies with all inertia, and the distinguished element of
degree one lifts arithmetic Frobenius. -/
structure Site.Spec (s : Site v) : Prop where
  dense : DenseRange s.inc
  norm_p : ‖(v.p.val : s.K)‖ = (v.p.val : ℝ)⁻¹
  center (x : 𝓞 F) : ‖s.inc x‖ < 1 ↔ x ∈ v.asIdeal
  «over» (x) : s.bar (algebraMap F _ x) = algebraMap s.K _ (s.inc x)
  equivariant (g x) : s.bar (s.gal g x) = g (s.bar x)
  continuous : Continuous s.gal
  injective : Injective s.send
  degree (x y) : s.deg (x * y) = s.deg x + s.deg y
  inertia (g : Galois s.K) :
    (∃ x, s.deg x = 0 ∧ s.send x = g) ↔ ∀ a, ‖a‖ ≤ 1 → ‖g a - a‖ < 1
  one : s.deg s.frob = 1
  lift (a) : ‖a‖ ≤ 1 → ‖s.send s.frob a - a ^ v.q‖ < 1

variable {s : Site v} {k W : Type} [Field k] [Group W]

structure Pair.Valid (s : Site v) (d : Pair k s.W) : Prop where
  nil : IsNilpotent d.N
  relation (g) : d.r.ρ g * d.N = (v.q : k) ^ s.deg g • (d.N * d.r.ρ g)
  smooth : ∃ U ∈ 𝓝 (1 : Galois s.K),
    ∀ g, s.deg g = 0 → s.send g ∈ U → d.r.ρ g = 1

/-- Centered monodromy filtration, g-stable for all g. -/
structure Monodromy (d : Pair k W) (M : ℤ → Submodule k d.r) : Prop where
  mono : Monotone M
  lo : ∃ j, M j = ⊥
  hi : ∃ j, M j = ⊤
  stable (g j) : ∀ x ∈ M j, d.r.ρ g x ∈ M j
  shift (j) : ∀ x ∈ M j, d.N x ∈ M (j-2)
  inj (j : ℕ) : ∀ x ∈ M j, (d.N ^ j) x ∈ M (-(j:ℤ) - 1) → x ∈ M ((j:ℤ)-1)
  surj (j : ℕ) : ∀ y ∈ M (-(j:ℤ)), ∃ x ∈ M j, y - (d.N ^ j) x ∈ M (-(j:ℤ) - 1)

end

/-- Global theory data for F. -/
structure World (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [NumberField F] where
  s (v : FinPlace F) : Site v
  view (v : FinPlace F) : Vista p (s v)

namespace World

variable (w : World p F) (X : GaloisRep p F) (v : FinPlace F)

abbrev loc := X.comp (w.s v).gal
abbrev D := (w.view v).wd (w.loc X v)

def Unramified : Prop :=
  ∀ g, (w.s v).deg g = 0 → (w.loc X v).ρ ((w.s v).send g) = 1

def FinitelyRamified : Prop := {v | ¬w.Unramified X v}.Finite

def Geometric : Prop :=
  X.IsContinuous ∧ w.FinitelyRamified X ∧
    ∀ v : FinPlace F, v.p.val = p → (w.view v).good (w.loc X v)

/-- The places and Weil–Deligne representations have the stated local constructions. -/
structure SoundAt (w : World p F) (b : Beaker p) : Prop where
  sites (v : FinPlace F) : (w.s v).Spec
  localTheory (v : FinPlace F) : Sound b (w.view v)
  valid (X : GaloisRep p F) : w.Geometric X → ∀ v, (w.D X v).Valid (w.s v)

open IntermediateField in
/-- On grade j of the centered monodromy filtration, every positive-degree
Weil element acts with arithmetic weight a − j, under every embedding. -/
def GradedWeights (a : ℤ) : Prop :=
  ∀ v : FinPlace F, ∃ M : ℤ → Submodule (Coeff p) (w.D X v).r, Monodromy (w.D X v) M ∧
    ∀ g, 0 < (w.s v).deg g → ∀ (j : ℤ) (α : Coeff p),
      (∃ x ∈ M j, x ∉ M (j-1) ∧ (w.D X v).r.ρ g x - α • x ∈ M (j-1)) →
      IsAlgebraic ℚ α ∧ ∀ γ : ℚ⟮α⟯ →+* ℂ,
        ‖γ (IntermediateField.AdjoinSimple.gen ℚ α)‖ =
          (v.q : ℝ) ^ (((w.s v).deg g : ℝ) * ((a : ℝ) - j) / 2)

end World

end

set_option maxHeartbeats 1800000

namespace Concrete

open WeightMonodromy
open scoped Period.Canonical LocalWD.Canonical

abbrev closures : Closures where
  Ω := AlgClosure
  norm K := AlgClosure.chosenNorm K

attribute [local instance] closures

variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [NumberField F] {v : FinPlace F}

abbrev periods (b : Charter.Beaker p) : Beaker p :=
  ⟨b.B, b.plus, b.t, b.const, b.gal, b.S, b.inc, b.φ, b.N, b.act⟩

theorem standard {b : Charter.Beaker p} (hb : Charter.Standard b) : Standard (periods b) := by
  obtain ⟨r, d, t⟩ := hb
  let a : Recipe (periods b) :=
    ⟨r.C, r.incl, r.T, r.val, r.ε, r.flat, r.ξ, r.Q, r.F, r.pd, r.D, r.θ,
    r.t, r.w, r.inB, r.cris, r.poly⟩
  refine ⟨a, ?_, ?_⟩
  · exact ⟨d.iso, d.dense, d.inj, d.sequences, d.mul, d.add, d.primitive, d.flat,
    d.ainf, d.sharp, d.integral, d.kernel, d.scalar, d.adic, d.approx,
    d.residue, d.uniformizer, d.complete, d.denom, d.log, d.plus, d.include_inj,
    d.frac, d.t, d.t_ne, d.const, d.stable, d.galois⟩
  · exact ⟨t.factorial, t.pd, t.frobenius, t.stable, t.completion, t.zero, t.contains,
    t.crystalline, t.inj, t.constants, t.log, t.φ, t.φX, t.N, t.action⟩

abbrev site (s : Charter.Site v) : Site v :=
  ⟨s.K, s.inc, s.bar, s.gal, s.W, s.send, s.deg, s.frob⟩

abbrev view {s : Charter.Site v} (u : Charter.Vista p s) : Vista p (site s) :=
  ⟨u.good, fun X => ⟨(u.wd X).r, (u.wd X).N⟩⟩

theorem localTheory {s : Charter.Site v} {b : Charter.Beaker p} {u : Charter.Vista p s}
    (h : Charter.Sound b u) : Sound (periods b) (view u) := by
  constructor
  · intro hp
    obtain ⟨c, a⟩ := h.here hp
    let l : Sound.Lift p (site s) := ⟨c.bar, c.isometry, c.gal, c.conjugate, c.f, c.size⟩
    refine ⟨l, a.good, a.dde, a.base, a.dst, a.enough, ?_⟩
    intro H hn τ
    obtain ⟨z⟩ := a.wd H hn τ
    exact ⟨⟨z.base, z.via, z.φ, z.frobenius, z.t, z.identifies⟩⟩
  · intro hp
    have a := h.away hp
    obtain ⟨t, ht⟩ := a.wd
    let m : Sound.Tame p (site s) :=
      ⟨t.π, t.uniformizer, t.root, t.z, t.val, t.compat, t.primitive, t.exponent,
    t.kummer, t.c, t.value, t.cocycle, t.nonzero⟩
    refine ⟨a.good, m, ?_⟩
    intro d z hd
    obtain ⟨u⟩ := ht d z hd
    exact ⟨⟨u.t, u.formula⟩⟩

abbrev world (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [NumberField F] : World p F :=
  ⟨fun v => site (Charter.camp v), fun v => view (Charter.vista p v)⟩

theorem sound {b : Charter.Beaker p}
    (h : (Charter.library p F).Basics)
    (u : ∀ v, Charter.Sound b ((Charter.library p F).view v)) :
    (world p F).SoundAt (periods b) := by
  constructor
  · intro v
    have a := h.sites v
    exact ⟨a.dense, a.norm_p, a.center, a.over, a.equivariant, a.continuous,
    a.injective, a.degree, a.inertia, a.one, a.lift⟩
  · exact fun v => localTheory (u v)
  · intro X hg v
    have a := (h.views v).valid (h.local_good hg v)
    exact ⟨a.nil, a.relation, a.smooth⟩

end Concrete

open WeightMonodromy
open scoped Period.Canonical LocalWD.Canonical

/-- Weight–monodromy at all finite places, including those over p.
Irreducible geometric representations have a common integral weight. For any
geometric representation pure of weight m at almost all geometric Frobenius
elements, the arithmetic weight is −m. Semisimple geometric representations
also have Frobenius-semisimple Weil–Deligne representations. -/
theorem weightMonodromy :
    ∃ _ : Closures, ∀ (p : ℕ) [Fact p.Prime], ∃ b : Beaker p, Standard b ∧
      Nonempty (Coeff p ≃+* ℂ) ∧
      ∀ (F : Type) [Field F] [NumberField F], ∃ w : World p F, w.SoundAt b ∧
        ∀ X : GaloisRep p F, w.Geometric X →
          (X.Simple → ∃ a : ℤ, w.GradedWeights X a) ∧
          (∀ (ι : Coeff p ≃+* ℂ) (m : ℤ),
            (∀ᶠ v in cofinite, ∀ α ∈ ((w.loc X v).ρ ((w.s v).send (w.s v).frob⁻¹)).charpoly.roots,
              ‖ι α‖ = (v.q : ℝ) ^ ((m : ℝ) / 2)) →
            w.GradedWeights X (-m)) ∧
          (X.Semisimple → ∀ v g, Module.End.IsSemisimple ((w.D X v).r.ρ g)) := by
  let closures := Concrete.closures
  refine ⟨closures, ?_⟩
  intro p _
  obtain ⟨_, b, hb, h⟩ := Charter.reliable p
  refine ⟨Concrete.periods b, Concrete.standard hb, exists_padic_complex_equiv p, ?_⟩
  intro F _ _
  obtain ⟨hw, hu⟩ := h F
  refine ⟨Concrete.world p F, Concrete.sound hw hu, ?_⟩
  intro X hg
  have g : (Charter.library p F).Geometric X := hg
  have hgeo := (Charter.geometric X).mp g
  have := WeightMonodromy.weightMonodromy
  have graded (a : ℤ) (hX : (Charter.library p F).Pure X)
      (ha : 0 < X.dim → (Charter.library p F).weight X = a) :
      (Concrete.world p F).GradedWeights X a := by
    intro v
    have m := hw.filtration g v
    refine ⟨(Charter.library p F).M X v,
      ⟨m.mono, m.lo, m.hi, m.stable, m.shift, m.inj, m.surj⟩, ?_⟩
    intro t ht j α e
    by_cases hd : 0 < X.dim
    · have y := hX.2 v t ht j α e
      rw [ha hd, Rat.cast_intCast] at y
      exact y
    · have v0 : (X.wd v).r.dim = 0 := (hgeo.wd_dim v).trans (Nat.eq_zero_of_not_pos hd)
      have : Subsingleton (X.wd v) := Module.finrank_zero_iff.mp v0
      obtain ⟨x, _, hx, _⟩ := e
      exact (hx (by rw [show x = 0 from Subsingleton.elim (α := X.wd v) x 0]
                    exact Submodule.zero_mem _)).elim
  refine ⟨?_, ?_, fun hs v t => GaloisReciprocity.coreResult.fss X hgeo hs v t⟩
  · intro hs
    have hX := Charter.purity.simple g hs
    obtain ⟨a, ha⟩ := hX.1
    exact ⟨a, graded a hX (fun _ => ha)⟩
  · intro ι m hm
    have := GaloisReciprocity.purityInput
    have wt : X.HasWeight ι m := by
      filter_upwards [hgeo.finitelyRamified.eventually_good, hm] with v hv h
      have hp : (resChar v.Comp).val ≠ p := by rw [v.resChar_comp]; exact hv.1
      rw [← hgeo.wd_roots_frob_inv hv, FRep.wd, (hgeo.loc v).localWD_roots hp]
      exact h
    have one : (Charter.library p F).OneWeight X (-(m : ℚ)) := by
      intro Y hs hy
      rw [Charter.weight]
      exact (hgeo.hasWeight_iff ι m).mp wt Y hs hy
    obtain ⟨hX, ha⟩ := Charter.purity.factors g one
    exact graded (-m) hX (fun hd => by rw [ha hd, Int.cast_neg])

end OAI.NumberTheory.Langlands.Challenges.GaloisTheory

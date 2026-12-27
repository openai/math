module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Arithmetic
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
public import Mathlib.RingTheory.AlgebraicIndependent.Basic


set_option autoImplicit false
@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ratio

open BSDSpec Abelian NumberField

variable {K M : Type} [Field K] [Field M]

/-! ## Curves and quadratic twisting -/

/-- Elliptic curve. -/
def Elliptic (E : Points K) : Prop :=
  E.IsAV ∧ Nonempty (E.LieBasis 1)

abbrev geo (E : Points K) := E.over (AlgebraicClosure K)

/-- CM: there is a geometric endomorphism not given by an integer. -/
def CM (E : Points K) : Prop :=
  ∃ f : (geo E).Hom (geo E), ∀ n : ℤ, ∃ x : E.geom, f.app (.id _) x ≠ n • x

/-- (Characteristic zero.) D a quadratic twist of E by a ≠ 0 (can be a square). Isomorphism over the
algebraic closure satisfying the cocycle formula, tested on geometric points. -/
def Twist (E D : Points K) (a : K) : Prop :=
  Elliptic D ∧ a ≠ 0 ∧
  ∃ (r : AlgebraicClosure K) (f : (geo E).Hom (geo D)),
    r ^ 2 = algebraMap K _ a ∧
    (∀ {S : Type} [CommRing S] (i : AlgebraicClosure K →+* S),
      Function.Bijective (f.app i)) ∧
    ∀ σ : Galois K, ∀ e : ℤ, σ r = e * r → ∀ x : E.geom,
      D.act σ (f.app (.id _) x) = e • f.app (.id _) (E.act σ x)

/-! ## Recovery: real elliptic curves -/

abbrev complex (A : Points ℝ) := A.over ℂ

abbrev HomC (A B : Points ℝ) := (complex A).Hom (complex B)

def Nonzero {A B : Points ℝ} (f : HomC A B) : Prop :=
  ∃ x : A.pts ℂ, f.app (.id ℂ) x ≠ 0

/-- Complex isogenous (nonzero complex morphism). -/
def Related (A B : Points ℝ) : Prop :=
  ∃ f : HomC A B, Nonzero f

/-- Isogenous over ℝ (nonzero real morphism). -/
def RelatedReal (A B : Points ℝ) : Prop :=
  ∃ (f : A.Hom B) (x : A.pts ℂ), f.app (algebraMap ℝ ℂ) x ≠ 0

def conjugation (A : Points ℝ) : A.pts ℂ →+ A.pts ℂ :=
  A.map Complex.conjAe.toAlgHom.toRingHom (RingHom.ext Complex.conjAe.commutes)

/-- Eigenmorphism for conjugation with eigenvalue e. -/
def Eigen {A B : Points ℝ} (f : HomC A B) (e : ℤ) : Prop :=
  ∀ x : A.pts ℂ, conjugation B (f.app (.id ℂ) x) =
    e • f.app (.id ℂ) (conjugation A x)

def HasEigen (A B : Points ℝ) (e : ℤ) : Prop :=
  ∃ f : HomC A B, Nonzero f ∧ Eigen f e

def tangent {A : Points ℝ} (b : A.LieBasis 1) (z : ℂ) : (complex A).Jet :=
  A.lincomb b.b (algebraMap ℝ ℂ) (fun _ => z)

/-- Multiplier: differential of f in real Lie bases. -/
def Mult {A B : Points ℝ} (b : A.LieBasis 1) (c : B.LieBasis 1)
    (f : HomC A B) (z : ℂ) : Prop :=
  ∀ v : ℂ, f.app _ (tangent b v) = tangent c (z * v)

/-- Multipliers of rational homomorphisms. -/
def RationalMult {A B : Points ℝ} (b : A.LieBasis 1) (c : B.LieBasis 1)
    (z : ℂ) : Prop :=
  ∃ (n : ℕ) (f : HomC A B), 0 < n ∧ Mult b c f (n * z)

/-- Period lattice up to commensurability: spans ℚ + ℚ i t. -/
def Frame {A : Points ℝ} (b : A.LieBasis 1) (t : ℝ) : Prop :=
  0 < t ∧ ∃ D : InfData ℂ b, ∀ z : ℂ,
    (∃ n : ℕ, 0 < n ∧ D.exp (fun _ => n * z) = 0) ↔
    ∃ x y : ℚ, z = x + y * Complex.I * t

/-- Rectangular curve: lattice exactly ℤ + ℤ i t in some real basis. -/
def Rectangle (A : Points ℝ) (t : ℝ) : Prop :=
  Elliptic A ∧ 0 < t ∧
  ∃ (b : A.LieBasis 1) (D : InfData ℂ b), ∀ z : ℂ,
    D.exp (fun _ => z) = 0 ↔ ∃ x y : ℤ, z = x + y * Complex.I * t

def IsRat (x : ℝ) : Prop := ∃ q : ℚ, x = q

/-- Calculates rationalized Hom and its two eigenspaces. -/
structure HomReport {A B : Points ℝ} (b : A.LieBasis 1) (s : ℝ)
    (c : B.LieBasis 1) (t : ℝ) : Prop where
  defined (f : HomC A B) : ∃! z, Mult b c f z
  faithful (f g : HomC A B) (z) : Mult b c f z → Mult b c g z → f = g
  eigen (f : HomC A B) (z) : Mult b c f z →
    ∀ e, Eigen f e ↔ Complex.conjAe z = e * z
  image (z : ℂ) :
    RationalMult b c z ↔
    ∃ x y : ℚ, z = x + y * Complex.I * t ∧ IsRat (x * s / t) ∧ IsRat (y * s * t)
  plus : HasEigen A B 1 ↔ IsRat (s / t)
  minus : HasEigen A B (-1) ↔ IsRat (s * t)
  related : Related A B ↔ IsRat (s / t) ∨ IsRat (s * t)

/-! ## Number fields, central values -/

abbrev RealPlace (K : Type) [Field K] := {w : InfinitePlace K // w.IsReal}

def realMap (w : RealPlace K) : K →+* ℝ :=
  InfinitePlace.embedding_of_isReal w.property

abbrev real (E : Points K) (w : RealPlace K) : Points ℝ :=
  E.bc (realMap w)

/-- Negative at exactly this real place. -/
def Single (w : RealPlace K) (d : K) : Prop :=
  ∀ u : RealPlace K, realMap u d < 0 ↔ u = w

variable [NumberField K] [NumberField M]

/-- Positive leading coefficient divided by regulator, via arithmetic data. -/
def v (E : Points K) : ℝ :=
  Classical.epsilon fun r => ∃ X : Arithmetic E, r = X.B / X.Z.regulator

/-- z is positive and gives the leading coefficient divided by regulator.
See `Report` for data existence and regulator positivity. -/
def PositiveValue (E : Points K) (z : ℝ) : Prop :=
  0 < z ∧ ∀ (X : Arithmetic E) D, IsEuler E D →
    D.HasLeading E.rank (↑(z * X.Z.regulator) : ℂ)

/-- Relative quotient. -/
def q [Algebra K M] (E : Points K) (D : Points M) : ℝ :=
  v D / v E ^ Module.finrank K M

/-- Recovery parameter from twist over K itself. -/
def parameter (E D : Points K) (d : K) : ℝ :=
  Real.sqrt |(Algebra.norm ℚ d : ℝ)| * v D / v E

/-! ## Independence: lists of values -/

/-- A twist of E over any finite extension (including trivial extensions and twists). -/
structure Sample (E : Points K) where
  L : Type
  [field : Field L]
  [nf : NumberField L]
  [alg : Algebra K L]
  a : L
  D : Points L
  twist : Twist (E.over L) D a

attribute [scoped instance] Sample.field Sample.nf Sample.alg

variable {E : Points K}

def Sample.value (x : Sample E) : ℂ := v x.D

def Sample.relative (x : Sample E) : ℂ := q E x.D

abbrev Qbar := ↥(algebraicClosure ℚ ℂ)

def values (E : Points K) :=
  IntermediateField.adjoin Qbar (Set.range (Sample.value (E := E)))

def relatives (E : Points K) :=
  IntermediateField.adjoin Qbar (Set.range (Sample.relative (E := E)))

/-- Field using only untwisted quadratic base-change quotients. -/
def quadratic (E : Points K) :=
  IntermediateField.adjoin Qbar {z : ℂ |
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra K L),
      Module.finrank K L = 2 ∧ z = q E (E.over L)}

/-- Quadratic extension in which exactly one specified real place goes complex. -/
def SingleQuadratic (w : RealPlace K) (L : Type) [Field L] [Algebra K L] : Prop :=
  Module.finrank K L = 2 ∧
  ∀ u : RealPlace K,
    (¬ ∃ w' : RealPlace L, w'.val.comap (algebraMap K L) = u.val) ↔ u = w

/-- Single-place twist quotient or single-place quadratic base-change quotient. -/
def Generator (E : Points K) (w : RealPlace K) (z : ℂ) : Prop :=
  (∃ (d : K) (D : Points K), Single w d ∧ Twist E D d ∧ z = q E D) ∨
  (∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra K L),
    SingleQuadratic w L ∧ z = q E (E.over L))

/-- One real place per non-CM complex isogeny class among the real conjugates.
(CM applies simultaneously to all conjugates.) -/
def Representatives (E : Points K) (S : Set (RealPlace K)) : Prop :=
  (CM E → S = ∅) ∧
  (¬ CM E → ∀ w, ∃! u : S, Related (real E u) (real E w))

open scoped Classical in
/-- The sign for a pair of real conjugates in the non-CM case,
zero if unrelated. -/
def sign (E : Points K) (u w : RealPlace K) : ℤ :=
  if HasEigen (real E u) (real E w) 1 then 1
  else if HasEigen (real E u) (real E w) (-1) then -1 else 0

/-- Place count: complex or negative-twist real. -/
def Sample.count (x : Sample E) (w : RealPlace K) : ℕ :=
  Nat.card {w' : InfinitePlace x.L //
    w'.comap (algebraMap K _) = w.val ∧
    (∀ h : w'.IsReal, realMap ⟨w', h⟩ x.a < 0)}

/-- Signed place-count row. -/
def Sample.row (x : Sample E) (S : Set (RealPlace K)) (u : S) : ℚ :=
  ∑ᶠ w, (sign E u w : ℚ) * x.count w

/-- And with extra field-degree column. -/
def Sample.valueRow (x : Sample E) (S : Set (RealPlace K)) : Option S → ℚ
  | some u => x.row S u
  | none => Module.finrank K x.L

/-- Rank rule on a list of numbers. -/
def RankRule {I J : Type} (z : I → ℂ) (row : I → J → ℚ) : Prop :=
  Algebra.trdeg Qbar (IntermediateField.adjoin Qbar (Set.range z)) =
    Module.rank ℚ (Submodule.span ℚ (Set.range row))

/-! ## Results -/

structure Rankings (E : Points K) (S : Set (RealPlace K)) : Prop where
  generate (z : S → ℂ) : (∀ u : S, Generator E u (z u)) →
    AlgebraicIndependent Qbar z ∧
    relatives E = IntermediateField.adjoin Qbar (Set.range z)
  trdeg : Algebra.trdeg Qbar (relatives E) = Nat.card S
  relative {I : Type} [Finite I] (x : I → Sample E) :
    RankRule (fun i => (x i).relative) (fun i => (x i).row S)
  absolute {I : Type} [Finite I] (x : I → Sample E) :
    RankRule (fun i => (x i).value) (fun i => (x i).valueRow S)

structure Report (E : Points K) : Prop where
  -- Setup & meaning of v
  footing : Footing E
  positive : 0 < v E
  value (X : Arithmetic E) :
    v E = X.B / X.Z.regulator ∧ 0 < X.Z.regulator
  relative : ∃ c : ℝ, PositiveValue E c ∧ ∀ x : Sample E,
    PositiveValue x.D (q E x.D * c ^ Module.finrank K x.L)
  base (L : Type) [Field L] [Algebra K L] :
    Twist (E.over L) (E.over L) 1
  real_curve (w : RealPlace K) : Elliptic (real E w)
  twist (a : K) : a ≠ 0 → ∃ D, Twist E D a
  single (w : RealPlace K) : ∃ d, d ≠ 0 ∧ Single w d
  singleQuadratic (w : RealPlace K) :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra K L),
      SingleQuadratic w L
  -- Recovery
  recover (w : RealPlace K) {d D} : Single w d → Twist E D d →
    ∃ b : (real E w).LieBasis 1, Frame b (parameter E D d)
  cm (w : RealPlace K) (b : (real E w).LieBasis 1) (s : ℝ) : Frame b s →
    (CM E ↔ IsRat (s ^ 2)) ∧ (CM E ↔ IsAlgebraic ℚ s)
  -- Independence, relative and absolute
  related : Equivalence (fun u w => Related (real E u) (real E w))
  signs (u w : RealPlace K) : ¬ CM E → Related (real E u) (real E w) →
    (sign E u w = 1 ∨ sign E u w = -1) ∧
    ∀ f : HomC (real E u) (real E w), Eigen f (sign E u w)
  representatives : ∃ S, Representatives E S
  ranking (S) : Representatives E S → Rankings E S
  quadratic_eq : quadratic E = relatives E
  transcendence : Transcendental (relatives E) (v E : ℂ)
  values_eq : values E = relatives E ⊔ IntermediateField.adjoin Qbar {(v E : ℂ)}

structure Theorem : Prop where
  hom {A B : Points ℝ} {b : A.LieBasis 1} {s : ℝ} {c : B.LieBasis 1} {t : ℝ} :
    Elliptic A → Elliptic B → Frame b s → Frame c t → HomReport b s c t
  rectangle {A : Points ℝ} {b : A.LieBasis 1} {s : ℝ} :
    Elliptic A → Frame b s →
    (∃ B, Rectangle B s) ∧ (∀ B, Rectangle B s → RelatedReal B A)
  curves {F : Type} [Field F] [NumberField F] {A : Points F} :
    Elliptic A → Report A

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ratio

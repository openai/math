module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Ops.Badge
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.BoundedArray.BoundedArray
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ArchSectorDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Ops.WeightDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.FormalDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.ControlDefs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Ops.Weight.WeightCost
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Basic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCatShape


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie

local notation "Ω" => AlgebraicClosure ℚ
variable {p : Nat.Primes}

/-- Functions constant at finite level on the archimedean sectors. -/
abbrev Sect (M : Type*) := LocallyConstant ArchSector M

/-- Action of algebraic scalars on an arithmetic projective, including its
formal (bounded-denominator) lifts and its archimedean sector scalars.
Mapped unit should be the defining idempotent; the maps needn't preserve 1 of
the full matrix rings. -/
structure ScalarAction (A R : Type*) [Ring A] [Ring R] [Algebra ℚ A] [Algebra ℝ R] (s : Log.Shape) where
  arith : Formal →ₙₐ[ℚ] Matrix s s A
  theta : Sect ℂ →ₙₐ[ℝ] Matrix s s R

namespace ScalarAction

variable {A R : Type*} [Ring A] [Ring R] [Algebra ℚ A] [Algebra ℝ R] {s : Log.Shape}
  (act : ScalarAction A R s)

/-- Canonical arithmetic scalar action. -/
def alpha : Ω →ₙₐ[ℚ] Matrix s s A :=
  act.arith.comp (Formal.canon : Ω →ₙₐ[ℚ] Formal)

/-- The complex scalars (constant sectors). -/
def complex : ℂ →ₙₐ[ℝ] Matrix s s R :=
  act.theta.comp (IsScalarTower.toAlgHom ℝ ℂ (Sect ℂ) : ℂ →ₙₐ[ℝ] Sect ℂ)

end ScalarAction

/-- Minimal fixed-band data shared with the path argument.
`s` presents the scalar band; `x` can present the coefficient band **at lower
cutoff**. Thus `psi` is Ψ *after* transition, given as rows in the Betti
coordinates; dually `beta` is given as columns. -/
structure PathBand (O : Ops p) (V : Shape) where
  s : Log.Shape
  x : Log.Shape
  cut : Matrix s s O.A
  beta : V → Matrix x s O.F
  psi : V → Matrix s x O.R
  support : Subalgebra ℚ O.A
  act : ScalarAction O.A O.R s

namespace PathBand

variable {O : Ops p} {V : Shape} (B : PathBand O V)

/-- Scalar action and its formal lifts have the stated agreements and bounds on this band.
Support applies to the arithmetic operators; real support not needed for columns.
-/
structure ScalarLaws : Prop where
  cut_eq : B.cut = B.act.arith 1
  support (z) : Entries (B.support : Set O.A) (B.act.arith z)
  theta_eval (z : Ω) : B.act.theta (ArchSector.eval z) = O.Rm (B.act.alpha z)
  theta_commute (φ z) : Commute (B.act.theta φ) (O.Rm (B.act.arith z))
  lift_clear {ι : Type} (z : ι → Ω) (h : Common.BoundedArray.IsBounded z) :
    O.AClear (fun i => B.act.arith (Formal.lift (z i)))
  lift_tame {ι : Type} (z : ι → Ω) (h : Common.BoundedArray.IsBounded z) :
    O.Tame (fun _ => 0) (fun i => O.Rm (B.act.arith (Formal.lift (z i))))
  theta_tame {ι : Type} (φ : ι → Sect ℂ) (C : ℝ) (h : ∀ i γ, ‖φ i γ‖ ≤ C) :
    O.Tame (fun _ => 0) (fun i => B.act.theta (φ i))

/-- One table of labeled projectors (restricting to eligible points).
The patch system may vary by sector; both tables of one bridge use
the same patch tag set. -/
structure Table (patch : Log.Shape) where
  idx : Log.Shape
  M : idx → Matrix B.s B.s O.A
  tag : idx → Sect patch
  lam : idx → V → ℤ
  u : idx → Sect (V → ℤ)

variable {B}

/-- A pair of initial/final tables and one bridge mask. -/
structure Chunk (B : PathBand O V) where
  patch : Log.Shape
  a : Table B patch
  b : Table B patch
  c : Matrix B.s B.s O.A

/-- Two pairs of initial/final tables, with their joint arithmetic path column. -/
structure Trial (B : PathBand O V) where
  pieces : Bool → Chunk B
  X : Matrix B.x B.s O.A

/-- Good mask: support, p-denominator, compatibility with cut and scalars. -/
structure GoodMask (B : PathBand O V) (d : ℕ) (m : Matrix B.s B.s O.A) : Prop where
  support : Entries (B.support : Set O.A) m
  tower : O.FI (d • O.Fm m)
  cut_left : B.cut * m = m
  cut_right : m * B.cut = m
  arith (z) : Commute m (B.act.arith z)
  theta (φ) : Commute (O.Rm m) (B.act.theta φ)

namespace Table

variable {patch : Log.Shape} (a : Table B patch)

/-- Sectorwise weighted mask on the band. -/
def real (φ : a.idx → Sect ℂ) : Matrix B.s B.s O.R :=
  ∑ i, B.act.theta (φ i) * O.Rm (a.M i)

structure Good (d : ℕ) : Prop where
  mask (i : a.idx) : B.GoodMask d (a.M i)
  mul (i j : a.idx) : a.M i * a.M j = if i = j then a.M i else 0

end Table

namespace Chunk

variable (P : Chunk B)

/-- Difference of labels on a pair. -/
def lam (i : P.a.idx) (j : P.b.idx) : V → ℤ :=
  P.b.lam j - P.a.lam i

/-- Difference of sectorwise labels on a pair. -/
def u (i : P.a.idx) (j : P.b.idx) : Sect (V → ℤ) :=
  P.b.u j - P.a.u i

def term (i : P.a.idx) (j : P.b.idx) : Matrix B.s B.s O.A :=
  P.a.M i * P.b.M j * P.c

end Chunk

namespace Trial

variable (t : Trial B)

def atP : Matrix B.x B.s O.F :=
  ∑ σ, ∑ i, ∑ j, (∑ l, (t.pieces σ).lam i j l • B.beta l) *
    O.Fm ((t.pieces σ).term i j)

def atInf (v : V) : Matrix B.s B.s O.R :=
  ∑ σ, ∑ i, ∑ j, B.act.theta (((t.pieces σ).u i j).map fun x => x v) *
    O.Rm ((t.pieces σ).term i j)

end Trial

/-- Abstract part of the path-label semantics supplied by the geometry.

* `left`: labels of the initial points have boundary 0.
* `right`: labels of final points have boundary that of the input vector v.
* `translate`: u keeps the boundary and is congruent, at division level
  m, to the transform by γ. We can use equivalently that the corresponding
  division point of label u at that boundary is the γ-translate.
-/
structure LabelRules (V : Shape) where
  left : (V → ℤ) → Prop
  right : (V → ℤ) → (V → ℤ) → Prop
  translate : ℕ → ArchSector → (V → ℤ) → (V → ℤ) → Prop

/-- Bound on **individual** short vectors (440 in the geometric box size). -/
def stencil (n : ℕ) : ℝ := Real.exp (Real.log n ^ 4) ^ 441

lemma stencil_ge (n) : 1 ≤ stencil n :=
  one_le_pow₀ (Real.one_le_exp (by positivity))

def Grown (p : Nat.Primes) (n : ℕ) : Prop :=
  (2 * stencil n)^10 ≤ (mord p n : ℝ)

/-- Uniform output on one of the two tables in a chunk. -/
structure OnTable {I : Type} {patch : I → Log.Shape}
    (d : ℕ) (n : I → ℕ) (a : ∀ i, Table B (patch i)) : Prop where
  good (i) : (a i).Good d
  grown (i) : Grown p (n i)
  short (i j γ l) : |((a i).u j γ l : ℝ)| ≤ stencil (n i)
  size : Bound.Moderate (fun i => n i) (fun i => Fintype.card (a i).idx)
  clear : O.AClear (fun ij : Σ i, (a i).idx => (a ij.1).M ij.2)
  tame : O.Tame (fun _ => 0) (fun ij : Σ i, (a i).idx => O.Rm ((a ij.1).M ij.2))
  cheap (φ : ∀ i, (a i).idx → Sect ℂ) (h : ∀ i j γ, ‖φ i j γ‖ ≤ 1) :
    O.Cheap n (fun i => (a i).real (φ i))

structure OnChunk {I : Type}
    (rules : LabelRules V) (v : V → ℤ) (d k : ℕ)
    (n : I → ℕ) (c : I → Chunk B) : Prop where
  a : OnTable d n (fun i => (c i).a)
  b : OnTable d n (fun i => (c i).b)
  a_left (i j) : rules.left ((c i).a.lam j)
  b_right (i j) : rules.right v ((c i).b.lam j)
  coarse (i x y) : ∃ w : V → ℤ, (c i).lam x y = v + (p.val ^ k) • w
  translate (i x y γ) (samePatch : (c i).a.tag x γ = (c i).b.tag y γ) :
    rules.translate (mord p (n i)) γ ((c i).lam x y) ((c i).u x y γ)
  transfer (φ : ∀ i, Sect ((c i).patch → ℂ))
      (f : ∀ i, (c i).a.idx → Sect ℂ)
      (g : ∀ i, (c i).b.idx → Sect ℂ)
      (h : ∀ i γ tag, ‖φ i γ tag‖ ≤ 1)
      (hf : ∀ i x γ, f i x γ = φ i γ ((c i).a.tag x γ))
      (hg : ∀ i y γ, g i y γ = φ i γ ((c i).b.tag y γ)) :
    O.Ultra n (fun i =>
      (c i).a.real (f i) - (c i).a.real 1 * (c i).b.real (g i))
  c_good (i) : B.GoodMask d (c i).c
  c_clear : O.AClear (fun i => (c i).c)
  c_tame : O.Tame (fun _ => 0) (fun i => O.Rm (c i).c)

/-- Column statement for a fixed input vector v, coarse exponent k, and varying n. -/
structure OnTrial {I : Type}
    (rules : LabelRules V) (v : V → ℤ) (d k : ℕ)
    (n : I → ℕ) (t : I → Trial B) : Prop where
  chunk (σ) : OnChunk rules v d k n (fun i => (t i).pieces σ)
  sum_term (i) : ∑ σ, ∑ x, ∑ y, ((t i).pieces σ).term x y = B.cut
  support (i) : Entries (B.support : Set O.A) (t i).X
  clear : O.AClear (fun i => (t i).X)
  tame : O.Tame (fun i => Bound.ell (n i)) (fun i => O.Rm (t i).X)
  finite_error : O.Brief n (fun i => O.Fm (t i).X - (t i).atP)
  real_error (l : V) :
    O.Tiny n (fun i => B.psi l * O.Rm (t i).X - (t i).atInf l)

/-- Full column output. d, a tower clearing for the masks, comes **before**
the choice of k. All other global clearings and estimates in `OnTrial`
may depend on v and k. -/
def Ready (B : PathBand O V) (rules : LabelRules V) : Prop :=
  B.ScalarLaws ∧
  ∃ d : ℕ, 0 < d ∧ ∀ v : V → ℤ, ∀ᶠ k in Filter.atTop,
    ∃ N, ∀ (I : Type) (n : I → ℕ), (∀ i, N ≤ n i) →
      ∃ t : I → Trial B, OnTrial rules v d k n t

variable {I : Type} {patch : I → Log.Shape} {rules : LabelRules V}
  {v : V → ℤ} {d k : ℕ} {n : I → ℕ}

lemma OnTable.u_le {a : ∀ i, Table B (patch i)} (h : OnTable d n a)
    (i j γ l) : |(a i).u j γ l| ≤ (mord p (n i) : ℤ)^2 := by
  have w : stencil (n i) ≤ (2 * stencil (n i))^10 := by
    have := stencil_ge (n i)
    exact le_trans (by linarith) (le_self_pow₀ (by linarith) (by decide))
  have b := (h.short i j γ l).trans (w.trans (h.grown i))
  have m : (mord p (n i) : ℝ) ≤ (mord p (n i) : ℝ)^2 :=
    le_self_pow₀ (by exact_mod_cast mord_pos ..) (by decide)
  exact_mod_cast b.trans m

lemma OnChunk.short {c : I → Chunk B} (h : OnChunk rules v d k n c)
    (i x y γ l) : |(c i).u x y γ l|^10 ≤ (mord p (n i) : ℤ) := by
  have z : |((c i).u x y γ l : ℝ)| ≤ 2 * stencil (n i) := by
    rw [Chunk.u, LocallyConstant.sub_apply, Pi.sub_apply, Int.cast_sub, two_mul]
    exact (abs_sub _ _).trans (add_le_add (h.b.short ..) (h.a.short ..))
  exact_mod_cast (pow_le_pow_left₀ (abs_nonneg _) z 10).trans (h.a.grown i)

lemma OnTrial.cheap [O.Laws] {t : I → Trial B} (h : OnTrial rules v d k n t) :
    O.Cheap n (fun i => O.Rm (t i).X) :=
  h.tame.cheap _ (.refl _)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.PathBand

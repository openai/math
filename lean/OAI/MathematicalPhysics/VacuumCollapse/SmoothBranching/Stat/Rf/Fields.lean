module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.Cells
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.Ledger
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.WickCross

/-!
# Rf statistical fields

* `pieces`, realization by Wick evaluation with pieces kept separate.
* `Sys.fieldRhs`, evolution right hand side for the arrays `Blocks`.
* `IsFields`, trajectories.
* Continuity, capping, reality, differentiation, realization to `RunPieces`.

## Nodes

Source terms in the statistical evolution equations (Rf3–4, Rf7–8),
split into homogeneous Wick degrees. This includes the Wick contractions.
The linear terms, including the potentials, are handled separately.

Schematically (with `+` and `-` frequency projections at 0.97 for Z,
`high` at 0.46) the sources are

* A: zero,
* Z: `high (Q(A,A) + 3 C(f,A,A))`, with the constant-chaos term removed,
* H: `2 Q(A,Z⁻)`,
* V: `high (2 Q(A,Z⁺) + C(A,A,A))`,
* W: `2 Q(Z⁻,H)`.

We will also need some "side" nodes for verifying the bill. These are the
low outputs omitted in Z, V, plus selected terms of `2 Q(A,H+V)` projected
low at 0.6.

Compared to Rf4:
* We need not label Z or V (there, B_S) by a dyadic index inside the fields.
  And instead of adding Z_i by index compared to a₁N or a₂N, split Z spectrally
  at `N^0.97`.
* In place of buffers with advancing upper cutoffs, we use external scale
  estimates and a global Galerkin cap.
* We have two potential flavors: A,H use hard and the others soft, as in
  `Piece.flavor`. W in the estimates is permitted to occupy the soft band.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open Micro Ultra Set

namespace Slab

set_option backward.isDefEq.respectTransparency.types false in
inductive Side | one | two | three | four
  deriving DecidableEq, Fintype

namespace Side

@[instance_reducible] def lbl : Side → Type → Type
  | one, K => K
  | two, K => K × K
  | three, K => K × K × K
  | four, K => K × K × K × K

variable {K : Type}

instance (b : Side) [Fintype K] : Fintype (b.lbl K) :=
  match b with
  | one => (inferInstance : Fintype K)
  | two => (inferInstance : Fintype (K × K))
  | three => (inferInstance : Fintype (K × K × K))
  | four => (inferInstance : Fintype (K × K × K × K))

def deg : Side → ℕ | one => 1 | two => 2 | three => 3 | four => 4

def slots (b : Side) : b.lbl K ≃ (Fin b.deg → K) :=
  match b with
  | one => slots1
  | two => slots2
  | three => slots3
  | four => slots4

abbrev wick {E : Type} [AddCommMonoid E] [Module ℝ E]
    (b : Side) [Fintype K] (g : K → ℝ) : (b.lbl K → E) →ₗ[ℝ] E :=
  wickEval b.slots g

set_option backward.isDefEq.respectTransparency.types false in
theorem sum {M : Type*} [AddCommMonoid M] (f : Side → M) :
    ∑ b, f b = f .one + f .two + f .three + f .four := by
  rw [show Finset.univ (α := Side) = {.one, .two, .three, .four} from by decide]
  simp (disch := decide) only [Finset.sum_insert, Finset.sum_singleton, add_assoc]

end Side

scoped instance (priority := 450) (b : Side) {K : Hy Type} [Testable K] :
    Testable (b.lbl K) := by
  cases b <;> unfold Side.lbl <;> exact inferInstance

/-- Data for evaluating the nodes, including the fields and the
(hard-low) coefficient f. -/
structure Snapshot (I K : Type) (X : Indices) where
  s : Sys I X
  N : ℝ
  t : ℝ
  f : FSeq 3 I
  F : Blocks I K

variable {I K : Type} {X : Indices}

/-- A frequency split on a field or a node. -/
inductive Cut
  | full
  | low (e : ℝ) (h : 0 ≤ e)
  | high (e : ℝ) (h : 0 ≤ e)

namespace Cut

def op (c : Cut) (N : ℝ) : FOp 3 I I :=
  match c with
  | full => LinearMap.id
  | low e _ => lpLow (N ^ e)
  | high e _ => LinearMap.id - lpLow (N ^ e)

abbrev minusZ := low 0.97 (by norm_num)
abbrev plusZ := high 0.97 (by norm_num)
abbrev lo := low 0.46 (by norm_num)
abbrev hi := high 0.46 (by norm_num)
abbrev residual := low 0.60 (by norm_num)

theorem op_full (N : ℝ) (v : FSeq 3 I) : full.op N v = v := rfl

theorem op_add {e : ℝ} (h : 0 ≤ e) (N : ℝ) (v : FSeq 3 I) :
    (high e h).op N v + (low e h).op N v = v :=
  sub_add_cancel v (lpLow (N ^ e) v)

end Cut

namespace Snapshot

variable (n : Snapshot I K X)

abbrev Q := n.s.q n.N n.t
abbrev C := n.s.c n.N n.t
abbrev A := n.F .a

abbrev pair {B D : Type} (v : B → FSeq 3 I) (w : D → FSeq 3 I) :=
  fun i j => n.Q (v i) (w j)

abbrev minus (i : K × K) := Cut.minusZ.op n.N (n.F .z i)
abbrev plus (i : K × K) := Cut.plusZ.op n.N (n.F .z i)

/-! ## Source nodes (prior to any high pass on the output) -/

def z : K × K → FSeq 3 I :=
  cross11₂ (n.pair n.A n.A) +
    (3 : ℝ) • cross11₂ (fun i j => n.C n.f (n.A i) (n.A j))

def h3 : K × K × K → FSeq 3 I :=
  (2 : ℝ) • cross12₃ (n.pair n.A n.minus)

def v3 : K × K × K → FSeq 3 I :=
  (2 : ℝ) • cross12₃ (n.pair n.A n.plus) +
    fun k => n.C (n.A k.1) (n.A k.2.1) (n.A k.2.2)

def w5 : K × K × K × K × K → FSeq 3 I :=
  (2 : ℝ) • cross23₅ (n.pair n.minus (n.F .h3))

section
variable [Fintype K]

def h1 : K → FSeq 3 I :=
  (2 : ℝ) • cross12₁ (n.pair n.A n.minus)

def v1 : K → FSeq 3 I :=
  (2 : ℝ) • cross12₁ (n.pair n.A n.plus) +
    (3 : ℝ) • (fun i => ∑ j, n.C (n.A i) (n.A j) (n.A j))

def w1 : K → FSeq 3 I :=
  (2 : ℝ) • (
    cross12₁ (n.pair (n.F .h1) n.minus) +
    cross23₁ (n.pair n.minus (n.F .h3)))

def w3 : K × K × K → FSeq 3 I :=
  (2 : ℝ) • (
    cross12₃ (n.pair (n.F .h1) n.minus) +
    cross23₃ (n.pair n.minus (n.F .h3)))

end

abbrev select {J : Type} (c : Cut) (v : J → FSeq 3 I) :=
  fun i => c.op n.N (v i)

/-- Field sources. -/
def source [Fintype K] : Blocks I K :=
  Blocks.mk 0 (n.select .hi n.z) n.h1 n.h3
    (n.select .hi n.v1) (n.select .hi n.v3)
    n.w1 n.w3 n.w5

/-! ## More terms of the bill -/

def cross2 [Fintype K] : K × K → FSeq 3 I :=
  (2 : ℝ) • (
    cross11₂ (n.pair n.A (n.F .h1)) +
    cross13₂rest (n.pair n.A (n.F .h3)) +
    cross11₂ (n.pair n.A (n.F .v1)) +
    cross13₂head (n.pair n.A (n.F .v3)) +
    cross13₂rest (n.pair n.A (n.F .v3)))

def cross4 : K × K × K × K → FSeq 3 I :=
  (2 : ℝ) • (
    cross13₄ (n.pair n.A (n.F .h3)) +
    cross13₄ (n.pair n.A (n.F .v3)))

/--
Low outputs omitted in `source` and low cross terms between A and H,V.
Excludes the means and the contraction on the single slot of H³.
-/
def side [Fintype K] : (b : Side) → b.lbl K → FSeq 3 I
  | .one => n.select .lo n.v1
  | .two => n.select .lo n.z + n.select .residual n.cross2
  | .three => n.select .lo n.v3
  | .four => n.select .residual n.cross4

end Snapshot

/-! ## A structural lemma

To help with continuity, capping, stability etc., we give a generic way
to propagate a property to the nodes. The extra index type `J` (on which
also K may depend) allows propagating external properties such as stability
up to a Tiny error; then take J = UIdx.
-/

section

variable {J Ω : Type} {K : J → Type} [∀ j, Fintype (K j)]

local notation "V" => J → Ω → FSeq 3 I

structure NodeStable (n : (j : J) → Ω → Snapshot I (K j) X)
    (P : (V) → Prop) : Prop where
  zero : P (fun _ _ => 0)
  add {v w : V} : P v → P w → P (fun j x => v j x + w j x)
  smul (r : ℝ) {v : V} : P v → P (fun j x => r • v j x)
  noise_sum {v : (j : J) → Ω → K j → FSeq 3 I} :
    (∀ k : (j : J) → K j, P (fun j x => v j x (k j))) →
    P (fun j x => ∑ k, v j x k)
  cut (c : Cut) {v : V} : P v → P (fun j x => c.op (n j x).N (v j x))
  q {v w : V} : P v → P w → P (fun j x => (n j x).Q (v j x) (w j x))
  c {u v w : V} : P u → P v → P w → P (fun j x => (n j x).C (u j x) (v j x) (w j x))
  f : P (fun j x => (n j x).f)
  field (b : Grade) (i : (j : J) → b.lbl (K j)) : P (fun j x => (n j x).F b (i j))

namespace NodeStable

variable {n : (j : J) → Ω → Snapshot I (K j) X} {P : (J → Ω → FSeq 3 I) → Prop}
  (s : NodeStable n P)
include s

theorem h1 (i : (j : J) → K j) : P (fun j x => (n j x).h1 (i j)) := by
  exact s.smul 2 (s.add
    (s.noise_sum fun k => s.q (s.field .a _) (s.cut .minusZ (s.field .z _)))
    (s.noise_sum fun k => s.q (s.field .a _) (s.cut .minusZ (s.field .z _))))

private theorem pair_sum {v : (j : J) → Ω → K j × K j → FSeq 3 I}
    (h : ∀ k : (j : J) → K j × K j, P (fun j x => v j x (k j))) :
    P (fun j x => ∑ k, v j x k) := by
  simp only [Fintype.sum_prod_type]
  exact s.noise_sum fun i => s.noise_sum fun k => h (fun j => (i j, k j))

private theorem minus (i : (j : J) → K j × K j) : P (fun j x => (n j x).minus (i j)) :=
  s.cut .minusZ (s.field .z i)

private theorem plus (i : (j : J) → K j × K j) : P (fun j x => (n j x).plus (i j)) :=
  s.cut .plusZ (s.field .z i)

theorem z (i : (j : J) → K j × K j) : P (fun j x => (n j x).z (i j)) :=
  s.add (s.q (s.field .a _) (s.field .a _))
    (s.smul 3 (s.c s.f (s.field .a _) (s.field .a _)))

theorem h3 (i : (j : J) → K j × K j × K j) : P (fun j x => (n j x).h3 (i j)) :=
  s.smul 2 (s.q (s.field .a _) (s.minus _))

theorem v3 (i : (j : J) → K j × K j × K j) : P (fun j x => (n j x).v3 (i j)) :=
  s.add (s.smul 2 (s.q (s.field .a _) (s.plus _)))
    (s.c (s.field .a _) (s.field .a _) (s.field .a _))

theorem v1 (i : (j : J) → K j) : P (fun j x => (n j x).v1 (i j)) :=
  s.add
    (s.smul 2 (s.add
      (s.noise_sum fun k => s.q (s.field .a k) (s.plus _))
      (s.noise_sum fun k => s.q (s.field .a k) (s.plus _))))
    (s.smul 3 (s.noise_sum fun k => s.c (s.field .a i) (s.field .a k) (s.field .a k)))

theorem w5 (i : (j : J) → K j × K j × K j × K j × K j) :
    P (fun j x => (n j x).w5 (i j)) :=
  s.smul 2 (s.q (s.minus _) (s.field .h3 _))

theorem w1 (i : (j : J) → K j) : P (fun j x => (n j x).w1 (i j)) := by
  refine s.smul 2 (s.add (s.add ?_ ?_) ?_)
  · exact s.noise_sum fun k => s.q (s.field .h1 k) (s.minus _)
  · exact s.noise_sum fun k => s.q (s.field .h1 k) (s.minus _)
  iterate 5 apply s.add
  all_goals exact s.pair_sum fun k => s.q (s.minus k) (s.field .h3 _)

theorem w3 (i : (j : J) → K j × K j × K j) : P (fun j x => (n j x).w3 (i j)) := by
  refine s.smul 2 (s.add (s.q (s.field .h1 _) (s.minus _)) ?_)
  iterate 5 apply s.add
  all_goals exact s.noise_sum fun _ => s.q (s.minus _) (s.field .h3 _)

theorem source (b : Grade) (i : (j : J) → b.lbl (K j)) :
    P (fun j x => (n j x).source b (i j)) := by
  cases b
  · exact s.zero
  · exact s.cut .hi (s.z i)
  · exact s.h1 i
  · exact s.h3 i
  · exact s.cut .hi (s.v1 i)
  · exact s.cut .hi (s.v3 i)
  · exact s.w1 i
  · exact s.w3 i
  · exact s.w5 i

theorem cross4 (i : (j : J) → K j × K j × K j × K j) :
    P (fun j x => (n j x).cross4 (i j)) :=
  s.smul 2 (s.add (s.q (s.field .a _) (s.field .h3 _))
    (s.q (s.field .a _) (s.field .v3 _)))

theorem cross2 (i : (j : J) → K j × K j) :
    P (fun j x => (n j x).cross2 (i j)) := by
  apply s.smul 2
  iterate 4 apply s.add
  · exact s.q (s.field .a _) (s.field .h1 _)
  · apply s.add <;> exact s.noise_sum fun k => s.q (s.field .a k) (s.field .h3 _)
  · exact s.q (s.field .a _) (s.field .v1 _)
  · exact s.noise_sum fun k => s.q (s.field .a k) (s.field .v3 _)
  · apply s.add <;> exact s.noise_sum fun k => s.q (s.field .a k) (s.field .v3 _)

theorem side (b : Side) (i : (j : J) → b.lbl (K j)) :
    P (fun j x => (n j x).side b (i j)) := by
  cases b
  · exact s.cut .lo (s.v1 i)
  · exact s.add (s.cut .lo (s.z i)) (s.cut .residual (s.cross2 i))
  · exact s.cut .lo (s.v3 i)
  · exact s.cut .residual (s.cross4 i)

end NodeStable

end

/-! ## Properties of cuts -/

namespace Cut

def sym (c : Cut) (N : ℝ) (ξ : V 3) : ℝ :=
  match c with
  | full => 1
  | low e _ => lpLowSym (N ^ e) ξ
  | high e _ => 1 - lpLowSym (N ^ e) ξ

variable (c : Cut) (N : ℝ)

theorem op_apply (x : FSeq 3 I) (k : Λ 3 × I) :
    c.op N x k = ↑(c.sym N (freq k.1)) * x k := by
  cases c
  · rw [op_full, sym, Complex.ofReal_one, one_mul]
  · exact lpLow_apply ..
  · rw [sym, Complex.ofReal_sub, sub_mul, Complex.ofReal_one, one_mul, ← lpLow_apply]
    rfl

theorem diag :
    c.op (I := I) N = diagOp fun k => ↑(c.sym N (freq k.1)) :=
  LinearMap.ext fun x => funext (op_apply c N x)

theorem abs_sym_le_one (ξ : V 3) : |c.sym N ξ| ≤ 1 := by
  cases c <;> unfold sym
  · exact abs_one.le
  · rw [abs_of_nonneg (lpLowSym_nonneg ..)]
    exact lpLowSym_le_one ..
  · rw [abs_of_nonneg (sub_nonneg.mpr (lpLowSym_le_one ..))]
    exact sub_le_self _ (lpLowSym_nonneg ..)

theorem supported {S : Set (Λ 3 × I)} {x : FSeq 3 I} (h : Supported S x) :
    Supported S (c.op N x) := by
  rw [diag]
  exact h.diag _

theorem realOp : RealOp (I := I) (c.op N) := by
  intro x
  cases c with
  | full => rfl
  | low => exact vflipConj_lpLow ..
  | high e _ =>
    rw [op, LinearMap.sub_apply, map_sub, vflipConj_lpLow]
    rfl

theorem continuous : Continuous (c.op (I := I) N) := by
  apply continuous_pi
  intro k
  simp only [op_apply]
  exact continuous_const.mul (continuous_apply k)

end Cut

end Slab

/-! ## Realization -/

def Grade.piece : Grade → Piece
  | .a => .a
  | .z => .z
  | .h1 | .h3 => .h
  | .v1 | .v3 => .v
  | .w1 | .w3 | .w5 => .w

abbrev Grade.flavor (b : Grade) := b.piece.flavor

def Piece.grades (i : Piece) : Finset Grade :=
  Finset.univ.filter (·.piece = i)

theorem Piece.mem_grades {b : Grade} {i : Piece} : b ∈ i.grades ↔ b.piece = i := by
  simp [grades]

open Slab

variable {I K : Type} {X : Indices}

namespace Slab

theorem supported_real_smul (a : ℝ) {S : Set I} {u : Arr I} (h : Supported S u) :
    Supported S (a • u) :=
  fun j hj => by rw [Pi.smul_apply, h j hj, smul_zero]

theorem path_sum {J : Type} {s : Finset J} {D : Set ℝ} {x x' : J → ℝ → Arr I}
    (h : ∀ j ∈ s, PathDerivOn D (x j) (x' j)) :
    PathDerivOn D (fun t => ∑ j ∈ s, x j t) (fun t => ∑ j ∈ s, x' j t) := by
  intro i t ht
  simp only [Finset.sum_apply]
  exact .fun_sum fun j hj => h j hj i t ht

variable [Fintype K] {J : Type} [Fintype J] {d : ℕ} (e : J ≃ (Fin d → K)) (g : K → ℝ)

theorem supported_wick {S : Set I} {u : J → Arr I}
    (h : ∀ j, Supported S (u j)) :
    Supported S (wickEval e g u) := by
  rw [wickEval_apply]
  exact supported_sum fun j _ => supported_real_smul _ (h j)

theorem real_wick {u : J → FSeq 3 I}
    (h : ∀ j, vflipConj (u j) = u j) :
    vflipConj (wickEval e g u) = wickEval e g u := by
  simp only [map_wickEval, h]

theorem cont_wick {Ω : Type*} [TopologicalSpace Ω] {D : Set Ω} {u : Ω → J → Arr I}
    (h : ∀ j, ContinuousOn (u · j) D) :
    ContinuousOn (fun x => wickEval e g (u x)) D := by
  simp only [wickEval_apply]
  exact continuousOn_finsetSum _ fun j _ => (h j).const_smul (wickWeight g (e j))

theorem path_wick {D : Set ℝ} {u u' : ℝ → J → Arr I}
    (h : ∀ j, PathDerivOn D (u · j) (u' · j)) :
    PathDerivOn D (fun t => wickEval e g (u t)) (fun t => wickEval e g (u' t)) := by
  simp only [wickEval_apply]
  exact path_sum fun j _ i t ht => (h j i t ht).const_smul (wickWeight g (e j))

theorem map_wick {L : Type} (M : Op I L) (u : J → Arr I) :
    M (wickEval e g u) = wickEval e g (fun j => M (u j)) :=
  map_wickEval (M.restrictScalars ℝ) ..

end Slab

variable [Fintype K]

section Realization

variable (g : K → ℝ)

/-- The fields evaluated at noise g, grouped into pieces A,Z,H,V,W. -/
def pieces : Blocks I K →ₗ[ℝ] (Piece → FSeq 3 I) :=
  LinearMap.pi fun i => ∑ b ∈ i.grades, (b.wick g).comp (LinearMap.proj b)

theorem pieces_apply (F : Blocks I K) (i : Piece) :
    pieces g F i = ∑ b ∈ i.grades, b.wick g (F b) :=
  LinearMap.sum_apply ..

attribute [irreducible] pieces

theorem pieces_a (F : Blocks I K) :
    pieces g F .a = wick1 g (F .a) := by
  rw [pieces_apply, show Piece.a.grades = {.a} by decide]
  exact Finset.sum_singleton ..

theorem pieces_z (F : Blocks I K) :
    pieces g F .z = wick2 g (F .z) := by
  rw [pieces_apply, show Piece.z.grades = {.z} by decide]
  exact Finset.sum_singleton ..

theorem pieces_h (F : Blocks I K) :
    pieces g F .h = wick1 g (F .h1) + wick3 g (F .h3) := by
  rw [pieces_apply, show Piece.h.grades = {.h1, .h3} by decide]
  rw [Finset.sum_insert (by decide), Finset.sum_singleton]
  rfl

theorem pieces_v (F : Blocks I K) :
    pieces g F .v = wick1 g (F .v1) + wick3 g (F .v3) := by
  rw [pieces_apply, show Piece.v.grades = {.v1, .v3} by decide]
  rw [Finset.sum_insert (by decide), Finset.sum_singleton]
  rfl

theorem pieces_w (F : Blocks I K) :
    pieces g F .w = wick1 g (F .w1) + wick3 g (F .w3) + wick5 g (F .w5) := by
  rw [pieces_apply, show Piece.w.grades = {.w1, .w3, .w5} by decide]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton, ← add_assoc]
  rfl

theorem combine_pieces (F : Blocks I K) : combine (pieces g F) = value g F := by
  rw [combine_apply, value_apply]
  simp only [pieces_apply]
  exact Finset.sum_fiberwise ..

theorem real_pieces {F : Blocks I K}
    (h : ∀ b k, vflipConj (F b k) = F b k) (i : Piece) :
    vflipConj (pieces g F i) = pieces g F i := by
  rw [pieces_apply, map_sum]
  exact Finset.sum_congr rfl fun b _ => real_wick _ _ (h b)

theorem supported_pieces {F : Blocks I K} {S : Set (Λ 3 × I)}
    (h : ∀ b k, Supported S (F b k)) (i : Piece) : Supported S (pieces g F i) := by
  rw [pieces_apply]
  exact supported_sum fun b _ => supported_wick _ _ (h b)

/-- Commutation with a spatial operator that can depend on the piece. -/
theorem pieces_map {J : Type} (L : Piece → FOp 3 I J) (F : Blocks I K) (i : Piece) :
    pieces g (fun b k => L b.piece (F b k)) i = L i (pieces g F i) := by
  rw [pieces_apply, pieces_apply, map_sum]
  refine Finset.sum_congr rfl fun b hb => ?_
  rw [Piece.mem_grades.mp hb]
  exact (map_wick ..).symm

theorem continuous_pieces : Continuous (pieces (I := I) g) := by
  apply continuous_pi
  intro i
  apply continuousOn_univ.mp
  simp only [pieces_apply]
  refine continuousOn_finsetSum _ fun b _ => cont_wick _ _ fun k => ?_
  exact ((continuous_apply k).comp (continuous_apply b)).continuousOn

variable {D : Set ℝ} {F F' : ℝ → Blocks I K}

theorem path_pieces (h : ∀ b k, PathDerivOn D (F · b k) (F' · b k)) (i : Piece) :
    PathDerivOn D (fun t => pieces g (F t) i) (fun t => pieces g (F' t) i) := by
  simp only [pieces_apply]
  exact path_sum fun b _ => path_wick _ _ (h b)

theorem path_value (h : ∀ b k, PathDerivOn D (F · b k) (F' · b k)) :
    PathDerivOn D (fun t => value g (F t)) (fun t => value g (F' t)) := by
  simp only [value_apply]
  exact path_sum fun b _ => path_wick _ _ (h b)

/-! ### Singletons -/

theorem hSingle_add (F G : Blocks I K) : hSingle g (F + G) = hSingle g F + hSingle g G := by
  funext i
  rw [Pi.add_apply, hSingle, hSingle, hSingle, add_add_add_comm (F .h1 i), ← map_add]
  rfl

theorem hSingle_map {J : Type} (L : Piece → FOp 3 I J) (F : Blocks I K) (i : K) :
    hSingle g (fun b k => L b.piece (F b k)) i = L .h (hSingle g F i) := by
  rw [hSingle, hSingle, map_add]
  exact congrArg (L .h (F .h1 i) + ·) (map_wick ..).symm

theorem supported_hSingle {S : Set (Λ 3 × I)} {F : Blocks I K}
    (h : ∀ b k, Supported S (F b k)) (i : K) : Supported S (hSingle g F i) :=
  (h .h1 i).add (supported_wick _ _ fun _ => h .h3 _)

theorem real_hSingle {F : Blocks I K} (h : ∀ b k, vflipConj (F b k) = F b k) (i : K) :
    vflipConj (hSingle g F i) = hSingle g F i := by
  rw [hSingle, map_add, h]
  exact congrArg (F .h1 i + ·) (real_wick _ _ fun _ => h _ _)

theorem continuous_hSingle : Continuous (hSingle (I := I) g) := by
  have h (b : Grade) (k) : Continuous (fun F : Blocks I K => F b k) :=
    (continuous_apply k).comp (continuous_apply b)
  refine continuous_pi fun i => (h .h1 i).add (continuousOn_univ.mp ?_)
  exact cont_wick _ _ fun _ => (h _ _).continuousOn

theorem path_hSingle (h : ∀ b k, PathDerivOn D (F · b k) (F' · b k)) (i : K) :
    PathDerivOn D (fun t => hSingle g (F t) i) (fun t => hSingle g (F' t) i) :=
  (h .h1 i).add (path_wick _ _ fun _ => h .h3 _)

end Realization

/-! ## Right hand side -/

namespace Sys

variable (s : Sys I X) (N t : ℝ) (r : FSeq 3 I) (F : Blocks I K)

/-- Include the low coefficient f. -/
def snap : Snapshot I K X :=
  ⟨s, N, t, low .hard N r, F⟩

/-- Source terms for the fields. -/
abbrev fieldSrc : Blocks I K :=
  (s.snap N t r F).source

/-- Right hand side after subtracting the unperturbed generator. -/
def fieldD : Blocks I K :=
  (fun b k => s.ins N b.flavor t r (F b k)) + s.fieldSrc N t r F

/-- Evolution right hand side. -/
def fieldRhs : Blocks I K :=
  (fun b k => s.lin N t (F b k)) + s.fieldD N t r F

theorem fieldD_apply (b k) :
    s.fieldD N t r F b k = s.ins N b.flavor t r (F b k) + s.fieldSrc N t r F b k := rfl

theorem fieldRhs_apply (b k) :
    s.fieldRhs N t r F b k = s.lin N t (F b k) + s.fieldD N t r F b k := rfl

theorem fieldRhs_eq_gen (r : ℝ → FSeq 3 I) :
    s.fieldRhs N t (r t) F =
      (fun b k => s.gen N b.flavor r t (F b k)) + s.fieldSrc N t (r t) F := by
  funext b k
  rw [fieldRhs_apply, fieldD_apply, Pi.add_apply, Pi.add_apply, gen_apply, add_assoc]

theorem fieldRhs_apply_gen (r : ℝ → FSeq 3 I) (b k) :
    s.fieldRhs N t (r t) F b k =
      s.gen N b.flavor r t (F b k) + s.fieldSrc N t (r t) F b k := by
  rw [fieldRhs_eq_gen]
  rfl

attribute [irreducible] fieldD fieldRhs

variable (g : K → ℝ)

theorem pieces_fieldD :
    pieces g (s.fieldD N t r F) =
      s.influ N t r (pieces g F) + pieces g (s.fieldSrc N t r F) := by
  rw [fieldD, map_add]
  exact congrArg (· + _) (funext (pieces_map g (fun i => s.ins N i.flavor t r) F))

theorem pieces_fieldRhs (i : Piece) :
    pieces g (s.fieldRhs N t r F) i =
      s.lin N t (pieces g F i) + pieces g (s.fieldD N t r F) i := by
  rw [fieldRhs, map_add, Pi.add_apply]
  exact congrArg (· + _) (pieces_map g (fun _ => s.lin N t) F i)

theorem value_fieldRhs :
    value g (s.fieldRhs N t r F) =
      s.lin N t (value g F) + value g (s.fieldD N t r F) := by
  rw [fieldRhs, map_add]
  exact congrArg (· + _) (map_value ((s.lin N t).restrictScalars ℝ) g F).symm

theorem hSingle_fieldRhs (r : ℝ → FSeq 3 I) (i : K) :
    hSingle g (s.fieldRhs N t (r t) F) i =
      s.gen N .hard r t (hSingle g F i) + hSingle g (s.fieldSrc N t (r t) F) i := by
  rw [fieldRhs_eq_gen, hSingle_add, Pi.add_apply]
  exact congrArg (· + _) (hSingle_map g (fun j => s.gen N j.flavor r t) F i)

/-- Partial realization of the H source: its degree-one part, plus
the quadratic-in-noise insertion with the single slot left open. -/
theorem hSingle_src (i : K) :
    hSingle g (s.fieldSrc N t r F) i =
      s.fieldSrc N t r F .h1 i +
      (2 : ℂ) • s.q N t (F .a i) (lpLow (N ^ (0.97 : ℝ)) (pieces g F .z)) := by
  rw [hSingle, pieces_z]
  refine congrArg (_ + ·) ?_
  let q := s.q N t (F .a i)
  let L := q ∘ₗ lpLow (N ^ (0.97 : ℝ))
  change wickEval slots2 g ((2 : ℝ) • fun k => L (F .z k)) = (2 : ℂ) • L _
  rw [map_smul, two_smul, two_smul]
  exact congrArg (fun x => x + x) (map_wick slots2 g L (F .z)).symm

end Sys

/-! ## Capping -/

namespace Sys

variable (s : Sys I X) {N : ℝ} (hN : 1 ≤ N) (t : ℝ) (r : FSeq 3 I) {F : Blocks I K}
    (hF : ∀ b i, Capped N (F b i))
include hN hF

theorem snap_capped :
    NodeStable (fun (_ _ : Unit) => s.snap N t r F) (fun u => Capped N (u () ())) where
  zero := supported_zero
  add hv hw := hv.add hw
  smul a {_} hv := supported_real_smul a hv
  noise_sum h := supported_sum fun i _ => h (fun _ => i)
  cut c {_} hv := c.supported _ hv
  q _ _ := s.capped_q hN t _ _
  c _ _ _ := s.capped_c hN t _ _ _
  f := capped_low .hard hN r
  field b i := hF b (i ())

theorem capped_side (b : Side) (i) : Capped N ((s.snap N t r F).side b i) :=
  (s.snap_capped hN t r hF).side b (fun _ => i)

theorem capped_fieldSrc (b i) : Capped N (s.fieldSrc N t r F b i) :=
  (s.snap_capped hN t r hF).source b (fun _ => i)

theorem capped_fieldD (b i) : Capped N (s.fieldD N t r F b i) := by
  rw [fieldD_apply]
  exact (s.capped_ins hN _ _ _ _).add (s.capped_fieldSrc hN t r hF b i)

theorem capped_fieldRhs (b i) : Capped N (s.fieldRhs N t r F b i) := by
  rw [fieldRhs_apply]
  exact (s.capped_lin hN _ _).add (s.capped_fieldD hN t r hF b i)

end Sys

/-! ## Reality and continuity -/

namespace GenBase

variable {s : Sys I X} {N : ℝ} (h : GenBase N s)
include h

section Real

variable (t : ℝ) {r : FSeq 3 I} {F : Blocks I K}
    (hr : vflipConj r = r) (hF : ∀ b i, vflipConj (F b i) = F b i)
include hr hF

theorem snap_real :
    NodeStable (fun (_ _ : Unit) => s.snap N t r F)
      (fun u => vflipConj (u () ()) = u () ()) := by
  constructor
  · exact map_zero _
  · intro _ _ hv hw
    rw [map_add, hv, hw]
  · intro _ _ hv
    rw [map_smul, hv]
  · intro _ hv
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => hv (fun _ => i)
  · intro c _ hv
    rw [c.realOp, hv]
  · intro _ _ hv hw
    exact (h.flip_q t ..).trans (by rw [hv, hw]; rfl)
  · intro _ _ _ hu hv hw
    exact (h.flip_c t ..).trans (by rw [hu, hv, hw]; rfl)
  · exact (flip_low .hard N r).trans (congrArg _ hr)
  · exact fun b i => hF b (i ())

theorem real_fieldSrc (b i) :
    vflipConj (s.fieldSrc N t r F b i) = s.fieldSrc N t r F b i :=
  (h.snap_real t hr hF).source b (fun _ => i)

theorem real_fieldD (b i) :
    vflipConj (s.fieldD N t r F b i) = s.fieldD N t r F b i := by
  rw [Sys.fieldD_apply, map_add, h.flip_ins, hr, hF, h.real_fieldSrc t hr hF]

theorem real_fieldRhs (b i) :
    vflipConj (s.fieldRhs N t r F b i) = s.fieldRhs N t r F b i := by
  rw [Sys.fieldRhs_apply, map_add, h.flip_lin, hF, h.real_fieldD t hr hF]

end Real

variable {Ω : Type} [TopologicalSpace Ω] {S : Set Ω}
  {t : Ω → ℝ} {r : Ω → FSeq 3 I} {F : Ω → Blocks I K}
  (ht : ContinuousOn t S) (hr : ContinuousOn r S) (hF : ContinuousOn F S)
include ht hr hF

theorem snap_cont :
    NodeStable (fun (_ : Unit) x => s.snap N (t x) (r x) (F x))
      (fun u => ContinuousOn (u ()) S) where
  zero := continuousOn_const
  add hv hw := hv.add hw
  smul a {_} hv := hv.const_smul a
  noise_sum hv := continuousOn_finsetSum _ fun i _ => hv (fun _ => i)
  cut c {_} hv := (c.continuous N).comp_continuousOn hv
  q hv hw := h.q_on ht hv hw
  c hu hv hw := h.c_on ht hu hv hw
  f := (continuous_low .hard N).comp_continuousOn hr
  field b i := continuousOn_pi.mp (continuousOn_pi.mp hF b) (i ())

theorem side_on (b i) :
    ContinuousOn (fun x => (s.snap N (t x) (r x) (F x)).side b i) S :=
  (h.snap_cont ht hr hF).side b (fun _ => i)

theorem fieldSrc_on :
    ContinuousOn (fun x => s.fieldSrc N (t x) (r x) (F x)) S :=
  continuousOn_pi.mpr fun b => continuousOn_pi.mpr fun i =>
    (h.snap_cont ht hr hF).source b (fun _ => i)

theorem fieldD_on :
    ContinuousOn (fun x => s.fieldD N (t x) (r x) (F x)) S := by
  unfold Sys.fieldD
  refine ContinuousOn.add ?_ (h.fieldSrc_on ht hr hF)
  exact continuousOn_pi.mpr fun b => continuousOn_pi.mpr fun i =>
    h.ins_on b.flavor ht hr (continuousOn_pi.mp (continuousOn_pi.mp hF b) i)

theorem fieldRhs_on :
    ContinuousOn (fun x => s.fieldRhs N (t x) (r x) (F x)) S := by
  unfold Sys.fieldRhs
  refine ContinuousOn.add ?_ (h.fieldD_on ht hr hF)
  exact continuousOn_pi.mpr fun b => continuousOn_pi.mpr fun i =>
    h.lin_on ht (continuousOn_pi.mp (continuousOn_pi.mp hF b) i)

end GenBase

/-! ## Fields -/

/-- Trajectories of the statistical fields along a remainder history.
Coordinate derivatives within the interval. -/
structure IsFields (s : Sys I X) (N T : ℝ) (r : ℝ → FSeq 3 I) (F : ℝ → Blocks I K) : Prop where
  deriv (b i) : PathDerivOn (Icc 0 T) (F · b i) (fun t => s.fieldRhs N t (r t) (F t) b i)
  real {t} : t ∈ Icc 0 T → ∀ b i, vflipConj (F t b i) = F t b i
  capped {t} : t ∈ Icc 0 T → ∀ b i, Capped N (F t b i)

namespace IsFields

variable {s : Sys I X} {N T : ℝ} {r : ℝ → FSeq 3 I} {F : ℝ → Blocks I K}
    (h : IsFields s N T r F)
include h

theorem cont : ContinuousOn F (Icc 0 T) :=
  continuousOn_pi.mpr fun b => continuousOn_pi.mpr fun i => (h.deriv b i).continuousOn

theorem col (b i) : ContinuousOn (F · b i) (Icc 0 T) := (h.deriv b i).continuousOn

theorem mono {t : ℝ} (ht : t ≤ T) : IsFields s N t r F where
  deriv b i := (h.deriv b i).mono (Icc_subset_Icc_right ht)
  real hs := h.real (Icc_subset_Icc_right ht hs)
  capped hs := h.capped (Icc_subset_Icc_right ht hs)

theorem deriv_lin (b i) :
    PathDerivOn (Icc 0 T) (F · b i)
      (fun t => s.lin N t (F t b i) + s.fieldD N t (r t) (F t) b i) := by
  simpa only [Sys.fieldRhs_apply] using h.deriv b i

theorem deriv_gen (b i) :
    PathDerivOn (Icc 0 T) (F · b i)
      (fun t => s.gen N b.flavor r t (F t b i) + s.fieldSrc N t (r t) (F t) b i) := by
  simpa only [Sys.fieldRhs_apply_gen] using h.deriv b i

theorem deriv_a (i : K) :
    PathDerivOn (Icc 0 T) (F · .a i) (fun t => s.gen N .hard r t (F t .a i)) :=
  (h.deriv_gen .a i).congr (fun _ _ => rfl) (fun _ _ => add_zero _)

theorem deriv_value (g : K → ℝ) :
    PathDerivOn (Icc 0 T) (fun t => value g (F t))
      (fun t => value g (s.fieldRhs N t (r t) (F t))) :=
  path_value g h.deriv

theorem deriv_single (g : K → ℝ) (i : K) :
    PathDerivOn (Icc 0 T) (fun t => hSingle g (F t) i)
      (fun t => s.gen N .hard r t (hSingle g (F t) i) +
        (s.fieldSrc N t (r t) (F t) .h1 i +
          (2 : ℂ) • s.q N t (F t .a i) (lpLow (N ^ (0.97 : ℝ)) (pieces g (F t) .z)))) := by
  refine (path_hSingle g h.deriv i).congr (fun _ _ => rfl) (fun _ _ => ?_)
  beta_reduce
  rw [Sys.hSingle_fieldRhs, Sys.hSingle_src]

variable (hs : GenBase N s) (hr : ContinuousOn r (Icc 0 T))
include hs hr

theorem cont_src (b i) :
    ContinuousOn (fun t => s.fieldSrc N t (r t) (F t) b i) (Icc 0 T) :=
  continuousOn_pi.mp (continuousOn_pi.mp (hs.fieldSrc_on continuousOn_id hr h.cont) b) i

theorem cont_D (b i) :
    ContinuousOn (fun t => s.fieldD N t (r t) (F t) b i) (Icc 0 T) :=
  continuousOn_pi.mp (continuousOn_pi.mp (hs.fieldD_on continuousOn_id hr h.cont) b) i

theorem cont_rhs :
    ContinuousOn (fun t => s.fieldRhs N t (r t) (F t)) (Icc 0 T) :=
  hs.fieldRhs_on continuousOn_id hr h.cont

theorem run (hN : 1 ≤ N) (g : K → ℝ) :
    RunPieces N T (fun t => pieces g (F t)) (fun t => pieces g (s.fieldRhs N t (r t) (F t))) where
  deriv := path_pieces g h.deriv
  cont := continuousOn_pi.mp ((continuous_pieces g).comp_continuousOn (h.cont_rhs hs hr))
  capped ht := supported_pieces g (h.capped ht)
  capped' ht := supported_pieces g (s.capped_fieldRhs hN _ _ (h.capped ht))

variable [Fintype I] (hN : 1 ≤ N)
include hN

theorem duhamel {t : ℝ} (ht : t ∈ Icc 0 T) (b i) :
    F t b i = prop (s.gen N b.flavor r) t 0 (F 0 b i) +
      respond (s.gen N b.flavor r) 0 (fun τ => s.fieldSrc N τ (r τ) (F τ) b i) t :=
  (hs.gen_fgen hN _ isPreconnected_Icc hr).duhamel (left_mem_Icc.mpr (ht.1.trans ht.2)) ht
    (h.cont_src hs hr b i) (h.deriv_gen b i)

theorem eq_prop_a {t : ℝ} (ht : t ∈ Icc 0 T) (i : K) :
    F t .a i = prop (s.gen N .hard r) t 0 (F 0 .a i) := by
  refine (h.duhamel hs hr hN ht .a i).trans ?_
  change _ + respond (s.gen N .hard r) 0 0 t = _
  rw [map_zero, Pi.zero_apply, add_zero]
  rfl

end IsFields

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf

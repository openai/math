module
public import OAI.NumberTheory.BSD.RADCOM.C06.PP.TensorDefs
public import OAI.NumberTheory.BSD.RADCOM.Cat.Linear.Defs
import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Basic
import Mathlib.Algebra.FreeMonoid.Basic

/-!
# A coefficient palette for the transfer construction

From any small repertoire of coefficient objects and arrows,
produce a small palette closed under tensor, with identity and
scalar edges.
-/

namespace OAI.NumberTheory.BSD.RADCOM.C06.Transfer
open Sheet PP

@[expose] public section

/-- A map of quivers, for restriction of representations. -/
structure Inclusion (Q S : Shape) where
  lane : Q.Lane → S.Lane
  edge {x y} : Q.Edge x y → S.Edge (lane x) (lane y)

variable {Q S : Shape} {C : Sheet}

def Inclusion.res (i : Inclusion Q S) (v : Rep S C) : Rep Q C where
  ob x := v.ob (i.lane x)
  arr e := v.arr (i.edge e)

theorem Inclusion.valid_res (i : Inclusion Q S) {v : Rep S C} (h : v.Valid) :
    (i.res v).Valid :=
  fun _ _ e => h (i.edge e)

/-- Identities are represented by edges. -/
def IdEdges (v : Rep S C) : Prop :=
  ∀ x, ∃ e : S.Edge x x, v.arr e = (v.ob x).id

/-- Scalars at the unit are represented by edges. -/
def UnitScalars (K : Type) [Field K] [C.Linear K] [Monoid S.Lane] (v : Rep S C) : Prop :=
  ∀ k : K, ∃ e : S.Edge 1 1, v.arr e = (v.ob 1).sca k

end

noncomputable section

namespace Coefficients

variable {Q : Shape} {K : Type} {N : Sheet}

private inductive Edge (K : Type) : FreeMonoid Q.Lane → FreeMonoid Q.Lane → Type
  | seed {x y} : Q.Edge x y → Edge K (.of x) (.of y)
  | left (x) {y z} : Edge K y z → Edge K (x*y) (x*z)
  | right {x y} : Edge K x y → ∀ z, Edge K (x*z) (y*z)
  | swap (x y) : Edge K (x*y) (y*x)
  | id (x) : Edge K x x
  | scalar (k : K) : Edge K 1 1

private abbrev close (K : Type) (Q : Shape) : Shape where
  Lane := FreeMonoid Q.Lane
  Edge := Edge K

private def inc (K : Type) (Q : Shape) : Inclusion Q (close K Q) where
  lane := FreeMonoid.of
  edge e := Edge.seed e

private def braid (K : Type) (Q : Shape) : Braid (close K Q) where
  left := Edge.left
  right := Edge.right
  swap := Edge.swap

variable [N.Tensor] (v : Rep Q N)

private def ob : FreeMonoid Q.Lane →* N.Ob :=
  FreeMonoid.lift v.ob

variable [Field K] [N.Linear K]

private def arr : ∀ {x y : FreeMonoid Q.Lane}, Edge K x y → N.Arr
  | _, _, .seed e => v.arr e
  | _, _, .left x e => (ob v x).id * arr e
  | _, _, .right e y => arr e * (ob v y).id
  | _, _, .swap x y => (ob v x).swap (ob v y)
  | _, _, .id x => (ob v x).id
  | _, _, .scalar k => (ob v 1).sca k

private theorem valid_arr (h : v.Valid)
    {x y : FreeMonoid Q.Lane} (e : Edge K x y) :
    arr v e :ₒ ob v x ⟶ ob v y := by
  induction e with
  | seed e => rw [arr]; simpa [ob] using h e
  | left x e ih => rw [arr, map_mul, map_mul]; exact Arr.On.mul ⟨rfl,rfl⟩ ih
  | right e y ih => rw [arr, map_mul, map_mul]; exact ih.mul ⟨rfl,rfl⟩
  | swap x y => rw [arr, map_mul, map_mul]; exact Ob.swap_on ..
  | id x => rw [arr]; exact ⟨rfl,rfl⟩
  | scalar k => rw [arr]; exact Center.on _ _

variable (K)

/-- Close a repertoire under identities, scalars and tensor structure. -/
public theorem exists_braid (h : v.Valid) :
    ∃ (S : Shape) (_ : Monoid S.Lane) (b : Braid S) (w : Rep S N)
      (i : Inclusion Q S), w.Valid ∧ b.Strict w ∧ IdEdges w ∧ UnitScalars K w ∧ i.res w = v := by
  let w : Rep (close K Q) N := { ob := ob v, arr := arr v }
  refine ⟨close K Q, inferInstance, braid K Q, w, inc K Q, (fun _ _ e => valid_arr v h e), ?_, ?_, ?_, ?_⟩
  · constructor
    · exact map_one (ob v)
    · exact map_mul (ob v)
    · intro x _ _ e
      exact arr.eq_2 ..
    · intro _ _ e x
      exact arr.eq_3 ..
    · intro x y
      exact arr.eq_4 ..
  · intro x; exact ⟨Edge.id x, arr.eq_5 ..⟩
  · intro k; exact ⟨Edge.scalar k, arr.eq_6 ..⟩
  · apply Rep.ext
    · exact funext fun x => FreeMonoid.lift_eval_of v.ob x
    · funext x y e
      exact arr.eq_1 ..

end Coefficients
end
end OAI.NumberTheory.BSD.RADCOM.C06.Transfer

module
public import Mathlib.Algebra.Module.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

/-!
## The frame calculus of a biextension

At each affine test ring R the frames form a grid over A × B with horizontal
and vertical abelian group laws satisfying interchange. Each populated fiber
is a torsor under the units; it can also be empty (an invertible module over R
needn't be free).

For ease of calculation both laws here are recorded as operations on the
*total* set E. The value of an add is junk unless the rows (respectively,
columns) match. Each slice has an actual AddCommGroup instance.
-/

namespace FrameGrid

structure Side {E I J : Type} [AddCommGroup J] (idx : E → I) (proj : E → J) where
  add : E → E → E
  zero : I → E
  neg : E → E
  idx_add {x y} : idx x = idx y → idx (add x y) = idx x
  idx_zero i : idx (zero i) = i
  idx_neg x : idx (neg x) = idx x
  assoc {x y z} : idx x = idx y → idx y = idx z → add (add x y) z = add x (add y z)
  comm {x y} : idx x = idx y → add x y = add y x
  add_zero x : add x (zero (idx x)) = x
  add_neg x : add x (neg x) = zero (idx x)
  proj_add {x y} : idx x = idx y → proj (add x y) = proj x + proj y

end FrameGrid

structure FrameGrid (R A B : Type) [CommRing R] [AddCommGroup A] [AddCommGroup B] where
  E : Type
  fst : E → A
  snd : E → B
  [action : MulAction Rˣ E]
  h : FrameGrid.Side snd fst
  v : FrameGrid.Side fst snd
  interchange {x y z w} : snd x = snd y → snd z = snd w → fst x = fst z → fst y = fst w →
    v.add (h.add x y) (h.add z w) = h.add (v.add x z) (v.add y w)

  fst_smul (r : Rˣ) x : fst (r • x) = fst x
  snd_smul (r : Rˣ) x : snd (r • x) = snd x
  torsor {x y} : fst x = fst y → snd x = snd y → ∃! r : Rˣ, r • y = x
  smul_h (r : Rˣ) {x y} : snd x = snd y → r • h.add x y = h.add (r • x) y
  smul_v (r : Rˣ) {x y} : fst x = fst y → r • v.add x y = v.add (r • x) y

attribute [instance] FrameGrid.action

namespace FrameGrid

variable {R S : Type} [CommRing R] [CommRing S]
  {A B A' B' : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup A'] [AddCommGroup B']

@[instance_reducible]
def flip (P : FrameGrid R A B) : FrameGrid R B A where
  E := P.E
  fst := P.snd
  snd := P.fst
  h := P.v
  v := P.h
  interchange h1 h2 h3 h4 := (P.interchange h3 h4 h1 h2).symm
  fst_smul := P.snd_smul
  snd_smul := P.fst_smul
  torsor h1 h2 := P.torsor h2 h1
  smul_h := P.smul_v
  smul_v := P.smul_h

namespace Side

variable {E I J : Type} [AddCommGroup J] {idx : E → I} {proj : E → J}
  (s : Side idx proj)

@[ext] structure Slice (_s : Side idx proj) (i : I) where
  val : E
  eq : idx val = i

instance {i} : Zero (s.Slice i) := ⟨⟨s.zero i, s.idx_zero i⟩⟩
instance {i} : Add (s.Slice i) := ⟨fun x y =>
  ⟨s.add x.val y.val, (s.idx_add (x.eq.trans y.eq.symm)).trans x.eq⟩⟩

instance {i} : Neg (s.Slice i) := ⟨fun x => ⟨s.neg x.val, (s.idx_neg x.val).trans x.eq⟩⟩

variable {i : I}

@[simp] theorem val_zero : (0 : s.Slice i).val = s.zero i := rfl
@[simp] theorem val_add (x y : s.Slice i) : (x + y).val = s.add x.val y.val := rfl
@[simp] theorem val_neg (x : s.Slice i) : (-x).val = s.neg x.val := rfl

instance : AddCommGroup (s.Slice i) where
  add_assoc x y z := Slice.ext (s.assoc (x.eq.trans y.eq.symm) (y.eq.trans z.eq.symm))
  add_comm x y := Slice.ext (s.comm (x.eq.trans y.eq.symm))
  add_zero x := Slice.ext (by simpa [x.eq] using s.add_zero x.val)
  zero_add x := Slice.ext (by
    rw [val_add, s.comm ((0 : s.Slice i).eq.trans x.eq.symm)]
    simpa [x.eq] using s.add_zero x.val)
  neg_add_cancel x := Slice.ext (by
    rw [val_add, s.comm ((-x).eq.trans x.eq.symm)]
    simpa [x.eq] using s.add_neg x.val)
  nsmul := nsmulRec
  zsmul := zsmulRec

/-- "Coordinate" function: projects a term to the specified slice if it matches,
and returns zero otherwise. Useful for reducing one-dimensional grid identities to
ordinary additive group identities. -/
def coord (i : I) (x : E) : s.Slice i :=
  open Classical in if h : idx x = i then ⟨x,h⟩ else 0

def mul (n : ℤ) (x : E) : E := (n • s.coord (idx x) x).val

def sum {ι : Type} [Fintype ι] (i : I) (x : ι → E) : E :=
  (∑ j, s.coord i (x j)).val

end Side

open Classical in
def ratio (P : FrameGrid R A B) (x y : P.E) : Rˣ :=
  if h : P.fst x = P.fst y ∧ P.snd x = P.snd y then
    (P.torsor h.1 h.2).exists.choose else 1

/-- To give an isomorphism P(x,gy) ≃ Q(fx,y), we give its graph.
Here `x` is read off the left frame, `y` the right frame. -/
structure Graph (P : FrameGrid R A B) (Q : FrameGrid R A' B')
    (f : A →+ A') (g : B' →+ B) where
  rel : P.E → Q.E → Prop
  fst {x y} : rel x y → Q.fst y = f (P.fst x)
  snd {x y} : rel x y → P.snd x = g (Q.snd y)
  forth (x) (b) : P.snd x = g b → ∃! y, Q.snd y = b ∧ rel x y
  back (y) (a) : Q.fst y = f a → ∃! x, P.fst x = a ∧ rel x y
  smul (r : Rˣ) {x y} : rel x y → rel (r • x) (r • y)
  add_h {x y x' y'} : rel x y → rel x' y' → Q.snd y = Q.snd y' →
    rel (P.h.add x x') (Q.h.add y y')
  add_v {x y x' y'} : rel x y → rel x' y' → P.fst x = P.fst x' →
    rel (P.v.add x x') (Q.v.add y y')

end FrameGrid
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

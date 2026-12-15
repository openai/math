module

public import OAI.NumberTheory.Beal.Klein.Frame
public import OAI.NumberTheory.Beal.IntegerDifference

/-!
# Ring operation preservation for shared Klein formulas

Since formulas work at the raw operation level, we can use these results also with
representations (not quotiented), for efficiency in checkers.
-/

@[expose] public section

set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Klein

variable {R S : Type}

lemma Mat.map_transpose (f : R → S) (x : Mat R) : x.transpose.map f = (x.map f).transpose := rfl

variable [Zero R] [One R] [Add R] [Neg R] [Sub R] [Mul R] [Pow R ℕ] [NatCast R]
variable [Zero S] [One S] [Add S] [Neg S] [Sub S] [Mul S] [Pow S ℕ] [NatCast S]

structure IsMap (f : R → S) : Prop where
  zero : f 0 = 0
  one : f 1 = 1
  add (x y : R) : f (x+y) = f x + f y
  mul (x y : R) : f (x*y) = f x * f y
  neg (x : R) : f (-x) = -f x
  sub (x y : R) : f (x-y) = f x - f y
  pow (x : R) (k : ℕ) : f (x^k) = f x ^ k
  natCast (k : ℕ) : f k = k

namespace IsMap

lemma diff : IsMap Diff.val :=
  ⟨Diff.val_zero, Diff.val_one, Diff.val_add, Diff.val_mul, Diff.val_neg, Diff.val_sub,
   Diff.val_pow, Diff.val_natCast⟩

lemma intCast (A : Type) [CommRing A] : IsMap (Int.cast : ℤ → A) := by
  constructor <;> simp

variable {f : R → S} (H : IsMap f)
include H

lemma ofNat (n : ℕ) [n.AtLeastTwo] : f ofNat(n) = ofNat(n) := H.natCast n

lemma vec_add (x y : Vec R) : (x + y).map f = x.map f + y.map f :=
  Vec.ext (H.add _ _) (H.add _ _) (H.add _ _)

lemma vec_scale (a : R) (x : Vec R) : (x.scale a).map f = (x.map f).scale (f a) :=
  Vec.ext (H.mul _ _) (H.mul _ _) (H.mul _ _)

lemma dot (x y : Vec R) : f (x.dot y) = (x.map f).dot (y.map f) := by
  simp only [Vec.dot, Vec.map, H.add, H.mul]

lemma cross (x y : Vec R) : (x.cross y).map f = (x.map f).cross (y.map f) := by
  simp only [Vec.cross, Vec.map, H.sub, H.mul]

lemma mat_add (x y : Mat R) : (x+y).map f = x.map f + y.map f :=
  Mat.ext (H.vec_add _ _) (H.vec_add _ _) (H.vec_add _ _)

lemma mat_scale (a : R) (x : Mat R) : (x.scale a).map f = (x.map f).scale (f a) :=
  Mat.ext (H.vec_scale _ _) (H.vec_scale _ _) (H.vec_scale _ _)

lemma det (x : Mat R) : f x.det = (x.map f).det := by
  simp only [Mat.det,H.dot,H.cross,Mat.map]

lemma mat_dot (x y : Mat R) : f (x.dot y) = (x.map f).dot (y.map f) := by
  simp only [Mat.dot,H.add,H.dot,Mat.map]

lemma adj (x : Mat R) : x.adj.map f = (x.map f).adj := by
  rw [Mat.adj, Mat.map_transpose, Mat.adj]
  exact congrArg Mat.transpose (Mat.ext (H.cross _ _) (H.cross _ _) (H.cross _ _))

lemma mulVec (x : Mat R) (v : Vec R) : (x.mulVec v).map f = (x.map f).mulVec (v.map f) := by
  rw [Mat.mulVec,H.vec_add,H.vec_add,H.vec_scale,H.vec_scale,H.vec_scale]; rfl

lemma form_scale (a : R) (A : Form R) : (A.scale a).map f = (A.map f).scale (f a) := by
  ext <;> exact H.mul _ _

lemma q (A : Form R) (v : Vec R) : f (A.q v) = (A.map f).q (v.map f) := by
  simp only [Form.q, Form.map, Vec.map, H.add, H.mul, H.ofNat]

lemma partials (A : Form R) (v : Vec R) :
    (A.partials v).map (Mat.map f) = (A.map f).partials (v.map f) := by
  simp only [Form.partials, Form.map, Vec.map, Mat.map, Mat.ofSymm, Vec.dot, H.add, H.mul, H.ofNat]

lemma pair (A : Form R) (v w : Vec R) :
    (A.pair v w).map f = (A.map f).pair (v.map f) (w.map f) := by
  simp only [Form.pair, H.mat_add, H.mat_scale, ← H.partials]
  rfl

lemma M (A : Form R) (v : Vec R) : (A.M v).map f = (A.map f).M (v.map f) :=
  H.pair A v v

lemma eval (A : Form R) (u v w x : Vec R) :
    f (A.eval u v w x) = (A.map f).eval (u.map f) (v.map f) (w.map f) (x.map f) := by
  rw [Form.eval, H.dot, H.mulVec, H.pair, Form.eval]

lemma pull (A : Form R) (m : Mat R) :
    (A.pull m).map f = (A.map f).pull (m.map f) := by
  ext <;> first | exact H.eval _ _ _ _ _ | exact H.q _ _

lemma h (A : Form R) (v : Vec R) : f (A.h v) = (A.map f).h (v.map f) := by
  rw [Form.h, H.neg, H.det, H.M, Form.h]

lemma g3 (A : Form R) (v : Vec R) :
    (A.g3 v).map f = (A.map f).g3 (v.map f) := by
  simp only [Form.g3, ← H.partials]
  simp only [Vec.map]
  simp only [H.neg, H.mat_dot, Mat.map_transpose, H.adj, H.M]
  rfl

lemma t9 (A : Form R) (v : Vec R) : f (A.t9 v) = (A.map f).t9 (v.map f) := by
  simp only [Form.t9, H.dot, H.mulVec, H.g3, H.adj, H.M]

lemma m (d : InvData R) : f d.m = (d.map f).m := by
  simp only [InvData.m, InvData.map, H.add, H.mul, H.pow, H.ofNat]

lemma n (d : InvData R) : f d.n = (d.map f).n := by
  simp only [InvData.n, InvData.map, H.neg, H.add, H.mul, H.pow, H.ofNat]

lemma rhs (q h t : R) : f (InvData.rhs q h t) = InvData.rhs (f q) (f h) (f t) := by
  simp only [InvData.rhs, H.add, H.sub, H.mul, H.pow, H.ofNat]

open InvData

lemma mainForm (d : InvData R) (r s : R) :
    (d.mainForm r s).map f = (d.map f).mainForm (f r) (f s) := by
  simp only [InvData.mainForm, Form.map, InvData.map,
    f0000, f0001, f0003, f0011, f0013, f0022, f0023, f0033, f0111, f0112, f0113,
    f0122, f0123, f0133, f0222, f0223, f0233, f0333, f1111, f1112, f1113, f1122,
    f1123, f1133, f1222, f1223, f1233, f1333, f2222, f2223, f2233, f2333, f3333,
    H.add, H.mul, H.neg, H.sub, H.pow, H.ofNat]

lemma sideForm (d : InvData R) : d.sideForm.map f = (d.map f).sideForm := by
  simp only [InvData.sideForm, Form.map, InvData.map,
    f0000, f0003, f0022, f0023, f0033, f0222, f0223, f0233, f0333, f2222, f2223,
    f2233, f2333, f3333,
    H.zero, H.add, H.mul, H.neg, H.sub, H.pow, H.ofNat]

end IsMap

end OAI.NumberTheory.Beal.Klein

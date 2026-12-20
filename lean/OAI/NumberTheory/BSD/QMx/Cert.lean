module

public import OAI.NumberTheory.BSD.C09.Quaternion.Defs
public import OAI.NumberTheory.BSD.C09.Quaternion.Push

/-!
# Certificates for noncommutative polynomial normalization of quaternion matrices

Lemma library for the `qmx` tactic. To keep proofs light, specialize to ℍ as used
in the block covariance computations and to finite index types.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.QMx.Cert

universe u v w t

open scoped Quaternion Matrix

structure Shape where
  ty : Type u
  finite : Finite ty

attribute [local instance] Shape.finite

@[implicit_reducible] def Shape.ft (i : Shape) : Fintype i.ty := Fintype.ofFinite _
@[implicit_reducible] def Shape.dec (i : Shape) : DecidableEq i.ty := Classical.typeDecidableEq _

attribute [local instance] Shape.ft Shape.dec

abbrev M (i : Shape.{u}) (j : Shape.{v}) := Matrix i.ty j.ty ℍ

variable {i : Shape.{u}} {j : Shape.{v}} {k : Shape.{w}} {l : Shape.{t}}

def z (i : Shape.{u}) (j : Shape.{v}) : M i j := 0
def unit (i) : M i i := 1
def plus (x y : M i j) : M i j := x + y
def mul (x : M i j) (y : M j k) : M i k := x * y
def scale (c : ℝ) (x : M i j) : M i j := c • x
def adj (x : M i j) : M j i := xᴴ

-- We use plus/scale for subtraction etc.
theorem refl (x : M i j) : x = x := rfl
theorem trans (x y w : M i j) : x = y → y = w → x = w := Eq.trans
theorem sym (x y : M i j) : x = y → y = x := Eq.symm

/-! ### Trie operations -/

def leaf (i) (c : ℝ) : M i i := scale c (unit i)
def node (a : M i j) (p : M j k) (t : M i k) := plus (mul a p) t

theorem dropLeaf (i) : leaf i 0 = z i i :=
  zero_smul ..

theorem dropNode (a : M i j) (t : M i k) :
    node a (z j k) t = t := by
  simp [node, z, mul, plus]

theorem addZ (p : M i j) : plus p (z i j) = p := add_zero _
theorem zAdd (p : M i j) : plus (z i j) p = p := zero_add _

theorem addLeaf (a b c : ℝ) (r : M i i)
    (h : a + b = c) (h' : leaf i c = r) :
    plus (leaf i a) (leaf i b) = r := by
  rw [← h', ← h]
  exact (add_smul a b (unit i)).symm

theorem addL (a : M i j) (p : M j k) (t u v : M i k)
    (h : plus t u = v) : plus (node a p t) u = node a p v := by
  rw [← h]
  exact add_assoc (mul a p) t u

theorem addR (a : M i j) (p : M j k) (t u v : M i k)
    (h : plus t u = v) : plus t (node a p u) = node a p v := by
  rw [← h]
  exact add_left_comm t (mul a p) u

theorem addBoth (a : M i j) (p q r : M j k) (t u v y : M i k)
    (h : plus p q = r) (h' : plus t u = v) (hval : node a r v = y) :
    plus (node a p t) (node a q u) = y := by
  rw [← hval, ← h, ← h']
  simp only [node, plus, mul, Matrix.mul_add]
  exact add_add_add_comm ..

theorem scaleZ (c : ℝ) : scale c (z i j) = z i j := smul_zero _
theorem scaleZero (p : M i j) : scale 0 p = z i j := zero_smul ..
theorem scaleOne (p : M i j) : scale 1 p = p := one_smul ..

theorem scaleLeaf (a b c : ℝ) (r : M i i)
    (h : a * b = c) (h' : leaf i c = r) :
    scale a (leaf i b) = r := by
  rw [← h', ← h]
  exact smul_smul a b (unit i)

theorem scaleNode (c : ℝ) (a : M i j) (p q : M j k) (t u y : M i k)
    (h : scale c p = q) (h' : scale c t = u) (hval : node a q u = y) :
    scale c (node a p t) = y := by
  rw [← hval, ← h, ← h']
  simp [node, plus, mul, scale]

-- Split off the part with prefix w.

theorem splitHere (p : M i j) :
    p = plus (mul (unit i) p) (z i j) := by
  simp [plus, mul, unit, z]

theorem splitFirst (a : M i j) (w : M j k)
    (p : M j l) (t : M i l)
    (x : M k l) (q : M j l) (y : M i l)
    (h : p = plus (mul w x) q)
    (hval : node a q t = y) :
    node a p t = plus (mul (mul a w) x) y := by
  rw [← hval, h]
  simp only [node, plus, mul]
  rw [Matrix.mul_add, Matrix.mul_assoc, add_assoc]

theorem splitLater (a : M i j) (w : M i k)
    (p : M j l) (t : M i l)
    (x : M k l) (q : M i l)
    (h : t = plus (mul w x) q) :
    node a p t = plus (mul w x) (node a p q) := by
  rw [h]
  exact add_left_comm (mul a p) (mul w x) q

theorem mulZ (p : M i j) : mul p (z j k) = z i k := Matrix.mul_zero p
theorem zMul (p : M j k) : mul (z i j) p = z i k := Matrix.zero_mul p

theorem leafMul (c : ℝ) (q r : M i j)
    (h : scale c q = r) : mul (leaf i c) q = r := by
  rw [← h]
  simp [leaf, scale, unit, mul]

theorem nodeMul (a : M i j) (p : M j k) (t : M i k)
    (q : M k l) (pq : M j l) (apq tq r : M i l)
    (h : mul p q = pq) (ha : mul a pq = apq)
    (ht : mul t q = tq) (hv : plus apq tq = r) :
    mul (node a p t) q = r := by
  rw [← hv, ← ht, ← ha, ← h]
  simp only [node, mul, plus]
  rw [Matrix.add_mul, Matrix.mul_assoc]

theorem consBase (a : M i j) (p : M j k) :
    mul a p = node a p (z i k) := (add_zero (mul a p)).symm

theorem consRewrite (a : M i j) (p : M j l)
    (w : M j k) (x : M k l) (y : M j l)
    (rhs : M i k) (rx ay r : M i l)
    (h : p = plus (mul w x) y)
    (hrel : mul a w = rhs)
    (hx : mul rhs x = rx) (hy : mul a y = ay) (hv : plus rx ay = r) :
    mul a p = r := by
  rw [h, ← hv, ← hx, ← hy, ← hrel]
  simp only [mul, plus]
  rw [Matrix.mul_add, Matrix.mul_assoc]

/-! ### Term operations -/

theorem plusCong (x x' y y' : M i j) :
    x = x' → y = y' → plus x y = plus x' y' := by
  rintro rfl rfl; rfl

theorem scaleCong (c : ℝ) (x y : M i j) :
    x = y → scale c x = scale c y := by rintro rfl; rfl

theorem mulCong (x x' : M i j) (y y' : M j k) :
    x = x' → y = y' → mul x y = mul x' y' := by
  rintro rfl rfl; rfl

theorem adjCong (x y : M i j) : x = y → adj x = adj y := by rintro rfl; rfl

theorem adjZ : adj (z i j) = z j i := by simp [adj, z]

theorem adjUnit : adj (unit i) = unit i := by simp [adj, unit]

theorem adjAdj (x : M i j) : adj (adj x) = x := by simp [adj]

theorem adjPlus (x y : M i j) : adj (plus x y) = plus (adj x) (adj y) := by
  simp [adj, plus]

theorem adjScale (c : ℝ) (x : M i j) : adj (scale c x) = scale c (adj x) := by
  simp [adj, scale]

theorem adjMul (x : M i j) (y : M j k) : adj (mul x y) = mul (adj y) (adj x) := by
  simp [adj, mul]

theorem unitLeaf : unit i = leaf i 1 := (scaleOne (unit i)).symm

theorem atomExpand (a : M i j) : a = mul a (leaf j 1) := by
  rw [← unitLeaf]; exact (Matrix.mul_one a).symm

theorem toDiff (x y : M i j) (h : x = y) :
    plus x (scale (-1) y) = z i j := by simp [h, plus, scale, z]

theorem ofDiff (x y : M i j)
    (h : plus x (scale (-1) y) = z i j) : x = y := by
  apply sub_eq_zero.mp
  simpa only [plus, scale, z, neg_one_smul, sub_eq_add_neg] using h

-- Rule orientation
theorem solvePos (w p : M i j)
    (h : plus (mul w (leaf j 1)) p = z i j) : w = scale (-1) p := by
  simp [plus, mul, leaf, scale, unit, z] at h
  simpa only [scale, neg_one_smul] using eq_neg_of_add_eq_zero_left h

theorem solveNeg (w p : M i j)
    (h : plus (mul w (leaf j (-1))) p = z i j) : w = p := by
  simp [plus, mul, leaf, scale, unit, z] at h
  exact (neg_add_eq_zero.mp h)

-- Word concatenation
theorem appendNil (x : M i j) : x = mul (unit i) x := (Matrix.one_mul x).symm

theorem appendCons (a : M i j) (x : M j k) (y : M k l)
    (xy : M j l) (h : xy = mul x y) :
    mul a xy = mul (mul a x) y := by
  rw [h]; exact (Matrix.mul_assoc ..).symm

theorem zeroLeaf (c : ℝ) (h : c = 0) : leaf i c = z i i := h.symm ▸ dropLeaf i

theorem zeroNode (a : M i j) (p : M j k) (t : M i k)
    (h : p = z j k) (h' : t = z i k) : node a p t = z i k := by
  rw [h, dropNode, h']

/-! ### Elementary scalar simplifications -/

namespace S

theorem refl (c : ℝ) : c = c := rfl

theorem oppL (c : ℝ) : -c + c = 0 := neg_add_cancel _
theorem oppR (c : ℝ) : c + -c = 0 := add_neg_cancel _
theorem double (c : ℝ) : - -c = c := neg_neg _
theorem negZ : -(0:ℝ) = 0 := neg_zero

theorem oneL (c : ℝ) : 1 * c = c := one_mul _
theorem oneR (c : ℝ) : c * 1 = c := mul_one _
theorem zL (c : ℝ) : 0 * c = 0 := zero_mul _
theorem zR (c : ℝ) : c * 0 = 0 := mul_zero _

theorem negL (a b c d : ℝ) (h : a*b = c) (g : -c = d) : (-a)*b = d := by
  rw [neg_mul, h, g]

theorem negR (a b c d : ℝ) (h : a*b = c) (g : -c = d) : a*(-b) = d := by
  rw [mul_neg, h, g]

end S

/-! ### Block and input operations -/

theorem eraseL [IsEmpty i.ty] (x : M i j) : x = z i j :=
  Matrix.ext fun a => isEmptyElim a

theorem eraseR [IsEmpty j.ty] (x : M i j) : x = z i j :=
  Matrix.ext fun _ b => isEmptyElim b

-- Reconcile potentially different instances in the input expression.
def oneWith (i : Shape) [DecidableEq i.ty] : M i i := 1

def mulWith [Fintype j.ty] (x : M i j) (y : M j k) : M i k := x * y

theorem parseOne [d : DecidableEq i.ty] : oneWith i = unit i := by
  rw [show d = i.dec from Subsingleton.elim ..]
  rfl

theorem parseMul [f : Fintype j.ty] (x : M i j) (y : M j k) :
    mulWith x y = mul x y := by
  rw [show f = j.ft from Subsingleton.elim ..]
  rfl

theorem parseNeg (x : M i j) : -x = scale (-1) x :=
  (neg_one_smul ℝ x).symm

theorem parseSub (x y : M i j) :
    x - y = plus x (scale (-1) y) := by simp [plus, scale, sub_eq_add_neg]

def sum (i : Shape.{u}) (j : Shape.{v}) : Shape := ⟨i.ty ⊕ j.ty, inferInstance⟩

def inl (i : Shape.{u}) (j : Shape.{v}) : M (sum i j) i := qpush Sum.inl
def inr (i : Shape.{u}) (j : Shape.{v}) : M (sum i j) j := qpush Sum.inr

theorem LL (i : Shape.{u}) (j : Shape.{v}) : mul (adj (inl i j)) (inl i j) = unit i := by
  unfold mul adj inl unit
  apply qpushH_mul_qpush
  exact Sum.inl_injective

theorem RR (i : Shape.{u}) (j : Shape.{v}) : mul (adj (inr i j)) (inr i j) = unit j := by
  unfold mul adj inr unit
  apply qpushH_mul_qpush
  exact Sum.inr_injective

set_option backward.isDefEq.respectTransparency false in
theorem LR (i : Shape.{u}) (j : Shape.{v}) : mul (adj (inl i j)) (inr i j) = z i j := by
  unfold mul adj inl inr z
  apply qpushH_mul_qpush_of_disjoint
  simp

set_option backward.isDefEq.respectTransparency false in
theorem RL (i : Shape.{u}) (j : Shape.{v}) : mul (adj (inr i j)) (inl i j) = z j i := by
  unfold mul adj inl inr z
  apply qpushH_mul_qpush_of_disjoint
  simp

set_option backward.isDefEq.respectTransparency false in
theorem sumRel (i : Shape.{u}) (j : Shape.{v}) :
    plus (mul (inl i j) (adj (inl i j))) (mul (inr i j) (adj (inr i j))) =
      unit (sum i j) := by
  unfold plus mul adj inl inr unit
  apply qpush_complete
  · exact Sum.inl_injective
  · exact Sum.inr_injective
  · simp
  · rintro (_ | _)
    · exact .inl ⟨_, rfl⟩
    · exact .inr ⟨_, rfl⟩

def rows (x : M i k) (y : M j k) : M (sum i j) k := Matrix.fromRows x y
def cols (x : M i j) (y : M i k) : M i (sum j k) := Matrix.fromCols x y

set_option backward.isDefEq.respectTransparency false in
theorem parseRows (x : M i k) (y : M j k) :
    rows x y = plus (mul (inl i j) x) (mul (inr i j) y) := by
  conv_lhs =>
    rw [show rows x y = mul (unit (sum i j)) (rows x y) by
      exact (Matrix.one_mul _).symm, ← sumRel]
  unfold plus mul adj inl inr
  rw [Matrix.add_mul, Matrix.mul_assoc, Matrix.mul_assoc, qpushH_mul, qpushH_mul]
  rfl

set_option backward.isDefEq.respectTransparency false in
theorem parseCols (x : M i j) (y : M i k) :
    cols x y = plus (mul x (adj (inl j k))) (mul y (adj (inr j k))) := by
  conv_lhs =>
    rw [show cols x y = mul (cols x y) (unit (sum j k)) by
      exact (Matrix.mul_one _).symm, ← sumRel]
  unfold plus mul adj inl inr
  rw [Matrix.mul_add, ← Matrix.mul_assoc, ← Matrix.mul_assoc, mul_qpush, mul_qpush]
  rfl

theorem parseBlocks (a : M i k) (b : M i l) (c : M j k) (d : M j l) :
    Matrix.fromBlocks a b c d = rows (cols a b) (cols c d) := by
  apply Matrix.ext
  rintro (_ | _) (_ | _) <;> rfl

def push (f : j.ty → i.ty) : M i j := qpush f

theorem parseSubmatrix (x : M i j) (f : k.ty → i.ty) (g : l.ty → j.ty) :
    x.submatrix f g = mul (mul (adj (push (i := i) (j := k) f)) x)
      (push (i := j) (j := l) g) :=
  submatrix_eq_qpush ..

theorem pushId (i) : push (i := i) (j := i) id = unit i :=
  qpush_id

theorem pushL (i : Shape.{u}) (j : Shape.{v}) (k : Shape.{w}) (f : k.ty → i.ty) :
    push (i := sum i j) (j := k) (Sum.inl ∘ f) =
      mul (inl i j) (push (i := i) (j := k) f) :=
  qpush_comp ..

theorem pushR (i : Shape.{u}) (j : Shape.{v}) (k : Shape.{w}) (f : k.ty → j.ty) :
    push (i := sum i j) (j := k) (Sum.inr ∘ f) =
      mul (inr i j) (push (i := j) (j := k) f) :=
  qpush_comp ..

theorem pushSplit (i : Shape.{u}) (j : Shape.{v}) (k : Shape.{w}) (f : (sum j k).ty → i.ty) :
    push (i := i) (j := sum j k) f =
      cols (push (i := i) (j := j) (f ∘ Sum.inl)) (push (i := i) (j := k) (f ∘ Sum.inr)) := by
  apply Matrix.ext
  intro a b
  cases b <;> rfl

abbrev unitShape : Shape := ⟨Unit, inferInstance⟩

theorem parseScalar (c : ℝ) :
    (QHerm.scalar c).m = scale c (unit unitShape) := by
  apply Matrix.ext
  rintro ⟨⟩ ⟨⟩
  unfold scale unit
  let : DecidableEq Unit := unitShape.dec
  rw [Matrix.smul_apply, Matrix.one_apply_eq]
  simp [Algebra.smul_def]

theorem projHerm (x : QHerm i.ty) :
    adj (i := i) (j := i) x.m = x.m :=
  x.herm

theorem projEq (x y : QHerm i.ty) (h : x = y) : x.m = y.m :=
  congrArg _ h

theorem eqProj (x y : QHerm i.ty) (h : x.m = y.m) : x = y :=
  QHerm.ext h

end OAI.NumberTheory.BSD.QMx.Cert

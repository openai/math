import OAI.Geometry.Skein.TorusSlopes.PrimitiveVectors

/-!
A central commutator gives the multiplication law for translated words in two generators.
-/

/-! This lemma is purely about groups. -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

namespace SlotActions
open Charge.Collar Skein.TorusSlopes

structure CentralShifts (G : Type*) [Group G] where
  invertibleShift : ℤ → G
  zero : invertibleShift 0 = 1
  add (m n) : invertibleShift (m+n) = invertibleShift m * invertibleShift n
  central (m) (x) : Commute (invertibleShift m) x
  primitiveShift {v : TorusLabel} : Primitive v → Bool → G
  neg {v} (h : Primitive v) :
    ∃ m, ∀ c, primitiveShift h.neg c = invertibleShift m * (primitiveShift h c)⁻¹
  comm {v} (h : Primitive v) : Commute (primitiveShift h true) (primitiveShift h false)
  join {v w} (h : intersectionNumber w v = 1) :
    let x := primitiveShift (primitive_right h)
    let y := primitiveShift (primitive_left h)
    let z := primitiveShift (primitive_sum h)
    ∃ m n, ∀ c,
      x c * y c = invertibleShift m * z c ∧
      y c * x c = invertibleShift n * z c ∧
      x c * y (!c) = invertibleShift (m-n-2) * (y (!c) * x c)

namespace CentralShifts
variable {G : Type*} [Group G] (s : CentralShifts G)
variable {a b d e : G} {m n : ℤ}

lemma invertibleShift_neg (m) : s.invertibleShift (-m) = (s.invertibleShift m)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← s.add, neg_add_cancel, s.zero])

def EqUpToShift (x y : G) (m : ℤ) := x = s.invertibleShift m * y

lemma free : s.EqUpToShift a b 0 ↔ a = b := by rw [EqUpToShift, s.zero, one_mul]

lemma eqUpToShift (x : G) (m : ℤ) : s.EqUpToShift (s.invertibleShift m * x) x m := rfl

namespace EqUpToShift
variable {s}

lemma trans (h : s.EqUpToShift a b m) (k : s.EqUpToShift b d n) :
    s.EqUpToShift a d (m+n) := by rw [EqUpToShift,h,k,s.add,mul_assoc]

lemma symm (h : s.EqUpToShift a b m) :
    s.EqUpToShift b a (-m) := by rw [EqUpToShift,h,s.invertibleShift_neg,inv_mul_cancel_left]

lemma right (h : s.EqUpToShift a b m) (x : G) :
    s.EqUpToShift (a*x) (b*x) m := by rw [EqUpToShift,h,mul_assoc]

lemma left (h : s.EqUpToShift a b m) (x : G) :
    s.EqUpToShift (x*a) (x*b) m := by rw [EqUpToShift,h,← mul_assoc,← (s.central m x).eq,mul_assoc]

lemma mul (h : s.EqUpToShift a b m) (k : s.EqUpToShift d e n) :
    s.EqUpToShift (a*d) (b*e) (m+n) :=
  (h.right _).trans (k.left _)

lemma inv (h : s.EqUpToShift a b m) :
    s.EqUpToShift (a⁻¹) (b⁻¹) (-m) := by
  rw [EqUpToShift, h, mul_inv_rev, ← s.invertibleShift_neg, (s.central _ _).eq]

end EqUpToShift

def Shift (x y : G) (m : ℤ) := s.EqUpToShift (x*y) (y*x) m

namespace Shift
variable {s}

lemma free (h : Commute a b) : s.Shift a b 0 :=
  s.free.mpr h.eq

lemma back (h : s.Shift a b m) : s.Shift b a (-m) :=
  EqUpToShift.symm h

lemma mul_right (h : s.Shift a b m) (k : s.Shift a d n) :
    s.Shift a (b*d) (m+n) := by
  have t := EqUpToShift.left k b
  rw [← mul_assoc, ← mul_assoc] at t
  rw [Shift, ← mul_assoc]
  exact (EqUpToShift.right h d).trans t

lemma mul_left (h : s.Shift a b m) (k : s.Shift d b n) :
    s.Shift (a*d) b (m+n) := by
  have t := (h.back.mul_right k.back).back
  rwa [← neg_add, neg_neg] at t

lemma inv_left (h : s.Shift a b m) :
    s.Shift (a⁻¹) b (-m) := by
  have t := EqUpToShift.symm ((EqUpToShift.left h a⁻¹).right a⁻¹)
  rwa [inv_mul_cancel_left, mul_assoc, mul_inv_cancel_right] at t

lemma pow_left (h : s.Shift a b m) (i : ℕ) :
    s.Shift (a^i) b (i*m) := by
  induction i with
  | zero =>
    rw [pow_zero, Nat.cast_zero, zero_mul]
    exact Shift.free (Commute.one_left _)
  | succ i ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact ih.mul_left h

lemma zpow_left (h : s.Shift a b m) (i : ℤ) :
    s.Shift (a^i) b (i*m) := by
  cases i with
  | ofNat i => rw [Int.ofNat_eq_natCast,zpow_natCast]; exact h.pow_left i
  | negSucc i =>
    rw [zpow_negSucc]
    change s.Shift ((a^(i+1))⁻¹) b ((-(i.succ : ℤ))*m)
    rw [neg_mul]
    exact (h.pow_left (i+1)).inv_left

lemma zpow_right (h : s.Shift a b m) (i : ℤ) :
    s.Shift a (b^i) (i*m) := by
  have t := (h.back.zpow_left i).back
  rwa [mul_neg, neg_neg] at t

lemma slide (h : s.Shift b d m) (x y : G) :
    s.EqUpToShift ((x*b)*(d*y)) ((x*d)*(b*y)) m := by
  simpa only [mul_assoc] using ((EqUpToShift.left h x).right y)

end Shift

lemma ratio_product
    {x₁ x₂ y₁ y₂ z₁ z₂ : G} {p : ℤ}
    (bright : s.EqUpToShift (x₁*y₁) z₁ m)
    (dark : s.EqUpToShift (y₂*x₂) z₂ n)
    (turn : s.Shift x₂ y₁ p) :
    s.EqUpToShift ((x₁*x₂⁻¹)*(y₁*y₂⁻¹)) (z₁*z₂⁻¹) (-p + (m + -n)) := by
  refine (turn.inv_left.slide _ _).trans (bright.mul ?_)
  rw [← mul_inv_rev]
  exact dark.inv

variable {v w : TorusLabel}

def ratio (h : Primitive v) := s.primitiveShift h true * (s.primitiveShift h false)⁻¹

lemma ratio_neg (h : Primitive v) : s.ratio h.neg = (s.ratio h)⁻¹ := by
  obtain ⟨m, g⟩ := s.neg h
  have a (c) : s.EqUpToShift (s.primitiveShift h.neg c) ((s.primitiveShift h c)⁻¹) m := g c
  have b := (a true).mul (a false).inv
  rw [add_neg_cancel, s.free] at b
  rw [ratio, ratio, b, mul_inv_rev, inv_inv]
  exact (s.comm h).inv_left.eq

lemma ratio_join (h : intersectionNumber w v = 1) :
    s.EqUpToShift (s.ratio (primitive_right h) * s.ratio (primitive_left h))
      (s.ratio (primitive_sum h)) 2 ∧
    s.EqUpToShift (s.ratio (primitive_left h) * s.ratio (primitive_right h))
      (s.ratio (primitive_sum h)) (-2) := by
  obtain ⟨m, n, e⟩ := s.join h
  have k (c) :
      s.Shift (s.primitiveShift (primitive_right h) c) (s.primitiveShift (primitive_left h) (!c))
        (m-n-2) :=
    (e c).2.2
  constructor
  · rw [show 2 = -(m-n-2)+(m+ -n) by omega]
    exact s.ratio_product (e true).1 (e false).2.1 (k false)
  · rw [show -2 = -(-(m-n-2))+(n+ -m) by omega]
    exact s.ratio_product (e true).2.1 (e false).1 (k true).back

lemma ratio_shift (h : intersectionNumber w v = 1) :
    s.Shift (s.ratio (primitive_right h)) (s.ratio (primitive_left h)) 4 :=
  (s.ratio_join h).1.trans (s.ratio_join h).2.symm

lemma basis : intersectionNumber secondSlope firstSlope = 1 := rfl

def turn (v : TorusLabel) :=
  s.invertibleShift (-2*v.1*v.2) * (s.ratio primitive_firstSlope ^ v.1 *
      s.ratio primitive_secondSlope ^ v.2)

lemma turn_zero : s.turn 0 = 1 := by simp [turn, s.zero]

lemma turn_add (v w) :
    s.EqUpToShift (s.turn v * s.turn w) (s.turn (v+w)) (2*intersectionNumber w v) := by
  unfold turn
  rw [Prod.fst_add, Prod.snd_add, zpow_add, zpow_add]
  rw [show 2*intersectionNumber w v =
    (-2*v.1*v.2 + -2*w.1*w.2) + ((w.1*(v.2*(-4))) + -(-2*(v.1+w.1)*(v.2+w.2))) by
    unfold intersectionNumber; ring]
  refine ((s.eqUpToShift _ _).mul (s.eqUpToShift _ _)).trans ?_
  exact ((((s.ratio_shift basis).back.zpow_left v.2).zpow_right w.1).slide _ _).trans
    (s.eqUpToShift _ _).symm

lemma turn_parallel {v w} (h : intersectionNumber w v = 0) :
    s.turn (v+w) = s.turn v * s.turn w := by
  have t := s.turn_add v w
  rw [h, mul_zero, s.free] at t
  exact t.symm

lemma turn_neg (v) : s.turn (-v) = (s.turn v)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← s.turn_parallel, neg_add_cancel, turn_zero]
  rw [meet_neg_right, meet_self, neg_zero]

lemma turn_nsmul (v) (m : ℕ) : s.turn (m • v) = s.turn v ^ m := by
  induction m with
  | zero => rw [zero_smul,turn_zero,pow_zero]
  | succ m ih =>
    rw [succ_nsmul, turn_parallel, ih, pow_succ]
    rw [meet_nsmul_right, meet_self, mul_zero]

lemma turn_prim (h : Primitive v) : s.turn v = s.ratio h := by
  refine primitive_induction (motive := fun v => ∀ k : Primitive v, s.turn v = s.ratio k)
    v h ?_ ?_ ?_ ?_ h
  · intro; simp [turn, firstSlope, s.zero]
  · intro; simp [turn, secondSlope, s.zero]
  · intro w k ih _
    rw [turn_neg, ih k, s.ratio_neg k]
  · intro a b k i j _
    have t := s.turn_add a b
    rw [k, mul_one, i (primitive_right k), j (primitive_left k)] at t
    exact s.free.mp (t.symm.trans (s.ratio_join k).1)

def Equal (x y : G) := ∃ m, s.EqUpToShift x y m

namespace Equal
variable {s}

lemma of_eq (h : a = b) : s.Equal a b := ⟨0, s.free.mpr h⟩

lemma refl (a) : s.Equal a a := of_eq rfl

lemma trans (h : s.Equal a b) (k : s.Equal b d) : s.Equal a d :=
  ⟨_, h.choose_spec.trans k.choose_spec⟩

lemma symm (h : s.Equal a b) : s.Equal b a := ⟨_, h.choose_spec.symm⟩

lemma mul (h : s.Equal a b) (k : s.Equal d e) :
    s.Equal (a*d) (b*e) := ⟨_, h.choose_spec.mul k.choose_spec⟩

lemma inv (h : s.Equal a b) : s.Equal (a⁻¹) (b⁻¹) := ⟨_, h.choose_spec.inv⟩

end Equal

lemma primitiveShift_rel (h : intersectionNumber w v = 1) (c d) :
    ∃ m, s.Shift (s.primitiveShift (primitive_right h) c) (s.primitiveShift (primitive_left h) d)
      m := by
  obtain ⟨m, n, e⟩ := s.join h
  by_cases g : c = d
  · subst d
    exact ⟨_, EqUpToShift.trans (e c).1 (EqUpToShift.symm (e c).2.1)⟩
  · rw [show d = !c from by cases c <;> cases d <;> first | rfl | contradiction]
    exact ⟨_, (e c).2.2⟩

def coordinateProduct (c : Bool) (v : TorusLabel) :=
  s.primitiveShift primitive_firstSlope c ^ v.1 * s.primitiveShift primitive_secondSlope c ^ v.2

lemma coordinateProduct_zero (c) : s.coordinateProduct c 0 = 1 := by simp [coordinateProduct]

lemma coordinateProduct_add (c v w) :
    s.Equal (s.coordinateProduct c v * s.coordinateProduct c w) (s.coordinateProduct c (v+w)) := by
  obtain ⟨_, g⟩ := s.primitiveShift_rel basis c c
  rw [coordinateProduct, coordinateProduct, coordinateProduct, Prod.fst_add, Prod.snd_add, zpow_add,
      zpow_add]
  exact ⟨_, ((g.back.zpow_left v.2).zpow_right w.1).slide _ _⟩

lemma coordinateProduct_neg (c v) :
    s.Equal (s.coordinateProduct c (-v)) ((s.coordinateProduct c v)⁻¹) := by
  have t := s.coordinateProduct_add c (-v) v
  rw [neg_add_cancel, coordinateProduct_zero] at t
  simpa using t.mul (.refl ((s.coordinateProduct c v)⁻¹))

lemma coordinateProduct_prim (h : Primitive v) (c) :
    s.Equal (s.primitiveShift h c) (s.coordinateProduct c v) := by
  refine primitive_induction (motive := fun v => ∀ h : Primitive v, s.Equal (s.primitiveShift h c)
      (s.coordinateProduct c v))
    v h ?_ ?_ ?_ ?_ h
  · intro; exact .of_eq (by simp [coordinateProduct, firstSlope])
  · intro; exact .of_eq (by simp [coordinateProduct, secondSlope])
  · intro a k ih _
    obtain ⟨_, e⟩ := s.neg k
    exact Equal.trans ⟨_, e c⟩ ((ih k).inv.trans (s.coordinateProduct_neg ..).symm)
  · intro a b k i j _
    obtain ⟨_, _, e⟩ := s.join k
    exact Equal.trans ⟨_, EqUpToShift.symm (e c).1⟩
      (((i _).mul (j _)).trans (s.coordinateProduct_add ..))

lemma coordinateProduct_shift (v w) :
    ∃ m, s.Shift (s.coordinateProduct false v) (s.coordinateProduct true w) m := by
  have same {v} (h : Primitive v) :
      s.Shift (s.primitiveShift h false) (s.primitiveShift h true) 0 :=
    .free (s.comm h).symm
  obtain ⟨_, e⟩ := s.primitiveShift_rel basis false true
  obtain ⟨_, f⟩ := s.primitiveShift_rel basis true false
  exact ⟨_,
    ((((same primitive_firstSlope).zpow_right w.1).mul_right (e.zpow_right w.2)).zpow_left v.1).mul_left
      (((f.back.zpow_right w.1).mul_right ((same primitive_secondSlope).zpow_right w.2)).zpow_left v.2)⟩

def normal (v w : TorusLabel) := s.coordinateProduct true v * s.coordinateProduct false w

lemma normal_left (v) : s.normal v 0 = s.coordinateProduct true v := by
  rw [normal, coordinateProduct_zero, mul_one]

lemma normal_right (w) : s.normal 0 w = s.coordinateProduct false w := by
  rw [normal, coordinateProduct_zero, one_mul]

lemma normal_zero : s.normal 0 0 = 1 := by rw [normal_left, coordinateProduct_zero]

lemma normal_add (u v w z) :
    s.Equal (s.normal u v * s.normal w z) (s.normal (u+w) (v+z)) := by
  obtain ⟨_, g⟩ := s.coordinateProduct_shift v w
  exact Equal.trans ⟨_, g.slide _ _⟩ ((s.coordinateProduct_add ..).mul (s.coordinateProduct_add ..))

end CentralShifts
end SlotActions

end

end OAI.Geometry.ExoticSphere

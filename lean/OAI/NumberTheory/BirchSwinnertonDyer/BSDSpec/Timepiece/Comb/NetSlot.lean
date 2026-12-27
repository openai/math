module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.CombSlot

/-!
# Elementary slot identities
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb

section Absorb

/-! Shorthand for calculations involving projections. The basic relation
`x*y = x` expresses factorization through restriction to a slot (when `y`
is a rewrite). Only associativity is needed here. -/

variable {A B : Type*} [Semigroup A] [Semigroup B] {x y z : A}

lemma absorb (h : x * y = x) (k : y * z = y) : x * z = x := by
  rw [← h, mul_assoc, k]

lemma absorb_left (x : A) (h : y * z = y) : x * y * z = x * y := by
  rw [mul_assoc, h]

lemma absorb_mul (h : x * y = x) (k : x * z = x) : x * (y * z) = x := by
  rw [← mul_assoc, h, k]

lemma absorb_middle {w : A} (h : Commute x y) (k : z * y = z) (l : y * w = y) :
    z * x * w = z * x := by
  rw [← k, mul_assoc z y x, ← h.eq, ← mul_assoc z x, mul_assoc, l]

lemma map_absorb {F : Type*} [FunLike F A B] [MulHomClass F A B] (f : F)
    (h : x * y = x) : f x * f y = f x := by rw [← map_mul, h]

end Absorb

variable {A : Type*} [Ring A] [Calculus A] {G : Grid A}
variable {P Q R : G.Pair} {r s t : ℝ} {U : Slot P r} {V : Slot Q s} {T : Slot R t}

namespace Slot

attribute [simp] range fix common

variable (U)

@[simp] lemma write_rep (i a) : U.write i a * U.rep = U.write i a := U.common ..
@[simp] lemma rep_write (i a) : U.rep * U.write i a = U.rep := U.common ..
@[simp] lemma rep_mul : U.rep * U.rep = U.rep := U.common ..

@[simp] lemma rep_range : P.strip false 0 r * U.rep = U.rep := by
  simpa only [zero_add, rep] using U.range false 0

@[simp] lemma rep_fix : U.rep * P.strip false 0 r = P.strip false 0 r := by
  simpa only [zero_add, rep] using U.fix false 0

lemma rep_filtered : Loss P U.rep 0 := U.filtered false 0
lemma rep_supported : P.Supported U.rep := U.supported false 0

lemma onAxes_common {I : Type} (e : Bool ↪ I) (i a j b) :
    onAxes e (U.write i a) * onAxes e (U.write j b) = onAxes e (U.write i a) :=
  map_absorb _ (U.common ..)

lemma Restricts.refl : U.Restricts U := U.rep_mul

variable {U}

lemma Restricts.trans (h : U.Restricts V) (k : V.Restricts T) : U.Restricts T :=
  absorb h k

lemma Restricts.rep_write (h : U.Restricts V) (i a) :
    U.rep * V.write i a = U.rep :=
  absorb h (V.rep_write ..)

lemma Restricts.write_rep (h : U.Restricts V) (i a) :
    U.write i a * V.rep = U.write i a :=
  absorb (U.write_rep ..) h

lemma Restricts.write (h : U.Restricts V) (i a j b) :
    U.write i a * V.write j b = U.write i a :=
  absorb (h.write_rep ..) (V.rep_write ..)

lemma restricts_iff (i a j b) :
    U.Restricts V ↔ U.write i a * V.write j b = U.write i a :=
  ⟨fun h => h.write .., fun h => absorb (absorb (U.rep_write ..) h) (V.write_rep ..)⟩

lemma Restricts.write_eq (h : U.Restricts V) {i j : Bool} {a b : ℝ}
    (range : P.strip i a (a + r) = Q.strip j b (b + s)) :
    U.write i a = V.write j b := by
  rw [← h.write i a j b, ← V.range j b, ← range, ← mul_assoc, U.fix]

lemma Restricts.eq {V : Slot P r} (h : U.Restricts V) : U = V := by
  have : U.write = V.write := funext fun _ => funext fun _ => h.write_eq rfl
  cases U; cases V; congr

lemma Flip.write (h : U.Flip V) (i a j b) :
    U.write i a * onAxes yx (V.write j b) = U.write i a :=
  absorb (absorb (U.write_rep ..) h) (map_absorb _ (V.rep_write ..))

end Slot

namespace Leaf

lemma path_xy (h : Leaf U V) (i a) : path U V * onAxes xy (U.write i a) = path U V := by
  rw [path, (h ..).eq, mul_assoc, U.onAxes_common]

lemma path_yz (U : Slot P r) (V : Slot Q s) (i a) :
    path U V * onAxes yz (V.write i a) = path U V := by
  rw [path, mul_assoc, V.onAxes_common]

lemma idem (h : Leaf U V) : path U V * path U V = path U V :=
  absorb_mul (h.path_xy false 0) (path_yz U V true 0)

/-- Outer rewrite on xy respects restriction on yz. -/
lemma keep_yz (h : Leaf U V) (a i b j c) :
    onAxes yz (V.write i b) * onAxes xy (U.write false a) * onAxes yz (V.write j c) =
      onAxes yz (V.write i b) * onAxes xy (U.write false a) :=
  absorb_middle (h a 0) (V.onAxes_common ..) (V.onAxes_common ..)

lemma keep_xy (h : Leaf U V) (a i b j c) :
    onAxes xy (U.write i b) * onAxes yz (V.write true a) * onAxes xy (U.write j c) =
      onAxes xy (U.write i b) * onAxes yz (V.write true a) :=
  absorb_middle (h 0 a).symm (U.onAxes_common ..) (U.onAxes_common ..)

lemma path_factor (h : Leaf U V) (a i b) :
    onAxes yz (V.write i b) * onAxes xy (U.write false a) * path U V =
      onAxes yz (V.write i b) * onAxes xy (U.write false a) :=
  absorb_mul (absorb_left _ (U.onAxes_common ..)) (h.keep_yz ..)

lemma path_factor' (h : Leaf U V) (a i b) :
    onAxes xy (U.write i a) * onAxes yz (V.write true b) * path U V =
      onAxes xy (U.write i a) * onAxes yz (V.write true b) :=
  absorb_mul (h.keep_xy ..) (absorb_left _ (V.onAxes_common ..))

end Leaf

namespace Triangle

lemma write (k : Triangle U V T) (i a) :
    path U V * onAxes xz (T.write i a) = path U V :=
  absorb k (map_absorb _ (T.rep_write ..))

lemma factor (k : Triangle U V T) (h : Leaf U V) (a i b j c) :
    onAxes yz (V.write i b) * onAxes xy (U.write false a) * onAxes xz (T.write j c) =
      onAxes yz (V.write i b) * onAxes xy (U.write false a) :=
  absorb (h.path_factor ..) (k.write ..)

lemma up {S : G.Pair} {u : ℝ} {W : Slot S u} (k : Triangle U V T)
    (hw : T.Restricts W) : Triangle U V W :=
  absorb k (map_absorb _ hw)

end Triangle

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb

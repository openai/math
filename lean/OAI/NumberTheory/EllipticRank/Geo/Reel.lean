module

public import OAI.NumberTheory.EllipticRank.Geo.Population

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Geo

open FW Housing
open scoped Stage Layer Shape Rise Classical

variable {p : Stage}

open scoped Fin.CommRing in
/-- Cyclic shift on phase positions. -/
def spin (a : ℤ) (x : Phase p) : Phase p := (((x.val:ℤ) + a : ℤ) : Fin p.half)

def carry (a : ℤ) (x : Phase p) := (x.val+a) / p.half

/-- Accompanying sign (flip on wrap-around). -/
def twist (a : ℤ) (x : Phase p) : ℤ := (carry a x).negOnePow

variable (a b : ℤ) (x : Phase p)

@[simp] theorem twist_ne : twist a x ≠ 0 := Units.ne_zero _

@[simp] theorem twist_abs : |twist a x| = 1 := by
  rw [← Int.natCast_natAbs,twist,Int.units_natAbs]; rfl

open scoped Fin.CommRing in
theorem spin_val : ((spin a x).val : ℤ) = (x.val+a)%p.half := by
  rw [spin,Fin.val_intCast]
  exact Int.toNat_of_nonneg (Int.emod_nonneg _ (by have := x.isLt; omega))

theorem spin_carry : (spin a x).val + (p.half:ℤ)*carry a x = x.val+a := by
  rw [spin_val]; exact Int.emod_add_mul_ediv ..

theorem spun (y : Phase p) (k : ℤ) (e : y.val + (p.half:ℤ)*k = x.val+a) :
    spin a x = y ∧ twist a x = (k.negOnePow:ℤ) := by
  constructor
  · apply Fin.ext; apply Int.ofNat_inj.mp
    rw [spin_val,←e,Int.add_mul_emod_self_left]
    exact Int.emod_eq_of_lt (by omega) (by omega)
  · rw [twist,carry,←e,Int.add_mul_ediv_left _ _ (by have := x.isLt; omega),
        Int.ediv_eq_zero_of_lt (by omega) (by omega),zero_add]

@[simp] theorem spin_zero : spin 0 x = x := (spun _ _ _ 0 (by simp)).1

@[simp] theorem twist_zero : twist 0 x = 1 := by
  rw [(spun _ _ x 0 (by simp)).2]
  simp

theorem spin_half :
    spin p.half x = x ∧ twist p.half x = -1 := by simpa using spun p.half x x 1 (by simp)

theorem spin_period :
    spin (2*p.half*a) x = x ∧ twist (2*p.half*a) x = 1 := by
  simpa [Int.negOnePow_two_mul] using spun (2*p.half*a) x x (2*a) (by ring)

private theorem spin_add_twist :
    spin (a+b) x = spin a (spin b x) ∧
    twist (a+b) x = twist a (spin b x) * twist b x := by
  simpa only [twist, Int.negOnePow_add, Units.val_mul] using
    spun (a+b) x (spin a (spin b x)) (carry a (spin b x) + carry b x) (by
      linarith only [spin_carry a (spin b x), spin_carry b x])

theorem spin_add : spin (a+b) x = spin a (spin b x) := (spin_add_twist ..).1

theorem twist_add : twist (a+b) x = twist a (spin b x) * twist b x := (spin_add_twist ..).2

@[simp] theorem spin_neg_spin : spin (-a) (spin a x) = x := by rw [←spin_add]; simp

@[simp] theorem spin_spin_neg : spin a (spin (-a) x) = x := by rw [←spin_add]; simp

@[simp] theorem spin_inj (y) : spin a x = spin a y ↔ x = y :=
  (Function.LeftInverse.injective (spin_neg_spin a)).eq_iff

/-- Optional shift trit coefficient. -/
def turn (a : Option ℤ) (x y : Phase p) : ℤ :=
  a.elim 0 fun t => if y = spin t x then twist t x else 0

variable {x y z : Phase p} {w v : Option ℤ}

@[simp] theorem turn_none : turn none x y = 0 := rfl

@[simp] theorem turn_some : turn (some a) x y = if y = spin a x then twist a x else 0 := rfl

theorem turn_ne : turn w x y ≠ 0 ↔ ∃ a, w = some a ∧ y = spin a x := by
  cases w <;> simp [twist_ne]

theorem turn_single (h : turn w x y ≠ 0) (g : turn w x z ≠ 0) : y = z := by
  obtain ⟨a,rfl,rfl⟩ := turn_ne.mp h
  simp [twist_ne] at g
  exact g.symm

theorem turn_trit : |turn w x y| ≤ 1 := by
  cases w <;> simp
  split <;> simp

theorem turn_spin :
    turn (w.map (a + ·)) x (spin a y) = twist a y * turn w x y := by
  cases w with
  | none => simp
  | some t =>
    simp only [Option.map_some,turn_some,spin_add,spin_inj]
    split
    · subst y; rw [twist_add]
    · simp

theorem spin_turn :
    turn (w.map (a + ·)) x y = turn w (spin a x) y * twist a x := by
  cases w with
  | none => simp
  | some t =>
    simp only [Option.map_some,turn_some,add_comm a t,spin_add]
    split
    · rw [twist_add]
    · simp

def glue (w v : Option ℤ) := w.bind fun a => v.map (a + ·)

theorem glue_comm (w v) : glue w v = glue v w := by
  cases w <;> cases v <;> simp [glue,add_comm]

theorem turn_glue (h : turn w x y ≠ 0) :
    turn v y z * turn w x y = turn (glue w v) x z := by
  obtain ⟨c,rfl,rfl⟩ := turn_ne.mp h
  rw [turn_some, ite_eq_left rfl, ←spin_turn]
  rfl

theorem turn_both (h : turn (glue w v) x z ≠ 0) :
    ∃ y, turn w x y ≠ 0 ∧ turn v y z ≠ 0 := by
  cases w with
  | none => simp [glue] at h
  | some a =>
    have hw : turn (some a) x (spin a x) ≠ 0 := by simp [twist_ne]
    rw [←turn_glue hw] at h
    exact ⟨_,hw,left_ne_zero_of_mul h⟩

end OAI.NumberTheory.EllipticRank.Geo

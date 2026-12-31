module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorJSysTable

/-!
# Discrete lattice labels

A wrapper type for `IntK` in the zoom field with a discrete representation.
Intervals such as `Zed.set` are tabular. We use these in ADS junction
arguments for large finite lattices of frequencies.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc Ultra
open scoped ZoomCalc.Tablet

variable [Zoom]

@[ext] structure Zed where
  val : K
  int : IntK val

attribute [coe] Zed.val
instance : Coe Zed K := ⟨Zed.val⟩

namespace Zed

theorem val_injective : Function.Injective val :=
  fun _ _ => Zed.ext

instance : LinearOrder Zed := .lift' val val_injective

instance : Zero Zed := ⟨⟨0, .zero⟩⟩
instance : One Zed := ⟨⟨1, .one⟩⟩
instance : Add Zed := ⟨fun x y => ⟨_, x.int.add y.int⟩⟩
instance : Mul Zed := ⟨fun x y => ⟨_, x.int.mul y.int⟩⟩
instance : Neg Zed := ⟨fun x => ⟨_, x.int.neg⟩⟩
instance : Sub Zed := ⟨fun x y => ⟨_, x.int.sub y.int⟩⟩
instance : NatCast Zed := ⟨fun n => ⟨_, .natCast n⟩⟩
instance : IntCast Zed := ⟨fun n => ⟨_, .intCast n⟩⟩

instance : SMul ℕ Zed :=
  ⟨fun n x => ⟨n • x.val, by rw [nsmul_eq_mul]; exact .mul (.natCast n) x.int⟩⟩
instance : SMul ℤ Zed :=
  ⟨fun n x => ⟨n • x.val, by rw [zsmul_eq_mul]; exact .mul (.intCast n) x.int⟩⟩
instance : Pow Zed ℕ := ⟨fun x n => ⟨x.val ^ n, by
  induction n with
  | zero => rw [pow_zero]; exact .one
  | succ _ ih => rw [pow_succ]; exact ih.mul x.int
⟩⟩

instance : CommRing Zed :=
  val_injective.commRing val rfl rfl (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ => rfl) (fun _ => rfl)

instance : IsStrictOrderedRing Zed :=
  Function.Injective.isStrictOrderedRing val rfl rfl (fun _ _ => rfl) (fun _ _ => rfl)
    .rfl .rfl

@[simp, norm_cast] theorem val_zero : val (0) = 0 := rfl
@[simp, norm_cast] theorem val_one : val (1) = 1 := rfl
@[simp, norm_cast] theorem val_natCast (n : ℕ) : val (n) = n := rfl
@[simp, norm_cast] theorem val_intCast (n : ℤ) : val (n) = n := rfl
@[simp, norm_cast] theorem val_add (x y : Zed) : val (x + y) = x.val + y.val := rfl
@[simp, norm_cast] theorem val_neg (x : Zed) : val (-x) = -x.val := rfl
@[simp, norm_cast] theorem val_sub (x y : Zed) : val (x - y) = x.val - y.val := rfl
@[simp, norm_cast] theorem val_mul (x y : Zed) : val (x * y) = x.val * y.val := rfl
@[simp, norm_cast] theorem val_pow (x : Zed) (n : ℕ) : val (x ^ n) = x.val ^ n := rfl
@[simp, norm_cast] theorem val_nsmul (n : ℕ) (x : Zed) : val (n • x) = n • x.val := rfl
@[simp, norm_cast] theorem val_zsmul (n : ℤ) (x : Zed) : val (n • x) = n • x.val := rfl

variable {x y : Zed}
@[simp, norm_cast] theorem val_le : x.val ≤ y.val ↔ x ≤ y := .rfl
@[simp, norm_cast] theorem val_lt : x.val < y.val ↔ x < y := .rfl
@[simp, norm_cast] theorem val_eq : x.val = y.val ↔ x = y := val_injective.eq_iff

@[simp, norm_cast] theorem val_abs (x : Zed) : val |x| = |x.val| := by
  cases le_total 0 x with
  | inl h => rw [abs_of_nonneg h, abs_of_nonneg (show 0 ≤ x.val from h)]
  | inr h => rw [abs_of_nonpos h, abs_of_nonpos (show x.val ≤ 0 from h)]; rfl

def cast : Zed →+* K where
  toFun := val
  map_one' := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

def floor (a : K) : Zed := ⟨a.floor, .floor a⟩

@[simp] theorem val_floor (a : K) : (floor a).val = a.floor := rfl
@[simp] theorem le_floor {a : K} : x ≤ floor a ↔ x.val ≤ a := x.int.le_floor_iff

instance : Reps Zed ℤ :=
  ⟨fun (x : Zed) (i : Hy ℤ) => Reads x.val (fun [ix:UIdx] => Int.cast (@i ix)),
   Zed.int,
   fun h g => val_injective (Reps.unique h g),
   fun h e => h.congr (e.mono fun v => congrArg (Int.cast : ℤ → ℝ) v)⟩

theorem reads {i : Hy ℤ} : Reads x i ↔ Reads x.val (↑i) := .rfl

instance : DiscreteZ Zed :=
  ⟨fun h g => ((reads.mp h).eq_int_iff (reads.mp g)).mp rfl⟩

theorem reads_round {u : Hy ℝ} (hx : Reads x.val u) : Reads x ⌊u + 1/2⌋ := by
  obtain ⟨i, hi⟩ := exists_reads x
  have hu : Reads (x.val + 1/2) (u + 1/2) :=
    hx.add (Reads.one.div (.ofNat 2) (by norm_num))
  have lo := (reads.mp hi).ev_lt hu (lt_add_of_pos_right _ (by norm_num))
  have hi' := hu.ev_lt ((reads.mp hi).add .one)
    (add_lt_add_right (by norm_num : (1:K)/2<1) _)
  refine hi.congr ?_
  exact (lo.and hi').mono fun e => (Int.floor_eq_iff.mpr ⟨e.1.le, e.2⟩).symm

variable {A R : Type} [Reps A R] {f g : A → Zed} {U : Set A}

theorem lifts_val_iff :
    LiftsOn (fun a => (f a).val) U ↔ LiftsOn f U := by
  constructor
  · rintro ⟨r, hr⟩
    exact ⟨fun a => ⌊r a + 1/2⌋, fun {_} ha {_} hx => reads_round (hr ha hx)⟩
  · rintro ⟨r, hr⟩
    exact ⟨fun a => (r a : ℝ), fun {_} ha {_} hx => reads.mp (hr ha hx)⟩

instance : RepsGroup Zed ℤ where
  zero := by simp only [reads, val_zero, Int.cast_zero]; exact .zero
  add h g := by
    simp only [reads, val_add, Int.cast_add]
    exact (reads.mp h).add (reads.mp g)
  neg h := by
    simp only [reads, val_neg, Int.cast_neg]
    exact (reads.mp h).neg

instance : RepsOne Zed ℤ :=
  ⟨by simp only [reads, val_one, Int.cast_one]; exact .one⟩

instance : RepsMul Zed ℤ where
  mul h g := by
    simp only [reads, val_mul, Int.cast_mul]
    exact (reads.mp h).mul (reads.mp g)

variable {i j : Hy ℤ}

theorem le_iff (h : Reads x i) (g : Reads y j) : x ≤ y ↔ Ev (i ≤ j) :=
  (reads.mp h).le_int_iff (reads.mp g)

theorem lt_iff (h : Reads x i) (g : Reads y j) : x < y ↔ Ev (i < j) :=
  (reads.mp h).lt_int_iff (reads.mp g)

theorem reads_abs (h : Reads x i) : Reads |x| |i| := by
  simp only [reads, val_abs, Int.cast_abs]
  exact (reads.mp h).abs

theorem lifts_le (h : LiftsOn f U) (k : LiftsOn g U) :
    LiftsOn (fun a => f a ≤ g a) U := by
  obtain ⟨r, h⟩ := h
  obtain ⟨s, k⟩ := k
  exact ⟨fun x => r x ≤ s x, fun {_} ha {_} hi =>
    reads_prop_iff.mpr (le_iff (h ha hi) (k ha hi))⟩

theorem lifts_lt (h : LiftsOn f U) (k : LiftsOn g U) :
    LiftsOn (fun a => f a < g a) U := by
  obtain ⟨r, h⟩ := h
  obtain ⟨s, k⟩ := k
  exact ⟨fun x => r x < s x, fun {_} ha {_} hi =>
    reads_prop_iff.mpr (lt_iff (h ha hi) (k ha hi))⟩

theorem lifts_abs (h : LiftsOn f U) : LiftsOn (fun a => |f a|) U := by
  obtain ⟨r, h⟩ := h
  exact ⟨fun x => |r x|, fun {_} ha {_} hi => reads_abs (h ha hi)⟩

/-- The interval `[-b, b]`. -/
def set (b : Zed) : Set Zed := {x | |x| ≤ b}

@[simp] theorem mem_set {b : Zed} : x ∈ b.set ↔ |x| ≤ b := .rfl

theorem reads_card (h : Reads x i) :
    Reads (max (x.val+x.val+1) 0) (↑(Finset.Icc (-i) i).card) := by
  have aux (n : ℤ) : (n.toNat : ℝ) = max (n:ℝ) 0 := by
    exact_mod_cast (show (n.toNat : ℤ) = max n 0 by omega)
  simp only [Int.card_Icc, sub_neg_eq_add, aux, Int.cast_add, Int.cast_one]
  have h₁ := reads.mp h
  rw [add_right_comm]
  exact ((h₁.add .one).add h₁).max .zero

theorem tabulates_set (h : Reads x i) :
    Tabulates x.set (Finset.Icc (-i) i) where
  moderate := (reads_card h).moderate
  complete {a _} ha := by
    simp only [Finset.mem_Icc, ← abs_le]
    exact (le_iff (reads_abs (x := a.val) ha) h).mp a.property
  sound {j} hj := by
    simp only [Finset.mem_Icc, ← abs_le] at hj
    have h' : Moderate ↑j :=
      (reads.mp h).moderate.of_bound (.of_abs_le
        (hj.mono fun e => le_trans (by exact_mod_cast e) (le_abs_self _)))
    have h'' : Reads (⟨K.of ↑j, ⟨j, h'.reads⟩⟩ : Zed) j := h'.reads
    exact ⟨⟨_, (le_iff (reads_abs h'') h).mpr hj⟩, h''⟩

instance (b : Zed) : Tabular b.set := by
  obtain ⟨i, h⟩ := exists_reads b
  exact (tabulates_set h).tabular

theorem card_set (b : Zed) : tabCard b.set = max (b.val+b.val+1) 0 := by
  obtain ⟨i, h⟩ := exists_reads b
  exact Reps.unique (tabulates_set h).reads_tabCard (reads_card h)

end Zed

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J

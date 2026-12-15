module

public import OAI.NumberTheory.Beal.Cone.PriceModel
import OAI.NumberTheory.Transcendence.Arith.Place.Value

@[expose] public section

namespace OAI.NumberTheory.Beal
noncomputable section

open Cone Filter

namespace LocalModel
open scoped Classical

/-- Inner stage; the finite set will allow approximation sequences, not just constants. -/
def ι (B : Type) : Type := ℕ × Finset (ℕ → B)

/-- Exhaustion ultrafilter. -/
def U (B : Type) : Ultrafilter (ι B) :=
  (Ultrafilter.of atTop : Ultrafilter (ℕ × Finset (ℕ → B)))

variable {B : Type}

def prec (i : ι B) : ℕ := i.1 + 1

theorem prec_pos (i : ι B) : 0 < prec i := Nat.succ_pos _

theorem eventually_ge_mem (k : ℕ) (s : Finset (ℕ → B)) :
    ∀ᶠ i in U B, k ≤ prec i ∧ s ⊆ i.2 := by
  filter_upwards [show ∀ᶠ (i : ι B) in U B, (k, s) ≤ (i : ℕ × Finset (ℕ → B)) from
    Ultrafilter.of_le (atTop : Filter (ℕ × Finset (ℕ → B))) (eventually_ge_atTop (k, s))] with i hi
  exact ⟨le_trans hi.1 (Nat.le_add_right ..), hi.2⟩

theorem tendsto_prec : Tendsto prec (U B).toFilter atTop :=
  tendsto_atTop.2 fun k => (eventually_ge_mem k ∅).mono fun _ hi => hi.1

end LocalModel

open LocalModel in
/-- Data needed for an inner lab. -/
structure LocalModel (B : Type) [Field B] [CharZero B] (p : Nat.Primes)
    extends PriceAt B where
  av_p_lt : av p.val < 1
  hasQbar : Nonempty (AlgebraicClosure ℚ →+* B)
  /-- Lab scalars (includes strict integers and all algebraic local integers). -/
  O : Subring B
  O_le_int : O ≤ toPriceAt.int
  mem_O_of_lt : ∀ {x}, av x < 1 → x ∈ O
  mem_O_of_alg : ∀ {x}, av x ≤ 1 → IsAlgebraic ℚ x → x ∈ O
  /-- Stage subrings included in the lab scalars; exhaustion even for sequences indexed
  by precision. -/
  S : ι B → Subring B
  S_le_O : ∀ i, S i ≤ O
  eventually_mem_S_seq : ∀ (x : ℕ → B), (∀ n, x n ∈ O) →
    ∀ᶠ i in U B, x (prec i) ∈ S i
  /-- Finite ring at this precision. -/
  R : ι B → Type
  [commRing : ∀ i, CommRing (R i)]
  [finite : ∀ i, Finite (R i)]
  π : ∀ i, S i →+* R i
  π_surj : ∀ i, Function.Surjective (π i)
  π_eq_zero : ∀ {i} (x : S i), π i x = 0 ↔ av x ≤ av p.val ^ prec i

attribute [instance] LocalModel.commRing LocalModel.finite

namespace LocalModel
variable {B : Type} [Field B] [CharZero B] {p : Nat.Primes}
variable (L : LocalModel B p) {i : ι B} {x y : B}
open scoped Classical

theorem mem_O_of_isIntegral (hx : IsIntegral ℤ x) : x ∈ L.O :=
  L.mem_O_of_alg
    (OAI.NumberTheory.Transcendence.Arith.abv_le_one_of_isIntegral L.ultra hx)
    (hx.tower_top.isAlgebraic)

theorem av_le_one (hx : x ∈ L.O) : L.av x ≤ 1 :=
  L.mem_int.mp (L.O_le_int hx)

theorem av_le_one_of_mem (hx : x ∈ L.S i) : L.av x ≤ 1 :=
  L.av_le_one (L.S_le_O i hx)

theorem eventually_mem_S (hx : x ∈ L.O) : ∀ᶠ i in U B, x ∈ L.S i :=
  L.eventually_mem_S_seq (fun _ => x) fun _ => hx

theorem av_p_pos : 0 < L.av p.val :=
  L.av.pos (Nat.cast_ne_zero.mpr p.property.ne_zero)

def threshold (i : ι B) : ℝ := L.av p.val ^ prec i

theorem threshold_pos (i : ι B) : 0 < L.threshold i :=
  pow_pos L.av_p_pos _

theorem threshold_lt (i : ι B) : L.threshold i < 1 :=
  pow_lt_one₀ (L.av.nonneg _) L.av_p_lt (prec_pos i).ne'

open scoped Topology in
theorem tendsto_threshold : Tendsto L.threshold (U B) (𝓝 0) :=
  (tendsto_pow_atTop_nhds_zero_of_lt_one L.av_p_pos.le L.av_p_lt).comp tendsto_prec

theorem π_eq_iff {x y : L.S i} :
    L.π i x = L.π i y ↔ L.av ((x : B) - y) ≤ L.threshold i := by
  rw [← sub_eq_zero, ← map_sub]
  exact L.π_eq_zero (x - y)

instance (i : ι B) : Nontrivial (L.R i) :=
  nontrivial_of_ne (L.π i 1) 0 fun h =>
    (L.threshold_lt i).not_ge (by simpa [threshold] using (L.π_eq_zero _).mp h)

/-- Reduction of general elements, outside `S` dummy. -/
def red (i : ι B) (x : B) : L.R i :=
  if h : x ∈ L.S i then L.π i ⟨x, h⟩ else 0

theorem red_of_mem (hx : x ∈ L.S i) : L.red i x = L.π i ⟨x, hx⟩ :=
  dite_eq_left hx

@[simp] theorem red_coe (x : L.S i) : L.red i x = L.π i x :=
  L.red_of_mem x.property

theorem red_eq_iff (hx : x ∈ L.S i) (hy : y ∈ L.S i) :
    L.red i x = L.red i y ↔ L.av (x - y) ≤ L.threshold i := by
  rw [L.red_of_mem hx, L.red_of_mem hy]
  exact L.π_eq_iff

@[simp] theorem red_zero (i : ι B) : L.red i 0 = 0 :=
  (L.red_of_mem (L.S i).zero_mem).trans (map_zero (L.π i))

@[simp] theorem red_one (i : ι B) : L.red i 1 = 1 :=
  (L.red_of_mem (L.S i).one_mem).trans (map_one (L.π i))

theorem red_add (hx : x ∈ L.S i) (hy : y ∈ L.S i) :
    L.red i (x + y) = L.red i x + L.red i y := by
  rw [L.red_of_mem ((L.S i).add_mem hx hy), L.red_of_mem hx, L.red_of_mem hy]
  exact map_add (L.π i) ⟨x, hx⟩ ⟨y, hy⟩

theorem red_mul (hx : x ∈ L.S i) (hy : y ∈ L.S i) :
    L.red i (x * y) = L.red i x * L.red i y := by
  rw [L.red_of_mem ((L.S i).mul_mem hx hy), L.red_of_mem hx, L.red_of_mem hy]
  exact map_mul (L.π i) ⟨x, hx⟩ ⟨y, hy⟩

theorem red_sub (hx : x ∈ L.S i) (hy : y ∈ L.S i) :
    L.red i (x - y) = L.red i x - L.red i y := by
  rw [L.red_of_mem ((L.S i).sub_mem hx hy), L.red_of_mem hx, L.red_of_mem hy]
  exact map_sub (L.π i) ⟨x, hx⟩ ⟨y, hy⟩

@[simp] theorem red_neg (i : ι B) (x : B) : L.red i (-x) = -L.red i x := by
  by_cases hx : x ∈ L.S i
  · simpa using L.red_sub (L.S i).zero_mem hx
  · simp [red, hx]

theorem red_pow (hx : x ∈ L.S i) (n : ℕ) :
    L.red i (x ^ n) = L.red i x ^ n := by
  rw [L.red_of_mem ((L.S i).pow_mem hx _), L.red_of_mem hx]
  exact map_pow (L.π i) ⟨x, hx⟩ n

@[simp] theorem red_natCast (i : ι B) (n : ℕ) : L.red i (n : B) = n := by
  simpa using (L.red_coe (n : L.S i)).trans (map_natCast (L.π i) n)

@[simp] theorem red_intCast (i : ι B) (n : ℤ) : L.red i (n : B) = n := by
  simpa using (L.red_coe (n : L.S i)).trans (map_intCast (L.π i) n)

theorem lift_aux (i : ι B) (x : L.R i) :
    ∃ y ∈ L.S i, L.red i y = x ∧ (x = 0 → y = 0) := by
  by_cases hx : x = 0
  · exact ⟨0, (L.S i).zero_mem, (L.red_zero _).trans hx.symm, fun _ => rfl⟩
  obtain ⟨y, hy⟩ := L.π_surj i x
  exact ⟨y, y.property, (L.red_coe y).trans hy, fun h => (hx h).elim⟩

/-- Chosen lift to the lab integers. -/
def lift (i : ι B) (x : L.R i) : B := (L.lift_aux i x).choose

theorem lift_mem (x : L.R i) : L.lift i x ∈ L.S i :=
  (L.lift_aux i x).choose_spec.1

theorem lift_av (x : L.R i) : L.av (L.lift i x) ≤ 1 :=
  L.av_le_one_of_mem (L.lift_mem x)

@[simp] theorem red_lift (x : L.R i) : L.red i (L.lift i x) = x :=
  (L.lift_aux i x).choose_spec.2.1

@[simp] theorem lift_zero (i : ι B) : L.lift i 0 = 0 :=
  (L.lift_aux i 0).choose_spec.2.2 rfl

theorem lift_red_sub (hx : x ∈ L.S i) :
    L.av (L.lift i (L.red i x) - x) ≤ L.threshold i :=
  (L.red_eq_iff (L.lift_mem _) hx).mp (L.red_lift _)

end LocalModel

end
end OAI.NumberTheory.Beal

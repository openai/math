module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Time.Ticks
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Int.ModEq


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Time
open Set Real

namespace Ticks

variable (g : Ticks) (r : ℝ)

/-- Gap width. -/
def d : ℝ := exp (-|r|) * min g.h 1 / 10000

def loss : ℝ := max (-log g.h) 0

lemma d_pos : 0 < g.d r :=
  div_pos (mul_pos (exp_pos _) (lt_min g.pos zero_lt_one)) (by norm_num)

lemma d_le : g.d r ≤ min g.h 1 / 10000 :=
  div_le_div_of_nonneg_right
    (mul_le_of_le_one_left (le_min g.pos.le (by norm_num))
      (exp_le_one_iff.mpr (neg_nonpos.mpr (abs_nonneg _)))) (by norm_num)

lemma d_le_h : g.d r ≤ g.h / 10000 :=
  (g.d_le r).trans (div_le_div_of_nonneg_right (min_le_left ..) (by norm_num))

lemma d_le_const : g.d r ≤ 1/10000 :=
  (g.d_le r).trans (div_le_div_of_nonneg_right (min_le_right ..) (by norm_num))

lemma log_inv_d : log (g.d r)⁻¹ = |r| + g.loss + log 10000 := by
  have p : 0 < min g.h 1 := lt_min g.pos zero_lt_one
  rw [log_inv, d, log_div (mul_pos (exp_pos _) p).ne' (by norm_num),
     log_mul (exp_pos _).ne' p.ne', log_exp]
  rcases le_total g.h 1 with h|h
  · rw [loss,min_eq_left h,max_eq_left (neg_nonneg.mpr (log_nonpos g.pos.le h))]
    ring
  · rw [loss,min_eq_right h,max_eq_right (neg_nonpos.mpr (log_nonneg h)), log_one]; ring

lemma loss_nonneg : 0 ≤ g.loss := le_max_right ..

/-- Nongap times are safe in the tile test. -/
def Safe (t : ℝ) : Prop := g.Clear (g.d r) t

end Ticks

structure Tile where
  g : Ticks
  r : ℝ
  k : ℕ
  kpos : 0 < k

/-- Tile parameters for a binary stripe test. -/
def Ticks.two (g : Ticks) (r : ℝ) : Tile := ⟨g,r,2,by decide⟩

namespace Tile

variable (a : Tile)

def rate : ℝ := exp |a.r| * 20000 * max a.g.h 1

def n : ℕ := ⌈a.rate⌉₊

lemma rate_pos : 0 < a.rate := by unfold rate; positivity
lemma le_n : a.rate ≤ a.n := Nat.le_ceil _
lemma n_pos : 0 < a.n := by
  exact_mod_cast a.rate_pos.trans_le a.le_n

def fine : Ticks := ⟨0, a.g.h / a.n, div_pos a.g.pos (by exact_mod_cast a.n_pos)⟩

lemma n_fine : (a.n : ℝ) * a.fine.h = a.g.h := by
  have : (a.n : ℝ) ≠ 0 := by exact_mod_cast a.n_pos.ne'
  exact mul_div_cancel₀ _ this

lemma fine_le : a.fine.h ≤ a.g.d a.r / 2 := by
  rw [show a.fine.h = a.g.h / a.n from rfl, div_le_iff₀ (by exact_mod_cast a.n_pos)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left a.le_n (div_nonneg (a.g.d_pos _).le (by norm_num : (0:ℝ) ≤ 2)))
  have eq : min a.g.h 1 * max a.g.h 1 = a.g.h := by
    rcases le_total a.g.h 1 with h|h
    · rw [min_eq_left h,max_eq_right h,mul_one]
    · rw [min_eq_right h,max_eq_left h,one_mul]
  apply le_of_eq
  calc
    a.g.h = min a.g.h 1 * max a.g.h 1 * (exp |a.r|)⁻¹ * exp |a.r| := by
      rw [eq, inv_mul_cancel_right₀ (exp_pos _).ne']
    _ = _ := by rw [rate, Ticks.d, exp_neg]; ring

def count : ℕ := a.n * a.k
lemma count_pos : 0 < a.count := Nat.mul_pos a.n_pos a.kpos

lemma count_le :
    (a.count : ℝ) ≤ (exp |a.r| * 20000 * max a.g.h 1 + 1) * a.k := by
  rw [count,Nat.cast_mul]
  exact mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one a.rate_pos.le).le (by positivity)

abbrev Mark := Fin a.count

def toMark (z : ℤ) : a.Mark := ⟨(z % a.count).toNat, by
  have h : (0:ℤ) < a.count := by exact_mod_cast a.count_pos
  exact (Int.toNat_lt (Int.emod_nonneg _ h.ne')).mpr (Int.emod_lt_of_pos _ h)⟩

def code (x : ℝ) : a.Mark := a.toMark (a.fine.bin x)

lemma code_mod (x : ℝ) : ((a.code x).val : ℤ) = a.fine.bin x % a.count :=
  Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast a.count_pos.ne'))

def interval (m : a.Mark) : Set ℝ := {x | a.code x = m}

lemma tidy (m : a.Mark) : Tidy (a.interval m) :=
  a.fine.stair.set (fun z => a.toMark z = m)

lemma code_shift {x y} (h : a.code x = a.code y) :
    ∃ i : ℤ, |(y-x)-((a.k*i:ℤ):ℝ)*a.g.h| < a.g.d a.r / 2 := by
  have m : a.fine.bin x ≡ a.fine.bin y [ZMOD a.count] := by
    unfold Int.ModEq
    rw [←a.code_mod,←a.code_mod,h]
  obtain ⟨i,e⟩ := Int.modEq_iff_dvd.mp m
  have eq :
      a.fine.round y - a.fine.round x = ((a.k*i:ℤ):ℝ)*a.g.h := by
    simp only [Ticks.round,Ticks.atBin,add_sub_add_left_eq_sub,
      ←sub_mul,←Int.cast_sub,e,count]
    rw [←a.n_fine]; push_cast; ring
  refine ⟨i, ?_⟩
  rw [←eq]
  exact lt_of_lt_of_le (abs_lt.mpr (by
    constructor <;> linarith [a.fine.round_le x, a.fine.round_le y,
      a.fine.lt_round_add x, a.fine.lt_round_add y])) a.fine_le

abbrev Cell := a.Mark × a.Mark

def cell (x y : ℝ) : a.Cell := (a.code x, a.code y)

lemma cell_iff (x y : ℝ) (c : a.Cell) :
    a.cell x y = c ↔ x ∈ a.interval c.1 ∧ y ∈ a.interval c.2 :=
  Prod.ext_iff

lemma color_eq {x y x' y' : ℝ} (h : a.cell x y = a.cell x' y')
    (c : a.g.Safe a.r (x-y)) :
    a.g.bin (x-y) ≡ a.g.bin (x'-y') [ZMOD a.k] := by
  obtain ⟨hx,hy⟩ := Prod.ext_iff.mp h
  obtain ⟨i,u⟩ := a.code_shift hx
  obtain ⟨j,v⟩ := a.code_shift hy
  have near : |(x'-y' + ((a.k*(j-i):ℤ):ℝ)*a.g.h) - (x-y)| < a.g.d a.r := by
    rw [mul_sub, Int.cast_sub, sub_mul, abs_lt]
    rw [abs_lt] at u v
    constructor <;> linarith
  have eq := a.g.bin_same c near
  rw [Ticks.bin_translation] at eq
  rw [←eq, Int.modEq_iff_dvd]
  exact ⟨-(j-i), by ring⟩

/-- Good cells: contain an example outside the gap-width zones. -/
def bright : Set a.Cell :=
  {c | ∃ x y, a.cell x y = c ∧ a.g.Safe a.r (x-y)}

lemma mem_bright {x y} (h : a.g.Safe a.r (x-y)) : a.cell x y ∈ a.bright :=
  ⟨_,_,rfl,h⟩

lemma bright_eq {x y x' y' : ℝ} (h : a.cell x y = a.cell x' y')
    (hb : a.cell x y ∈ a.bright) :
    a.g.bin (x-y) ≡ a.g.bin (x'-y') [ZMOD a.k] := by
  rcases hb with ⟨u,v,e,s⟩
  exact (a.color_eq e s).symm.trans (a.color_eq (e.trans h) s)

/-- Selected cells for a stripe. -/
def lit : Set a.Cell :=
  {c | c ∈ a.bright ∧ ∀ x y, a.cell x y = c → x-y ∈ a.g.stripe}

lemma lit_subset : a.lit ⊆ a.bright := fun _ h => h.1

lemma lit_pos {x y} (h : a.cell x y ∈ a.lit) : x-y ∈ a.g.stripe :=
  h.2 x y rfl

lemma lit_iff {x y} (h : a.cell x y ∈ a.bright) (two : a.k = 2) :
    a.cell x y ∈ a.lit ↔ x-y ∈ a.g.stripe := by
  refine ⟨a.lit_pos,fun p => ⟨h,fun _ _ e => ?_⟩⟩
  have q := a.bright_eq e.symm h
  rw [two] at q
  rw [Ticks.mem_stripe,Int.odd_iff] at p ⊢
  exact Eq.trans q.symm p

end Tile

namespace Ticks

variable (g : Ticks) (r : ℝ)

lemma two_lit {x y} (h : (g.two r).cell x y ∈ (g.two r).bright) :
    (g.two r).cell x y ∈ (g.two r).lit ↔ x-y ∈ g.stripe :=
  (g.two r).lit_iff h rfl

lemma two_count :
    ((g.two r).count : ℝ) ≤ (exp |r| * 20000 * max g.h 1 + 1) * 2 :=
  (g.two r).count_le

/-- If required, the number of bin colors can instead be taken
large enough to distinguish all bin indices occurring on a compact
seam. This is for pointwise obstruction tests, not cost estimates! -/
lemma separates (L : ℝ) :
    ∃ k : ℕ, 0 < k ∧ ∀ x y : ℝ, |x| ≤ L → |y| ≤ L →
      g.bin x ≡ g.bin y [ZMOD k] → g.bin x = g.bin y := by
  let k := (g.bin L - g.bin (-L)).toNat+1
  refine ⟨k,Nat.succ_pos _,fun x y hx hy h => ?_⟩
  have lx := g.bin_mono (abs_le.mp hx).1
  have ly := g.bin_mono (abs_le.mp hy).1
  have ux := g.bin_mono (abs_le.mp hx).2
  have uy := g.bin_mono (abs_le.mp hy).2
  rcases lt_trichotomy (g.bin x) (g.bin y) with l|e|l
  · have := Int.le_of_dvd (by omega) (Int.modEq_iff_dvd.mp h)
    omega
  · exact e
  · have := Int.le_of_dvd (by omega) (Int.modEq_iff_dvd.mp h.symm)
    omega

end Ticks
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Time

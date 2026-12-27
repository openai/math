module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Local.Slot

/-!
# Phase gels

Select narrow intervals on the fundamental phase at p. Each has
its midpoint weight `η` (in depth units log p). Width is also bounded
below: even ordinary powers of x give a good rate interval.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Local

/-- Indices for a finite phase partition. -/
def Gel (p : Nat.Primes) := Fin ⌈100 * Real.log (p : ℕ)⌉₊

namespace Gel

variable {p : Nat.Primes}

instance : Fintype (Gel p) := inferInstanceAs (Fintype (Fin _))
instance : DecidableEq (Gel p) := inferInstanceAs (DecidableEq (Fin _))

abbrev size (p : Nat.Primes) := ⌈100 * Real.log (p : ℕ)⌉₊

def width (p : Nat.Primes) := Real.log (p : ℕ) / size p

def start (i : Gel p) := (Fin.val i : ℝ) * width p

def mid (i : Gel p) := i.start + width p / 2

def η (i : Gel p) := Real.exp (-i.mid)

variable (p)

lemma size_pos : 0 < size p := Nat.ceil_pos.mpr (by have := log_pos p; positivity)

lemma width_le : width p ≤ 0.01 := by
  rw [width, div_le_iff₀ (by exact_mod_cast size_pos p)]
  linarith [show _ ≤ (size p : ℝ) from Nat.le_ceil _]

lemma le_width : 0.009 ≤ width p := by
  rw [width, le_div_iff₀ (by exact_mod_cast size_pos p)]
  have h : 0.5 ≤ Real.log (p : ℕ) := calc
    _ ≤ Real.log 2 := by
      convert Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num) using 1
      norm_num
    _ ≤ _ := Real.log_le_log (by norm_num) (by exact_mod_cast p.2.two_le)
  unfold size
  linarith [Nat.ceil_lt_add_one (show 0 ≤ 100 * Real.log (p : ℕ) by linarith)]

lemma width_pos : 0 < width p := lt_of_lt_of_le (by norm_num) (le_width p)

lemma size_mul_width : (size p : ℝ) * width p = Real.log (p : ℕ) :=
  mul_div_cancel₀ _ (by exact_mod_cast (size_pos p).ne')

variable {p} (i : Gel p)

lemma η_pos : 0 < i.η := Real.exp_pos _

lemma η_le : i.η ≤ 0.996 := by
  have hi : 0 ≤ i.start := mul_nonneg (by positivity) (width_pos p).le
  have hm : 0.0045 ≤ i.mid := by unfold mid; linarith [le_width p]
  rw [η, Real.exp_neg, inv_eq_one_div, div_le_iff₀ (Real.exp_pos _)]
  linarith [Real.add_one_le_exp i.mid]

lemma le_mul_η : 1.004 ≤ (p : ℕ) * i.η := by
  have hi : i.start + width p ≤ Real.log (p : ℕ) := by
    rw [← size_mul_width, start, ← add_one_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Fin.isLt i) (width_pos p).le
  rw [← Real.exp_log (show 0 < ((p : ℕ) : ℝ) by exact_mod_cast p.2.pos), η, ← Real.exp_add, mid]
  refine le_trans ?_ (Real.add_one_le_exp _)
  linarith [le_width p]

def window := Set.Ico i.start (i.start + width p)

lemma window_iff {x : ℝ} (hx : 0 ≤ x) :
    x ∈ i.window ↔ Fin.val i = ⌊x / width p⌋₊ := by
  rw [window, Set.mem_Ico, start, ← add_one_mul, eq_comm,
    Nat.floor_eq_iff (div_nonneg hx (width_pos p).le), le_div_iff₀ (width_pos p), div_lt_iff₀ (width_pos p)]

variable {i}

lemma existsUnique {x : ℝ} (h : x ∈ Set.Ico 0 (Real.log (p : ℕ))) :
    ∃! i : Gel p, x ∈ i.window := by
  simp_rw [window_iff _ h.1]
  have hx := h.2
  rw [← size_mul_width, ← div_lt_iff₀ (width_pos p)] at hx
  refine ⟨⟨_, (Nat.floor_lt (div_nonneg h.1 (width_pos p).le)).mpr hx⟩, rfl, ?_⟩
  intro y hy
  apply Fin.ext
  exact hy

lemma le_exp {x : ℝ} (h : x ∈ i.window) :
    0.99 * i.η ≤ Real.exp (-x) := by
  rw [η, ← le_div_iff₀ (Real.exp_pos _), ← Real.exp_sub, mid]
  refine le_trans ?_ (Real.add_one_le_exp _)
  linarith [width_le p,h.2]

lemma exp_le {x : ℝ} (h : x ∈ i.window) :
    Real.exp (-x) ≤ 1.01 * i.η := by
  rw [η, ← div_le_iff₀' (by norm_num), div_eq_mul_inv,
    ← le_div_iff₀' (Real.exp_pos _), ← Real.exp_sub, mid]
  refine le_trans ?_ (Real.add_one_le_exp _)
  linarith [width_le p,h.1]

end Gel

open _root_.CategoryTheory CategoryTheory Category Limits Subobject
namespace Slot

variable {C : Type*} [Category* C] [Abelian C] [HasLimitsOfShape ℕᵒᵖ C]
variable {p : Nat.Primes} {H : C} (A : Slot p H)

/-- Series presentations of stages at base depth, with shift and phase weights. -/
structure Film where
  K (r : ℝ) (i : Gel p) : C
  π (r : ℝ) (i : Gel p) (k : ℕ) : (A.U r 0 : C) ⟶ K r i
  limit (r : ℝ) : IsLimit (Fan.mk _ fun s : Gel p × ℕ => π r s.1 s.2)
  shift (r i) (n k : ℕ) :
    (A.maps_x n r 0).restrict ≫ π r i k = if n ≤ k then π r i (k-n) else 0
  tune {W : C} {r s} {f : W ⟶ (A.U r 0 : C)} {g : W ⟶ (A.U s 0 : C)}
      (e : f ≫ (A.U _ _).arrow = g ≫ (A.U _ _).arrow) {i : Gel p}
      (z : ∀ k, f ≫ π r i k = 0) (k : ℕ) : g ≫ π s i k = 0
  zoom {W : C} {r t : ℝ} {f : W ⟶ (A.U r 0 : C)}
      (z : ∀ (i : Gel p) (k : ℕ), i.η*k < t → f ≫ π r i k = 0) :
    (A.U r (0.99*t)).Factors (f ≫ (A.U _ _).arrow)
  crop {r t : ℝ} (ht : 0 ≤ t) (i : Gel p) (k : ℕ) (h : min (1.01*i.η*(k+1)) (k+1) ≤ t) :
    ofLE _ _ (A.anti r ht) ≫ π r i k = 0

end Slot
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Local

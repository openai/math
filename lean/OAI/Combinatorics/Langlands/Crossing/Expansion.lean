module

public import OAI.Combinatorics.Langlands.Crossing.Kernel

/-!
# The two expansions and residue
-/

@[expose] public section

noncomputable section

namespace OAI.Combinatorics.Langlands.Crossing

open Finset

def pole (x y : List ℕ) := x.sum + y.sum + x.length

/-- Vacuum pairing on equal lengths. -/
def vac : List ℕ → List ℕ → ℤ
  | [], _ => 1
  | p::x, y => ∑ i : Slot y, (alt x.length * alt i.val) *
      (cc p (val y i) * vac x (cut y i))

def topCoeff : List ℕ → List ℕ → State → State → ℤ
  | [], y, a, b => if pole [] y = 0 then Y cf cg y a b else 0
  | p::x, y, a, b => ∑ i : Slot y, (alt x.length * alt i.val) *
      (cc p (val y i) * topCoeff x (cut y i) a b)

theorem cut_sum (y : List ℕ) (i : Slot y) : val y i + (cut y i).sum = y.sum := by
  induction y with
  | nil => exact isEmptyElim i
  | cons q y ih =>
    induction i using Fin.cases with
    | zero => rw [val_zero, cut_zero, List.sum_cons]
    | succ i =>
      rw [val_succ, cut_succ, List.sum_cons, List.sum_cons,
        add_left_comm, ih]

variable (x y : List ℕ) (a b : State)

theorem top_vac (h : x.length = y.length) :
    topCoeff x y a b = vac x y * unitMat a b := by
  induction x generalizing y with
  | nil =>
    have hy : y = [] := List.length_eq_zero_iff.mp h.symm
    subst y
    simp [topCoeff, pole, vac, Y]
  | cons p x ih =>
    rw [topCoeff, vac, sum_mul]
    refine sum_congr rfl (fun i _ => ?_)
    rw [ih _ (by have := cut_length y i; simp only [List.length_cons] at h; omega),
      ← mul_assoc (cc _ _), ← mul_assoc]

theorem Regular.sum_zero {ι : Type*} (s : Finset ι) {f : ι → Duo} {k}
    (h : ∀ i, Regular (f i) k 0) : Regular (∑ i ∈ s, f i) k 0 := by
  simpa using Regular.sum s h

theorem two_regular :
    Regular (two cf cg x y a b) (pole x y) (topCoeff x y a b) := by
  induction x generalizing y a b with
  | nil =>
    rw [two_nil,topCoeff]
    have h := Regular.constant (Y cf cg y a b)
    split
    · rename_i h0; rwa [h0]
    · exact h.mono (by omega)
  | cons p x ih =>
    have lt : pole x y < pole (p::x) y := by
      simp only [pole,List.sum_cons,List.length_cons]; omega
    have aux (a b : State) (c s : ℤ) :
        Regular (c • move s (two cf cg x y a b)) (pole (p::x) y) 0 :=
      (((ih y a b).moved s).smul c).mono lt
    rw [← zero_add (topCoeff ..), ← zero_add (0 : ℤ)]
    rw [wick,topCoeff]
    refine Regular.add (Regular.add ?_ ?_) ?_
    · exact Regular.sum_zero _ (fun _ => aux ..)
    · exact Regular.sum_zero _ (fun _ => aux ..)
    · refine Regular.sum _ (fun i => Regular.smul ?_ _)
      rw [show pole (p::x) y = pole x (cut y i) + (p + val y i + 1) by
            simp only [pole,List.sum_cons,List.length_cons]
            have := cut_sum y i
            omega]
      exact kern_regular _ _ (two_high ..) (two_low ..) (ih ..)

/-- The residue identity. -/
theorem two_residue (h : x.length = y.length) (pos : 0 < pole x y) (s : ℤ) :
    diff (pole x y - 1) (two cf cg x y a b false) s -
      diff (pole x y - 1) (two cf cg x y a b true) s =
    vac x y * unitMat a b := by
  have r := two_regular x y a b
  rw [show pole x y = pole x y - 1 + 1 by omega, top_vac _ _ _ _ h] at r
  exact r.residue (two_high ..) (two_low ..) s

/-- The two-orders identity holds with `f` as pairing and weight window centered anywhere.

More precisely, the sum through intermediate states of each order can be cut off
at *any* set covering this window for the x-step. -/
def Hits (m j : ℕ) (f : List ℕ → ℤ) : Prop :=
  ∀ D : ℤ, ∃ X : Mat, ∀ y : List ℕ, y.length = m → y.sum = j →
    ∀ (a b : State) (S T : Finset State),
      (∀ c, |(wt a:ℤ) - wt c - D| ≤ 2*(j:ℤ) + m → c ∈ S) →
      (∀ c, |(wt c:ℤ) - wt b - D| ≤ 2*(j:ℤ) + m → c ∈ T) →
      (∑ c ∈ S, X a c * Y cf cg y c b) -
        rev (m+m) * (∑ c ∈ T, Y cf cg y a c * X c b) = f y * unitMat a b

/-- Coefficient of z^s after multiplying M_x by (z−1)^k. -/
def mode (k : ℕ) (s : ℤ) : Mat :=
  fun a b =>
    diff k (fun t => if wt b = mid x a t then Y cf cg x a b else 0) s

theorem mode_succ (k : ℕ) (s : ℤ) :
    mode x (k+1) s a b = mode x k (s-1) a b - mode x k s a b := diff_succ ..

def delta (len k : ℕ) (s : ℤ) : Set ℤ :=
  Set.Icc (2*s + len - 2*k) (2*s + len)

/-- Either order, using equal lengths; after taking a difference only
a bounded band is needed. -/
theorem finite_difference (len : x.length = y.length) (S T : Finset State)
    (k : ℕ) (s : ℤ)
    (hS : ∀ c, (wt a:ℤ) - wt c ∈ delta x.length k s → c ∈ S)
    (hT : ∀ c, (wt c:ℤ) - wt b ∈ delta x.length k s → c ∈ T) :
    (∑ c ∈ S, mode x k s a c * Y cf cg y c b) = diff k (two cf cg x y a b false) s ∧
      rev (x.length + y.length) * (∑ c ∈ T, Y cf cg y a c * mode x k s c b) =
        diff k (two cf cg x y a b true) s := by
  induction k generalizing s with
  | zero =>
    simp only [mode,diff_zero,two,high]
    constructor
    · simp_rw [ite_mul, zero_mul, ← sum_filter]
      refine sum_congr ?_ (by intros; rfl)
      ext c
      rw [mem_filter,mem_shell,and_iff_right_iff_imp]
      intro hc; apply hS c
      unfold mid at hc
      rw [delta,Set.mem_Icc]; omega
    · simp_rw [mul_ite, mul_zero, ← sum_filter]
      congr 1
      refine sum_congr ?_ ?_
      · ext c; rw [mem_filter,mem_shell]
        have he : (wt c:ℤ) = mid x b (-s - x.length) ↔ (wt b:ℤ) = mid x c s := by
          unfold mid; omega
        rw [he,and_iff_right_iff_imp]
        intro hc; apply hT c
        unfold mid at hc
        rw [delta,Set.mem_Icc]; omega
      · intro c _
        rw [swap_Y x cf cg, swap_Y y cf cg, len, mul_mul_mul_comm (rev _),
          ← pow_two, rev_sq, one_mul, mul_comm]
  | succ k ih =>
    have hd : delta x.length k (s-1) ⊆ delta x.length (k+1) s := by
      intro d
      simp only [delta,Set.mem_Icc]
      omega
    have hd' : delta x.length k s ⊆ delta x.length (k+1) s := by
      intro d
      simp only [delta,Set.mem_Icc]
      omega
    obtain ⟨f,g⟩ := ih (s-1) (fun c h => hS _ (hd h)) (fun c h => hT _ (hd h))
    obtain ⟨f',g'⟩ := ih s (fun c h => hS _ (hd' h)) (fun c h => hT _ (hd' h))
    simp only [mode_succ,mul_sub,sub_mul,sum_sub_distrib,f,g,f',g',diff_succ,true_and]

theorem hits_vac (m j : ℕ) (hm : 0 < m) (hlen : x.length = m) (hsum : x.sum ≤ j) :
    Hits m j (vac x) := by
  intro D
  let s : ℤ := (D + 2*j)/2
  refine ⟨mode x (x.sum+j+m-1) s, ?_⟩
  intro y hy hy' a b S T hS hT
  have he : x.sum+j+m = pole x y := by simp [pole,hy',hlen]
  have len := hlen.trans hy.symm
  have hd (d : ℤ) (hd : d ∈ delta x.length (pole x y - 1) s) :
      |d-D| ≤ 2*(j:ℤ) + m := by
    rw [delta,Set.mem_Icc,←he] at hd
    dsimp [s] at hd
    rw [abs_le]; omega
  obtain ⟨f,g⟩ := finite_difference x y a b len S T (pole x y - 1) s
    (fun c h => hS _ (hd _ h)) (fun c h => hT _ (hd _ h))
  rw [he, f, show m+m = x.length+y.length by omega, g]
  exact two_residue _ _ _ _ len (by omega) s

end OAI.Combinatorics.Langlands.Crossing

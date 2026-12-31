module

public import OAI.Combinatorics.Langlands.Crossing.Junction
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Field.Rat
public import Mathlib.Data.Int.Interval
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Interval
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-!
# Two-leg telescoping as a finite sum
-/

@[expose] public section
noncomputable section
namespace OAI.Combinatorics.Langlands.Crossing.Pack

open Finset

/-- Shift range and bins. -/
structure Grid where
  w : ℕ
  wp : 0 < w
  R : ℤ
  ok : 0 ≤ R
  Z : ℤ
  P : ℕ
  span : R + w ≤ (P:ℤ)*w

def dir (r : Bool) (s : ℤ) := if r then -s else s

def bit (h : Bool) : ℤ := if h then 1 else 0

def sign (r h : Bool) : ℚ := if r = h then -1 else 1

abbrev Curves := Bool → Bool → ℤ → ℚ

namespace Grid

variable (g : Grid)

abbrev Page := ↥(Icc (-(g.P:ℤ)) g.P)

abbrev Case := Bool × Bool × g.Page

def loc (p : g.Page) (i : Fin g.w) : ℤ := p.val*g.w + i.val

def check (r h : Bool) (s : ℤ) : ℚ :=
  if s - bit h ∈ Ico (-g.R) g.R then sign r h else 0

/-- Term for a first-leg shift s, reverse flag r, offset bit h. -/
def term (f : Curves) (r h : Bool) (s : ℤ) : ℚ :=
  g.check r h s * f false r s * f true r (g.Z + bit h - s)

theorem loc_inj {p q : g.Page} {i j : Fin g.w} (h : g.loc p i = g.loc q j) :
    p = q ∧ i = j := by
  have hi := i.isLt
  have hj := j.isLt
  unfold loc at h
  have lt : p.val ≤ q.val := by
    by_contra! hh
    have := mul_le_mul_of_nonneg_right (Int.add_one_le_iff.mpr hh)
      (show (0:ℤ) ≤ g.w by omega)
    rw [add_mul,one_mul] at this
    omega
  have gt : q.val ≤ p.val := by
    by_contra! hh
    have := mul_le_mul_of_nonneg_right (Int.add_one_le_iff.mpr hh)
      (show (0:ℤ) ≤ g.w by omega)
    rw [add_mul,one_mul] at this
    omega
  obtain rfl : p = q := Subtype.ext (lt.antisymm gt)
  exact ⟨rfl,Fin.ext (by omega)⟩

theorem loc_surj (x : ℤ) (hx : -(g.R + g.w) ≤ x) (hx' : x ≤ g.R + g.w) :
    ∃ p i, g.loc p i = x := by
  have hp : (0:ℤ) < g.w := by exact_mod_cast g.wp
  have span := g.span
  have hi : x / g.w ≤ g.P :=
    Int.lt_add_one_iff.mp ((Int.ediv_lt_iff_lt_mul hp).mpr (by rw [add_mul,one_mul]; omega))
  have lo : -(g.P:ℤ) ≤ x / g.w :=
    (Int.le_ediv_iff_mul_le hp).mpr (by rw [neg_mul]; omega)
  have nonneg := Int.emod_nonneg x hp.ne'
  have lt := Int.emod_lt_of_pos x hp
  refine ⟨⟨_,mem_Icc.mpr ⟨lo,hi⟩⟩,⟨(x % g.w).toNat,by omega⟩,?_⟩
  dsimp [loc]
  rw [Int.toNat_of_nonneg nonneg,add_comm,mul_comm,Int.emod_add_mul_ediv]

variable (f : Curves)

theorem reindex (r h : Bool) (d : ℤ) (hd : 0 ≤ d) (hd' : d ≤ g.w) :
    (∑ p, ∑ i, g.term f r h (dir r (g.loc p i - d))) =
      ∑ s ∈ Ico (-g.R) g.R, sign r h * f false r (s+bit h) * f true r (g.Z-s) := by
  rw [← Fintype.sum_prod_type']
  simp only [term,check,ite_mul,zero_mul,← sum_filter]
  refine sum_bij (fun x _ => dir r (g.loc x.1 x.2 - d) - bit h) (fun a ha => (mem_filter.mp ha).2)
    ?_ ?_ ?_
  · rintro ⟨p,i⟩ _ ⟨q,j⟩ _ h
    have e : g.loc p i = g.loc q j := by
      dsimp only [dir] at h
      split at h <;> omega
    obtain ⟨rfl,rfl⟩ := g.loc_inj e
    rfl
  · intro s hs
    have hbit : 0 ≤ bit h ∧ bit h ≤ 1 := by unfold bit; split <;> omega
    have hh : -g.R ≤ s + bit h ∧ s + bit h ≤ g.R := by rw [mem_Ico] at hs; omega
    obtain ⟨p,i,hpi⟩ := g.loc_surj (dir r (s + bit h) + d)
      (by unfold dir; split <;> omega) (by unfold dir; split <;> omega)
    have e : dir r (g.loc p i - d) - bit h = s := by rw [hpi]; unfold dir; split <;> omega
    exact ⟨(p,i),mem_filter.mpr ⟨mem_univ _,e.symm ▸ hs⟩,e⟩
  · intro x _
    rw [sub_add_cancel, sub_sub_eq_add_sub]

def endpoint (r : Bool) := dir r (-g.R)

theorem telescope (I : Bool → ℚ) (h : ∀ j s, f j false s + f j true s = I j)
    (d : Bool → ℤ) (hd : ∀ r, 0 ≤ d r) (hd' : ∀ r, d r ≤ g.w) :
    I false * I true =
      (∑ c : g.Case, ∑ i, g.term f c.1 c.2.1 (dir c.1 (g.loc c.2.2 i - d c.1))) +
      ∑ r, f false r (g.endpoint r) * I true := by
  have step (s : ℤ) :
      (∑ r, ∑ h, sign r h * f false r (s+bit h) * f true r (g.Z-s)) =
        f false true s * I true - f false true (s+1) * I true := by
    rw [← h true (g.Z-s)]
    simp only [Fintype.sum_bool, sign, bit, Bool.false_eq_true, Bool.true_eq_false, ite_false,
      ite_true, add_zero]
    linear_combination
      f true false (g.Z-s) * h false (s+1) - f true false (g.Z-s) * h false s
  have tail := sum_Ico_int_sub g.R.toNat (fun s => f false true s * I true)
  rw [Int.toNat_of_nonneg g.ok] at tail
  simp only [Fintype.sum_prod_type, g.reindex f _ _ _ (hd _) (hd' _)]
  simp_rw [sum_comm (t := Ico (-g.R) g.R)]
  simp_rw [step]
  rw [tail, Fintype.sum_bool]
  simp only [endpoint, dir, Bool.false_eq_true, ite_false, ite_true, neg_neg]
  linear_combination -(I true) * h false (-g.R)

end Grid

/-! ### Obtaining curves from junctions

A single-leg path in the forward flag uses the x-step starting
at x (input), then y-step returning to y (output). In reverse,
x denotes output and y denotes input instead.
-/

variable {I : Type*} [DecidableEq I] {N : ℕ}

def delta (i j : I) (a d : World) : ℚ := if i = j ∧ a = d then 1 else 0

def band (N : ℕ) (x : World) (s : ℤ) : Finset World :=
  bath ((wt x.1:ℤ) + s + N).toNat ×ˢ {x.2}

def through (N : ℕ) (x : World) (s : ℤ) : band N x s ↪ World :=
  Function.Embedding.subtype _

theorem covers_through (N : ℕ) (x : World) (s : ℤ) :
    Covers (through N x s) N x s := by
  intro c hc
  refine ⟨⟨(c,x.2),?_⟩,rfl⟩
  refine mem_product.mpr ⟨mem_bath.mpr ?_,mem_singleton.mpr rfl⟩
  have := le_of_abs_le hc
  dsimp
  omega

variable (J : Junction ℚ I N)

def xstep (r : Bool) (s : ℤ) (i : I) (x c : World) : ℚ :=
  if r then J.x' s i x c else J.x s i c x

def ystep (r : Bool) (j : I) (y c : World) : ℚ :=
  if r then J.y j c y else J.y j y c

variable (i j : I) (a d : World)

def walk (r : Bool) (x y : World) (s : ℤ) {A : Type} [Fintype A] (v : A ↪ World) :=
  ∑ c, xstep J r s i x (v c) * ystep J r j y (v c)

theorem walk_add (s : ℤ) {A B : Type} [Fintype A] [Fintype B]
    (v : A ↪ World) (w : B ↪ World)
    (hv : Covers v N d s) (hw : Covers w N a (-s)) :
    walk J i j false d a s v + walk J i j true a d s w = delta i j a d := by
  simp only [walk,xstep,ystep,Bool.false_eq_true,ite_false,ite_true,mul_comm (J.x _ _ _ _)]
  exact J.iden _ _ _ _ _ v w hv hw

def path (r : Bool) (x y : World) (s : ℤ) :=
  walk J i j r x y s (through N x (dir r s))

theorem path_add (s : ℤ) :
    path J i j false d a s + path J i j true a d s = delta i j a d :=
  walk_add J i j a d s _ _ (covers_through _ _ _) (covers_through _ _ _)

/-- For each flag, one can realize the path value by using *any* middle
block covering the required window for the x-step. -/
theorem walk_eq (r : Bool) (x y : World) (s : ℤ) {A : Type} [Fintype A]
    (v : A ↪ World) (hv : Covers v N x (dir r s)) :
    walk J i j r x y s v = path J i j r x y s := by
  cases r with
  | false =>
    exact add_right_cancel ((walk_add J i j y x s v _ hv (covers_through _ _ _)).trans
      (path_add J i j y x s).symm)
  | true =>
    exact add_left_cancel ((walk_add J i j x y s _ v (covers_through _ _ _) hv).trans
      (path_add J i j x y s).symm)

end OAI.Combinatorics.Langlands.Crossing.Pack

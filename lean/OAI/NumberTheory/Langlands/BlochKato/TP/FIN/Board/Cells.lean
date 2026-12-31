module

public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Board.Geometry
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
Thick-cell coverage estimates and elementary horizontal connectivity.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.FIN

open Real CMP Filter
namespace Board
variable {J : Finset ℕ} {b : Board}

/-- Endpoints of frequency cells (cell i has endpoints q i and q (i+1)). -/
def q (b : Board) (i : ℕ) := b.a * exp (i*b.τ)

/-- Relation of cells i (at root) and j (at leaf) to test on step-one edges.
In particular both cells are among the first `2*m`. -/
def Linked (b : Board) (i j : ℕ) :=
  i < 2*b.m ∧ j < 2*b.m ∧ i ≤ j + b.m + 1 ∧ j + b.m ≤ i+1

def Thick (b : Board) (w : ℝ) := w*b.q (2*b.m) ≤ b.H

lemma q_zero (b : Board) : b.q 0 = b.a := by simp [q]

lemma q_succ (b : Board) (i : ℕ) : b.q (i+1) = b.q i * exp b.τ := by
  unfold q
  rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul,exp_add,mul_assoc]

lemma q_initial (b : Board) : b.q (2*b.m) = b.a*exp (2*b.L) := by
  unfold q L; rw [Nat.cast_mul,Nat.cast_ofNat,mul_assoc]

lemma thick (w : ℝ) : ∀ᶠ b in boards, b.Thick w := by
  unfold Thick
  filter_upwards [boards_H (fun t m a => w*(a*exp (2*(m*t))))] with b h
  rw [q_initial]
  exact h.le

lemma prev (h : J.card=4) (x : ↥J) : ∃ e : Edge J, e.step = 1 ∧ e.y=x := by
  obtain ⟨⟨x',y,ne⟩,hx,hs⟩ := Edge.exists_step h x 3 (by decide) le_rfl

  change x'=x at hx; subst x'
  change (dial y+4-dial x)%4 = 3 at hs
  refine ⟨⟨y,x,ne.symm⟩,?_,rfl⟩
  have := dial_lt x; have := dial_lt y
  change (dial x+4-dial y)%4 = 1; omega

private lemma axis_reaches (h : J.card=4) (P : ↥J → Prop)
    (k : ∀ e : Edge J, e.step = 1 → P e.x → P e.y)
    (z : ∃ x, P x) : ∀ y, P y := by
  obtain ⟨x,hx⟩ := z
  have go (n : ℕ) : ∃ y, dial y=(dial x+n)%4 ∧ P y := by
    induction n with
    | zero => have := dial_lt x; exact ⟨x, by omega, hx⟩
    | succ n ih =>
      obtain ⟨y,dy,hy⟩ := ih
      obtain ⟨e,rfl,hs⟩ := Edge.exists_step h y 1 le_rfl (by decide)
      exact ⟨e.y, by rw [e.dial_y h,dy,hs]; omega, k e hs hy⟩
  intro y
  obtain ⟨w,d,p⟩ := go (dial y+4-dial x)
  have := dial_lt x; have := dial_lt y
  have : w=y := dial_inj (by omega)
  rwa [←this]

namespace Ready
variable (r : b.Ready)
include r
lemma q_pos (i) : 0 < b.q i := mul_pos r.aPos (exp_pos _)

lemma q_strictMono : StrictMono b.q := by
  apply strictMono_nat_of_lt_succ
  intro n; rw [q_succ]
  exact lt_mul_of_one_lt_right (r.q_pos n) (Real.one_lt_exp_iff.mpr r.pos)


lemma q_large (v : ℝ) : ∃ i, v < b.q i := by
  obtain ⟨i,hi⟩ := exists_nat_gt ((v/b.a)/b.τ)
  exact ⟨i, (div_lt_iff₀' r.aPos).mp
    (((div_lt_iff₀ r.pos).mp hi).trans (Real.add_one_le_exp _ |>.trans_lt'
      (lt_add_of_pos_right _ one_pos)))⟩

lemma q_first {i} (hi : i ≤ 2*b.m) : b.q i < b.C := by
  apply lt_of_le_of_lt (r.q_strictMono.monotone hi)
  rw [q_initial]
  exact r.rows

lemma log_q (i) : log (b.q i)=log b.a + i*b.τ := by
  rw [q,log_mul r.aPos.ne' (exp_pos _).ne',log_exp]

private lemma log_cell {i x} (hx : x ∈ Set.Icc (b.q i) (b.q (i+1))) :
    log x ∈ Set.Icc (log b.a+i*b.τ) (log b.a+((i:ℝ)+1)*b.τ) := by
  rw [← r.log_q,← Nat.cast_add_one,← r.log_q]
  exact ⟨Real.log_le_log (r.q_pos i) hx.1,
    Real.log_le_log ((r.q_pos i).trans_le hx.1) hx.2⟩

lemma close_pair {i j : ℕ} (l : b.Linked i j)
    {x y} (hx : x ∈ Set.Icc (b.q i) (b.q (i+1))) (hy : y ∈ Set.Icc (b.q j) (b.q (j+1))) :
    |(log x-log y) - b.L| ≤ 2*b.τ := by
  have v := mul_le_mul_of_nonneg_right
    (show (i:ℝ) ≤ j+b.m+1 by exact_mod_cast l.2.2.1) r.pos.le

  have z := mul_le_mul_of_nonneg_right
    (show (j:ℝ) + b.m ≤ i+1 by exact_mod_cast l.2.2.2) r.pos.le
  obtain ⟨x₁,x₂⟩ := r.log_cell hx
  obtain ⟨y₁,y₂⟩ := r.log_cell hy
  rw [abs_le,L]; constructor <;> linarith

lemma covers {w} (ww : 0 ≤ w) (hw : b.Thick w)
    (hj : J.card=4) {e : Edge J} (ne : e.step=1)
    {i j} (l : b.Linked i j)
    {x y} (hx : x ∈ Set.Icc (b.q i) (b.q (i+1))) (hy : y ∈ Set.Icc (b.q j) (b.q (j+1))) :
    w*y ≤ b.win e (log x-log y) := by
  have cap := r.close_pair l hx hy
  rw [r.plateau hj e]
  · exact (mul_le_mul_of_nonneg_left
      (hy.2.trans (r.q_strictMono.monotone l.2.1)) ww).trans
      ((show _ ≤ _ from hw).trans (r.lo hj e))
  · rw [Board.center,ne,Nat.cast_one,one_mul]
    linarith [r.pos]

/-- On the centered critical window, matching leaf frequency of point
in a later cell lies in the previously read interval. -/
lemma dot_prev {e : Edge J} (ne : e.step=1)
    {i} (hi : 2*b.m ≤ i)
    {s x} (hs : 0 < b.dot e 0 s)
    (hx : x ∈ Set.Ioc (b.q i) (b.q (i+1))) :
    x*exp (-s) ∈ Set.Ioc b.a (b.q i) := by
  have ks := (r.dot_spec e 0).2.2 _ hs
  rw [Board.center,ne,Nat.cast_one,one_mul,zero_mul,add_zero,abs_le] at ks

  rw [exp_neg,← div_eq_mul_inv]
  constructor
  · apply (lt_div_iff₀ (exp_pos _)).mpr
    apply lt_of_le_of_lt _ (lt_of_le_of_lt (r.q_strictMono.monotone hi) hx.1)
    rw [q_initial]
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by linarith [r.lBig,r.small])) r.aPos.le
  · apply (div_le_iff₀ (exp_pos _)).mpr
    apply le_trans hx.2
    rw [q_succ]
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by linarith [r.lBig,r.small])) (r.q_pos i).le

/-- `P x i w`: nominal reading `w` at cell `i` of vertex `x`.
Agreement for linked cells of step-one edges forces all first cells. -/
lemma connect (hj : J.card=4) {α : Type*}
    (P : ↥J → ℕ → α → Prop)
    (uniq : ∀ x i, i < 2*b.m → ∀ v w, P x i v → P x i w → v=w)
    (link : ∀ e : Edge J, e.step=1 → ∀ i j, b.Linked i j →
      ∃ w, P e.x i w ∧ P e.y j w) :
    ∃ w, ∀ x i, i < 2*b.m → P x i w := by
  have := r.mLarge
  have cross (e : Edge J) (he : e.step=1) (i j) (hij : b.Linked i j) (w) :
      P e.x i w ↔ P e.y j w := by
    obtain ⟨v,h₁,h₂⟩ := link e he i j hij
    exact ⟨fun a => (uniq _ _ hij.1 v w h₁ a) ▸ h₂,
      fun a => (uniq _ _ hij.2.1 v w h₂ a) ▸ h₁⟩

  have start (x i) (hi : i < 2*b.m) (w) : P x 0 w → P x i w := by
    induction i with
    | zero => exact id
    | succ i ih =>
      refine Function.comp ?_ (ih (by omega))
      by_cases hm : i < b.m
      · obtain ⟨e,he,rfl⟩ := prev hj x
        intro h
        exact (cross e he (i+b.m) (i+1) (by unfold Linked; omega) w).mp
          ((cross e he (i+b.m) i (by unfold Linked; omega) w).mpr h)
      · obtain ⟨e,rfl,he⟩ := Edge.exists_step hj x 1 le_rfl (by decide)
        intro h
        exact (cross e he (i+1) (i-b.m) (by unfold Linked; omega) w).mpr
          ((cross e he i (i-b.m) (by unfold Linked; omega) w).mp h)
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (by omega : 0 < J.card)
  obtain ⟨e,_,he⟩ := Edge.exists_step hj ⟨x,hx⟩ 1 le_rfl (by decide)
  have h : b.Linked b.m 0 := by unfold Linked; omega
  obtain ⟨w,_,hw⟩ := link e he b.m 0 h
  have all := axis_reaches hj (fun x => P x 0 w)
    (fun g hg k => (cross g hg _ _ h w).mp (start _ _ h.1 w k)) ⟨e.y,hw⟩
  exact ⟨w,fun x i hi => start x i hi w (all x)⟩

end Ready
end Board

end OAI.NumberTheory.Langlands.BlochKato.TP.FIN

module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Gates.Token
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Gates.Deposit

@[expose] public section
noncomputable section

/-!
# Branching the token tree

At an internal scale s, each active deposit (for 4/5 selector)
has nominal fractions ≤0.85. We assign child scales approximately
proportional to fractions; they have enough total credit, good
width-cost potential, and active child windows contain their demands
when listening within the parent window.
 -/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Gates.Token

/-- Lower bound on number of paid leaves (in any tree of allowed child-scale choices). -/
def credit (s : ℕ) :=
  if Active s then ⌈(s+50000 : ℝ)/2000000⌉₊ else 0

@[simp] lemma credit_zero : credit 0 = 0 := _root_.ite_eq_right (by decide)

lemma credit_paid {s} (hs : Paid s) : credit s ≤ 1 := by
  have : (s : ℝ) < 1000000 := by exact_mod_cast hs.2
  rw [credit,_root_.ite_eq_left hs.1,Nat.ceil_le]
  push_cast
  linarith

lemma credit_ge {s} (hs : Active s) : s+50000 ≤ 2000000*(credit s : ℝ) := by
  rw [credit,_root_.ite_eq_left hs,mul_comm,← div_le_iff₀ (by norm_num : (0:ℝ) < 2000000)]
  exact Nat.le_ceil _

lemma credit_root {m} (hm : 0 < m) : 2*m ≤ credit (root m) := by
  suffices 2*m ≤ (credit (root m) : ℝ) by exact_mod_cast this
  have h := credit_ge (root_active hm)
  rw [show (root m : ℝ) = 10000000*m by simp [root]] at h
  linarith [Nat.cast_nonneg (α:=ℝ) m]

structure Node where
  s : ℕ
  big : 1000000 ≤ s

namespace Node

variable (n : Node)

lemma active : Active n.s := le_trans (by decide) n.big

lemma pos : 0 < n.s := lt_of_lt_of_le (by decide) n.active

lemma big' : 1000000 ≤ (n.s : ℝ) := by exact_mod_cast n.big

def knob : Knob where
  t := 4/5
  h := 1/(10*n.s)
  left := by norm_num
  right := le_rfl
  pos := by have := n.pos; positivity
  tiny := one_div_le_one_div_of_le (by norm_num) (by linarith [n.big'])

lemma sharp : 10*n.s*n.knob.h = 1 := by
  have := n.pos
  change 10*n.s*(1/(10*(n.s:ℝ))) = 1
  field_simp

lemma frac {f} (g : n.knob.Allowed f) (i) : f i ≤ 0.85 := by
  have e : n.knob.t = 4/5 := rfl
  rcases g i with h|⟨j,d,h⟩
  · linarith [n.knob.tiny]
  have x := f.sum
  rw [sum_slot i] at x
  rcases (slot_cases i j).resolve_left d with rfl|rfl <;>
    linarith [n.knob.tiny, f.nn (i+1), f.nn (i+2)]

def child (f : Frac) (i : Slot) : ℕ :=
  if 10001 ≤ n.s * f i then ⌊n.s * f i - 1⌋₊ else 0

variable {f : Frac}

private lemma child_split (f) (i) :
    Active (n.child f i) ∧ n.child f i + 1 ≤ n.s * f i ∧ n.s * f i ≤ n.child f i + 2 ∨
      n.child f i = 0 ∧ n.s * f i ≤ 10001 := by
  unfold child
  split
  · rename_i h
    exact .inl ⟨Nat.le_floor (by push_cast; linarith),
      le_sub_iff_add_le.mp (Nat.floor_le (by linarith)),
      by linarith [Nat.lt_floor_add_one (n.s * f i - 1)]⟩
  · exact .inr ⟨rfl,by linarith⟩

lemma child_idle {i} (h : ¬ Active (n.child f i)) : n.child f i = 0 :=
  (n.child_split f i).elim (fun a => (h a.1).elim) (·.1)

lemma child_lt (f) (i) : n.child f i < n.s := by
  rcases n.child_split f i with ⟨_,a,_⟩ | ⟨e,_⟩
  · have h := a.trans (mul_le_of_le_one_right (Nat.cast_nonneg _) (f.le_one i))
    exact_mod_cast h
  · rw [e]; exact n.pos

private lemma child_active {i} (h : Active (n.child f i)) :
    n.child f i + 1 ≤ n.s * f i ∧ n.s * f i ≤ n.child f i + 2 := by
  rcases n.child_split f i with a | ⟨e,_⟩
  · exact a.2
  · exact ((by decide : ¬ Active 0) (e ▸ h)).elim

lemma child_le (f) (i) : (n.child f i : ℝ) ≤ n.s * f i := by
  rcases n.child_split f i with ⟨_,a,_⟩ | ⟨e,_⟩
  · linarith
  · rw [e,Nat.cast_zero]
    exact mul_nonneg (Nat.cast_nonneg _) (f.nn i)

lemma sum_lt (f) : ∑ i, n.child f i < n.s := by
  by_cases h : ∃ i, Active (n.child f i)
  · suffices (∑ i, (n.child f i : ℝ)) < n.s by exact_mod_cast this
    obtain ⟨i,hi⟩ := h
    exact lt_of_lt_of_eq (Finset.sum_lt_sum (fun j _ => n.child_le f j)
      ⟨i, Finset.mem_univ _, by linarith [(n.child_active hi).1]⟩)
        (by rw [← Finset.mul_sum,f.sum,mul_one])
  · push Not at h
    simpa [fun i => n.child_idle (h i).not_ge] using n.pos

private lemma pair (g : n.knob.Allowed f) :
    ∃ i : Slot, 0.06 ≤ f i ∧ 0.06 ≤ f (i+1) := by
  have z := f.sum3
  by_cases a : 0.06 ≤ f 0
  · by_cases b : 0.06 ≤ f 1
    · exact ⟨0,a,b⟩
    · exact ⟨2,by linarith [n.frac g 0], a⟩
  · refine ⟨1,by linarith [n.frac g 2], ?_⟩
    change 0.06 ≤ f 2
    linarith [n.frac g 1]

private lemma large {i} (hi : 0.06 ≤ f i) :
    n.s * f i + 49998 ≤ 2000000*(credit (n.child f i) : ℝ) ∧
    (n.s:ℝ)+1 ≤ 20*(n.child f i+1) := by
  have h := mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg n.s)
  rcases n.child_split f i with ⟨a,_,b⟩ | ⟨_,c⟩
  · exact ⟨by linarith [credit_ge a],by linarith [n.big']⟩
  · exfalso
    linarith [n.big']

private lemma small (f) (i) :
    n.s * f i - 10001 ≤ 2000000*(credit (n.child f i) : ℝ) := by
  rcases n.child_split f i with ⟨a,_,b⟩ | ⟨e,c⟩
  · linarith [credit_ge a]
  · simp [e,c]

lemma credit_le (g : n.knob.Allowed f) :
    credit n.s ≤ ∑ i, credit (n.child f i) := by
  obtain ⟨i,a,b⟩ := n.pair g
  have z := f.sum
  rw [sum_slot i] at z
  have hz := congrArg (fun t : ℝ => n.s * t) z
  rw [credit,_root_.ite_eq_left n.active,Nat.ceil_le,sum_slot i]
  push_cast
  linarith only [hz, (n.large a).1, (n.large b).1, n.small f (i+2)]

lemma product_ge (g : n.knob.Allowed f) :
    ((n.s:ℝ)+1)^2 ≤ 400 * ∏ i, ((n.child f i:ℝ)+1) := by
  obtain ⟨i,a,b⟩ := n.pair g
  have hi : (1:ℝ) ≤ (n.child f (i+2):ℝ)+1 := by simp
  rw [prod_slot i,pow_two]
  apply (mul_le_mul (n.large a).2 (n.large b).2 (by positivity) (by positivity)).trans
  rw [mul_mul_mul_comm,show (20:ℝ)*20=400 by norm_num,← mul_assoc (_+1:ℝ)]
  exact mul_le_mul_of_nonneg_left
    (le_mul_of_one_le_right (by positivity) hi) (by norm_num)

lemma near (g : n.knob.Allowed f) {I J : Band} (sub : J.sub (window n.s I))
    {i} (hi : Active (n.child f i)) {r} (hr : NearFrac n.knob.h J (f i) r) :
    r ∈ (window (n.child f i) I).range := by
  obtain ⟨u,v⟩ := n.child_active hi
  have hx := n.frac g i
  have eq := n.sharp
  have hp := n.knob.pos
  have ht := n.knob.tiny
  have a : n.child f i - 32 < (f i - 2*n.knob.h)*(n.s - 32 : ℝ) := by
    linarith only [u,hx,eq,hp]
  have b : (f i + 2*n.knob.h)*(n.s + 32 : ℝ) < n.child f i + 32 := by
    linarith only [v,hx,eq,ht]
  have nn : 0 ≤ f i - 2*n.knob.h := by
    apply nonneg_of_mul_nonneg_right _ (show 0 < (n.s:ℝ) by exact_mod_cast n.pos)
    linarith only [eq, u, Nat.cast_nonneg (α:=ℝ) (n.child f i)]
  rw [Band.range,window_a hi,window_b hi]
  rw [Band.sub,window_a n.active,window_b n.active] at sub
  constructor
  · apply (mul_lt_mul_of_pos_right a I.pos).trans_le
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left sub.1 nn).trans hr.1
  · apply lt_of_le_of_lt _ (mul_lt_mul_of_pos_right b I.pos_b)
    rw [mul_assoc]
    exact hr.2.trans (mul_le_mul_of_nonneg_left (J.lt.le.trans sub.2)
      (add_nonneg (f.nn i) (by positivity)))

end Node

inductive Mood where
  | tag
  | quiet

/-- Desired ink grade as a function of scale and Taylor order. -/
def Mood.grade : Mood → ℕ → ℕ → ℕ
  | .tag => fun s j => credit s - j
  | .quiet => fun _ j => j

@[simp] lemma grade_zero (m : Mood) : m.grade 0 0 = 0 := by
  cases m <;> simp [Mood.grade]

lemma Node.grade_le (n : Node) {f} (g : n.knob.Allowed f) (m : Mood) (j : Triple ℕ) :
    m.grade n.s (∑ i, j i) ≤ ∑ i, m.grade (n.child f i) (j i) := by
  cases m with
  | quiet => exact le_rfl
  | tag =>
    simp only [Mood.grade,tsub_le_iff_right,← Finset.sum_add_distrib]
    exact (n.credit_le g).trans (Finset.sum_le_sum fun _ _ => le_tsub_add)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Gates.Token

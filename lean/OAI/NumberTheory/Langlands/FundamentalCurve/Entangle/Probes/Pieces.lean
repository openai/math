module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.Block
public import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.ChargeCost
public import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.Cross

/-!
# Splitting a rectangle into A and B pieces

For each family, make one A test using all its A probes, and one B test
per index using either a single B probe or zero. Decompose the cost of
a charged rectangle into costs on pairs of pieces.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Entangle

open scoped Matrix.Norms.Elementwise ENNReal

open scoped NNReal

namespace Probes

variable {ι I J : Type}
  (X : Probes ι I) (Y : Probes ι J)

def head : Probes ι I :=
  ⟨X.block, fun i => if X.block i = 0 then X.col i else 0⟩

def foot (i) := if X.block i = 1 then X.col i else 0

variable [Fintype I] [Fintype J]

lemma head_test : X.head.test = focus 0 X.test := by
  rw [test,test,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : X.block i = 0
  · simp [head,h]
  · simp [head,h,focus_probe_of_ne (Ne.symm h)]

def piece : Option I → Test ι
  | none => focus 0 X.test
  | some i => probe 1 (X.foot i)

lemma piece_sum : ∑ i, X.piece i = X.test := by
  rw [Fintype.sum_option,piece, ←head_test, test, ←Finset.sum_add_distrib,test]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [piece]
  simp only [head,foot]
  generalize X.block i = b
  fin_cases b <;> simp

def headTail (p : Lor (I × J)) (k : I × J) : ℝ :=
  if X.block k.1 = 0 ∧ Y.block k.2 = 0 then p.2.2 k else 0

def footTail (p : Lor (I × J)) (i : I) (j : J) : ℝ :=
  if X.block i = 1 ∧ Y.block j = 1 then p.2.2 (i,j) else 0

/-- A coefficient after dropping B pieces. -/
def headRate (p : Lor (I × J)) (s : Option I → ℝ≥0) (t : Option J → ℝ≥0) :
    Lor (I × J) := (s none,t none,X.headTail Y p)

private lemma rates_half (a : ℝ) (w : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (ha : (∑ i, w i) ≤ a) :
    ∃ s : Option I → ℝ≥0, (∑ i, (s i : ℝ)) = a ∧
      (∑ i, if X.block i = 0 then w i else 0) ≤ (s none : ℝ) ∧
      ∀ i, X.block i = 1 → w i = s (some i) := by
  let tail i := if X.block i = 0 then 0 else w i
  have htail i : 0 ≤ tail i := by dsimp [tail]; split; rfl; exact hw _
  have hb : (∑ i, if X.block i = 0 then w i else 0) ≤ a - ∑ i, tail i := by
    rw [le_sub_iff_add_le, ←Finset.sum_add_distrib]
    apply le_trans _ ha
    refine Finset.sum_le_sum fun i _ => ?_
    dsimp [tail]
    split <;> simp
  have h0 : 0 ≤ a - ∑ i, tail i :=
    le_trans (Finset.sum_nonneg fun i _ => by split; exact hw i; rfl) hb
  refine ⟨fun i => i.elim ⟨_,h0⟩ (fun i => ⟨_,htail i⟩),
    ?_,hb,fun i hi => ?_⟩
  · rw [Fintype.sum_option]
    exact sub_add_cancel ..
  · change w i = tail i; simp [tail,hi]

lemma rates (p) (hp : X.Allowed Y p) :
    ∃ s : Option I → ℝ≥0, ∃ t : Option J → ℝ≥0,
      (∑ i, (s i : ℝ)) = p.1 ∧ (∑ j, (t j : ℝ)) = p.2.1 ∧
      X.head.Allowed Y.head (X.headRate Y p s t) ∧
      ∀ i j, X.footTail Y p i j ^ 2 ≤ (s (some i) : ℝ) * t (some j) := by
  obtain ⟨-,u,v,hu,hv,ha,hb,h⟩ := hp
  obtain ⟨s,hs,hs0,hs1⟩ := X.rates_half _ u hu ha
  obtain ⟨t,ht,ht0,ht1⟩ := Y.rates_half _ v hv hb
  refine ⟨s,t,hs,ht, ⟨?_,_,_,?_,?_,hs0,ht0,?_⟩,?_⟩
  · intro i j hij
    exact ite_eq_right fun e => hij (e.1.trans e.2.symm)
  · intro i; split; exact hu i; rfl
  · intro i; split; exact hv i; rfl
  · intro i j
    by_cases hi : X.block i = 0 <;> by_cases hj : Y.block j = 0 <;>
      simp [headRate,headTail,hi,hj,h]
  · intro i j
    unfold footTail
    split
    · rename_i e; rw [←hs1 i e.1,←ht1 j e.2]; exact h ..
    · rw [show (0:ℝ)^2 = 0 by norm_num]; positivity

omit [Fintype I] [Fintype J] in
lemma focus_head_z (κ) (k) :
    focus 0 (X.head.z Y.head κ k) = X.head.z Y.head κ k := by
  rw [z]
  split; swap
  · rw [map_zero]
  by_cases h : X.block k.1 = 0
  · simp [head,h]
  · simp [head,h]

omit [Fintype I] [Fintype J] in
lemma head_z_congr (κ κ') (h : κ 0 = κ' 0) (k) :
    X.head.z Y.head κ k = X.head.z Y.head κ' k := by
  by_cases hx : X.block k.1 = 0 <;> simp [z,head,hx,h]

variable [Fintype ι] {L : Type*} [CompleteLattice L] [Ranked L]
  (c : Chart L ι) (κ : Fin 2 → ℝ) (e : Form (Test ι))
  {K : Type} [Fintype K] (u : K → L) (r : K → Lor (I × J))

def headCost (k) :=
  tailCost u (c.d (X.head.z Y.head κ k)) (fun t => X.headTail Y (r t) k)

def footCost (i j) :=
  tailCost u (c.d (Real.sqrt (κ 1) • mix 1 (X.foot i) (Y.foot j)))
    (fun t => X.footTail Y (r t) i j)

private lemma tail_zero (z) : tailCost u z (fun _ => 0) = 0 := tailCost_zero u z

omit [Fintype I] [Fintype J] in
lemma tail_split (i j) (hs : ∀ t, X.Supported Y (r t).2.2) :
    X.headCost Y c κ u r (i,j) + X.footCost Y c κ u r i j =
      tailCost u (c.d (X.z Y κ (i,j))) (fun t => (r t).2.2 (i,j)) := by
  simp only [headCost,footCost,headTail,footTail,z,head,foot]
  by_cases h : X.block i = Y.block j
  · simp only [h,ite_true]
    generalize Y.block j = b; fin_cases b <;> simp [tail_zero]
  · simp [hs _ i j h, tail_zero]

def deduction : Option I → Option J → ℝ
  | none, none => ∑ k, X.headCost Y c κ u r k
  | some i, some j => X.footCost Y c κ u r i j
  | none, some _ | some _, none => 0

lemma deduction_sum (hs : ∀ t, X.Supported Y (r t).2.2) :
    ∑ i, ∑ j, X.deduction Y c κ u r i j =
      ∑ k, tailCost u (c.d (X.z Y κ k)) (fun t => (r t).2.2 k) := by
  simp only [Fintype.sum_option,deduction,Finset.sum_const_zero,add_zero,zero_add,
    Fintype.sum_prod_type, ←Finset.sum_add_distrib]
  simp_rw [X.tail_split Y c κ u r _ _ hs]

variable (s : K → Option I → ℝ≥0) (t : K → Option J → ℝ≥0)

def cost (i : Option I) (j : Option J) :=
  e (X.piece i) (Y.piece j) +
  sideCost u (c.d (X.piece i)) (fun k => s k i)
    (c.d (Y.piece j)) (fun k => t k j) -
  X.deduction Y c κ u r i j

omit [Ranked L] in
lemma d_piece_sum : ∑ i, c.d (X.piece i) = c.d X.test := by
  funext x; simp only [Finset.sum_apply,Chart.d, ← map_sum, X.piece_sum]

lemma cost_sum
    (hs : ∀ k, ∑ i, (s k i : ℝ) = (r k).1)
    (ht : ∀ k, ∑ j, (t k j : ℝ) = (r k).2.1)
    (hr : ∀ k, X.Allowed Y (r k)) :
    ∑ i, ∑ j, X.cost Y c κ e u r s t i j =
      ((c.packet κ e X Y).charge u r).e := by
  simp only [cost,Finset.sum_sub_distrib, Finset.sum_add_distrib,
    deduction_sum _ _ _ _ _ _ (fun k => (hr k).1)]
  simp_rw [←Form.sum2, ←Form.sum1, piece_sum]
  have h (i) : ∑ j, sideCost u (c.d (X.piece i)) (fun k => s k i)
      (c.d (Y.piece j)) (fun k => t k j) =
      sideCost u (c.d (X.piece i)) (fun k => s k i) (c.d Y.test) (fun k => (r k).2.1) := by
    simp_rw [sideCost_sym u (c.d (X.piece i))]
    rw [sideCost_many, d_piece_sum]
    rw [show (∑ j, fun k => (t k j : ℝ)) = (fun k => (r k).2.1) by
      ext; simp only [Finset.sum_apply, ht]]
  simp_rw [h]
  rw [sideCost_many, d_piece_sum,
    show (∑ i, fun k => (s k i : ℝ)) = (fun k => (r k).1) by ext; simp only [Finset.sum_apply,hs],
    Packet.charge_cost]
  rfl

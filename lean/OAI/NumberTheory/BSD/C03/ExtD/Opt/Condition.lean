module

public import OAI.NumberTheory.BSD.C03.ExtD.Opt.Assign
import OAI.NumberTheory.BSD.Cat.Cyl.AmbientBasic
import OAI.NumberTheory.BSD.C03.ExtD.Trial.Basic
import Mathlib.Tactic.LinearCombination

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C03.ExtD

open ShaFiniteness Stage
open scoped ShaFiniteness.AddSeed
open HeckeWeil.AR

variable {I : Input} {T : Trial I}

variable {x z : I.S.Obj}

/-! ## Stability -/

lemma tiltscore_le (p : Penalty (T.Cut x)) (s : ℝ) {U : T.Cut x} (h : (T.cost.d x).reg U) :
    tiltscore T p s U ≤ ((T.cost.d x).penalize p).call s := by
  unfold tiltscore
  rw [← Degree.d_penalize _ h]
  exact Degree.le_call ((T.cost.d x).penalize p) h s

lemma call_le_of_tilt (p : Penalty (T.Cut x)) (s : ℝ) {a : ℝ}
    (h : ∀ U, (T.cost.d x).reg U → tiltscore T p s U ≤ a) :
    ((T.cost.d x).penalize p).call s ≤ a := by
  apply Degree.call_le
  intro U hU
  rw [Degree.d_penalize (T.cost.d x) hU]
  exact h U hU

namespace Trial.Growth
variable {T' : Trial I} (g : Growth T T')

lemma cut_eval (l : Label I x z) (U : T.Cut x) :
    g.cut (T.eval l U) = T'.eval l (g.cut U) := by
  rcases l with ⟨⟨rfl⟩⟩ | (V|⟨y,rfl⟩|f)
  · rfl
  · exact g.cut_old V
  · exact g.cut_right y U
  · exact g.cut_comap f U

lemma gap_cut (U V : T.Cut x) :
    gap (g.cut U) (g.cut V) = gap U V := by
  rw [gap_eq, ← g.cut_inf, g.len_cut, g.len_cut]
  exact (gap_eq ..).symm

lemma cost_cut (p : Penalty (T.Cut x)) (U : T.Cut x) :
    (p.push g.cut).cost (g.cut U) = p.cost U := by
  rw [Penalty.push_cost]
  exact p.sum_congr fun V _ => g.gap_cut U V

lemma best [HasStart I] {A : Assign T} (h : A.Best) (he : T'.err = 0) :
    (A.push g.cut).Best := by
  refine ⟨he, h.reg.push _ (fun _ _ => g.reg_cut), fun i => (h.lower i).trans ?_⟩
  unfold Assign.score Assign.payoff
  change _ ≤ Bid.prize _ (_ - _) (len (g.cut (A.pick i)))
  rw [g.len_cut]
  apply Bid.prize_mono
  exact sub_le_sub (g.d_cut (h.reg i))
    ((A.cost_push_le g.cut (fun l U => (g.cut_eval l U).le) i.node _).trans_eq (g.cost_cut _ _))

end Trial.Growth

namespace Assign

/-- Tilts with retained references. -/
def Uses (A : Assign T) (p : Penalty (T.Cut x)) : Prop := ∀ U ∈ p, U ∈ A.kept x

lemma Best.stable [HasStart I] {A : Assign T} (h : A.Best)
    {p : Penalty (T.Cut x)} (hp : A.Uses p) : T.Stable p := by
  intro T' he g s
  apply call_le_of_tilt
  intro U hU
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  obtain ⟨r, hr⟩ := h.single p hp s δ hδ g.cut (g.best h he) g.gap_cut
  exact (hr U hU).trans (add_le_add (tiltscore_le p s (h.reg.get r)) le_rfl)

end Assign

/-! ## Properties of conditioning -/

variable {p : Penalty (T.Cut x)} {ε t₀ : ℝ}

namespace Trial.Condition
variable (C : T.Condition p ε t₀)

lemma m_nonneg (j) : 0 ≤ C.m j := (C.pos j).le

lemma mean_len (U : T.Cut (x ⊗ₚ z)) : mean C.m (fun j => len (C.grade j U)) = len U :=
  C.len_grade U

lemma mean_gap (U V : T.Cut (x ⊗ₚ z)) :
    mean C.m (fun j => gap (C.grade j U) (C.grade j V)) ≤ gap U V := by
  unfold gap
  rw [mean_sub, C.mean_len, ← C.mean_len (U ⊓ V)]
  exact sub_le_sub le_rfl <| mean_mono C.m_nonneg fun j =>
    len_mono (le_inf (C.grade_mono j inf_le_left) (C.grade_mono j inf_le_right))

lemma mean_cost (q : Penalty (T.Cut z)) (U : T.Cut (x ⊗ₚ z)) :
    mean C.m (fun j => (q.push (C.dot j)).cost (C.grade j U))
      ≤ (q.push (T.A.left x)).cost U := by
  simp only [Penalty.push_cost]
  apply mean_sum_le
  intro V _
  simpa only [C.grade_left] using C.mean_gap U (T.A.left x V)

/-- Conditioning bound at an arbitrary cut under both tilts. -/
lemma mean_tiltscore (q : Penalty (T.Cut z)) (s : ℝ) {U : T.Cut (x ⊗ₚ z)}
    (hU : (T.cost.d _).reg U) :
    tiltscore T (p.push (T.A.right z) + q.push (T.A.left x)) s U ≤
      mean C.m (fun j =>
        tiltscore (C.trial j) (q.push (C.dot j)) (s - C.y j) (C.grade j U)) := by
  have h :
      ((T.cost.d _).penalize (p.push (T.A.right z))).d U ≤
      mean C.m (fun j => ((C.trial j).cost.d z).d (C.grade j U) + C.y j * len (C.grade j U)) :=
    C.d_grade hU
  rw [mean_add, Degree.d_penalize _ hU] at h
  simp only [tiltscore, Penalty.add_cost, sub_mul, mean_sub, mean_mul, C.mean_len]
  linear_combination h + C.mean_cost q U

lemma dot_reg (j) {V : T.Cut z} (hV : (T.cost.d z).reg V) :
    ((C.trial j).cost.d z).reg (C.dot j V) := by
  rw [← C.grade_left]
  exact C.reg_grade j (T.reg_left x hV)

lemma dot_eval (j) {w : I.S.Obj} (l : Label I z w) (U : T.Cut z) :
    C.dot j (T.eval l U) ≤ (C.trial j).eval l (C.dot j U) := by
  rcases l with ⟨⟨rfl⟩⟩ | (V|⟨y,rfl⟩|f)
  · exact le_rfl
  · exact (C.dot_old j V).le
  · exact (C.dot_right j y U).le
  · exact C.dot_comap j f U

lemma push_reg {A : Assign T} (hA : A.Regular) (j) : (A.push (C.dot j)).Regular :=
  hA.push _ fun _ _ => C.dot_reg j

/-- Length fluctuations. -/
def fluc (U : T.Cut z) (j : C.ι) : ℝ := len (C.dot j U) - len U

/-- Expected change relative to target score. -/
def change [HasStart I] (A : Assign T) (i : Ix I) : ℝ :=
  mean C.m (fun j => (A.push (C.dot j)).score i - value i)

lemma len_dot (U : T.Cut z) :
    mean C.m (fun j => len (C.dot j U)) = (I.m.obj x).vol * len U := by
  simpa only [C.grade_left, T.A.len_left] using C.mean_len (T.A.left x U)

lemma dot_mono (j) : Monotone (fun U : T.Cut z => C.dot j U) := by
  intro U V h
  simp only [← C.grade_left]
  exact C.grade_mono j (T.A.left_mono x h)

lemma gap_dot (U V : T.Cut z) :
    mean C.m (fun j => gap (C.dot j U) (C.dot j V)) ≤ (I.m.obj x).vol * gap U V := by
  unfold gap
  rw [mean_sub, C.len_dot, mul_sub, ← C.len_dot (U ⊓ V)]
  exact sub_le_sub le_rfl <| mean_mono C.m_nonneg fun j =>
    len_mono (le_inf (C.dot_mono j inf_le_left) (C.dot_mono j inf_le_right))

lemma cost_dot (q : Penalty (T.Cut z)) (U : T.Cut z) :
    mean C.m (fun j => (q.push (C.dot j)).cost (C.dot j U)) ≤
      (I.m.obj x).vol * q.cost U := by
  simp only [Penalty.push_cost]
  rw [Penalty.cost, ← Penalty.sum_mul']
  exact mean_sum_le _ _ (fun V _ => C.gap_dot U V)

lemma refs_dot (A : Assign T) (r : Req I z) (U : T.Cut z) :
    mean C.m (fun j => ((A.push (C.dot j)).refs r).cost (C.dot j U)) ≤
      (I.m.obj x).vol * (A.refs r).cost U :=
  (mean_mono C.m_nonneg (fun j => A.cost_push_le _ (C.dot_eval j) r _)).trans (C.cost_dot _ _)

/-- Penalty identity on the cylinder. -/
private lemma cost_cyl (p : Penalty (T.Cut x)) (U : T.Cut z) :
    (p.push (T.A.right z)).cost (T.A.left x U) =
      p.cost ⊤ * len U - p.sum (fun V => T.A.disc V U) := by
  rw [Penalty.push_cost, Penalty.cost, ← Penalty.sum_mul, ← Penalty.sum_sub]
  apply Penalty.sum_congr
  intro V _
  rw [gap_eq, T.A.len_left, gap_of_ge le_top, len_top]
  have h : total (T.Cut x) = (I.m.obj x).vol := T.vol x
  rw [h, Cat.Ambient.disc, inf_comm]
  ring

lemma d_dot {U : T.Cut z} (hU : (T.cost.d z).reg U) :
    (I.m.obj x).vol * (T.cost.d z).d U + mean C.m C.y * len U +
      p.sum (fun V => T.A.disc V U) ≤
    mean C.m (fun j => ((C.trial j).cost.d z).d (C.dot j U) + C.y j * len (C.dot j U)) := by
  have hr := T.reg_left x hU
  refine le_trans ?_ (by simpa only [C.grade_left, mean] using C.d_grade hr)
  rw [Degree.d_penalize _ hr, cost_cyl]
  have hm : mean C.m C.y = ((T.cost.d x).penalize p).d ⊤ := C.moment
  rw [hm, Degree.d_penalize _ (Degree.reg_top _), T.d_top]
  linear_combination T.d_left x hU

theorem gain [HasStart I] {A : Assign T} (h : A.Best) (i : Ix I) :
    Gain C.m i.node.data.β (C.fluc (A.pick i)) C.y
      (p.sum (fun V => T.A.disc V (A.pick i))) (C.change A i) := by
  unfold change
  simp only [← h.eq_value i]
  exact gain_prize i.node.data C.mass (C.len_dot (A.pick i))
    (C.refs_dot A i.node (A.pick i)) (C.d_dot (h.reg i))

end Trial.Condition

/-! ## The two discrepancy estimates -/

namespace Assign

variable [HasStart I]

/-- Invariance inequality to be proved by induction. -/
def Holds (A : Assign T) (i : Ix I) : Prop :=
  ∀ {x} {p : Penalty (T.Cut x)}, A.Uses p → ∀ {ε t₀} (C : T.Condition p ε t₀), 0 ≤ C.change A i

namespace Best

variable {A : Assign T} {i : Ix I}

lemma change_small [Trial.Ops] (h : A.Best) (ih : ∀ j < i, A.Holds j) (hp : A.Uses p)
    (s : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (ε : ℝ) (C : T.Condition p ε s),
      C.change A i ≤ (I.m.obj x).vol * (i.node.data.β * δ^2) := by
  obtain ⟨b, hb, hsmall⟩ := (game I).expected i (i.node.data.β * δ^2)
    (mul_pos i.node.data.pos (pow_pos hδ _))
  obtain ⟨C⟩ := Trial.Ops.condition h.err (h.stable hp) (lt_min hb one_pos) (min_le_right ..) s
  refine ⟨_, C, ?_⟩
  rw [← C.mass]
  exact (mean_le_max C.m_nonneg _).trans <| hsmall C.m C.m_nonneg
    (fun j => ⟨_, _, C.push_reg h.reg j⟩)
    (fun j => (C.err j).trans_le (min_le_left ..))
    (fun k hk => ih k hk hp C)

lemma disc_nonpos_good [Trial.Ops] (h : A.Best) (ih : ∀ j < i, A.Holds j)
    (hx : I.good x) {U} (hU : U ∈ A.kept x) :
    T.A.disc U (A.pick i) ≤ 0 := by
  let β := i.node.data.β
  have hβ : 0 < β := i.node.data.pos
  refine close_zero (2 * (I.m.obj x).vol) fun δ hδ => ?_
  let q := Penalty.one (β * δ) U
  have hq : A.Uses q := by
    intro V hV
    exact (Penalty.mem_one ..).mp hV ▸ hU
  have hwt := (mul_pos hβ hδ).le
  obtain ⟨ε, C, hC⟩ := h.change_small ih hq 0 hδ
  have hy (j) : |C.y j| ≤ β * δ := by
    have hg : (T.cost.d x).Bounded 0 := h.err ▸ T.good hx
    simpa only [q, Penalty.mass_one, max_eq_left hwt, zero_add] using C.abs_le j hg
  have hsum :
      q.sum (fun V => T.A.disc V (A.pick i)) = β * δ * T.A.disc U (A.pick i) := by
    simp only [q, Penalty.one_sum, max_eq_left hwt]
  have hg := C.gain h i
  rw [hsum] at hg
  exact hg.bounded C.m_nonneg C.mass hβ hδ hy hC

lemma variance (h : A.Best)
    (hn : ∀ s, T.A.disc (((T.cost.d x).penalize p).weak s) (A.pick i) ≤ 0)
    (hd : ∀ U ∈ p, T.A.disc U (A.pick i) = 0)
    (C : T.Condition p ε t₀) :
    i.node.data.β * mean C.m (fun j => (C.fluc (A.pick i) j)^2) ≤ C.change A i := by
  have hs : p.sum (fun U => T.A.disc U (A.pick i)) = 0 :=
    (p.sum_congr hd).trans p.sum_zero
  have hg := C.gain h i
  rw [hs] at hg
  exact hg.variance (C.covariance _ hn)

lemma change_nonneg (h : A.Best)
    (hn : ∀ s, T.A.disc (((T.cost.d x).penalize p).weak s) (A.pick i) ≤ 0)
    (hd : ∀ U ∈ p, T.A.disc U (A.pick i) = 0)
    (C : T.Condition p ε t₀) :
    0 ≤ C.change A i :=
  le_trans (mul_nonneg i.node.data.pos.le (mean_nonneg C.m_nonneg (fun _ => sq_nonneg _)))
    (h.variance hn hd C)

/-- Second estimate: upgrade nonpositive discrepancy to zero on weak
prefixes for any tilt whose references already pair with zero discrepancy. -/
lemma disc_weak [Trial.Ops] (h : A.Best) (ih : ∀ j < i, A.Holds j)
    (hp : A.Uses p)
    (hn : ∀ s, T.A.disc (((T.cost.d x).penalize p).weak s) (A.pick i) ≤ 0)
    (hd : ∀ U ∈ p, T.A.disc U (A.pick i) = 0)
    (s : ℝ) :
    T.A.disc (((T.cost.d x).penalize p).weak s) (A.pick i) = 0 := by
  refine le_antisymm (hn s) (neg_nonpos.mp ?_)
  refine close_zero (2 * (I.m.obj x).vol) fun δ hδ => ?_
  obtain ⟨ε, C, hC⟩ := h.change_small ih hp s hδ
  rw [← C.prefix_disc]
  exact Gain.prefix_bound C.m_nonneg C.mass i.node.data.pos hδ
    ((h.variance hn hd C).trans hC) _

end Best
end Assign

/-! ## The reverse convolution bound

For now the RHS can be any bound on averages of call values at strikes
shifted by the bin centers. We work with scores directly on graded cuts;
it isn't necessary to control whole successor calls.
-/

private lemma strike_lip {L : Type*} [RankLat L] (D : Degree L) (a : ℝ)
    {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ total L) (t u : ℝ) :
    (a - t * r - D.call t) - (a - u * r - D.call u) ≤ total L * |t - u| := by
  rw [sub_sub_eq_add_sub, sub_le_iff_le_add, ← le_sub_iff_add_le']
  apply D.call_le
  intro X hX
  have hlen : |len X - r| ≤ total L :=
    abs_sub_le_iff.mpr ⟨(sub_le_self _ hr).trans (len_le_total _),
      (sub_le_self _ (len_nonneg X)).trans hr'⟩
  have hm : (len X - r) * (t - u) ≤ total L * |t - u| := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right hlen (abs_nonneg _)
  linear_combination D.le_call hX t + hm

private def excess (C : T.Condition p ε t₀) (q : Penalty (T.Cut z))
    (U : T.Cut (x ⊗ₚ z)) (j : C.ι) (t : ℝ) : ℝ :=
  tiltscore (C.trial j) (q.push (C.dot j)) t (C.grade j U) -
    ((T.cost.d z).penalize q).call t

private lemma excess_lip (C : T.Condition p ε t₀) (q : Penalty (T.Cut z))
    (U : T.Cut (x ⊗ₚ z)) (j : C.ι) (t u : ℝ) :
    excess C q U j t - excess C q U j u ≤ total (T.Cut z) * |t-u| := by
  have h : total ((C.trial j).Cut z) = total (T.Cut z) :=
    ((C.trial j).vol z).trans (T.vol z).symm
  exact strike_lip _ _ (len_nonneg (C.grade j U)) ((len_le_total _).trans_eq h) t u

namespace Assign.Best
variable [HasStart I] {A : Assign T} {q : Penalty (T.Cut z)}

private lemma fixed_strike (h : A.Best) (hh : ∀ i, A.Holds i)
    (hp : A.Uses p) (hq : A.Uses q) {U : T.Cut (x ⊗ₚ z)} (hU : (T.cost.d _).reg U)
    (t : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ b > 0, ∀ {e}, e ≤ b → ∀ (C : T.Condition p e 0),
      mean C.m (fun j => max (excess C q U j t) 0) ≤ (∑ j, C.m j) * δ := by
  obtain ⟨r, b, hb, hr⟩ := h.random q hq t δ hδ
  have hl := tiltscore_le q t (h.reg.get r)
  refine ⟨b, hb, ?_⟩
  intro e he C
  refine le_trans ?_ (hr C.m C.m_nonneg C.trial C.dot (fun j => (C.err j).trans_le he)
    (C.push_reg h.reg) (fun i => hh i hp C)
    (fun V W => by rw [C.mass]; exact C.gap_dot V W)
    _ (fun j => C.reg_grade j hU))
  exact mean_mono C.m_nonneg fun j => max_le_max (sub_le_sub le_rfl hl) le_rfl

theorem reverse [Trial.Ops] (h : A.Best) (hh : ∀ i, A.Holds i)
    (hp : A.Uses p) (hq : A.Uses q) (s R : ℝ)
    (hR : ∀ {e} (C : T.Condition p e 0),
      mean C.m (fun j => ((T.cost.d z).penalize q).call (s - C.y j)) ≤ R) :
    ((T.cost.d (x ⊗ₚ z)).penalize
      (p.push (T.A.right z) + q.push (T.A.left x))).call s ≤ R := by
  apply call_le_of_tilt
  intro U hU
  refine close_err (I.m.obj x).vol fun δ hδ => ?_
  obtain ⟨d, -, hd⟩ := Trial.bounded_exists I x
  let B := d + p.mass
  let K := Set.Icc (s - B) (s + B)
  obtain ⟨ks, η, hη, test⟩ := test_points (K := K) isCompact_Icc (total_nonneg (T.Cut z)) hδ
  obtain ⟨b, hb, hk⟩ := Game.finite_threshold ks _ fun t _ => h.fixed_strike hh hp hq hU t hη
  obtain ⟨C⟩ := Trial.Ops.condition h.err (h.stable hp) (lt_min hb one_pos) (min_le_right ..) 0
  have hm : mean C.m (fun j => excess C q U j (s - C.y j)) ≤ (I.m.obj x).vol * δ := by
    rw [← C.mass]
    refine test C.m C.m_nonneg _ (excess_lip C q U) (fun t ht => ?_) _ (fun j => ?_)
    · obtain ⟨a, ha, hfixed⟩ := hk t ht
      exact hfixed ((min_le_left ..).trans ha) C
    · obtain ⟨hl, hu⟩ := abs_le.mp (C.abs_le j (hd T))
      exact ⟨sub_le_sub le_rfl hu, (sub_le_sub le_rfl hl).trans_eq (sub_neg_eq_add ..)⟩
  unfold excess at hm
  rw [mean_sub] at hm
  exact (C.mean_tiltscore q s hU).trans ((sub_le_iff_le_add'.mp hm).trans
    (add_le_add (hR C) le_rfl))

end Assign.Best

end OAI.NumberTheory.BSD.C03.ExtD

module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Down.Ray
import Mathlib.Tactic.LinearCombination

/-! Mass on invariant flats. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Down

open ED
open scoped Ac

variable [Division] {d : Type} [Fintype d] {G : Ac.{0}} [Abel G] {J : Type}
    {S : Atelier G J} {A : Diagram d G}

namespace Cloth

variable (F : Cloth S A) [F.Still] (j : J) (P Q : F.Pool)

omit [F.Still] in
theorem bank_delta (W) : F.bank j W P = F.delta j P.view W := by
  rw [delta,P.flat.zero,sub_zero]; rfl

theorem bank_bot (W) : F.bank j W ⊥ = 0 := S.d_bot ..

omit [F.Still] in
theorem bank_zero : F.bank j 0 P = 0 := P.flat.zero _

variable [Measured G] [S.Tame]

omit [F.Still] in
theorem bank_add (W V) :
    F.bank j (W+V) P = F.bank j W P + F.bank j V P := by
  simp only [bank_delta, F.delta_add j P.flat.1]

omit [F.Still] in
theorem bank_neg (W) :
    F.bank j (-W) P = -F.bank j W P := by
  apply eq_neg_of_add_eq_zero_left
  rw [← bank_add,neg_add_cancel,bank_zero]

omit [Measured G] in
theorem bank_tariff (W) : Tariff (F.bank j W) where
  super _ _ := S.d_super ..
  bdd := ((S.tariff j (F.m W)).bdd).imp fun _ h P => h (P W)

theorem bank_modular (W) :
    F.bank j W (P ⊔ Q) + F.bank j W (P ⊓ Q) = F.bank j W P + F.bank j W Q := by
  apply le_antisymm _ ((F.bank_tariff j W).super P Q)
  simpa only [bank_neg,← neg_add,neg_le_neg_iff] using
    (F.bank_tariff j (-W)).super P Q

theorem bank_mono (u) : Monotone (F.bank j (twice u)) := by
  intro P Q h
  rw [bank_delta, bank_delta]
  exact F.delta_le_twice j P.flat.1 Q.flat.1 h u

theorem bank_continuous [sp : S.Spans] (W) : Continuous (F.bank j W) := by
  have upper {a} (ta : S.Tight a) (V r) : IsClosed {U | r ≤ F.bank a V U} :=
    (ta (F.m V) r).isClosed.preimage (Pool.isometry_at _).continuous
  have cont {a} (ta : S.Tight a) : Continuous (F.bank a W) := by
    rw [continuous_iff_continuousAt]
    intro X
    rw [ContinuousAt,tendsto_order]
    constructor
    · intro r lt
      have lo : IsClosed {U | F.bank a W U ≤ r} := by
        simpa only [bank_neg, neg_le_neg_iff] using upper ta (-W) (-r)
      exact Filter.eventually_of_mem (lo.isOpen_compl.mem_nhds (not_le.mpr lt))
        (fun _ h => lt_of_not_ge h)
    · intro r lt
      exact Filter.eventually_of_mem ((upper ta W r).isOpen_compl.mem_nhds (not_le.mpr lt))
        (fun _ h => lt_of_not_ge h)
  obtain ⟨a,b,ta,tb,s⟩ := sp.diff j
  exact ((cont ta).sub (cont tb)).congr (fun P => (s _ _).symm)

omit [S.Tame] in
theorem net_bank (W t) :
    net (F.bank j W) t P = net (F.val j W) t (P W) := by
  rw [net,net,P.rk_at]; rfl

variable {F P Q j} {W : Width d}

theorem Sharp.win_bank (s : F.Sharp j W) (h : P ≤ Q) (t) :
    win (F.bank j W) P Q t = win (F.val j W) (P W) (Q W) t := by
  apply le_antisymm
  · apply win_le h
    intro R a b
    rw [gain,net_bank,net_bank]
    exact (S.tariff ..).le_win (a W) (b W) t
  · obtain ⟨K,k,i⟩ := s P.flat Q.flat h t
    let R : F.Pool := ⟨K,k⟩
    rw [← i.eq]
    apply le_trans _ ((F.bank_tariff j W).le_win
      ((P.at_le R W).mp i.lo) ((R.at_le Q W).mp i.hi) t)
    rw [gain,gain,net_bank,net_bank]

theorem Sharp.tip_bank (s : F.Sharp j W) (h : P ≤ Q) {t R}
    (p : Tip (F.bank j W) P Q t R) :
    Tip (F.val j W) (P W) (Q W) t (R W) := by
  have e : win (F.bank j W) P Q = _ := funext (s.win_bank h)
  refine ⟨p.lo W,p.hi W,?_,?_⟩
  · rw [gain,← net_bank, ← net_bank, ← e]; exact p.eq
  · rw [R.rk_at, P.rk_at, ← e]; exact p.cap


theorem Sharp.exists_tip_bank (s : F.Sharp j W) (h : P ≤ Q) (t) :
    ∃ R, Tip (F.bank j W) P Q t R := by
  have e : win (F.bank j W) P Q = _ := funext (s.win_bank h)
  obtain ⟨K,k,i⟩ := s P.flat Q.flat h t
  let R : F.Pool := ⟨K,k⟩
  refine ⟨R,(P.at_le R W).mp i.lo, (R.at_le Q W).mp i.hi, ?_,?_⟩
  · rw [gain,net_bank,net_bank,e]
    exact i.eq
  · rw [e, ← R.rk_at W, ← P.rk_at W]
    exact i.cap
end Cloth

/-! ## Trimming

Reduce preservation of calls of a flat mass under splitting,
to intervals with bounded slopes at both ends.
-/
omit [Division]

variable {L : Type} [Lattice L] [Ranked L]

def Fair (b : L → ℝ) (U V : L) : Prop :=
  ∀ Z, U ≤ Z → Z ≤ V → ∀ t, win b U V t = win b U Z t + win b Z V t

def Trim (b : L → ℝ) (U V : L) : Prop :=
  ∃ t : ℝ, ∀ Z, U ≤ Z → Z ≤ V →
    b Z - b U ≤ t * (rk Z - rk U) ∧ b V - b Z ≤ t * (rk V - rk Z)

open Filter
open scoped Topology RankMetric

variable [BoundedOrder L]

private theorem exists_trim {b : L → ℝ}
    (m : Monotone b) (h : Tariff b) (h' : Tariff (-b))
    (p : ∀ t, ∃ U, Tip b ⊥ ⊤ t U)
    (q : ∀ U t, ∃ V, Tip (-b) U ⊤ t V) (t : ℝ) :
    ∃ U V, U ≤ V ∧ Trim b U V ∧
      t * (rk U - rk (⊥ : L)) ≤ b ⊤ - b ⊥ ∧ t * (rk (⊤ : L) - rk V) ≤ b ⊤ - b ⊥ := by
  obtain ⟨U,x⟩ := p t
  obtain ⟨V,y⟩ := q U (-t)
  refine ⟨U,V,y.lo,⟨t,?_⟩,?_,?_⟩
  · intro Z l u
    constructor
    · have g := x.max h (y := Z) bot_le le_top
      unfold net at g
      linear_combination g
    · have g := y.max h' (y := Z) l le_top
      simp only [net,Pi.neg_apply] at g
      linear_combination g
  · have g := x.max h le_rfl le_top
    unfold net at g
    linear_combination g + m (show U ≤ ⊤ from le_top)
  · have g := y.max h' le_top le_rfl
    simp only [net,Pi.neg_apply] at g
    linear_combination g + m (show ⊥ ≤ V from bot_le)

private theorem Fair.four {b : L → ℝ} (h : Tariff b)
    {U P X Q V : L} (s : Fair b U V)
    (u : U ≤ P) (p : P ≤ X) (q : X ≤ Q) (v : Q ≤ V) (t) :
    gain b t ⊥ P + gain b t X Q ≤ win b ⊥ ⊤ t := by
  have a := add_le_add (h.le_win u p t) (h.le_win q v t)
  rw [← s X (u.trans p) (q.trans v)] at a
  rw [← gain_add _ _ _ U P, add_assoc]
  apply (add_le_add_right a _).trans
  rw [← le_sub_iff_add_le']
  apply win_le ((u.trans p).trans (q.trans v))
  intro R _ _
  rw [le_sub_iff_add_le', gain_add]
  exact h.le_win bot_le le_top t

variable [MetricSpace L] [RankMetric L]

theorem fair_of_trim {b : L → ℝ}
    (m : Monotone b) (h : Tariff b) (h' : Tariff (-b))
    (p : ∀ t, ∃ U, Tip b ⊥ ⊤ t U)
    (q : ∀ U t, ∃ V, Tip (-b) U ⊤ t V)
    {f : L → ℝ} (ct : Continuous f) (hf : Tariff f)
    (s : ∀ U V, U ≤ V → Trim b U V → Fair f U V) : Fair f ⊥ ⊤ := by
  choose U V uv tr du dv using exists_trim m h h' p q
  have move (X : ℝ → L) (Y : L) (e : ∀ t, t * dist (X t) Y ≤ b ⊤ - b ⊥) :
      Tendsto X atTop (𝓝 Y) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg)
      _ (tendsto_const_nhds.div_atTop tendsto_id (a := b ⊤ - b ⊥))
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    exact (le_div_iff₀' ht).mpr (e t)
  have tu := move U ⊥ (fun t => by rw [dist_comm,dist_eq_rdist,rdist_of_le bot_le]; exact du _)
  have tv := move V ⊤ (fun t => by rw [dist_eq_rdist,rdist_of_le le_top]; exact dv _)
  let c (t) (X : L) := U t ⊔ (V t ⊓ X)
  have cm (t) : Monotone (c t) := fun _ _ h => sup_le_sup le_rfl (inf_le_inf le_rfl h)
  intro X l u t
  have tn (Y : L) : Tendsto (fun r => net f t (c r Y)) atTop (𝓝 (net f t Y)) := by
    have cont : Continuous (net f t) :=
      ct.sub (continuous_const.mul continuous_rk)
    apply cont.continuousAt.tendsto.comp
    simpa [c] using tu.sup_nhds (tv.inf_nhds (tendsto_const_nhds (x := Y)))
  apply (hf.split l u t).antisymm
  rw [← le_sub_iff_add_le]
  apply win_le l
  intro P _ px
  rw [le_sub_iff_add_le, ← le_sub_iff_add_le']
  apply win_le u
  intro Q xq _
  rw [le_sub_iff_add_le']
  apply le_of_tendsto' (((tn P).sub tendsto_const_nhds).add ((tn Q).sub (tn X)))
  intro r
  exact Fair.four hf (s _ _ (uv r) (tr r)) le_sup_left
    (cm r px) (cm r xq) (sup_le (uv r) inf_le_left) t

end OAI.NumberTheory.Langlands.FundamentalCurve.Down

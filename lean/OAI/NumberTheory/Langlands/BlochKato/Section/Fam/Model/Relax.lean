module

public import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.Capture
public import OAI.NumberTheory.Langlands.BlochKato.Section.Envelope
import OAI.NumberTheory.Langlands.Degree.DegreeProfit

/-!
# The relaxed axis degree

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Section

open Filter Topology
open scoped ENNReal

namespace Fam

variable {D : DivSys} {F : Fam D} [F.Sound]

attribute [local instance] basicAPI

open scoped RankMetric

namespace Model

variable {M N : F.Model} {d : D} {x : F.Generic}

theorem limit_upper (h : M ≤ F.line d) (i x) :
    M.axisLimit i x ≤ ↑(D.deg d i * rk x) :=
  envelope_le (g := fun y => ↑(D.deg d i * rk y)) (s := {z | F.Good z})
    (fun y hy => (charge_mono h i y).trans (charge_line_le d i hy.1))
    ((EReal.continuous_coe_iff.mpr (continuous_const.mul continuous_rk)).continuousAt
      ).upperSemicontinuousAt

theorem limit_upper' (h : F.line d ≤ M) (i x) :
    M.axisLimit i x ≤ ↑(M.charges i - D.deg d i * (1 - rk x)) :=
  envelope_le (g := fun y => ↑(M.charges i - D.deg d i * (1 - rk y))) (s := {z | F.Good z})
    (fun _ hy => charge_upper' h i hy.1)
    ((EReal.continuous_coe_iff.mpr (continuous_const.sub
      (continuous_const.mul (continuous_const.sub continuous_rk)))).continuousAt
      ).upperSemicontinuousAt

variable (M)

theorem charge_le_limit (i) (hx : F.Actual x) :
    M.charge i x ≤ M.axisLimit i x := by
  obtain ⟨y,c,t,l,h⟩ := M.charge_approx i hx
  refine usc_bound (f := envelope {z | F.Good z} (M.charge i)) (envelope_usc x) t l ?_
  exact fun n => (h n).2.2.trans (le_envelope _ (h n).2.1)

theorem limit_bot (i) : M.axisLimit i ⊥ = 0 := by
  obtain ⟨p,-,-,hi⟩ := M.bounds
  refine le_antisymm (by simpa using limit_upper hi i ⊥) ?_
  rw [← M.charge_bot i]
  exact M.charge_le_limit i F.actual_bot

theorem limit_top (i) : M.axisLimit i ⊤ = ↑(M.charges i) := by
  obtain ⟨p,-,lo,-⟩ := M.bounds
  refine le_antisymm (by simpa [F.rk_top] using limit_upper' lo i ⊤) ?_
  rw [charge_top]
  exact M.charge_le_limit i F.actual_top

theorem axis_limit (i x) : M.axis i x = M.axisLimit i x := by
  apply axis_of
  obtain ⟨C,h⟩ := M.charge_bdd i
  have b (y) : M.axisLimit i y ≤ ↑C :=
    envelope_le (s := {z | F.Good z}) (g := fun _ => ↑C)
      (fun y hy => h y hy.1) continuous_const.continuousAt.upperSemicontinuousAt
  refine ⟨⟨_, M.limit_bot i, ?_, ⟨C,b⟩, ?_, ?_⟩, fun _ => rfl⟩
  · rw [M.limit_top i]; exact EReal.coe_ne_bot _
  · exact envelope_super lipschitz_rk_sup.continuous lipschitz_rk_inf.continuous F.dense_good
      (fun _ h _ k => Good.sup h k) (fun _ h _ k => Good.inf h k)
      (fun _ h _ k => M.charge_super i h.1 k.1)
      (fun y => ((b y).trans_lt (EReal.coe_lt_top _)).ne)
  · rw [← metric_eq_ranked]
    exact envelope_usc

theorem charge_le_axis (i) (hx : F.Actual x) : M.charge i x ≤ M.axis i x := by
  rw [axis_limit]; exact M.charge_le_limit i hx

theorem axis_total (i) : (M.axis i).total = M.charges i := by
  rw [← EReal.coe_eq_coe_iff, Degree.coe_total, axis_limit, limit_top]

theorem axis_twist (d) (i x) :
    (twist d M).axis i x = M.axis i x + ↑(D.deg d i * rk x) := by
  rw [axis_limit, axis_limit]
  exact envelope_add_cont (s := {z | F.Good z}) (p := fun y => D.deg d i * rk y)
    (continuous_const.mul continuous_rk).continuousAt (fun _ hy => charge_twist d M i hy.1)

variable {M}

theorem axis_upper (h : M ≤ F.line d) (i x) :
    M.axis i x ≤ ↑(D.deg d i * rk x) := by
  rw [axis_limit]; exact limit_upper h i x

theorem axis_upper' (h : F.line d ≤ M) (i x) :
    M.axis i x ≤ ↑(M.charges i - D.deg d i * (1 - rk x)) := by
  rw [axis_limit]; exact limit_upper' h i x

theorem axis_mono (h : M ≤ N) (i x) : M.axis i x ≤ N.axis i x := by
  rw [axis_limit, axis_limit]
  exact limsup_le_limsup (.of_forall (charge_mono h i))

end Model

end Fam

end OAI.NumberTheory.Langlands.BlochKato.Section

/-!
## Bonus of changing model

-/

namespace OAI.NumberTheory.Langlands.BlochKato.Section

open Filter Topology
open scoped ENNReal

namespace Fam

variable {D : DivSys} {F : Fam D} [F.Sound]

attribute [local instance] basicAPI

namespace Model

/-- Positive bonus when changing model increasingly. -/
def bonus (M N : F.Model) (i) (x) := (F.beta i (N.val ⊓ F.rep x) M.val).toReal

variable {M N P : F.Model} {x y : F.Generic}

section
omit [F.Sound]

theorem bonus_fin (M N : F.Model) (i x) :
    F.beta i (N.val ⊓ F.rep x) M.val ≠ ⊤ :=
  (F.beta_finite i (N.small.mono inf_le_left) M.large).ne

theorem bonus_chain (h : M ≤ N) (k : N ≤ P) (i x) :
    M.bonus P i x = M.bonus N i x + N.bonus P i x := by
  change M.val ≤ N.val at h
  change N.val ≤ P.val at k
  unfold bonus
  rw [← ENNReal.toReal_add (M.bonus_fin N i x) (N.bonus_fin P i x),
    Gap.split _ _ h, inf_right_comm, inf_eq_right.mpr k, add_comm]

theorem bonus_mono (M N : F.Model) (i) : Monotone (M.bonus N i) :=
  fun _ _ h => ENNReal.toReal_mono (M.bonus_fin N i _)
    ((F.beta i).mono_left (inf_le_inf le_rfl (F.rep_mono h)))

end

theorem bonus_twist (M : F.Model) {d} (hd : 0 ≤ d) (i) (hx : F.Actual x) :
    M.bonus (twist d M) i x = D.deg d i * rk x := by
  rw [bonus, F.basic.beta_spec i hd M hx,
     ENNReal.toReal_ofReal (mul_nonneg (D.deg_nonneg hd i) (rk_nonneg _))]

theorem bonus_diff {d} (hd : 0 ≤ d) (h : M ≤ N) (k : N ≤ twist d M)
    (i) (hx : F.Actual x) (hy : F.Actual y) :
    M.bonus N i x - M.bonus N i y ≤ D.deg d i * gap x y := by
  rw [gap, mul_sub, ← bonus_twist M hd i hx, ← bonus_twist M hd i (hx.inf hy),
    bonus_chain h k i x, bonus_chain h k i (x ⊓ y)]
  have a := M.bonus_mono N i (show x ⊓ y ≤ y from inf_le_right)
  have b := N.bonus_mono (twist d M) i (show x ⊓ y ≤ x from inf_le_left)
  linarith

/-- The change bonus on actual cuts extends to a monotone Lipschitz function;
thus it's still the change bonus for relaxed degrees. -/
theorem bonus_extension (h : M ≤ N) (i) :
    ∃ (K : NNReal) (q : F.Generic → ℝ), LipschitzWith K q ∧ Monotone q ∧
      (∀ x, F.Actual x → M.bonus N i x = q x) ∧
      ∀ x, N.axis i x = M.axis i x + ↑(q x) := by
  obtain ⟨d,hd,k⟩ := N.small.exists_turn M.large
  rw [F.basic.turn_model] at k
  change N ≤ twist d M at k
  let K : NNReal := ⟨_,D.deg_nonneg hd i⟩
  have b x y := bonus_diff (x := x) (y := y) hd h k i
  have b' x y (hx : F.Actual x) (hy : F.Actual y) :
      M.bonus N i x - M.bonus N i y ≤ K * dist x y := by
    rw [dist_eq_rdist, rdist]
    exact (b x y hx hy).trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (gap_nonneg ..)) K.2)
  have l : LipschitzOnWith K (M.bonus N i) {x | F.Actual x} :=
    LipschitzOnWith.of_dist_le_mul fun x hx y hy =>
      Real.dist_eq .. ▸ abs_sub_le_iff.mpr ⟨b' x y hx hy, dist_comm y x ▸ b' y x hy hx⟩
  obtain ⟨q,L,e⟩ := l.extend_real
  have diff : ∀ x y, q x - q y ≤ D.deg d i * gap x y :=
    F.dense_gen.induction_on₂
      (isClosed_le ((L.continuous.comp continuous_fst).sub (L.continuous.comp continuous_snd))
        (continuous_const.mul continuous_gap))
      (fun x y => by
        rw [← e (F.actual_gen x), ← e (F.actual_gen y)]
        exact b _ _ (F.actual_gen _) (F.actual_gen _))
  refine ⟨K,q,L,fun x y hx => sub_nonpos.mp ?_, fun _ hx => e hx, ?_⟩
  · simpa [gap_eq_zero.mpr hx] using diff x y
  · intro x
    rw [axis_limit,axis_limit]
    refine envelope_add_cont (s := {z | F.Good z}) L.continuous.continuousAt ?_
    intro y hy
    rw [charge_add h i hy.1, ← e hy.1]
    rfl

theorem axis_bonus (h : M ≤ N) (i) (hx : F.Actual x) :
    N.axis i x = M.axis i x + ↑(M.bonus N i x) := by
  obtain ⟨K,q,-,-,e,g⟩ := bonus_extension h i
  exact (e _ hx).symm ▸ g _

theorem axis_change (h : M ≤ N) (i) (hx : F.Actual x) :
    N.axis i x = M.axis i x + (F.beta i (N.val ⊓ F.rep x) M.val : EReal) := by
  rw [axis_bonus h i hx, bonus, EReal.coe_ennreal_toReal (M.bonus_fin N i x)]

end Model

end Fam

end OAI.NumberTheory.Langlands.BlochKato.Section

/-!
## First-axis Hilbert function as profit

-/

namespace OAI.NumberTheory.Langlands.BlochKato.Section

open Filter Topology
open scoped ENNReal

namespace Fam

variable {D : DivSys} {F : Fam D} [F.Sound]

attribute [local instance] basicAPI

namespace Model

variable (M : F.Model) (i : Bool)

omit [F.Sound] in
theorem ribbon_mono (a) : Monotone (fun x => M.ribbon i x a) :=
  fun _ _ h => ENNReal.toReal_mono (M.band_fin i a _ _)
    ((F.band i a).mono_left (inf_le_inf le_rfl (F.rep_mono h)))

omit [F.Sound] in
private theorem net (a x) :
    (M.axis i).net (-a) x = M.axis i x + ↑(rk x * a) := by
  rw [Degree.net, neg_mul, mul_comm, EReal.coe_neg, sub_eq_add_neg, neg_neg]

private theorem le_net {x} (hx : F.Actual x) {a c} (h : ↑(c - rk x*a) ≤ M.charge i x) :
    ↑c ≤ (M.axis i).net (-a) x := by
  rw [net]
  refine le_trans ?_ (add_le_add_left (h.trans (M.charge_le_axis i hx)) _)
  rw [← EReal.coe_add, sub_add_cancel]

theorem ribbon_profit (a) : M.ribbon i ⊤ a = (M.axis i).profit (-a) := by
  apply le_antisymm
  · apply le_of_forall_lt_imp_le_of_dense
    intro c hc
    obtain ⟨x,-,hx,h⟩ := M.capture i hc
    exact EReal.coe_le_coe_iff.mp ((M.le_net i hx.1 h).trans (Degree.net_le_profit ..))
  · apply Degree.profit_le
    intro x
    rw [net]
    have b : M.axis i x ≤ ↑(M.ribbon i ⊤ a - rk x * a) := by
      rw [axis_limit]
      apply envelope_le (g := fun y => ↑(M.ribbon i ⊤ a - rk y * a))
      · intro y _
        exact (M.charge_le i y a).trans
          (EReal.coe_le_coe_iff.mpr (sub_le_sub_right (M.ribbon_mono i a le_top) _))
      · exact (EReal.continuous_coe_iff.mpr
          (continuous_const.sub (continuous_rk.mul continuous_const))).continuousAt.upperSemicontinuousAt
    exact (add_le_add_left b _).trans (by rw [← EReal.coe_add, sub_add_cancel])

theorem band_profit (a) : (F.band i a M.val ⊥).toReal = (M.axis i).profit (-a) := by
  rw [← ribbon_profit, ribbon, rep_top, inf_top_eq]

variable {M i}

theorem sweep_opt {n} (hn : n ≤ M.val) {u} (hs : F.Span i u n)
    (hf : ∀ w : Width, w i < u → F.ell w M.val n = 0) :
    (M.axis i).net (-u) (F.gen n) = ↑((M.axis i).profit (-u)) := by
  refine le_antisymm (Degree.net_le_profit ..) (le_net _ _ (F.actual_gen _) ?_)
  rw [← M.ribbon_profit, mul_comm]
  refine le_trans ?_ (hs.lb hn le_rfl)
  rw [EReal.coe_le_coe_iff, sub_le_sub_iff_right]
  apply le_of_forall_lt_imp_le_of_dense
  intro c hc
  obtain ⟨a,ha,b⟩ := exists_between (show u - (M.ribbon i ⊤ u - c) < u by linarith)
  have e := M.ribbon_anti i F.actual_top b.le
  dsimp only at e
  rw [F.rk_top] at e
  have sm := M.small.mono hn
  have k : c ≤ M.ribbon i ⊤ a := by linarith
  rw [ribbon, rep_top, inf_top_eq] at k
  refine k.trans (le_trans ?_ (ENNReal.toReal_mono (F.band_finite i u sm _).ne
    (by simpa [F.rep_bot] using F.band_rep_mono i n ⊥ b.le)))
  refine le_of_tendsto_of_tendsto' (F.tendsto_band i a M.small _)
    (F.tendsto_band i a sm _) fun t => ?_
  rw [(F.ell _).congr_left (hf _ (by simpa)) ((F.ell _).zero hn)]

end Model

end Fam

end OAI.NumberTheory.Langlands.BlochKato.Section

module
public import OAI.NumberTheory.BSD.C02.LA.Conversion
import OAI.NumberTheory.RankCircuits.Bose.Assembly
import OAI.NumberTheory.RankCircuits.ScoreSector.Move
import OAI.NumberTheory.RankCircuits.ScoreSector.Mono
import OAI.NumberTheory.HeckeWeil.T.Score.Base

/-!
# Price conversion proof

Proves `Convert`. The width needed for direct sums on the HW side
is automatic by the Euclidean-slice width formula for ERH prices.
For scored prices we must reconcile two definitions:
on a finite tensor the trial sector price `OAI.NumberTheory.ExtendedRiemannHypothesis.Price.sector`
equals the HW sector price `OAI.NumberTheory.HeckeWeil.T.Price.score`. Both take
tensor powers and reward restrictions: we compare trials with
box restrictions below.
-/

set_option autoImplicit false

noncomputable section
open OAI.NumberTheory.Transcendence.Tensor
open scoped Classical RealInnerProductSpace

namespace OAI.NumberTheory.BSD.C02

variable {S E K X Y : Type} [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Field K]

open ExtendedRiemannHypothesis (logBot scaleBot)
open HeckeWeil.T

section width
variable {W : Finset E → ℝ} {v : AbsoluteValue K ℝ} {C : Tariff K}

private theorem width_ok (P : ExtendedRiemannHypothesis.Price W v)
    (hd : ∀ x y, P.d x y = dist x y)
    (s : Finset E) (hs : s.Nonempty) : W s = width s := by
  let := borel E
  have : BorelSpace E := ⟨rfl⟩
  rw [← show s.image id = s from Finset.image_id] -- both sides
  rw [RankCircuits.Bose.width_formula P id hd s hs, Finset.image_id]
  dsimp only [RankCircuits.gwidth, width]
  rw [dite_eq_left hs]
  congr 1
  congr 1
  ext g
  have := hs.to_subtype
  apply le_antisymm
  · apply ciSup_le
    intro x
    rw [real_inner_comm]
    exact Finset.le_sup' _ x.property
  · apply Finset.sup'_le
    intro x hx
    rw [real_inner_comm]
    exact Finite.le_ciSup (fun x : s => ⟪(x:E),g⟫) ⟨x,hx⟩

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private theorem mv_ok (P : ExtendedRiemannHypothesis.Price W v)
    (hscalar : ∀ x, logBot (v x) = C.scalar x)
    [Finite X] [Finite Y] {L : Layout E X} {M : Layout E Y}
    {A : Matrix Y X K} (h : IsLocal L M A) (T : X → K) :
    P.val M (mv A T) ≤ P.val L T + C.charge (C.op A) := by
  let := Fintype.ofFinite X
  let A' : Y × X → K := fun i => A i.1 i.2
  have ha : P.val (M.prod L) A' ≤ C.feeOp A := by
    rcases isEmpty_or_nonempty (Y × X) with he | he
    · exact (P.val_eq_bot.mpr (Subsingleton.elim A' 0)).le.trans bot_le
    · obtain ⟨i,hi⟩ := Finite.exists_max (fun j => v (A' j))
      have hp : (M.prod L).Pure A' := h
      rw [P.val_pure hp i hi, hscalar]
      exact C.le_feeOp A _ _
  rw [Tariff.feeOp] at ha
  apply le_trans _ (add_le_add le_rfl ha)
  rw [add_comm, ← P.val_tmul]
  calc
    _ = P.val M (fun y => ∑ x, A' (y,x) * T x) := congrArg _ (funext fun _ => mv_apply ..)
    _ ≤ P.val (M.prod L) (fun i => A' i * T i.2) :=
      P.val_contract_le M L (fun i => A' i * T i.2)
    _ ≤ _ := P.val_le_of_pull ((M.prod L).local_id.prod (M.local_snd L)) (fun _ => rfl)

/-- Reinterpret as an HW price once scalar and pair costs match. -/
private def reinterpret (P : ExtendedRiemannHypothesis.Price W v) (C : Tariff K)
    (hc : ¬ C.arch)
    (hscalar : ∀ x, logBot (v x) = C.scalar x)
    (hd : ∀ x y, P.d x y = dist x y) : Price E C where
  val := P.val
  val_eq_bot := P.val_eq_bot
  val_tmul := P.val_tmul
  val_smul L a T := by rw [P.val_smul, hscalar]
  val_mv := mv_ok P hscalar
  direct hs hL hT := by
    rw [P.direct hs hL hT, width_ok P hd _ hs, C.c_nonarch hc, add_zero]
  move L a b T := by
    rcases eq_or_ne T 0 with rfl | h
    · simp
    rw [P.val_eq_real _ h, P.val_eq_real _ h, ← WithBot.coe_add, WithBot.coe_le_coe,
      ← sub_le_iff_le_add', ← hd a b]
    exact (abs_sub_le_iff.mp (P.move_leg_left L T a b)).2
end width

section trials
open RankCircuits.ScoreSector
variable {W : Finset E → ℝ} {v : AbsoluteValue K ℝ} {C : Tariff K}

private theorem box_range [Finite Y] {L : Layout S X} {M : Layout S Y} {f : X → Y}
    (hf : L.Local M f) (x₀ : X) : Box M.view (Set.range f) := by
  intro y hy
  have h (s) : ∃ x, M.rel s y (f x) := by
    obtain ⟨_,⟨x,rfl⟩,e⟩ := hy s
    exact ⟨x,e⟩
  choose x hx using h
  obtain ⟨i,hi⟩ := L.glue x₀ x
  exact ⟨i,M.separate (fun s => M.trans (hf s (hi s)) (M.symm (hx s)))⟩

variable (P : ExtendedRiemannHypothesis.Price W v) (Q : Price E C)
variable (hp : ∀ {Z : Type} [Finite Z] (L : Layout E Z) (T),
  P.val L T = Q.val L T)
variable [Finite X]
include hp

private theorem val_pow (L : Layout E X) (n : ℕ) (R : (Fin n → X) → K) :
    Q.book.vval (L.view.pow n) R = P.val (L.pow n) R :=
  (Q.rules.vval_view (L.pow n) R).trans (hp _ _).symm

/-- A trial restriction factors through an HW box restriction. -/
private theorem trials_bound (L : Layout E X) (w : X → ℝ) (T : X → K) :
    P.sector L w T ≤ embedBot (Q.score L.view w T) := by
  refine P.sector_le fun t ht a ha => ?_
  have nz : t.read T ≠ 0 := fun e => ha (congrFun e a)
  let e : Fin t.len ≃ t.I := (Fintype.equivFin _).symm
  let f (b : t.A) (i : Fin t.len) := t.word b (e i)
  have hf : t.M.Local (L.pow t.len) f := fun s _ _ h i => t.loc (e i) s h
  let R := (Set.range f).indicator (tpow T t.len)
  have hbox : Box (L.view.pow t.len) (Set.range f) := box_range hf a
  have hm : Mono (tsumScore w t.len) R (t.score w a) := by
    apply mono_indicator.mpr
    rintro _ ⟨b,rfl⟩ -
    exact (e.sum_comp (fun i => w (t.word b i))).trans (ht b a)
  rw [← embedBot_coe, embedBot_le, Trial.payoff, div_eq_inv_mul, ← ExtendedRiemannHypothesis.scaleBot_coe,
    scale_inv_le t.len_pos, WithBot.coe_add, ← P.val_eq_real _ nz]
  apply le_trans _ (Q.sector t.len_pos hbox hm)
  rw [val_pow P Q hp]
  apply add_le_add _ le_rfl
  apply P.val_le_of_pull hf
  intro b
  rw [Set.indicator_of_mem (Set.mem_range_self b)]
  exact (e.prod_comp (fun i => T (t.word b i))).symm

omit hp in
private theorem embed_of_not_top (x : EReal) (h : x ≠ ⊤) :
    ∃ r, x = embedBot r := by
  induction x
  · exact ⟨⊥,rfl⟩
  · rename_i x; exact ⟨↑x,rfl⟩
  · exact (h rfl).elim

/-- Both scores agree. Converse inequality tested on an HW box:
the indicator is pure, so ERH sector monotonicity applies. -/
private theorem trial_sector {L : Layout E X} {w : X → ℝ}
    (hw : L.IsScore w) (T : X → K) :
    P.sector L w T = embedBot (Q.score L.view w T) := by
  apply (trials_bound P Q hp _ _ _).antisymm
  obtain ⟨r,e⟩ := embed_of_not_top _ (P.sector_ne_top L w T)
  rw [e, embedBot_le]
  apply Q.sc_le
  intro n _ B hB b hm
  have hpow : (L.pow n).IsScore (tsumScore w n) := by
    unfold tsumScore
    exact Layout.IsScore.sum (fun i _ => hw.pull (fun _ _ _ h => h i))
  rw [val_pow P Q hp, ← embedBot_le, ← P.sector_const_eq, map_nsmul, ← e,
      ← P.sector_tpow hw]
  refine P.sector_le_of_pull_mul hpow (L.pow n).local_id (box_pure hB) ?_ ?_
  · intro y
    simp [Set.indicator]
  · intro y hy
    have hb : y ∈ B := by
      by_contra h
      exact hy (Set.indicator_of_notMem h _)
    simp [hb]
    exact (hm y hy).ge

end trials

open RankCircuits.ScoreSector

private theorem mul_embed {s : ℝ} (hs : 0 < s) (x : WithBot ℝ) :
    (s:EReal) * embedBot x = embedBot (scaleBot s x) := by
  cases x
  · rw [embedBot_bot, EReal.mul_bot_of_pos (by exact_mod_cast hs : (0:EReal) < s)]
    rfl
  · rw [embedBot_coe, ExtendedRiemannHypothesis.scaleBot_coe, embedBot_coe, EReal.coe_mul]

private theorem real_of_scale (s : ℝ) {x y : WithBot ℝ} (h : x = scaleBot s y) :
    x.unbotD 0 = s * y.unbotD 0 := by
  rw [h]
  cases y
  · simp
  · rfl

public theorem convertProof : Convert := by
  constructor
  intro S E K _ _ _ _ W v P C hc s hs f hscalar hd
  -- Normalize and pull back
  obtain ⟨v',hv⟩ := P.exists_powAV (inv_pos.mpr hs)
  let P' := (P.pull f).scalePow (inv_pos.mpr hs) hv
  have hs' (x) : logBot (v' x) = C.scalar x := by
    have h : logBot (v' x) = scaleBot s⁻¹ (logBot (v x)) := by
      rcases eq_or_ne x 0 with rfl | hx
      · simp
      rw [logBot, logBot, ite_eq_right (v'.pos hx).ne', ite_eq_right (v.pos hx).ne',
        hv, Real.log_rpow (v.pos hx), ExtendedRiemannHypothesis.scaleBot_coe]
    rw [h, hscalar, ExtendedRiemannHypothesis.scaleBot_scaleBot, inv_mul_cancel₀ hs.ne', ExtendedRiemannHypothesis.scaleBot_one]
  have hd' (x y) : P'.d x y = dist x y := by
    change s⁻¹ * (P.pull f).d x y = _
    rw [P.pull_d, hd, inv_mul_cancel_left₀ hs.ne']
  let Q := reinterpret P' C hc hs' hd'
  have he {X : Type} [Finite X] (L : Layout E X) (T : X → K) :
      P.val (L.map f) T = scaleBot s (P'.val L T) := by
    change _ = scaleBot s (scaleBot s⁻¹ (P.val (L.map f) T))
    rw [ExtendedRiemannHypothesis.scaleBot_scaleBot, mul_inv_cancel₀ hs.ne', ExtendedRiemannHypothesis.scaleBot_one]
  refine ⟨Q, ⟨he, ?_⟩⟩
  intro X _ L w hw T
  rw [P.sector_scale P' L.finite_supp f id hw T hs, Layout.map_id,
    trial_sector P' Q (fun _ _ => rfl) hw T, mul_embed hs]
  intro Y _ M _ D
  rw [Layout.map_id]
  exact real_of_scale s (he _ _)

end OAI.NumberTheory.BSD.C02

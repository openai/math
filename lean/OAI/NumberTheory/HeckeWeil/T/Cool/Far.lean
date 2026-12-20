module
public import OAI.NumberTheory.HeckeWeil.T.Cool.Law
public import OAI.NumberTheory.HeckeWeil.T.Score.Dominates
public import OAI.NumberTheory.HeckeWeil.T.Volume.Transport
public import OAI.NumberTheory.HeckeWeil.T.ReductionAPI
import OAI.Algebra.Order.MultiplicationBounds

/-!
# Upper horizon
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.T

open OAI.NumberTheory.Transcendence Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis (View)
open Filter
open scoped Classical

variable {E K : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Field K]

variable {C : Tariff K}
variable {X : Type} [Finite X]

lemma Price.v_cross {F : Type} [Field F] {D : Tariff F}
    (P : Price Site C) (Q : Price Site D) (hc : C.c = D.c)
    {r : ℝ} {g : Gen K X} {h : Gen F X} (hg : g.Full) (hh : h.Full)
    (hp : ∀ J, P.hubPrice r g J ≤ Q.hubPrice r h J) : P.vol r g ≤ Q.vol r h := by
  cases isEmpty_or_nonempty X
  · simp [Price.vol, not_nonempty_iff.mpr ‹IsEmpty X›]
  refine le_of_tendsto_of_tendsto' (P.net_lim r hg) (Q.net_lim r hh) fun J => ?_
  unfold net rent
  rw [hc]
  refine sub_le_sub_right (WithBot.coe_le_coe.mp ?_) _
  rw [P.hub_coe r hg.tensor_ne_zero, Q.hub_coe r hh.tensor_ne_zero]
  exact hp J

namespace Cool

variable (hc : ¬ C.arch)

/-- Identity at infinity. -/
def far (hc : ¬ C.arch) : Quench K C K .far where
  nonarch := hc
  i := .id K
  j := .id K
  surj := fun r => ⟨r, rfl⟩
  scalar r := by
    simp only [RingHom.id_apply]
    by_cases hr : r = 0
    · simp [hr]
    obtain ⟨c, h⟩ := WithBot.ne_bot_iff_exists.mp (mt C.scalar_eq_bot.mp hr)
    simp_rw [← h, OAI.NumberTheory.ExtendedRiemannHypothesis.scaleBot_coe, Tariff.cold_scalar hr]
    have ht := tendsto_inv_atTop_zero.mul_const c
    rw [zero_mul] at ht
    exact (WithBot.continuous_coe.tendsto _).comp ht

lemma val_far (P : Price E C) (L : Layout E X) (T : X → K)
    (hi : ∀ x, C.abv (T x) ≤ 1) : P.val L T ≤ (far hc).val P L T := by
  let := Fintype.ofFinite X
  rw [val_diff P L T hc, (far hc).val_of_lift P L T (f := T) rfl]
  change _ ≤ (Tariff.cold K).mass T + ↑(Side.far.bound (diff P L T))
  refine add_le_add ?_ (WithBot.coe_le_coe.mpr
    (le_csSup (diff_above ..) ⟨1, Set.mem_Ioi.mpr zero_lt_one, rfl⟩))
  rw [C.mass_eq, Tariff.mass_eq, C.c_nonarch hc, (Tariff.cold K).c_nonarch not_false]
  refine OAI.NumberTheory.ExtendedRiemannHypothesis.soft_mono le_rfl fun x => ?_
  by_cases hx : T x = 0
  · simp [hx]
  rw [Tariff.cold_scalar hx]
  exact C.scalar_nonpos.mpr (hi x)

lemma score_far (P : Price E C) {V : View E X} (hv : V.Separates) {s} (hs : V.Score s)
    (T : X → K) (hi : ∀ x, C.abv (T x) ≤ 1) :
    P.score V s T ≤ ((far hc).cold P).score V s T := by
  refine P.sc_pair _ (fun a b => a = b ∧ C.abv a ≤ 1)
    (by simp) (by simp) ?_ ?_ hv hs T T (fun x => ⟨rfl, hi x⟩)
  · rintro a _ c _ ⟨rfl, ha⟩ ⟨rfl, hc'⟩
    rw [map_mul]
    exact ⟨rfl, OAI.OrderedMultiplication.mul_le_one_of_nonneg_right ha (C.abv.nonneg _) hc'⟩
  · intro _ _ L t u h
    rw [← show t = u from funext fun x => (h x).1]
    exact val_far hc P L t fun x => (h x).2

/-- Far quench compares from above. -/
def farUpper (hc : ¬ C.arch) : Upper C where
  price := (far hc).ice
  price_score_ge P _ _ _ hv _ hs := score_far hc P hv hs
  law := (far hc).law
  law_exact := (far hc).law_exact
  law_avg _ _ := rfl
  law_vol_ge := by
    intro L r R _ g hg hi
    refine L.mono (Price.vol_bnd r hg)
      ((Price.vol_bnd r hg).comp (far hc).cold) fun P _ => ?_
    refine P.v_cross _ ?_ hg hg fun J => score_far hc P (Gen.Ctx.sep_place g r (hub J))
      (Gen.Ctx.sc_place ..) _ (fun i => hi i.1 i.2)
    rw [C.c_nonarch hc, (Tariff.cold K).c_nonarch not_false]

end Cool

end OAI.NumberTheory.HeckeWeil.T

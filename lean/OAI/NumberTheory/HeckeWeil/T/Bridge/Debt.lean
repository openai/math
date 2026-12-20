module
public import OAI.NumberTheory.HeckeWeil.T.Apply.Transfer

/-!
# Difference between cold and thermal quotes
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.T

open OAI.NumberTheory.Transcendence Tensor Arith
open OAI.NumberTheory.ExtendedRiemannHypothesis (View)
open scoped Classical

variable {K : Type} [Field K]
variable {X Y : Type} [Finite X] [Finite Y]

variable {C : Tariff K} {V W : View Site X}
variable {T : X → K}

namespace Price
variable (P : Price Site C)

/-- Unscored real price. -/
def cash (V : View Site X) (T : X → K) := (P.book.vval V T).unbotD 0

lemma coe_cash (hv : V.Separates) (hT : T ≠ 0) : ↑(P.cash V T) = P.book.vval V T :=
  P.rules.coe_real _ ((P.rules.val_eq_bot).not.mp (P.rules.vval_ne hv hT))

lemma cash_score (V : View Site X) (T : X → K) :
    P.cash V T = P.scoreReal V 0 T := by
  rw [scoreReal, P.sc_mono (s := 0) (c := 0) (fun _ _ => rfl)]
  simp [cash]

end Price

namespace Law

variable (L : Law Site C)

/-- Average unscored price. -/
def cash (V : View Site X) (T : X → K) := L.avg (fun P => P.cash V T)

lemma cash_score (V : View Site X) (T : X → K) :
    L.cash V T = L.score V 0 T := by simp only [cash, score, Price.cash_score]

lemma b_cash (hv : V.Separates) (T : X → K) :
    Bounded (fun P : Price Site C => P.cash V T) := by
  simp_rw [Price.cash_score]
  exact Price.bounded_sc C hv .zero T

lemma cash_mono {Y : Type} [Finite Y] {W : View Site Y} {U : Y → K}
    (hv : V.Separates) (hw : W.Separates) (hT : T ≠ 0) (hU : U ≠ 0) {r : ℝ}
    (h : ∀ P ∈ L.support, P.book.vval V T ≤ P.book.vval W U + ↑r) :
    L.cash V T ≤ L.cash W U + r := by
  rw [cash, cash, ← L.const r, ← avg_add]
  refine L.mono (b_cash hv _) ((b_cash hw _).add (.const _)) (fun P hp => ?_)
  rw [← WithBot.coe_le_coe, WithBot.coe_add, P.coe_cash hv hT, P.coe_cash hw hU]
  exact h P hp

lemma cash_pi {I : Type} [Fintype I] {V : I → View Site X} {T : I → X → K}
    (hv : ∀ i, (V i).Separates) (h : ∀ i, T i ≠ 0) :
    L.cash (View.pi V) (tpi T) = ∑ i, L.cash (V i) (T i) := by
  unfold cash
  rw [← avg_sum]
  refine congrArg L.avg (funext fun P => WithBot.coe_injective ?_)
  rw [WithBot.coe_sum, P.coe_cash (View.separates_pi hv) (OAI.NumberTheory.ExtendedRiemannHypothesis.tpi_ne_zero h), P.rules.vval_pi]
  exact Finset.sum_congr rfl fun i _ => (P.coe_cash (hv i) (h i)).symm

lemma cash_push {W : View Site Y} (f : X → Y)
    (r : ∀ x y a, V.rel a x y ↔ W.rel a (f x) (f y)) (T : X → K) :
    L.cash V T = L.cash W (View.push f T) :=
  congrArg L.avg (funext fun P => congrArg (WithBot.unbotD 0)
    (P.rules.vval_push (fun _ _ _ _ _ => r ..)))

end Law

variable [NumberField K] {H : ExactPrice Site K} {t : ℝ} {ht : 0 < t}
variable {v : Place K} {S : Finset (Place K)}

/-- Total weight in `S`. -/
def weight (S : Finset (Place K)) := ∑ v ∈ S, v.weight

lemma weight_nn (S : Finset (Place K)) : 0 ≤ weight S :=
  Finset.sum_nonneg fun v _ => v.weight_pos.le

omit [Finite X] in
lemma emb_ne (v : Place K) (hT : T ≠ 0) : emb v ∘ T ≠ 0 :=
  fun h => hT (funext fun x => (emb v).injective (by simpa using congrFun h x))

/-- Nonzero tensor integral outside `S`. -/
structure Sound (S : Finset (Place K)) (T : X → K) : Prop where
  nz : T ≠ 0
  ok : ∀ v : Place K, v ∉ S → ∀ x, v.abv (T x) ≤ 1

lemma Admissible.finite (hS : Admissible S) (hv : v ∉ S) : ¬ v.IsInf := by
  cases v with
  | inf _ => exact (hv (hS.1 _)).elim
  | fin _ => simp

omit [Finite Y] in
lemma Sound.push (h : Sound S T) {f : X → Y} (hf : Function.Injective f) :
    Sound S (View.push f T) where
  nz H := h.nz (funext fun x => by rw [← View.push_injective f hf T x, H]; rfl)
  ok v hv y := by
    by_cases e : ∃ x, f x = y
    · obtain ⟨x, rfl⟩ := e
      rw [View.push_injective _ hf]; exact h.ok v hv x
    · push Not at e
      let := Fintype.ofFinite X
      simp [View.push_apply, e]

omit [Finite X] in
lemma Sound.pi (h : Sound S T) (I : Type) [Fintype I] :
    Sound S (tpi (fun _ : I => T)) where
  nz := OAI.NumberTheory.ExtendedRiemannHypothesis.tpi_ne_zero (fun _ => h.nz)
  ok v hv x := by
    rw [tpi, map_prod]
    exact Finset.prod_le_one₀ (fun _ _ => v.abv.nonneg _) (fun _ _ => h.ok v hv _)

omit [NumberField K] in
lemma ExactPrice.cash_translation (H : ExactPrice Site K)
    (hv : V.Separates) (T : X → K) (e : Site) :
    H.law.cash (V.map (· + e)) T = H.law.cash V T := by
  change H.cash _ _ = H.cash _ _
  rw [Price.cash_score, Price.cash_score, Price.scoreReal, Price.scoreReal,
    H.sc_transl not_false hv .zero]

namespace Thermal
variable (τ : Thermal H big ht)

/-- How much the cold price in the second view exceeds
thermal prices in the first, with weights for places in S. -/
def debt (S : Finset (Place K)) (V W : View Site X) (T : X → K) :=
  weight S * H.law.cash W T - ∑ v ∈ S, v.weight * (τ.localLaw v).cash V (emb v ∘ T)

lemma debt_push {V' W' : View Site Y} (f : X → Y)
    (r : ∀ x y a, V.rel a x y ↔ V'.rel a (f x) (f y))
    (s : ∀ x y a, W.rel a x y ↔ W'.rel a (f x) (f y)) (T : X → K) :
    τ.debt S V W T = τ.debt S V' W' (View.push f T) := by
  rw [debt, debt, H.law.cash_push f s]
  refine congrArg (_ - ·) (Finset.sum_congr rfl fun v _ => ?_)
  rw [(τ.localLaw v).cash_push f r]
  have : View.push f (emb v ∘ T) = emb v ∘ View.push f T := by
    let := Fintype.ofFinite X
    ext; simp [View.push_apply, apply_ite (emb v)]
  rw [this]

lemma debt_translate (hv : V.Separates) (hw : W.Separates) (T : X → K) (e f : Site) :
    τ.debt S (V.map (· + e)) (W.map (· + f)) T = τ.debt S V W T := by
  rw [debt, debt, H.cash_translation hw]
  simp only [Law.cash_score, τ.stationary_score _ hv .zero]

lemma debt_pi {I : Type} [Fintype I] {V W : I → View Site X}
    (hv : ∀ i, (V i).Separates) (hw : ∀ i, (W i).Separates) (hT : T ≠ 0) :
    τ.debt S (View.pi V) (View.pi W) (tpi (fun _ => T)) =
      ∑ i, τ.debt S (V i) (W i) T := by
  unfold debt
  rw [H.law.cash_pi hw (fun _ => hT), Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun v _ => ?_
  have : emb v ∘ tpi (fun _ : I => T) = tpi (fun _ => emb v ∘ T) := by ext; simp [tpi]
  rw [this, (τ.localLaw v).cash_pi hv (fun _ => emb_ne _ hT), Finset.mul_sum]

lemma debt_self (hS : Admissible S) (hv : V.Separates) (h : Sound S T) :
    τ.debt S V V T ≤ 0 := by
  have ne : V.expand T ≠ 0 :=
    fun z => h.nz (funext fun x => by rw [← hv.expand_encode T x, z]; rfl)
  obtain ⟨s, hs, p⟩ := τ.arithmetic V.layout ne
  have q : HasSum (fun v : Place K =>
      (v.weight * H.law.cash V T - v.weight * (τ.localLaw v).cash V (emb v ∘ T))) (-s) := by
    refine p.neg.congr_fun fun v => ?_
    rw [mul_sub, neg_sub, ← pad_emb]
    rw [← Law.prob_cont (τ.μ v) (Price.continuous_real ..)]
    rfl
  rw [debt, weight, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine (sum_le_hasSum S ?_ q).trans (neg_nonpos.mpr hs)
  intro v o
  rw [sub_nonneg, Law.cash_score, Law.cash_score]
  refine mul_le_mul_of_nonneg_left (?_) v.weight_pos.le
  refine (τ.localLaw v).avg_le (Price.bounded_sc _ hv .zero _) (fun P hp => ?_)
  change _ ≤ H.scoreReal _ _ _
  rw [← WithBot.coe_le_coe, H.coe_sc hv _ h.nz, P.coe_sc hv _ (emb_ne _ h.nz)]
  exact τ.upper_score_fin _ (hS.finite o) hv 0 T (h.ok v o) P hp

end Thermal

end OAI.NumberTheory.HeckeWeil.T

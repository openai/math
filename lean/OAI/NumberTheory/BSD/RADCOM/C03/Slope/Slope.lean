module
public import OAI.NumberTheory.BSD.RADCOM.C03.Slope.Law
public import OAI.NumberTheory.BSD.RADCOM.C03.Slope.Sorted
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.Optimizer

public section
namespace OAI.NumberTheory.BSD.RADCOM.Deg
open Set Filter OAI.NumberTheory.HeckeWeil.AR

variable {L : Type*} {D : Deg L ℝ} {u x : L} {t : ℝ}

lemma slope_eq [Len L] {a : SLaw} (h : ∀ t, D.H t = a.call t) : D.slope = a :=
  have ex : ∃ b : SLaw, b.call = D.H := ⟨a, (funext h).symm⟩
  SLaw.call_ext fun t => (congrFun (Classical.epsilon_spec ex) t).trans (h t)

lemma slope_congr {M : Type*} [Len L] [Len M] {E : Deg M ℝ}
    (h : ∀ t, D.H t = E.H t) : D.slope = E.slope := by
  rw [slope, slope, funext h]

variable [ValLat L] [OrderBot L] [LenZero L]

lemma Feasible.monotone_sub (h : D.Feasible) (le : ∀ ⦃x⦄, D.Reg x → len x ≤ len u) :
    Monotone (fun t => D.H t - D.score t u) := by
  intro s t st
  dsimp only
  rw [sub_le_iff_le_add, h.H_le_iff]
  intro x hx
  have p := h.score_le_H t hx
  unfold score at p ⊢
  linear_combination p + mul_nonneg (sub_nonneg.mpr st) (sub_nonneg.mpr (le hx))

open scoped Topology in
lemma Feasible.slope_law (h : D.Feasible) (hu : D.Reg u)
    (le : ∀ ⦃x⦄, D.Reg x → x ≤ u)
    (ct : Tendsto D.H atTop (𝓝 0))
    (pt : Tendsto (fun t => D.H t - D.score t u) atBot (𝓝 0)) :
    (∀ t, D.slope.call t = D.H t) ∧
    (∀ t, D.slope.put t = D.H t - D.score t u) ∧
    D.slope.mass = len u ∧ D.slope.moment = D.deg u := by
  have cp (t) : 0 ≤ D.H t :=
    le_of_tendsto ct ((eventually_ge_atTop t).mono fun _ le => h.antitone_H le)
  have e (t : ℝ) : D.H t - (D.H t - D.score t u) = D.deg u - len u * t := by
    unfold score; ring
  obtain ⟨a, hc, hp, hm, hm'⟩ :=
    SLaw.exists_law (P := fun t => D.H t - D.score t u)
      (LenZero.nonneg u) cp
      (fun t => sub_nonneg.mpr (h.score_le_H t hu))
      h.antitone_H (h.monotone_sub (fun _ hx => len_mono (le hx)))
      e h.convexOn_H ct pt
  rw [slope_eq (fun t => congrFun hc.symm t)]
  exact ⟨congrFun hc, congrFun hp, hm, hm'⟩

variable [PseudoMetricSpace L] [DistRank L]

lemma RelativeLaw.slope_data (h : D.RelativeLaw) (hb : D.Reg ⊥)
    (db : D.deg ⊥ = 0) (hu : D.Reg u) (le : ∀ ⦃x⦄, D.Reg x → x ≤ u) :
    (∀ t, D.slope.call t = D.H t) ∧
    (∀ t, D.slope.put t = D.H t - D.score t u) ∧
    D.slope.mass = len u ∧ D.slope.moment = D.deg u := by
  apply h.slope_law hu le _ (h.H_tail_atBot hu le)
  simpa [score, db, LenZero.len_bot] using h.H_tail_atTop hb (fun _ _ => bot_le)

namespace FullOn
variable (h : D.FullOn u)
include h

private lemma data :
    (∀ t, D.slope.call t = D.H t) ∧
    (∀ t, D.slope.put t = D.H t - D.score t u) ∧
    D.slope.mass = len u ∧ D.slope.moment = D.deg u :=
  h.relativeLaw.slope_data h.bot h.deg_bot h.top (fun _ => h.le)

lemma call (t) : D.slope.call t = D.H t := h.data.1 t

lemma put (t) : D.slope.put t = D.H t - D.score t u := h.data.2.1 t

lemma mass : D.slope.mass = len u := h.data.2.2.1

lemma moment : D.slope.moment = D.deg u := h.data.2.2.2

lemma lower_iff_opt : D.slope.Lower t ↔ D.Opt t u := by
  rw [SLaw.lower_iff, h.put, sub_eq_zero, eq_comm, Opt, and_iff_right h.top]

lemma upper_iff_opt : D.slope.Upper t ↔ D.Opt t ⊥ := by
  rw [SLaw.upper_iff, h.call, Opt, and_iff_right h.bot, score, LenZero.len_bot,
    h.deg_bot, mul_zero, sub_zero, eq_comm]

lemma lower_iff :
    D.slope.Lower t ↔
      ∀ ⦃x⦄, D.Reg x → t * (len u - len x) ≤ D.deg u - D.deg x := by
  rw [SLaw.lower_iff, eq_comm, ← (D.slope.put_nonneg t).ge_iff_eq, h.put, sub_nonpos,
    h.feasible.H_le_iff]
  refine forall_congr' fun _ => imp_congr_right fun _ => ?_
  unfold score
  constructor <;> intro k <;> linarith

lemma upper_iff :
    D.slope.Upper t ↔ ∀ ⦃x⦄, D.Reg x → D.deg x ≤ t * len x := by
  rw [SLaw.upper_iff, h.call, eq_comm, ← (h.H_nonneg t).ge_iff_eq, h.feasible.H_le_iff]
  simp [score]

end FullOn
end OAI.NumberTheory.BSD.RADCOM.Deg

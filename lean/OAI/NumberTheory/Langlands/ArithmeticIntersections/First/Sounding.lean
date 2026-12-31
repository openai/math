module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Hull
public import OAI.NumberTheory.Langlands.Search.Output
import OAI.NumberTheory.Langlands.Search.Setup.Degrees

/-! # Turning search results into fleets -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.First

open Arith Search Filter
open scoped _root_.Topology

variable {I : Type} (d : Setup I)
  {L : I → Type} [∀ i, CompleteLattice (L i)] [∀ i, Ranked (L i)] [∀ i, CutOK (L i)]
  {R : Arith} [Ambient R] (A : d.Ω → Row R.B)

def debt (w : d.Ω) (x : (A w).bdl.Cut) := -(A w).bdl.d x

variable (H : ∀ w : d.Ω, Score (L w.2) → Score (A w).bdl.Cut)
    (x : ∀ w : d.Ω, Tray d.g (d.n w.2) (L w.2))

local notation "k" => searchCut d H x

def FitCut (w : d.Ω) : Prop := (A w).bdl.Rational (k w) ∧ 0 < rk (k w)

structure Sound : Prop where
  ae : ∀ᶠ w in d.W.f, FitCut d A H x w
  small : Tendsto (fun w => rk (k w)) d.W.f (𝓝 0)
  cheap : Tendsto (fun w => (A w).bdl.d (k w) * ↑((rk (k w))⁻¹)) d.W.f (𝓝 0)

lemma sound (h : SearchOutput d H (debt d A) x) : Sound d A H x := by
  have hl := d.degΛ.large (by positivity)
  have hinv := EReal.tendsto_coe.mpr (tendsto_inv_atTop_zero.comp hl)
  have hp := h.cost.prodMk_nhds hinv
  have ht := ((EReal.continuousAt_mul (by simp) (by simp) (by simp) (by simp)).tendsto.comp hp)
  rw [zero_mul] at ht
  have hc : Tendsto (fun w => (A w).bdl.d (k w) * ↑((rk (k w))⁻¹)) d.W.f (𝓝 0) := by
    rw [← neg_zero]
    refine ht.neg.congr' ?_
    filter_upwards [d.degΛ.pos] with w hw
    dsimp only [Function.comp, debt]
    rw [mul_assoc, ← EReal.coe_mul, div_eq_mul_inv, mul_comm (d.cfg w).Λ,
      mul_assoc, mul_inv_cancel₀ hw.ne', mul_one, EReal.neg_mul, neg_neg]
  refine ⟨?_, ?_, hc⟩
  · filter_upwards [h.pos, hc.eventually (lt_mem_nhds (show (⊥ : EReal) < 0 by simp))] with w hw hv
    refine ⟨Bundle.d_ne_bot.mp ?_, hw⟩
    change ⊥ < (A w).bdl.d (k w) * _ at hv
    intro he
    rw [he, EReal.bot_mul_of_pos (EReal.coe_pos.mpr (inv_pos.mpr hw))] at hv
    exact lt_irrefl _ hv
  obtain ⟨j,hj⟩ := h.size_band
  have hm := d.B_top
  have he := Real.tendsto_exp_neg_atTop_nhds_zero.comp ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp hm)
  refine squeeze_zero' (.of_forall fun _ => rk_nonneg _) ?_ he
  filter_upwards [hj, (d.degN.pow j).le_exp_B_sq, (d.degTwo.mul d.degB).le d.degT
    (by simp; positivity)] with w h1 h2 h3
  dsimp only [tailBase] at h1
  refine ((div_le_iff₀ (Real.exp_pos _)).mp (h1.2.trans h2)).trans ?_
  rw [← Real.exp_add]
  dsimp only [Function.comp]
  exact Real.exp_le_exp.mpr (by linarith only [pow_le_pow_left₀ (by positivity) h3 2])

theorem soundFleet [ChargeTensorAPI] {S : Arith}
    (p : Passage d.W (fun _ => R) S)
    (h : SearchOutput d H (debt d A) x)
    (ha : ∀ᶠ w in d.W.f, (A w).bdl.Neutral)
    (r : ℝ) (hr : 0 < r) {t} (ht : Tailor t) :
    ∃ u : ∀ w, (A w).bdl.Cut, (∀ᶠ w in d.W.f, k w = u w) ∧
      ∃ F : Fleet p u, (∀ i, Tagged (F.harvest i) t r) ∧ F.Y.rank = r ∧ F.Y.Neutral := by
  classical
  let u w := if FitCut d A H x w then k w else ⊤
  have hh := sound d A H x h
  have hu : (∀ᶠ w in d.W.f, k w = u w) := hh.ae.mono fun _ hi => (ite_eq_left hi).symm
  refine ⟨_,hu,outfit p ha (fun w => ?_) (fun w => ?_)
    (hh.small.congr' (hu.mono fun w e => by rw [e]))
    (hh.cheap.congr' (hu.mono fun w e => by rw [e])) r hr ht⟩
  · unfold u
    split
    · exact (‹FitCut _ _ _ _ _›).1
    · exact Bundle.rational_top _
  · unfold u
    split
    · exact (‹FitCut _ _ _ _ _›).2
    · rw [Sb.rk_top]; exact (A w).dim_pos

end OAI.NumberTheory.Langlands.ArithmeticIntersections.First

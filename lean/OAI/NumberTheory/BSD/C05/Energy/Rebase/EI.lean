module

public import OAI.NumberTheory.BSD.C05.Energy.Rebase.Euler
public import OAI.NumberTheory.BSD.C05.Energy.EI
public import OAI.NumberTheory.BSD.C05.Energy.PD

/-! Rectangular rebase preserves EI. No nonsingularity assumption. -/

public section
open OAI.NumberTheory.HeckeWeil.AR
open scoped Matrix

namespace OAI.NumberTheory.BSD.Paints.MatrixDegree

variable {ι κ : Type} [Fintype ι] [Fintype κ] {β : Set.Ioc (0:ℝ) 1}
variable {L : Type*} [RankLat L]
variable (D : MatrixDegree (Paint.mono ι β) L)
variable (M : Matrix ι κ ℝ) (e : (Paint.mono ι β).Euler)

section
variable {J : Type*} [Fintype J] (X Y : (Paint.mono κ β).Swatch) (U : J → L) (a b : J → ℝ)

lemma pay_rebase_bid :
    (D.rebase M).pay (rebaseEuler e M) (bid X U a) (bid Y U b) =
      D.pay e (bid (monoPush β M X) U a) (bid (monoPush β M Y) U b) := by
  simp only [pay_bid, d_rebase, rebaseEuler_apply, dot_monoPush]

lemma tax_rebase_bid :
    (D.rebase M).tax (bid X U a) = D.tax (bid (monoPush β M X) U a) := by
  simp only [tax_bid, d_rebase, dot_monoPush]

variable {X a}

lemma channel_rebase_bid (hX : 0 ≤ X) (ha : 0 ≤ a) :
    (D.rebase M).channel (bid X U a) = D.channel (bid (monoPush β M X) U a) := by
  refine Degree.ext _ _ (fun _ => Iff.rfl) fun x hx => ?_
  rw [d_channel_bid _ hX _ ha hx, d_channel_bid _ (monoPush_nonneg _ _ hX) _ ha hx,
      d_rebase, dot_monoPush]

lemma energy_rebase_bid (hX : 0 ≤ X) (ha : 0 ≤ a) :
    (D.rebase M).energy (bid X U a) = D.energy (bid (monoPush β M X) U a) := by
  rw [energy, energy, channel_rebase_bid _ _ _ hX ha]

end
variable {D e}

lemma Finite.rebase (h : D.Finite) : (D.rebase M).Finite := by
  intro X hX
  rw [D.view_rebase M hX]
  exact h (monoPush_nonneg _ _ hX)

lemma Basic.rebase (h : D.Basic e) : (D.rebase M).Basic (rebaseEuler e M) where
  finite := h.finite.rebase M
  symm X Y := h.symm _ _
  dec hU X Y hX hY _ _ ha hb := by
    rw [energy_rebase_bid _ _ _ hX ha, pay_rebase_bid, ← bid_add,
      energy_rebase_bid _ _ _ (add_nonneg hX hY) (add_nonneg ha hb), map_add, bid_add]
    exact h.dec hU (monoPush_nonneg _ _ hX) (monoPush_nonneg _ _ hY) ha hb

lemma EI.rebase (h : D.EI e) : (D.rebase M).EI (rebaseEuler e M) where
  toBasic := h.toBasic.rebase M
  mix hU i x y _ _ _ ha hb hc := by
    rcases i with ⟨⟩
    have hp := (Paint.mono κ β).probe_nonneg ()
    rw [energy_rebase_bid _ _ _ (hp x) ha, pay_rebase_bid, tax_rebase_bid, ← bid_add,
      energy_rebase_bid _ _ _ (add_nonneg (hp x) (hp y)) (add_nonneg ha hb), map_add, bid_add,
      monoPush_probe, monoPush_probe, monoPush_mix]
    exact h.mix hU () _ _ ha hb hc

lemma RUSC.rebase (h : D.RUSC) : (D.rebase M).RUSC :=
  h.map _ _

lemma Closed.rebase (h : D.Closed) (hM : Function.Injective (· ᵥ* M)) :
    (D.rebase M).Closed := by
  rw [closed_iff_view_pd]
  intro X hX
  rw [view_rebase _ _ hX.nonneg]
  exact h.view (monoPush_pd _ _ hM hX)

end OAI.NumberTheory.BSD.Paints.MatrixDegree

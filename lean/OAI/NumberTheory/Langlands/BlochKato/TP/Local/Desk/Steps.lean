module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Desk
import Mathlib.Tactic.Module

/-! # Subdividing the x frequencies on a ribbon -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Local

open scoped ENNReal

open Pad Binomial MPoly MvPolynomial
namespace Desk

variable (D : Desk) (x : Q)

/-- Intercept width. -/
def wid : D.U →ₗ[ℝ] ℝ := D.hi x + D.lo x

theorem wid_eq (c) : D.wid x c = D.hi x c + D.lo x c := rfl

theorem wid_mono : Monotone (D.wid x) :=
  fun _ _ h => add_le_add (D.hi_mono _ h) (D.lo_mono _ h)

@[simp] theorem wid_top : D.wid x (D.top x) = 1 := by simp [wid_eq]
@[simp] theorem wid_bot : D.wid x (D.bot x) = 1 := by simp [wid_eq]
@[simp] theorem wid_sh : D.wid x (D.sh x) = 0 := by simp [wid_eq]
@[simp] theorem wid_H (i) : D.wid x (D.H i) = 0 := by simp [wid_eq]

/-- A segment starting at l, of width t. c holds the collapsed left endpoint. -/
def seg (c : D.U) (l t : ℝ) := c + t • D.top x + l • D.sh x

theorem wid_seg {c} (hc : D.wid x c = 0) (l t) : D.wid x (D.seg x c l t) = t := by
  simp [seg,hc]

variable {D x}

/-- Each ribbon segment splits at every breakpoint. -/
def Cuts (D : Desk) (x : Q) (I : Band) (a : D.U) : Prop :=
  ∀ (c : D.U) (s t : ℝ), D.wid x c = s+t → 0 ≤ s → 0 ≤ t →
    D.B.ribbon I a c ≤ D.B.ribbon I a (c - t • D.top x) ⊔
      D.B.ribbon I a (c - s • D.bot x)

variable {I : Band} {a c : D.U} {s t w ε : ℝ}

theorem Cuts.seg (h : D.Cuts x I a) (hc : D.wid x c = 0)
    (l : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    D.B.ribbon I a (D.seg x c l (s+t)) ≤ D.B.ribbon I a (D.seg x c l s) ⊔
      D.B.ribbon I a (D.seg x c (l+s) t) := by
  have := h _ _ _ (D.wid_seg x hc l (s+t)) hs ht
  rwa [show D.seg x c l (s+t) - t • D.top x = D.seg x c l s by
       unfold Desk.seg; module,
       show D.seg x c l (s+t) - s • D.bot x = D.seg x c (l+s) t by
       unfold Desk.seg; rw [D.sh_eq]; module] at this

theorem Cuts.steps (h : D.Cuts x I a) {L : AddSubgroup D.R} (hc : D.wid x c = w)
    (hw : 0 ≤ w) (hε : 0 < ε)
    (step : ∀ l t, 0 ≤ l → 0 ≤ t → l+t ≤ w → t ≤ ε →
      D.B.ribbon I a (D.seg x (c-w • D.top x) l t) ≤ L) :
    D.B.ribbon I a c ≤ L := by
  let d := c-w • D.top x
  have hd : D.wid x d = 0 := by simp [d,hc]
  suffices H : ∀ (n : ℕ) (l t : ℝ), 0 ≤ l → 0 ≤ t → l+t ≤ w → t ≤ n*ε →
      D.B.ribbon I a (D.seg x d l t) ≤ L by
    obtain ⟨n,hn⟩ := exists_nat_gt (w/ε)
    simpa [Desk.seg,d] using H n 0 w le_rfl hw (by simp) ((div_lt_iff₀ hε).mp hn).le
  intro n
  induction n with
  | zero =>
    intro l t hl ht hw hn
    exact step _ _ hl ht hw (hn.trans (by simp; exact hε.le))
  | succ n ih =>
    intro l t hl ht hw hn
    rcases le_total t ε with he|he
    · exact step _ _ hl ht hw he
    rw [← add_sub_cancel ε t]
    apply (h.seg hd _ hε.le (sub_nonneg.mpr he)).trans
    rw [Nat.cast_succ,add_mul,one_mul] at hn
    exact sup_le (step _ _ hl hε.le (by linarith) le_rfl)
      (ih _ _ (add_nonneg hl hε.le) (sub_nonneg.mpr he) (by linarith) (by linarith))

end Desk
end OAI.NumberTheory.Langlands.BlochKato.TP.Local

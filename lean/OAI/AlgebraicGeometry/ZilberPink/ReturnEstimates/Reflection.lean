module

public import OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates.PolynomialCost
import OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates.Perturb

/-!
# Reflection from nearby points

At a poly point, a disk of poly log-depth preserves nonzero values
of all low polynomials. Also gives uniform lower bound.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates

open Nonstandard

def Reflects [M : World] (l : Tier) {i : Ix} (x y : Space i) : Prop :=
  ∀ p : MP i, MPay l p → p.eval y = 0 → p.eval x = 0

theorem MPay.step :
    ∀ᵂ M, ∀ {l l' : Tier}, Step l l' → ∀ {i : Ix} {p : MP i},
      MPay l p → MPay l' p := by
  eventually M =>
  rintro l l' h i p ⟨_,_,hd,hh,hp⟩
  refine ⟨_,_,h.wide hd ?_,h.high hh ?_,hp⟩
  · transfer [hp]; exact hp.nonneg
  · transfer [hp]; exact hp.height_nonneg

theorem MPay.maximum :
    ∀ᵂ M, ∀ {u : ★ ℝ}, Huge u → ∀ {i : Ix} {p : MP i},
      MPay (.low u) p → ☆(Mass u u p) := by
  eventually M =>
  rintro u hu i p ⟨d,h,hd,hh,hp⟩
  have hd' := Subpower.lt hd hu
  have hh' := Subpower.lt hh hu
  transfer [hp,hd',hh']
  exact hp.mono hd'.le hh'.le

theorem reflection :
    ∀ᵂ M, ∀ {i : Ix}, StdArity i → ∀ {u : ★ ℝ}, Huge u →
      ∀ {x : Space i}, Pays (.poly u) x →
        ∃ D : ★ ℝ, Poly u D ∧ 0 ≤ D ∧
          (∀ y : Space i, ☆(dist y x) ≤ sExp (-D) → Reflects (.low u) x y) ∧
          ∀ p : MP i, MPay (.low u) p → p.eval x ≠ 0 → sExp (-D) ≤ cnorm (p.eval x) := by
  eventually M =>
  intro i hi u hu x hx
  have g := strongPoly hu
  obtain ⟨d,hd,sx,ud⟩ := ((‡Pays.load g hi hx).and
    (Request.degree g.toSound Poly.self)).uniform g.wide
  have four : 4 ≤ d := ((Subpower.ofNat hu 4).lt hu).le.trans ud
  have card : (i.card : ★ ℝ) ≤ d :=
    (Subpower.lt ((soundLow hu).wide.standard hi) hu).le.trans ud
  refine ⟨_,g.pow hd (by positivity) 10,by positivity,?_,?_⟩
  · intro y hy p hp
    have h := ‡MPay.maximum hu hp
    transfer [hy,h,sx,ud,four,card]
    rw [← Nat.card_eq_fintype_card] at card
    contrapose!
    intro nz
    exact norm_pos_iff.mp ((Real.exp_pos _).trans_le
      ((h.mono ud ud).persist (by simpa using four) card sx nz hy))
  · intro p hp nz
    have h := ‡MPay.maximum hu hp
    transfer [h,sx,ud,four,card,nz]
    rw [← Nat.card_eq_fintype_card] at card
    have h4 : 4 ≤ d := by simpa using four
    refine le_trans ?_ ((h.mono ud ud).gap h4 card sx nz)
    exact Real.exp_le_exp.mpr (neg_le_neg (pow_le_pow_right₀ (by linarith) (by decide)))

end OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates

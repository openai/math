module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Parapet.Gauze.Coarse
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Engine
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Parapet.Gauze.Bin
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Catalyst.Component
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Catalyst.Outer
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.BookLemmas
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Assembly.Basic

/-!
Addition for the coarse reading.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

namespace Parapet.Gauze

open Oscillator OC Literal Filter
open scoped NNRat
variable {p : ℕ} [Fact p.Prime] {N L L' : Type}
variable {Ω : Type} {Ls : Ω → Type} {κ : Casting Ls L} [∀ n, Finite (Ls n)]
variable [Finite L] [Finite L']

open Catalyst

variable {D : Stage p N κ} {w v : World D}
variable {x : Book N} {X Y Z : Raw p Ls} {b d : ℝ} {q : ℚ≥0}

variable [Engine] [Bose.SlabAPI] [Nontrivial N]

lemma Coarse.add (h : Coarse w x X b) (g : Coarse w x Y b)
    (hx : w.Compact X) (hy : w.Compact Y) : Coarse w x (X+Y) b := by
  obtain ⟨W,hW,fx,fy⟩ :=
    ((eventually_ge_atTop 1).and ((footprint hx).and (footprint hy))).exists
  obtain ⟨a,⟨z,hz⟩,_⟩ := Book.exists_apt x x
  have ex : dest a 0 z = x := by
    rw [← hz]
    change ((a.site z).1,z.im + 0) = _
    rw [add_zero]
    rfl
  have l : w.Open (X+Y) := ((hx.add hy).live 0).here.isOpen
  refine ⟨l,fun q => ?_⟩
  rcases eq_or_lt_of_le (show 0 ≤ q by positivity) with e|hq
  · subst q
    exact one_of_step World.step_zero
  refine one_of_lt fun d hd ε he => ?_
  obtain ⟨r,_,hr⟩ := exists_market z b (-W) (show 0 < W by linarith)
    (sub_pos_of_lt hd) (show 0 < ε/3 by positivity) hq
  obtain ⟨S,hS,⟨m⟩⟩ := ((eventually_ge_atTop 1).and hr).exists
  obtain ⟨u,hu,px⟩ := fx.plan hW hS
  have fy' : Foot u (-W) W Y := ⟨fy.1.extend hu.le, fy.2.extend hu.le⟩
  obtain ⟨v,hv,py⟩ := fy'.plan hW hS
  obtain ⟨v',hv',j⟩ := (v.cash_free.and
    (World.market_iff.mp ((px v hv.le).and (py v le_rfl)))).exists
  have hf := (hu.trans hv).trans hv'

  have sz : 0 ≤ size m.R := by unfold size; positivity
  let τ := ε/3 / (size m.R+1)
  have t : 0 < τ := by unfold τ; positivity
  have fee : size m.R * τ ≤ ε/3 := by
    have : τ * (size m.R + 1) = ε/3 := div_mul_cancel₀ _ (by positivity)
    linarith

  filter_upwards [hf (ε/3) (by positivity), (h.extend hf.le).all r τ t,
    (g.extend hf.le).all r τ t, v'.good,j,l]
    with n c xn yn good splits l
  have rfl' := binTag m a (by linarith) good splits.1 splits.2 (P := D.bg n) (τ := τ)
  rw [ex,sub_sub_cancel] at rfl'
  exact ((rfl' xn yn).reflect (Tray.legal_option.mpr (l.power _ _)) c).mono (by linarith only [fee])

lemma Coarse.sub (h : Coarse w x X b) (g : Coarse w x Y b)
    (hx : w.Compact X) (hy : w.Compact Y) : Coarse w x (X-Y) b := by
  rw [sub_eq_add_neg]
  exact h.add g.neg hx hy.neg

end Parapet.Gauze

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

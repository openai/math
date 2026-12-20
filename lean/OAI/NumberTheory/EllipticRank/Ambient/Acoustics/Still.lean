module

import OAI.NumberTheory.EllipticRank.Ambient.Acoustics.Mortality
import OAI.NumberTheory.EllipticRank.Ambient.Acoustics.Wharf
import OAI.NumberTheory.RankCircuits.Analytic.Zeta.PNT
public import OAI.NumberTheory.EllipticRank.Ambient.Acoustics.Reverb
public import OAI.NumberTheory.EllipticRank.Ambient.Supply.Listing

public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square

namespace Scenery

open DeskTheory

variable {z : Scenery} {I : Type} [Fintype I] {s : I → Stamp} {x : ℝ}

theorem Reach.still [PrismAPI] [Spectrum.WAPI] [Laws z.theater.P]
    (r : z.Reach s x) (over : z.kit.surcharge ≤ z.N)
    {α : Type} {d : Desk z.theater.P α} {f : α → z.Rod}
    (tag : ∀ i, z.Hears d (s i) f)
    (soft : ∀ a, z.Soft x (f a)) :
    d.H f ≤ z.rods * z.dial.eps^101 := by
  classical
  have ep := z.dial.eps_pos
  rcases lt_or_ge x z.fold with h|h
  · rw [show f = fun _ => 0 from funext (fun _ => z.soft_zero h (soft _)), Desk.H, d.ctx.ent_const]
    exact mul_nonneg z.rods_pos.le (by positivity)
  have sp : 0 ≤ z.kit.surcharge + z.n * (x-z.fold) :=
    add_nonneg z.kit.surcharge_nonneg (mul_nonneg (by positivity) (by linarith))
  have be := (mul_le_mul_of_nonneg_right r.breadth ep.le).trans (Wharf.beat z.dial)
  have ee := (mul_le_mul_of_nonneg_right
    (Frost.ell_le_breadth_profiles _ _) ep.le).trans be
  have size : 1 ≤ (z.N : ℝ)^2 := one_le_pow₀ (le_trans (by norm_num) z.dial.N_large)
  have trim : Frost.Trim z.kit (z.n * (x-z.fold)) f := soft
  have sum := low_strict ⟨_,ep,Wharf.small z.dial⟩ Zeta.basic r.separate
    (x := d) (f := f)
    (fun p j => tag p.1 p.1.2 p.2 j)
    sp trim.width be ee size (by
      apply le_trans _ r.total
      rw [mul_sub,mul_sub]
      have wage := Wharf.room z.dial
      change z.N + 7 + (z.N:ℝ)^2 + z.n * (z.N * (z.N * (2*z.trim))) ≤ z.n * z.fold at wage
      linarith only [wage,over])
  have t := sum.trans (mul_le_mul_of_nonneg_left (Wharf.wage z.dial) (by positivity))
  rw [← Nat.card_eq_fintype_card,mul_left_comm (Nat.card z.L : ℝ),mul_assoc] at t
  have t' := le_of_mul_le_mul_left t (by dsimp; positivity)
  unfold rods
  rw [mul_assoc]
  exact (inv_mul_le_iff₀ (show 0 < z.deg by
    unfold deg; exact_mod_cast Module.finrank_pos)).mp t'

end Scenery

end OAI.NumberTheory.EllipticRank.Casting

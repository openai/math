module

public import OAI.NumberTheory.EllipticRank.Ambient.Acoustics.CastingCall
public import OAI.NumberTheory.EllipticRank.Ambient.Acoustics.Still
public import OAI.NumberTheory.RankCircuits.Frost.Shard

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square

open Gate DeskTheory

lemma subadd {F : Flow} [Flow.Laws F] {I A : Type} [Finite I]
    (c : Flow.Ctx F) (f : c.Ω → I → A) :
    c.ent f ≤ ∑ᶠ i, c.ent (fun a => f a i) := by
  let := Fintype.ofFinite I
  rw [finsum_eq_sum_of_fintype]
  exact Frost.subarray ..

namespace Scenery

variable {z : Scenery} {r : Shard}

lemma seating {F : Flow} [Flow.Laws F] {A : Type} (c : Flow.Ctx F) (f : c.Ω → z.Seat r → A)
    (x : ℝ) (h : ∀ v, c.ent (fun a => f a v) ≤ (z.aperture v).mass * (z.par * x)) :
    c.ent f / z.stage.E r ≤ x := by
  rw [div_le_iff₀' (z.stage.E_pos _), ← z.audience_par, mul_assoc,audience,finsum_mul]
  exact (subadd c f).trans (FSum.le h)

variable {I : Type} [Fintype I] {s : I → Stamp} {x : ℝ}

theorem Reach.quiet [PrismAPI] [Spectrum.WAPI] [Laws z.theater.P]
    (h : z.Reach s x) (over : z.kit.surcharge ≤ z.N)
    {α : Type} {d : Desk z.theater.P α} {f : α → z.Song r}
    (tag : ∀ i v, z.Hears d (s i) (fun a => f a v))
    (soft : ∀ a v, z.Soft x (f a v)) :
    d.H f / z.stage.E r ≤ 1/z.n := by
  refine seating d.ctx f _ (fun v => ?_)
  apply (h.still over (fun i => tag i v) (fun a => soft a v)).trans
  rw [par,mul_assoc,mul_one_div_cancel (show (z.n : ℝ) ≠ 0 from z.stage.n_pos.ne'),mul_one,
    mul_comm z.rods]
  refine mul_le_mul_of_nonneg_right ((pow_le_pow_of_le_one ?_ ?_ (by decide)).trans
    (z.seat_floor v)) z.rods_pos.le
  · exact z.dial.eps_pos.le
  · lcash [z.dial.M_large,z.dial.M_eps',z.dial.eps_pos]

end Scenery

end OAI.NumberTheory.EllipticRank.Casting

module
public import OAI.NumberTheory.BSD.RADCOM.C03.Slope.Attainment

/-!
# Preserving transforms

Length- and degree-preserving maps with this property preserve not
just optimizers but extremal optimizers. No lattice compatibility
needed.
-/

@[expose] public section
namespace OAI.NumberTheory.BSD.RADCOM.Deg
open OAI.NumberTheory.HeckeWeil.AR
open scoped DistRank

variable {L M : Type*} {D : Deg L ℝ} {E : Deg M ℝ} {f : L → M} {x : L} {t : ℝ}

/-- Preserves degree data, including all transforms. -/
structure HMap [Len L] [Len M] (D : Deg L ℝ) (E : Deg M ℝ) (f : L → M) : Prop where
  reg {x : L} : D.Reg x → E.Reg (f x)
  deg {x : L} : D.Reg x → E.deg (f x) = D.deg x
  length {x : L} : D.Reg x → len (f x) = len x
  H : E.H = D.H

namespace HMap

section
variable [Len L] [Len M] (h : D.HMap E f)
include h

theorem score (hx : D.Reg x) (t : ℝ) : E.score t (f x) = D.score t x := by
  rw [Deg.score, h.deg hx, h.length hx]
  rfl

theorem opt_iff (hx : D.Reg x) : E.Opt t (f x) ↔ D.Opt t x := by
  rw [Opt, Opt, and_iff_right (h.reg hx), and_iff_right hx, h.score hx, h.H]

theorem opt (hx : D.Opt t x) : E.Opt t (f x) :=
  (h.opt_iff hx.1).mpr hx

theorem slope : E.slope = D.slope :=
  slope_eq_of_H h.H

end

variable [ValLat L] [OrderBot L] [LenZero L] [MetricSpace L] [DistRank L] [IicComplete L]
variable [ValLat M] [OrderBot M] [LenZero M] [MetricSpace M] [DistRank M] [IicComplete M]

variable (h : D.HMap E f) (hd : D.ClosedLaw) (he : E.ClosedLaw)
include h hd he

theorem hi (t : ℝ) : E.hi t = f (D.hi t) := by
  symm
  refine eq_of_len_eq (he.le_hi (h.opt (hd.hi_opt t))) ?_
  rw [h.length (hd.hi_reg t)]
  have lim := he.H_secant_left t
  rw [h.H] at lim
  exact tendsto_nhds_unique (hd.H_secant_left t) lim

theorem lo (t : ℝ) : E.lo t = f (D.lo t) := by
  refine eq_of_len_eq (he.lo_le (h.opt (hd.lo_opt t))) ?_
  rw [h.length (hd.lo_reg t)]
  have lim := he.H_secant_right t
  rw [h.H] at lim
  exact tendsto_nhds_unique lim (hd.H_secant_right t)

end HMap
end OAI.NumberTheory.BSD.RADCOM.Deg

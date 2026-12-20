module
import Mathlib.Topology.Algebra.Group.Order
public import OAI.NumberTheory.BSD.RADCOM.C14.Folding.Affordable
public import OAI.NumberTheory.BSD.RADCOM.C14.NFlag.Geometry
public import OAI.NumberTheory.BSD.RADCOM.C05.Energy.FlagLaw
public import OAI.NumberTheory.BSD.RADCOM.C03.Slope.SlopeTail
public import OAI.NumberTheory.BSD.RADCOM.C03.Slope.CohLaw
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.LawTail

/-!
# Backward HN

`hn` packages HN as a flag on the generic dual; for a bundle with
bounded slopes its cut of score `s` is the largest affordable cut at
`-s`. Mean is minus degree per rank, via the flag-score law.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Coh.Folding

open Sheet Ob Cut OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness Filter Topology

/-- Dual affordable core at strike `t`. -/
def core (W : Coh) (A : W.C.Ob) (t : ℝ) : W.G.Back.Cut :=
  (W.η.ob A).perp ((W.D A).lo t)

/-- Bundles with bounded slopes; bounds in dual convention. -/
structure Capped (W : Coh) (A : W.C.Ob) (a b : ℝ) : Prop where
  lower : W.Affordable A (-a) (W.H A).full
  upper {X} : W.Regular A X → (-b)*len X ≤ W.cost A X

def hn (W : Coh) [W.Metric] (A : W.C.Ob) : W.G.Back.NFlag :=
  (W.H A).flag (fun t => core W A (-t))

@[simp, wt] theorem host_hn (W : Coh) [W.Metric] (A : W.C.Ob) :
    (hn W A).host = W.H A := rfl

variable {W : Coh} [W.Metric] {A : W.C.Ob} {X : W.G.Back.Cut}
  {a b t : ℝ} [BackAPI]

theorem affordable_core (ha : W.Bundle A) (t : ℝ) :
    W.Affordable A t (core W A t) := by
  have r : W.Reg A ((W.D A).lo t) := ha.good.lo_reg t
  unfold core
  refine ⟨r.regular_perp, ?_⟩
  intro Y y _
  rw [r.cost_perp, len_perp r.le, cost]
  have d := ha.good.score_le_H t y.reg
  rw [← (ha.good.lo_opt t).2, Deg.score, Deg.score, D_deg,
    y.len_orth, Coh.r] at d
  linarith only [d]

theorem le_core (x : W.Affordable A t X) : X ≤ core W A t := by
  rw [← x.perp_orth]
  apply perp_anti
  refine x.bundle.good.lo_le_of_score x.reg ?_
  intro U u h
  change W.Reg .. at u
  have d := x.diff u.regular_perp (((W.η.ob A).perp_anti h).trans_eq x.perp_orth)
  rw [u.cost_perp, cost, len_perp u.le] at d
  rw [Deg.score, Deg.score, D_deg, x.len_orth, Coh.r]
  linarith only [d]

namespace Capped
variable (c : Capped W A a b)
include c

theorem core_full (le : t ≤ a) : core W A (-t) = (W.H A).full :=
  (affordable_core c.lower.bundle _).le.antisymm (le_core (c.lower.weaken (neg_le_neg le)))

theorem core_bot (lt : b < t) : core W A (-t) = ⊥ := by
  by_contra h
  have r := affordable_core c.lower.bundle (-t)
  have p : 0 < len (core W A (-t)) := by
    simpa only [Cut.len_bot] using strictMono_len (bot_lt_iff_ne_bot.mpr h)
  exact (mul_lt_mul_of_pos_right (neg_lt_neg lt) p).not_ge
    ((c.upper r.toRegular).trans (cost_bound r))

theorem cut_hn : (hn W A).cut t = core W A (-t) := by
  let f : ℝ → NC (W.H A) :=
    fun s => ⟨core W A (-s), (affordable_core c.lower.bundle _).le⟩
  have hf : IsFil f := by
    apply isFil_bounded (X := F (NC (W.H A))) f _ _ a b
    · exact fun _ k => NC.ext (c.core_full k)
    · exact fun _ k => NC.ext (c.core_bot k)
    · exact fun _ _ k =>
        le_core ((affordable_core c.lower.bundle _).weaken (neg_le_neg k))
    · intro s
      rw [← continuousWithinAt_Iio_iff_Iic, ContinuousWithinAt]
      have h : Tendsto (fun r => (f r).val) (𝓝[<] s) (𝓝 (f s).val) :=
        (continuous_perp _).continuousAt.tendsto.comp
          ((c.lower.bundle.good.lo_right _).comp tendsto_neg_nhdsLT)
      rw [tendsto_iff_dist_tendsto_zero] at h ⊢
      simpa only [← NC.dist_eq, zero_div] using h.div_const (W.H A).rk
  apply congrFun (NFlag.cut_flag _)
  refine ⟨⟨W.H A, assemble _ f⟩, rfl, ?_⟩
  ext1 s
  flag_at (W.H A)
  rw [cut_assemble hf]

theorem inCap_hn : (hn W A).InCap a b := by
  rw [NFlag.inCap_iff (host_hn W A)]
  constructor
  · rwₒ [NFlag.le_iff_cut]
    intro t
    rw [NFlag.cut_anchor, c.cut_hn]
    split
    · exact (c.core_full ‹_›).ge
    · exact bot_le
  · rwₒ [NFlag.le_iff_cut]
    intro t
    rw [NFlag.cut_anchor]
    split
    · wt
    · rw [c.cut_hn, c.core_bot (not_le.mp ‹_›)]

open MeasureTheory
open scoped NNReal

theorem mean_hn : W.r A * (hn W A).mean = -W.d A := by
  have ha := c.lower.bundle
  let g := (hn W A).valAt (W.H A)
  let ρ : ℝ≥0 := ⟨(W.H A).rk, (W.H A).rk_nonneg⟩
  have tail (s : ℝ) :
      (ρ • flagLaw g).μ.real (Set.Ici s) =
        (W.slope A).reflect.μ.real (Set.Ici s) := by
    rw [SLaw.μ_smul, measureReal_nnreal_smul_apply, flagLaw.Ici,
      SLaw.Ici_reflect, ha.slope_mass, slope, ha.fullOn.Ioi]
    refine (NC.len_val_mul (cut g s)).symm.trans ?_
    rw [← NFlag.cut_at _ (host_hn ..), c.cut_hn, core]
    exact len_perp (show W.Reg A _ from ha.good.lo_reg _).le
  have e : ρ • flagLaw g = (W.slope A).reflect :=
    SLaw.TailLE.antisymm (fun s => (tail s).le) (fun s => (tail s).ge)
  rw [← rk_H, NFlag.mean_at _ (host_hn ..), ← flagLaw.moment]
  change (ρ : ℝ) * (flagLaw g).moment = _
  rw [← SLaw.moment_smul, e, SLaw.moment_reflect, ha.slope_moment]
end Capped

end OAI.NumberTheory.BSD.RADCOM.Coh.Folding

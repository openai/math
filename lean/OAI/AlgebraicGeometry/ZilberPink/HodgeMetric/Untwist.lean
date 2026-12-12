module

public import OAI.AlgebraicGeometry.ZilberPink.HodgeMetric.TwoSlices
public import OAI.AlgebraicGeometry.ZilberPink.HodgeMetric.LogExtension
public import OAI.AlgebraicGeometry.ZilberPink.HodgeMetric.DiskDescent
public import OAI.AlgebraicGeometry.ZilberPink.HodgeMetric.Turn

/-!
# The untwisted matrix
-/

public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.HodgeMetric

open Transport OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Matrix
open scoped Matrix.Norms.Elementwise

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
variable {ι : Type} [Fintype ι]
variable {B : BoundaryPair E ι}
variable {n : Type} [DecidableEq n] [Fintype n]

open Filter _root_.Topology NormedSpace Groups
open scoped Real

local notation "θ" => (2 * π * Complex.I : ℂ)

structure UntwistedFrame (b : NearbyMark B) (V : PeriodVariation B n) where
  N : Matrix n n ℚ
  nc : Matrix n n ℂ
  map : N.map (algebraMap ℚ ℂ) = nc
  nil : IsNilpotent N
  expN : exp nc = (turn b V.toArithmeticSystem).val.map (algebraMap ℚ ℂ)
  F : B.D.Mark → ℂ → GL n ℂ
  res (y) : θ • ((F y 0).val * V.res (B.D.loc y)) = nc * (F y 0).val
  hol (y w) (h : ‖w‖ < 2*b.rad y) : AnalyticAt ℂ (fun w => (F y w).val) w
  raw (y τ) (h : ‖Puiseux.q τ‖ ≤ 2*b.rad y) :
    (V.P (b.seat y τ)).val = wave nc τ * (F y (Puiseux.q τ)).val

variable (b : NearbyMark B) {V : PeriodVariation B n} (hv : V.Good)

include hv

lemma PeriodVariation.Good.turn_one (y τ) (h : ‖Puiseux.q τ‖ ≤ 2*b.rad y) :
    (V.P (b.seat y (τ+1))).val = (turn b V.toArithmeticSystem).val.map (algebraMap ℚ ℂ) *
      (V.P (b.seat y τ)).val := by
  have e := hv.P_eq _ _ (b.turn_loc _ _ h 1)
  rw [b.turn_shift _ _ _ _ h,zpow_one,Int.cast_one] at e
  rw [e]
  rfl

lemma PeriodVariation.Good.analytic_q {y τ} (h : ‖Puiseux.q τ‖ < 2*b.rad y) :
    AnalyticAt ℂ (fun z => (V.P (b.seat y z)).val) τ :=
  Complex.analyticAt_iff_eventually_differentiableAt.mpr
    ((b.room_ev continuousAt_const continuousAt_id h).mono fun _ h =>
      (hv.deriv_q b h).differentiableAt)

lemma PeriodVariation.Good.spiral : Nonempty (UntwistedFrame b V) := by
  let T := turn b V.toArithmeticSystem
  let N := nilLog T
  let nc := N.map (algebraMap ℚ ℂ)
  have each (y : B.D.Mark) :
      ∃ F : ℂ → GL n ℂ, IsNilpotent N ∧ exp nc = T.val.map (algebraMap ℚ ℂ) ∧
        θ • ((F 0).val * V.res (B.D.loc y)) = nc * (F 0).val ∧
        (∀ τ, ‖Puiseux.q τ‖ ≤ 2*b.rad y →
          (V.P (b.seat y τ)).val = wave nc τ * (F (Puiseux.q τ)).val) ∧
        (∀ w, ‖w‖ < 2*b.rad y → AnalyticAt ℂ (fun z => (F z).val) w) := by
    have p : ‖(0:ℂ)‖ < 2*b.rad y := by have := b.pos y; rw [norm_zero]; positivity
    have ev : ∀ᶠ τ in comap Puiseux.q (𝓝 0), ‖Puiseux.q τ‖ < 2*b.rad y :=
      tendsto_comap.eventually ((continuous_norm.tendsto 0).eventually (gt_mem_nhds p))
    obtain ⟨hn,he,G,hg,ug,res,raw⟩ :=
      logForm (P := fun z => (V.P (b.seat y z)).val) (analytic_view b (V.ω none) y p.le)
        (by rw [view_zero]; exact hv.nil _) (ev.mono fun _ h => ⟨Units.isUnit _,hv.deriv_q b h⟩)
        T (ev.mono fun _ h => hv.turn_one b _ _ h.le)
    obtain ⟨F,e,f,h⟩ := descend nc (fun _ => hv.analytic_q b) (fun τ ht => by
      change exp nc = _ at he
      rw [he]; exact hv.turn_one b y τ ht) hg ug raw
    rw [view_zero] at res
    exact ⟨F,hn,he,by rw [e]; exact res,f,h⟩
  choose F n e r u h using each
  exact ⟨⟨N,nc,rfl,n B.D.zero,e B.D.zero,F,r,h,u⟩⟩

end OAI.AlgebraicGeometry.ZilberPink.HodgeMetric

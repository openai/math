module

public import OAI.AlgebraicGeometry.ZilberPink.HodgeMetric.FaceDeformation
public import OAI.AlgebraicGeometry.ZilberPink.HodgeMetric.FlagMotion
public import OAI.AlgebraicGeometry.ZilberPink.HodgeMetric.PolarEstimate

/-!
# The local part of excellence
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

namespace UniformPeriod

open FlagGeneration.GrowthBounds _root_.Topology Filter
open Groups (FI)

variable [Tangent.Current]
variable {n : ℕ → FI} {b : NearbyMark B} {V : ∀ m, PeriodVariation B (n m)}
variable {c : ∀ m, BoundaryVariation b (V m)} {G : VariationBase B}
variable (h : UniformPeriod G c)
include h

lemma P_disk {a s} {S : Set B.D.Mark} (W : Window S) : BoundExists fun t =>
    ∀ (m) {d y} (_ : y ∈ S),
      WithinBound ⟨m,d⟩ (bulk B y) a →
      WithinBound ⟨m,d⟩ ((V m).J.map (faceVal B y))⁻¹ s →
      WithinBound ⟨m,d⟩ ((c m).P y) t := by
  start_ticket; intro m d y hy l j
  have p := (h.disk W).pay y hy l 0 (by rw [norm_zero]; exact (b.pos _).le)
  rw [(c m).zero] at p
  apply WithinBound.unit p
  change WithinBound _ ((c m).P y)⁻¹.val _
  rw [reverse (c m) (h.good m) G.cp y]
  have hc := (h.rank m).zthaw d
  exact .matMul hc (.matMul hc j (.mat (fun i k => p.entry k i)))
    ((h.altar_price.pay m).zthaw d)

theorem on_arc {S : Set B.D.Mark} (W : Window S) (q : GrowthTerm) : Generous fun m K =>
    ∀ (g e) (_ : (V m).Adapts g e) (_ : HeightBound.withinBound .two (q.eval m) g)
      (y : B.D.Mark) (_ : y ∈ S) (a : ι → ℂ) (u : ℝ) (_ : 1 ≤ u),
    bulk B y ≤ Real.exp u → ‖a‖ ≤ Real.exp u →
    IsUnit (g.map (faceVal B y)) →
    ‖(g.map (faceVal B y))⁻¹‖ ≤ Real.exp u →
    ‖((V m).J.map (faceVal B y))⁻¹‖ ≤ Real.exp u →
    Neighborhood K u (c m) y a g := by
  start_wallet 8
  intro m K w g e hg pg y hy a u hu by' ha gy ig ij s hs z
  let d : Depth := ⟨u,hu⟩
  obtain ⟨r,k,lr⟩ := (cabin B).pay m d y a by' ha
  have third := (WithinBound.fixed (x := (3:ℝ))).mul (Depth.raise lr (K*d.u))
  rw [← div_eq_mul_inv, ← inv_div] at third
  have r₃ := hs.trans ((rim_clear.use w) (le_refl _) (by linarith [k.pos] : 0 < r / 3) third)
  have sr : ‖s‖ < r := r₃.trans (by linarith [k.pos])
  have lg := (show WithinBound ⟨m,.two⟩ g q from pg).zthaw d.scale
  have hc := (h.rank m).zthaw d.scale
  have sc := WithinBound.scale (r := d.jar m)
  have iy := sc.zbound ig
  have jy := sc.zbound ij
  have Gz := ((stay B).use w) k hc lr lg gy iy hs.le
  have Jz := ((stay B).use w) k hc lr ((h.J m).zthaw d.scale)
    ((c m).J_unit (h.good m) y) jy hs.le
  have gi := (hc.castNat.mul (iy.znorm.mul WithinBound.fixed)).zbound Gz.2
  have ji := (hc.castNat.mul (jy.znorm.mul WithinBound.fixed)).zbound Jz.2
  have bz := k.light sr m
  have gc := (face_price B).pay bz lg
  have zs : z ∈ legs B S := ⟨y,hy,a,s,k.clear sr,rfl⟩
  have p := (h.P_disk W.walk).pay m zs bz ji
  refine ⟨center_leg B _ _ _ (k.clear sr), (k.leg_slice sr).cont, Depth.pay w bz, Gz.1,
    Depth.pay w (gc.znorm.zmax gi.znorm), Depth.pay w p.zboth, ?_⟩
  intro t τ ht depth re x
  have v := (h.slur.use w) k r₃ ht depth re
  exact ⟨v.2.1, ((h.tilt W.walk).use w) zs hg lg bz Gz.1 gi p ht depth re v.1, v.2.2⟩

end UniformPeriod
end OAI.AlgebraicGeometry.ZilberPink.HodgeMetric

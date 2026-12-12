module

public import OAI.AlgebraicGeometry.ZilberPink.HodgeMetric.MarkingPaths
public import OAI.AlgebraicGeometry.ZilberPink.HodgeMetric.CuspBound

/-!
# Launch to/from the smooth sample
-/

public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.HodgeMetric

open Transport OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open scoped Matrix.Norms.Elementwise

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
variable {ι : Type} [Fintype ι]
variable {B : BoundaryPair E ι}
variable {n : Type} [DecidableEq n] [Fintype n]

namespace NearbyMark

open Tangent
open scoped unitInterval

variable (b : NearbyMark B) [Current] {y z : B.D.Mark}

private lemma crossing (V : ArithmeticSystem 2 B.U n)
    (p : Path y z) (l : I → (ι → ℂ)) (hl : ∀ i, center B (p i) = l i)
    (τ : ℂ) (h : ∀ i, ‖Puiseux.q τ‖ ≤ 2*b.rad (p i)) :
    ∃ (a : NearbyPath B y) (c : B.Clear l τ),
      a.x = b.seat z τ ∧ a.ray = B.ray _ _ c ∧ fly V (b.nest y) a = 1 := by
  obtain rfl : l = _ := (funext hl).symm
  have hy : ‖Puiseux.q τ‖ ≤ 2*b.rad y := by simpa using h 0
  let turnP (u i : I) := center B (p (u*i))
  have c (u : I) : B.Clear (turnP u) τ :=
    fun i => b.clear _ _ (h (u*i)) i
  have r (u : I) :
      B.edge.Runs (B.ray _ _ (c u)) (B.D.loc y).toRingHom
        (B.U.loc (b.seat (p u) τ)).toRingHom :=
    B.runs_ray _ _ (c u)
      ((continuous_center B).comp (p.continuous.comp (continuous_const.mul continuous_id)))
      _ _ (by simp [turnP,center])
      (by simpa [turnP] using b.coord _ _ (h u))

  refine ⟨⟨_,_,r 1⟩,fun i => b.clear _ _ (h i) i,
    congrArg (b.seat · τ) p.target,?_,?_⟩
  · have e : turnP 1 = fun i => center B (p i) := by funext; simp [turnP]
    dsimp only
    congr 1
  rw [fly_split V _ (b.bird y τ hy), b.fly_bird, mul_one]
  refine fly_sail V _ _
    ⟨⟨fun u => b.seat (p u) τ,
      b.cont.comp_continuous (p.continuous.prodMk continuous_const) h⟩,
      congrArg (b.seat · τ) p.source, rfl⟩
    (fun u => B.ray _ _ (c u)) ?_ rfl r
    (B.family_ray _ _ c
      ((continuous_center B).comp (p.continuous.comp (continuous_fst.mul continuous_snd)))
      continuous_const)
  dsimp only [bird,ray]
  congr 1
  funext; simp [turnP]

theorem launch {V : PeriodVariation B n} (c : BoundaryVariation b V)
    (p : Path y z) (a : ι → ℂ) (s : ℂ) (τ : ℂ)
    (hl : ∀ i, center B (p i) = center B y + ((i : ℝ) * s : ℂ) • a)
    (h : ∀ i, ‖Puiseux.q τ‖ ≤ 2*b.rad (p i)) :
    Launch c y a s τ (b.seat z τ) := by
  have hz : ‖Puiseux.q τ‖ ≤ 2*b.rad z := by simpa using h 1
  intro s₀ a₀ φ he ha k
  have hb : φ ∘ (b.arc s₀ a₀).b = center B y := by
    funext i; exact DFunLike.congr_fun he (B.face.X i)
  have hl' (i) : center B (p i) = (b.arc s₀ a₀).line φ s i := by
    rw [Arc.line, hb, hl, ← ha]; rfl
  obtain ⟨t,ct,ht,rt,ft⟩ := crossing b V.toArithmeticSystem p _ hl' (τ+k)
    (fun i => b.add_turn _ _ (h i) k)
  let f : (b.arc s₀ a₀).RayLift φ s (τ+k) :=
    ⟨B.D.loc y, he, ct, b.seat z τ, by
      rw [← hl', p.target, Puiseux.q_add, Tangent.q_int,mul_one,b.coord _ _ hz]⟩
  let d : NearbyPath B y := ⟨_,_,f.runs⟩
  refine ⟨f,Smooth.ext rfl rfl ?_⟩
  change _ * fare V.toArithmeticSystem (b.nest s₀) (b.nest y) (via φ he) =
    fare V.toArithmeticSystem (b.nest s₀) d (via φ he)
  erw [fare_split _ (b.nest s₀) (b.nest y) d, fly_split _ _ t, ft, mul_one,
    b.fly_return _ _ _ _ hz k ht rfl rt, zpow_neg, map_inv, map_zpow]

end NearbyMark

end OAI.AlgebraicGeometry.ZilberPink.HodgeMetric

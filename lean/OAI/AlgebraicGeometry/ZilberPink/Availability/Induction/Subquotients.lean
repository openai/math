module

public import OAI.AlgebraicGeometry.ZilberPink.Availability.Induction.CommonStep
import OAI.AlgebraicGeometry.ZilberPink.Availability.GradedSplitting

/-! Transport along subobjects and quotients, using active flag splittings. -/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.ZilberPink.Availability

open OAI.NumberTheory.Transcendence Groups Matrix
open PeriodBounds MarkedSystems FormalFlags FlagInterpolation
open Nonstandard Grid Transport
open Function

variable [M : World] [Arith M] [BandRules M] [AutWorld M]
variable {i j : Type} [Fintype i] [DecidableEq i] [Fintype j] [DecidableEq j]

namespace InductionData

variable {S : Scale} {v : ℕ} {N : ℕ → ℕ} {T : Type*} (m : InductionData S v N T)
variable {X : ComparisonFamily S.diagram i} {Y : ComparisonFamily S.diagram j}
variable {D : S.Pick → GL i (★ℝ)} {E : S.Pick → GL j (★ℝ)}
variable {A : T → ModuleFlag (★ℂ) i} {B : T → ModuleFlag (★ℂ) j}

variable {f : Matrix j i S.K}

abbrev topCost (t) := Poly (S.puff (m.β t))

abbrev realCast (g : Matrix j i ℚ) := g.map (Rat.castHom (★ℝ))
abbrev complexCast (g : Matrix j i ℚ) := g.map (Rat.castHom (★ℂ))

omit [BandRules M] [AutWorld M] [DecidableEq i] [DecidableEq j] [Fintype i] [Fintype j] in
lemma cx (g : Matrix j i ℚ) : (realCast g).map cxMap = complexCast g :=
  Matrix.ext fun i j => map_ratCast cxMap (g i j)

lemma pipe_square (hf : X.GoodMap Y f) (t) :
    complexCast (X.rat Y f (m.pick t)) * (m.pipe X t).val =
      (m.pipe Y t).val * complexCast (X.rat Y f (m.pick t)) := by
  unfold pipe
  obtain ⟨_,h⟩ := hf.realizes
  cases m.smoke t
  · simp
  · exact h.spin ..

lemma into (a : S.Solid X D) (b : S.Solid Y E)
    (w : ∃ n, ∀ t, Fits n (A t))
    (hf : X.GoodMap Y f) (hi : Injective f.mulVec)
    (dg : ∀ p, Inherit S.dust (D p) (E p) (realCast (X.rat Y f p)))
    (s : ∀ t, SplitMono (m.topCost t) (A t) (B t) (f.map (S.twist (m.pick t))))
    (y : m.Heard Y E B) :
    m.Heard X D A := by
  let := frameIx j
  intro _
  refine MeasurementSystem.Heard.into (f := fun t => X.rat Y f (m.pick t))
    (r := X.rat Y f m.origin) y (m.steady a w) (fun t => hf.across ..) ?_
  intro t
  let p := m.pick t
  obtain ⟨_,e⟩ := hf.realizes
  have g := m.good.puff_gap (m.window t)
  have g' := m.good.dust_gap.trans g
  have : Giant (S.puff (m.β t)) := ⟨g.upper⟩
  have := m.good.giant

  refine ⟨max_rat _,?_,?_,dg p⟩
  · rw [cx]
    exact ((s t).act ((a.sound.P p).relax g.poly) ((b.sound.P p).relax g.poly) (e.P p)).act
      ((m.pipe_both a t).relax g'.poly) ((m.pipe_both b t).relax g'.poly) (m.pipe_square hf t)
  · rw [cx]
    obtain ⟨_,i⟩ := a.sound.casts
    obtain ⟨_,j⟩ := b.sound.casts
    obtain ⟨r,h⟩ := minj_iff_leftInverse.mp ((hf.minj p).mpr hi)
    exact ((i p).splitMono (j p) (a.sound.H p) (b.sound.H p) (e.H p) (by
      rw [← Matrix.map_mul,h]
      exact Matrix.map_one _ (map_zero _) (map_one _)) (max_rat r)).act
        (m.pipe_both a t) (m.pipe_both b t) (m.pipe_square hf t)

lemma onto (a : S.Solid X D) (b : S.Solid Y E)
    (w : ∃ n, ∀ t, Fits n (B t))
    (hf : X.GoodMap Y f) (hs : Surjective f.mulVec)
    (dg : ∀ p, Descend S.dust (D p) (E p) (realCast (X.rat Y f p)))
    (s : ∀ t, SplitEpi (m.topCost t) (A t) (B t) (f.map (S.twist (m.pick t))))
    (x : m.Heard X D A) :
    m.Heard Y E B := by
  let := frameIx i
  intro _
  refine MeasurementSystem.Heard.onto (f := fun t => X.rat Y f (m.pick t))
    (r := X.rat Y f m.origin) x (m.steady b w) (fun t => hf.across ..) ?_
  intro t
  let p := m.pick t
  obtain ⟨_,e⟩ := hf.realizes
  have g := m.good.puff_gap (m.window t)
  have g' := m.good.dust_gap.trans g
  have : Giant (S.puff (m.β t)) := ⟨g.upper⟩
  have := m.good.giant

  refine ⟨max_rat _,?_,?_,dg p⟩
  · rw [cx]
    exact ((s t).act ((a.sound.P p).relax g.poly) ((b.sound.P p).relax g.poly) (e.P p)).act
      ((m.pipe_both a t).relax g'.poly) ((m.pipe_both b t).relax g'.poly) (m.pipe_square hf t)
  · rw [cx]
    obtain ⟨_,i⟩ := a.sound.casts
    obtain ⟨_,j⟩ := b.sound.casts
    obtain ⟨r,h⟩ := mulVec_surjective_iff_exists_right_inverse.mp ((hf.msurj p).mpr hs)
    exact ((i p).splitEpi (j p) (a.sound.H p) (b.sound.H p) (e.H p) (by
      rw [← Matrix.map_mul,h]
      exact Matrix.map_one _ (map_zero _) (map_one _)) (max_rat r)).act
        (m.pipe_both a t) (m.pipe_both b t) (m.pipe_square hf t)

end InductionData
end OAI.AlgebraicGeometry.ZilberPink.Availability

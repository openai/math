module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Windrose.Air.Crossbar
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Motion

/-!
# Reel the unary move
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Windrose.Air

open LatticeModifications Pair Illum Emission Supply DG Aero _root_.CategoryTheory PIT

variable [Serre.Available.{0}] [Db.Law]
    {F : Type} [Field F] [NumberField F]
    {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]

variable {A : Air g K} {e : A.Spool} {M : Type} {w : Coord g}
    {Y X : Galaxy g K} {q p : Pole g K}
    {b : Spark g} {a : Pilot q p} {s : Droit}

set_option backward.isDefEq.lazyProjDelta false


namespace Lift

variable [CoreLaw] [Illum.MotionLaw]
    {r r' : Rig A.gov} {G H : Face}

lemma reels (h : A.Lift r r' G H) (l : A.f.W.Inert)
    (X₁ : Port A r.m G) (X₂ : Port A r'.m H) (pin : Col) (c : ℚ) :
    ∃ f : Reel (aperture G pin c) X₁ X₂ (A.jump G r.m H r'.m),
      ∀ ⦃i j δ⦄, f.flow i j δ →
        h.crossing.Traverse False i.w X₁.star X₂.star i j δ := by
  obtain ⟨p,u⟩ := Illum.MotionLaw.entry h.crossing
  obtain ⟨s,t⟩ := h.opens l X₁ X₂ pin c
  refine ⟨{ source := s
            target := t
            flick := p
            flow := fun i j δ =>
              h.crossing.Traverse False i.w X₁.star X₂.star i j δ ∧
              p.Glow X₁.star.lens X₂.star.lens i j δ ∧
              aperture G pin c i.w ∧ i.w = j.w
            glow := fun _ _ _ g => g.2.1
            guarded := fun _ _ _ g => g.2.2
            moves := ?_ }, fun _ _ _ g => g.1⟩
  intro i j a eq
  obtain ⟨δ,tr,gl⟩ := u X₁.star X₂.star i j i.w rfl eq.symm
  exact ⟨δ,tr,gl,a,eq⟩

end Lift
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Windrose.Air

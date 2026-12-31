module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Taut
import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Passport
import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Clutch
import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Pull

/-!
# Hauling a cable across a bridge
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Stitch


open DG _root_.CategoryTheory LatticeModifications Sweep UpperHalfPlane

variable {d : ℕ} {X C Y : Dial}

/-- Move the cache end of a cable to source position. -/
def cross (p : X.C ⟶ C.C) (q : C.C ⟶ X.C)
    (c : Cable d C Y) : Cable d X Y where
  T := (p.h ⋙ c.T) ⋙ q.h
  U := (p.h ⋙ c.U) ⋙ q.h
  α := Functor.whiskerRight (Functor.whiskerLeft p.h c.α) q.h
  A v := c.A (p.obj v)
  B v := c.B (p.obj v)
  β v := c.β (p.obj v)
  t := c.t
  y := c.y
  r := c.r
  a := c.a

lemma taut_cross [Probe.PricingAPI]
    {p : X.C ⟶ C.C} {q : C.C ⟶ X.C}
    {home : ℚ → Set X.C.Obj} {base : ℚ → Set C.C.Obj}
    {c : Cable d C Y} {σ : Sonar d Y} {r : Rigging} {ξ : ℝ}
    (send : X.Shows C p 1) (back : C.Shows X q 1)
    (park : ∀ s, ∀ v ∈ home s, ∃ w ∈ base s, Nonempty (p.obj v ≅ w))
    (t : c.Taut σ r base ξ) :
    (cross p q c).Taut σ r home ξ := by
  have hit (v z f) :
      miss (X.price z) f ((cross p q c).α.app v) = miss (C.price z) f (c.α.app (p.obj v)) :=
    (miss_shows (back z) _ _).trans (one_mul _)
  refine ⟨⟨t.pos, t.ty, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · exact t.motion.of_track (fun v => ⟨_, Track.of_shows send v, Track.refl⟩)
  · intro u hu v
    exact (Drift.show_iff (send I) (DMap.Shows.refl _) (mul_comm c.r 1)).mp
      ((t.static u hu (p.obj v)).iso (.refl _) (DMap.objId _ _).symm)
  · intro u hu v f h
    exact t.source u hu (p.obj v) f (((Track.of_shows send v).ge I f).mp h)
  · intro v z f
    exact (t.alpha (p.obj v) z f).trans (hit v z f).symm
  · exact t.steady.of_track (fun v =>
      ⟨_, Track.of_shows send v, (Track.of_shows back _).symm⟩)
  · exact t.promise.cross send park hit

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Stitch

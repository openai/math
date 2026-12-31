module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.L
public import OAI.NumberTheory.Langlands.BF.BFComplete

/-!
# Completeness of bounded arrows at a place
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place

open Filter

variable {R : Arith} {v : Place R} [v.Central] {X Y : v.L} {f g : Mor X Y} {t : ℝ}

theorem HasBound.sub (hf : v.HasBound f t) (hg : v.HasBound g t) :
    v.HasBound (f-g) t := BF.Bound.sub hf hg

theorem eq_zero_of_hasBound (h : ∀ t, v.HasBound f t) : f = 0 :=
  BF.eq_zero_of_bound h

theorem hasBound_complete {ι : Type*} (l : Filter ι) [l.NeBot]
    (s : ι → Mor X Y) (h : ∀ t, ∃ f, ∀ᶠ i in l, v.HasBound (s i - f) t) :
    ∃ f, ∀ t, ∀ᶠ i in l, v.HasBound (s i - f) t :=
  BF.complete (A := v.formalF (v.ofL X)) (B := v.formalF (v.ofL Y))
    l (fun i => v.bounded.map (s i)) h

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place

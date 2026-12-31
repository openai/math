module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.PreviewDress
public import OAI.NumberTheory.Langlands.LMS.Basic

/-!
# Approximate rehearsal witnesses
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

variable {rawFog : UFrame ℕ} [RawFree rawFog]

open Arith _root_.Filter Measurements Selection Lab Lantern
open scoped SG _root_.Topology

variable {U : UFrame ℕ} {K : LabelKit}
variable {p : Nat.Primes}

variable {s r : ChainShelf} {x x' y y' : Gleam p s} {z : Gleam p r} {f : Filter (Lantern p)}

def Shadow (f : Filter (Lantern p)) (x x' : Gleam p s) :=
  Tendsto (fun j => dist (x j) (x' j)) f (𝓝 0)

namespace Shadow

lemma refl (x : Gleam p s) : Shadow f x x := by
  unfold Shadow; simp; exact tendsto_const_nhds
lemma symm (h : Shadow f x y) : Shadow f y x := h.congr (fun _ => dist_comm ..)

lemma trans (h : Shadow f x y) (k : Shadow f y y') : Shadow f x y' :=
  squeeze_zero (fun _ => dist_nonneg) (fun _ => dist_triangle _ _ _) (zero_add (0:ℝ) ▸ h.add k)

lemma couple {z' : Gleam p r} (h : Shadow f x x') (k : Shadow f z z') :
    Shadow f (Gleam.pair x z) (Gleam.pair x' z') :=
  squeeze_zero (fun _ => dist_nonneg) (fun j => by
    rw [Gleam.pair,Gleam.pair,Lantern.couple,Lantern.couple,LMS.dist_act]
    exact j.S.dist_mul_le ..) (zero_add (0:ℝ) ▸ h.add k)

lemma square (h : Shadow f x x') (k : Shadow f y y') {a}
    (t : Tendsto (fun j => dist (x j) (y j)^2) f (𝓝 a)) :
    Tendsto (fun j => dist (x' j) (y' j)^2) f (𝓝 a) := by
  rcases f.eq_or_neBot with rfl|ne
  · simp
  have b : 0 ≤ a := ge_of_tendsto' t (fun _ => sq_nonneg _)
  rw [← Real.sq_sqrt b]
  apply Tendsto.pow

  have u : Tendsto (fun j => dist (x j) (y j)) f (𝓝 (Real.sqrt a)) := by
    simpa [Real.sqrt_sq (dist_nonneg)] using t.sqrt
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le
    (by simpa using u.sub (h.add k) :
      Tendsto (fun j => dist (x j) (y j) - (dist (x j) (x' j) + dist (y j) (y' j)))
        f (𝓝 (Real.sqrt a)))
    (by simpa using u.add (h.add k) :
      Tendsto (fun j => dist (x j) (y j) + (dist (x j) (x' j) + dist (y j) (y' j)))
        f (𝓝 (Real.sqrt a)))
    (fun j => ?_) (fun j => ?_)
  · linarith [dist_triangle4 (x j) (x' j) (y' j) (y j), dist_comm (y j) (y' j)]
  · linarith [dist_triangle4 (x' j) (x j) (y j) (y' j), dist_comm (x j) (x' j)]

variable {T : PlaceTower} {l : Look T U p}

lemma link (h : Shadow l.f x' x) {g : GA (s : Stock U) (r : Stock U)} (k : l.links g x z) :
    ∃ z', l.links g x' z' ∧ Shadow l.f z' z := by
  let ok (j : Lantern p) := ∃ u, Stack.Shows j.n g u ∧ j.wire u (x j) = z j
  classical
  let z' (j : Lantern p) := if a : ok j then j.wire a.choose (x' j) else 0
  change ∀ᶠ j in l.f, ok j at k
  refine ⟨z',k.mono (fun j a => ⟨a.choose,a.choose_spec.1,by simp [z',a]⟩), h.congr' ?_⟩
  filter_upwards [k] with j a
  rw [← a.choose_spec.2,show z' j = _ from dite_eq_left a,wire,wire,LMS.dist_act]

end Shadow
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

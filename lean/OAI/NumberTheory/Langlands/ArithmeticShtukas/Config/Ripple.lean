module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Config.LandDefs
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.QuakeRecut
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Config.Resolve

/-!
The quake and colors for rotation and wall steps at bank terrain.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications FieldSetup Supply Filter Topology

variable {F : Type} [Field F] [NumberField F]
variable {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
variable {p : Nat.Primes} {I J : Type} {U : UFrame I} {V : UFrame J}

namespace Config

open Scope

variable (g) (l : g.setup.Scope p) {f r : Fold g.d.Leg}

/-- Quake at every slot for a bank visit. -/
abbrev ripple (f r : Fold g.d.Leg) : l.Quake :=
  ⟨g.shape l f r, g.tags p f.turn⟩

theorem ripple_rotate {i m} (hf : f.order = m ++ [i]) (hr : r.order = i :: m)
    (hi : r.turn i = f.turn i + 1)
    (hj : ∀ j, j ≠ i → r.turn j = f.turn j) :
    Quake.Rotate i (g.ripple l f f) false (g.ripple l r r) false :=
  g.rotateAt l (fun _ => false) hf hr hi hj

theorem ripple_same (h : f.Wall r) (s : Bool) :
    Quake.Same (g.ripple l f r) s
      (g.ripple l (cond s r f) (cond s r f)) false := by
  cases s
  · exact ⟨rfl,rfl,rfl⟩
  refine ⟨rfl, ?_, ?_⟩
  · funext i
    change ((g.d.letter i).map (l.perm ^ f.turn i : Equiv.Perm _)).toStep _ = _
    rw [h.1]
    rfl
  · exact congrArg (g.tags p) h.1

variable (p)

theorem fold_rotate {i}
    (hi : r.turn i = f.turn i + 1) (hj : ∀ j, j ≠ i → r.turn j = f.turn j)
    (δ : g.d.Leg → ℝ) (di : δ i = -Real.log p) (dj : ∀ j, j ≠ i → δ j = 0)
    (t : g.clock.Color) :
    g.clock.fold p r t = g.clock.shift δ (g.clock.fold p f t) := by
  funext j
  obtain ⟨j|j,k⟩ := j
  · change _ + -((r.turn j : ℝ) * Real.log p) =
      _ + -((f.turn j : ℝ) * Real.log p) + δ j
    by_cases e : j = i
    · subst j
      rw [hi, di, Int.cast_add, Int.cast_one]
      ring
    · rw [hj j e, dj j e, add_zero]
  · exact Fin.elim0 j

theorem fold_wall (h : f.Wall r) (s : Bool) :
    g.clock.fold p f = g.clock.fold p (cond s r f) := by
  cases s
  · rfl
  change g.clock.shift (-f.lag p) = g.clock.shift (-r.lag p)
  unfold Fold.lag
  rw [h.1]

theorem bankSide_self (f : Fold g.d.Leg) (t) :
    g.bankSide p f f t = false := by simp [bankSide]

theorem bankSide_wall (h : f.Wall r) (s : Bool) {t}
    (k : g.clock.Chamber p (cond s r f) t) :
    g.bankSide p f r t = s := by
  cases s
  · have : g.clock.Chamber p f t := k
    simp [bankSide, this]
  have ne : ¬ g.clock.Chamber p f t := by
    intro hf
    have a := hf.strict.pairwise
    have b := k.strict.pairwise
    rw [← g.fold_wall p h true, Bool.cond_true] at b
    obtain ⟨_, l,i,j,u, hl,hr,_⟩ := h
    rw [hl] at a
    rw [hr] at b
    have ab := (List.pairwise_cons.mp (List.pairwise_append.mp a).2.1).1 j (by simp)
    have ba := (List.pairwise_cons.mp (List.pairwise_append.mp b).2.1).1 i (by simp)
    exact lt_asymm (ab (g.clock.first _).2 (g.clock.first _).2)
      (ba (g.clock.first _).2 (g.clock.first _).2)
  have fr : f ≠ r := by rintro rfl; exact ne k
  simp [bankSide, ne, fr]

end Config
end OAI.NumberTheory.Langlands.ArithmeticShtukas

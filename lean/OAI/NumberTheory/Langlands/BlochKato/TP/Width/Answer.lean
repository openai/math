module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Width.Tripod
public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Desk.Width
public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Desk.Geo

/-!
# Answers seen by dyadic readings

We push solutions up to a larger desk in the auxiliary system of
`Desk.Lines`, using the width property (`Desk.Adjusts`). We test
solutions via their readings (`peek`) on dyadic pages. For complementary
steps we can go backwards too: suppose two given arrays of readings,
zero off the active axes, on adding after pushforward represent a
solution at the larger desk. Then each array itself represents a solution.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Width
open Gait Studio
open Scale CX REC

variable {epochIndex : Unit} [epoch : Epoch epochIndex]
variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K]
  {I : Batch} {R : Type} [Ring R] {J : Type} [Fintype J]
  {F : Fabric R (HD I K)}

/-- The marks read a raw solution. -/
def Answer (d : Desk K) (M : Roll F J) (A : Finset ℕ)
    (u : ∀ x k, d.Mark F J x k) : Prop :=
  ∃ q, (d.Lines M A 0.06 q ∧ ∀ x ∉ A, q x = 0) ∧
    ∀ x k, swift k → d.peek x k (q x) = u x k

variable {D : Cadre K} {S : Finset (Place ℚ)} {A : Finset ℕ} {z : ℕ}
  {M : Roll F J} (adj : ∀ d : Desk K, d.Plays D S → d.Adjusts M)
  {d d' e : Desk K}
  {u : ∀ x k, d.Mark F J x k} {u' : ∀ x k, d'.Mark F J x k}
  {v : ∀ x k, e.Mark F J x k}

include adj

theorem Answer.push (s : Step D S A z d e) (hu : Answer d M A u)
    (on : ∀ x (hx : x ∈ A) k, swift k →
      v x k = voiceUp ((s.shared hx).bill I k) (u x k))
    (off : ∀ x ∉ A, ∀ k, swift k → v x k = 0) : Answer e M A v := by
  obtain ⟨o, ho, a, c, le, rfl, rfl⟩ := s.form
  obtain ⟨q, ⟨hq, -⟩, reads⟩ := hu
  obtain ⟨r, hr, sup, step⟩ := (adj o ho).raise s.idle (by norm_num) le hq
  refine ⟨r, ⟨hr, sup⟩, fun x k hk => ?_⟩
  by_cases hx : x ∈ A
  · rw [step x hx (s.ne hx) k hk, reads x k hk, on x hx k hk]
  · rw [sup x hx, map_zero, off x hx k hk]

theorem Answer.split (s : Tripod D S A z d d' e) (hv : Answer e M A v)
    (on : ∀ x (hx : x ∈ A) k, swift k →
      v x k = voiceUp ((s.left.shared hx).bill I k) (u x k) +
        voiceUp ((s.right.shared hx).bill I k) (u' x k))
    (off : ∀ x ∉ A, ∀ k, swift k → u x k = 0) : Answer d M A u := by
  obtain ⟨o, ho, a, b, c, cut, rfl, rfl, rfl⟩ := s.form
  obtain ⟨r, ⟨hr, -⟩, reads⟩ := hv
  obtain ⟨q, _, hq, _, sup, step⟩ := (adj o ho).cut s.left.idle (by norm_num) cut hr
  refine ⟨q, ⟨hq, fun x hx => (sup x hx).1⟩, fun x k hk => ?_⟩
  by_cases hx : x ∈ A
  · exact (step x hx (s.left.ne hx) k hk _ _ ((reads x k hk).trans (on x hx k hk))).1
  · rw [(sup x hx).1, map_zero, off x hx k hk]

end OAI.NumberTheory.Langlands.BlochKato.TP.Width

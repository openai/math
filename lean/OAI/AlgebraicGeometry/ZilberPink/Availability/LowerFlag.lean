module

public import OAI.AlgebraicGeometry.ZilberPink.Availability.MeasurementFamily
import OAI.AlgebraicGeometry.ZilberPink.Availability.CaseScalar

/-!
# Changing the gauge by a lower flag

A shift to shrink the gauge, then merge.
This follows §L8.
-/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.ZilberPink.Availability

open OAI.NumberTheory.Transcendence Groups
open Nonstandard Grid

variable [M : World] [Arith M] [BandRules M]

open ValuedLattice Matrix
variable {T : Type*} {k : ★ℝ} {v : ℕ} {N : ℕ → ℕ}
variable {i j : Type} [DecidableEq i] [Fintype i] [DecidableEq j] [Fintype j]

namespace MeasurementSystem
variable {s : MeasurementSystem k v N T}
variable {X : T → Case i} {G : T → GL i (★ℚ_[2])}

def Audible (s : MeasurementSystem k v N T) (X : T → Case i) (G : T → GL i (★ℚ_[2])) : Prop :=
  ∀ [FrameIx i], s.Heard X G

namespace Heard
variable [orig : FrameIx i]

/-- Change framing, same index. -/
lemma audible (p : s.Heard X G) : s.Audible X G := by
  have h := p.toSteady
  intro fr
  refine @Heard.into _ _ _ _ _ _ _ i i _ _ _ _ X G X G fr orig s (fun _ => 1) 1 p h ?_ ?_
  · intro t
    rw [Matrix.map_one _ (map_zero _) (map_one _),Matrix.one_mul,Matrix.mul_one]
  · intro t
    rw [Matrix.map_one _ (map_zero _) (map_one _)]
    have := (s.d t).giant
    simpa only [one_smul] using (Case.nat_one (X t) (s.d t).gap (n:=1) one_ne_zero).1

lemma shift (p : s.Heard X G) {z : ★ℤ} (e : Limited (level (sLog k) z)) :
    s.Heard (fun t => (X t).shift z) G := by
  have : Giant k := ⟨s.huge⟩
  obtain ⟨m,a⟩ := p.bound
  obtain ⟨n,d⟩ := id e
  rw [level_lg] at d
  refine ⟨⟨⟨_,fun t => (a t).shift d⟩,p.path⟩,fun {J} w => ?_⟩
  refine ((p.sync (w.slide e)).pull (Band.rise _ J (J.shift z)) (w.line i)).congr fun t => ?_
  unfold signals
  rw [(s.d t).shift w (p.good t) e, untwist_rise]

lemma reset {Y : T → Case i} (p : s.Heard X G) (q : s.Heard Y G)
    (f : ∀ t, (Y t).F ≤ (X t).F)
    (g : ∀ t, (Y t).G ≤ (X t).G) :
    s.Heard (fun t => (X t).regauge (Y t).D) G := by
  obtain ⟨m,a,c⟩ := p.together q.toSteady
  have h : Steady k (fun t => (X t).regauge (Y t).D) G :=
    ⟨⟨m, fun t => ⟨(a t).active,(a t).dormant,(c t).gauge⟩⟩,p.path⟩
  obtain ⟨z,e⟩ := exists_level s.huge.log (-(m + (m : ★ℝ)))
  rw [map_neg,map_add,trim_natCast] at e
  have r := p.shift (z := z) (e.symm ▸ ((Limited.natCast m).add (Limited.natCast m)).neg)
  refine (r.sum q).onto (f := fun _ => fromCols 1 1) (r := fromCols 1 1) h ?_ ?_
  · intro t
    rw [fromCols_map,Matrix.map_one _ (map_zero _) (map_one _),
      glSum_val,fromCols_mul_fromBlocks, mul_fromCols,
      Matrix.one_mul,Matrix.mul_one,Matrix.mul_zero,add_zero,zero_add]
  · intro t
    rw [fromCols_map,Matrix.map_one _ (map_zero _) (map_one _)]
    rw [level_lg] at e
    have := (s.d t).giant; have := (s.d t).swell_giant
    exact Case.onto_merge (X := (X t).shift z) (f t) (g t)
      ((a t).shift_gaze (c t) e.le)

end Heard
end MeasurementSystem
end OAI.AlgebraicGeometry.ZilberPink.Availability

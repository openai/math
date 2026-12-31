module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Literal.Postflight.Fan

/-!
# Advancement at fixed displacement vectors
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Literal

open Filter NumberField Thin Desk
open scoped Topology

set_option autoImplicit false

variable {lens : Unit} [Observer lens]
variable [VerticalSystem] {V : Venue}

namespace Postflight


variable {J L : Type} [Finite L] {A C : Stack V L} {c : ℝ}

lemma walk_avg {R} (h : Live C A R) (k : Budget A c) (D : Drift L)
    (he : D.cast = R) (p r) :
    Tendsto (fun σ => (walk C D σ r).avg p - (A σ 0).avg p)
      through (𝓝 (r * D.slope)) := by
  obtain ⟨K,hK⟩ := k.loss p
  simp_rw [← h.start he]
  apply tends_signed through (fun σ r => (walk C D σ r).avg p) _ K
  · intro t ε hp
    filter_upwards [hK, Reaches.of_tendsto (h.tends D he t).neg ε hp] with σ hs hh
    rw [h.start he]
    unfold Pad.loss at hs
    linarith [(h.core.walk D σ t).avg_le p]
  · exact fun t x y ht => .of_forall fun _ =>
      (arc_walk C D _ t x y).avg_bound ht (h.core.walk ..) (h.core.walk ..) (h.core.walk ..) _

variable [Finite J] {a : J → Actor L} {z : J → ℝ}

omit [VerticalSystem] in
lemma sup_roll {X : Type*} [CompleteLattice X] (f : J → X) :
    (roll f).sup = ⨆ i, f i := by
  apply eq_of_forall_ge_iff
  simp [Multiset.sup_le]

/-- At nonnegative displacements the old holdings of all actors
are redundant behind the new ones. -/
lemma fan_walk (h : Live C A (roll a)) (hz : ∀ j, 0 ≤ z j) :
    ∀ᶠ σ in through, fan A a σ z = walk C (roll fun i => (a i,z i)) σ 1 := by
  let D : Drift L := roll fun i => (a i,z i)
  have e : D.cast = roll a := Drift.cast_roll _

  have behind : ∀ᶠ σ in through, ∀ j, (a j).b.send (a j).x σ 0 ≤ walk C D σ 1 :=
    eventually_all.mpr fun j =>
      h.behind D e 1 (on_roll (fun i => (a i,z i)) j) (by simpa using hz j)
  filter_upwards [behind] with σ hs
  have le : (⨆ j, (a j).b.send (a j).x σ 0) ≤ walk C D σ 1 :=
    iSup_le hs
  rw [fan, ← h.assembled, home, map_roll, sup_roll, sup_right_comm]
  simp only [D, walk, map_roll, sup_roll, mark, one_mul] at le ⊢
  exact sup_eq_left.mpr le

lemma fan_rate (h : Ready A (roll a)) (hz : ∀ j, 0 ≤ z j) :
    Tendsto (fun σ => (fan A a σ z).rate - (A σ 0).rate)
      through (𝓝 (∑ᶠ i, z i * (a i).e)) := by
  obtain ⟨C,h⟩ := h
  have s := h.tends (roll fun i => (a i,z i)) (Drift.cast_roll _) 1
  rw [one_mul,Drift.slope_roll] at s
  exact s.congr' ((fan_walk h hz).mono fun σ hs => by dsimp only; rw [hs])

lemma fan_loss (h : Ready A (roll a)) (k : Budget A c) (hz : ∀ j, 0 ≤ z j) (p) :
    Tendsto (fun σ => (fan A a σ z).loss p - (A σ 0).loss p) through (𝓝 0) := by
  obtain ⟨C,h⟩ := h
  let D : Drift L := roll fun i => (a i,z i)
  have e : D.cast = roll a := Drift.cast_roll _
  have s := (h.tends D e 1).sub (walk_avg h k D e p 1)
  rw [sub_self] at s
  exact s.congr' ((fan_walk h hz).mono fun σ hs => by dsimp only; rw [hs]; exact sub_sub_sub_comm ..)

end Postflight

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Literal

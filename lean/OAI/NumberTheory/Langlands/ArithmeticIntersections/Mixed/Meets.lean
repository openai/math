module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Relay
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.LimitSpecAPI.SpecAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Marking.FlueAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Cut
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.CuspContact

/-!
# Contact for an output sample
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

open Arith Filter Topology

variable [LMS.RevalueAPI.{0}] {I : Type} {U : UFrame I} {R : I → Arith} {S : Arith}
  {d : Passage U R S} {v w} {br : PlaceBridge d v w} {e : w.Eval}
  (s : br.Sample e)
  {X : ∀ i, (R i).Bundle} {X' : S.Bundle} (b : Bridge d X X')
  (pos : ∀ i, 0 < (X i).rank) (pos' : 0 < X'.rank)
  {p : Nat.Primes} {Y : ∀ i, Stream p (v i) (X i)}

theorem reaches_act (y) {t} (ht : 0 ≤ t) :
    s.Reaches (A := fun i => (X i).row (pos i)) (B := X'.row pos') b
      (fun j => (Y j.1).act j.2 _ y t) ((Stream.along br b Y).act e pos' y t) :=
  s.reaches_grow (A := fun i => (X i).row (pos i)) (B := X'.row pos') b ht (fun i => (Y i).win y t)

variable [∀ i, Full (R i)] [Full S] [HaveCanSpec] [LimitSpecAPI]

theorem reaches_strip {Z Z'} (cut : b.Cut Z Z') (tight : Tight U X Z) {t} (ht : 0 ≤ t) :
    s.Reaches (A := fun i => (X i).row (pos i)) (B := X'.row pos') b
      (fun j => j.2.pt ((v j.1).canSpec.strip 0 t (X j.1) (Z j.1)))
      (e.pt (w.canSpec.strip 0 t X' Z')) := by

  have : ∀ i, (v i).canSpec.Good := fun _ => HaveCanSpec.good _
  have := HaveCanSpec.good w
  unfold Specialization.strip
  rw [← LimitSpecAPI.tight br (fun i => (v i).canSpec) w.canSpec b cut tight]
  exact s.reaches_grow (A := fun i => (X i).row (pos i)) (B := X'.row pos') b ht
    (fun i => (v i).canSpec.sp 0 t (X i) (Z i))

theorem meets_along [Marking.FlueAPI] {F : GField}
    {q : ∀ i, Target F (X i)} {q' : Target F X'}
    {ι} {r : Request F} {a}
    (mass : ∀ i, (q i).mass = q'.mass)
    (cut : ∀ k h u, b.Cut (fun i => (q i).level k h u) (q'.level k h u))
    (tight : ∀ k h u, Tight U X (fun i => (q i).level k h u))
    (good : ∀ ε, 0 < ε → ∀ᶠ j in s.V.f, (Y j.1).Meets j.2 (pos _) ι r (q j.1) a ε) :
    (Stream.along br b Y).Meets e pos' ι r q' a 0 := by
  let k : s.flue.Link (fun i => (X i).row (pos i)) (X'.row pos') := b
  have vld := Marking.FlueAPI.valid s
  refine Contact.transfer (fun x y => s.flue.Rel k (fun j => (x j).val) y.val) ?_ ?_ ?_ ?_ ?_ good
  · intro x y x' y' hx hy
    simp only [Weight.gap_eq_mul]
    refine (b.tendsto_rank.comp s.proj).mul ?_
    simpa only [one_mul] using vld.tends hx hy
  · refine ⟨fun _ => ⟨0⟩, ⟨0⟩, vld.zero k, ?_⟩
    simp [LMS.rk_zero]

  · exact tendsto_const_nhds.congr fun _ => (mass _).symm
  · exact fun k h u _ ht => reaches_strip s b pos pos' (cut k h u) (tight k h u) ht
  · exact fun y _ ht => reaches_act s b pos pos' (Y := Y) y ht

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

module

public import Mathlib.Data.ZMod.Basic
public import OAI.Geometry.PlaneColoring.CarrierSampling

@[expose] public section

noncomputable section

namespace OAI.Geometry.PlaneColoring.Pants

open Set Filter _root_.Topology Metric
open scoped ComplexConjugate

open Classical Finset

/-!
### Charge modulo two

The initial system has odd size. Tracking the parity of its charge selects
the probes.
-/

namespace Mode

abbrev F := ZMod 2

lemma one_of_ne_zero {x : F} (h : x ≠ 0) : x = 1 :=
  (by decide : ∀ x : F, x ≠ 0 → x = 1) x h

section
variable {α β : Type} (s : Finset α) (c : α → β) [DecidableEq β]

def weight (a : α) : F :=
  (s.filter fun b => c b = c a).card

/-- Discarding even-size classes doesn't change totals for class functions. -/
lemma weight_sum {f : α → F}
    (hf : ∀ a ∈ s, ∀ b ∈ s, c a = c b → f a = f b) :
    ∑ a ∈ s, weight s c a * f a = ∑ a ∈ s, f a := by
  have h : ∀ a ∈ s, c a ∈ s.image c := fun a => mem_image_of_mem c
  rw [← sum_fiberwise_of_maps_to h, ← sum_fiberwise_of_maps_to h f]
  refine sum_congr rfl fun b hb => ?_
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hb
  let t := s.filter fun a' => c a' = c a
  have ef : ∀ j ∈ t, f j = f a := by
    intro j hj
    exact hf j (mem_filter.mp hj).1 a ha (mem_filter.mp hj).2
  have ew : ∀ j ∈ t, weight s c j * f j = (t.card : F) * f a := by
    intro j hj
    rw [ef j hj,weight,(mem_filter.mp hj).2]
  rw [sum_congr rfl ef, sum_congr rfl ew, sum_const, sum_const,
    nsmul_eq_mul,nsmul_eq_mul,← mul_assoc,
    (by decide : ∀ x : F, x*x=x)]

lemma exists_weight_key {γ : Type} [DecidableEq γ] (k : α → γ) (hs : Odd s.card) :
    ∃ y, ∑ a ∈ s, (if k a = y then weight s c a else 0) ≠ 0 := by
  have ne : ∑ a ∈ s, weight s c a ≠ 0 := by
    have h := weight_sum s c (f := fun _ => 1) (by intros; rfl)
    simp only [mul_one,sum_const,nsmul_eq_mul] at h
    rw [h,CharTwo.natCast_eq_ite, ite_eq_right (Nat.not_even_iff_odd.mpr hs)]
    exact one_ne_zero
  rw [← sum_fiberwise_of_maps_to (fun a => mem_image_of_mem (s:=s) k)] at ne
  obtain ⟨y,-,h⟩ := exists_ne_zero_of_sum_ne_zero ne
  exact ⟨y,by rwa [← sum_filter]⟩

end

variable (A : Atlas)

def pair (d : A.D) : Finset Color :=
  {A.label (A.src d), A.label (A.tgt d)}

lemma pair_eq_pair {x y z w : Color} (h : ({x,y} : Finset Color) = {z,w}) :
    x = z ∧ y = w ∨ x = w ∧ y = z := by
  apply Set.pair_eq_pair_iff.mp
  simpa using congrArg (fun t : Finset Color => (t : Set Color)) h

lemma pair_back (d : A.D) : pair A (A.back d) = pair A d := by
  simp [pair, Finset.pair_comm]

private lemma pair_unique {d e : A.D} (h : d.1 = e.1) (p : pair A d = pair A e) : d = e := by
  obtain ⟨j,r⟩ := d
  obtain ⟨_,s⟩ := e
  cases h
  rcases pair_eq_pair p with e|e
  · exact Prod.ext rfl (A.corner_inj j e.1)
  · exact (False.elim ((by decide : ∀ r s : Fin 3, r = s+1 → r+1 ≠ s)
      r s (A.corner_inj j e.1) (A.corner_inj j e.2)))

private lemma pair_exists (j : A.J) {q : Finset Color}
    (hq : q.card = 2) (hs : q ⊆ A.triple (A.sys j)) :
    ∃ d : A.D, d.1 = j ∧ pair A d = q := by
  obtain ⟨x,y,ne,rfl⟩ := card_eq_two.mp hq
  obtain ⟨r,rfl⟩ := (A.triple_spec j x).mp (hs (by simp))
  obtain ⟨s,rfl⟩ := (A.triple_spec j y).mp (hs (by simp))
  rcases (by decide : ∀ r s : Fin 3, r ≠ s → s = r+1 ∨ r = s+1) r s
    (by rintro rfl; exact ne rfl) with rfl|rfl
  · exact ⟨(j,r),rfl,rfl⟩
  · exact ⟨(j,s),rfl,Finset.pair_comm ..⟩

/-- A sum over junctions cancels if its nonzero terms pair across bands
of a prescribed color pair. -/
lemma cancel {s : Finset A.J} {f : A.J → F}
    (q : Finset Color) (hq : q.card = 2)
    (hs : ∀ j ∈ s, q ⊆ A.triple (A.sys j))
    (hb : ∀ d : A.D, d.1 ∈ s → f d.1 ≠ 0 → pair A d = q →
      (A.back d).1 ∈ s ∧ f (A.back d).1 ≠ 0) :
    ∑ j ∈ s, f j = 0 := by
  let t := s.filter fun j => f j ≠ 0
  choose d dj dp using fun j (hj : j ∈ t) =>
    pair_exists A j hq (hs j (mem_filter.mp hj).1)
  have closed (j) (hj : j ∈ t) : (A.back (d j hj)).1 ∈ t := by
    have h : (d j hj).1 ∈ t := by rw [dj]; exact hj
    exact mem_filter.mpr (hb _ (mem_filter.mp h).1 (mem_filter.mp h).2 (dp j hj))
  have val (j) (hj : j ∈ t) : f j = 1 := one_of_ne_zero (mem_filter.mp hj).2
  rw [← sum_filter_ne_zero]
  refine sum_involution _ ?_ ?_ closed ?_
  · intro j hj
    rw [val j hj, val _ (closed j hj)]
    decide
  · exact fun j hj _ e => A.back_fst_ne _ (e.trans (dj j hj).symm)
  · intro j hj
    have h : d _ (closed j hj) = A.back (d j hj) :=
      pair_unique A (dj _ _) (by rw [dp,pair_back,dp])
    rw [h, A.back_back, dj]

end Mode
end OAI.Geometry.PlaneColoring.Pants

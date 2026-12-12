module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Extraction.Cap
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Extraction.Cover
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Sensor.Mask
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Mask.Read
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.View.Basic

/-!
# Reading a capped tent on an independent label

Given a small sensor on `w`, the shared index `c` available over its
sites by convexity of taps, and a copy of `z + c*w` at the cap site,
we obtain a read of `z` with the capped profile. We multiply by `c`
facetwise, **not** invoking any multiplicative closure assumption
on reads.
-/

open OAI.NumberTheory.Transcendence.Tensor
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

variable {R L X : Type} [CommRing R] {T : Bose R L X}

private lemma axis_taps {w : Signal R L X} {C a : ℝ}
    (hn : T.Taps w ⟨-C • axis, 0⟩) (hp : T.Taps w ⟨C • axis, 0⟩)
    (ha : |a| ≤ C) : T.Taps w ⟨a • axis, 0⟩ := by
  have : Convex ℝ {x : ℝ | T.Taps w ⟨x • axis, 0⟩} := by
    intro x hx y hy u v hu hv h
    change T.Taps w _
    convert Bose.Taps.convex hx hy hu hv h using 1
    apply Pair.ext <;> simp [add_smul, mul_smul]
  exact this.ordConnected.out hn hp (abs_le.mp ha)

private lemma mask_mul {M : Mask} {j : M.Y → X} {w c : Signal R L X}
    (h : M.Applied T j w)
    (hhead : ∀ i, T.Taps c ⟨(M.head i).site, 0⟩)
    (hside : ∀ y i, T.Taps c ⟨(M.sideFacet y i).site, 0⟩) :
    T.Read (c * w) M.profile := by
  have aux {x : Signal R L X} {a : Pair}
      (hx : T.Taps x a) (hc : T.Taps c ⟨a.site, 0⟩) :
      T.Read (c * x) a.pl := by
    exact .tap (by simpa using hc.mul (b := a.b) hx)
  have mul_share (k : Option M.Y) : T.Read (c * M.share j w k) (M.clause k) := by
    cases k with
    | none => exact .finSup fun i => aux (h.head i) (hhead i)
    | some y => exact .finSup fun i => aux (h.sideFacet y i) (hside y i)
  rw [← M.sum_share j w, Finset.mul_sum]
  exact .sum fun k _ => (mul_share k).mono (finInf_le M.clause k)

namespace Activation.Tent

/-- The catalyst mask: cap the tent with one affine clause. -/
@[expose] public def catalyst (u : Tent) (s : Plane) : Mask :=
  u.mask.cap ⟨s, 0⟩ u.mask_neg

public lemma catalyst_neg (u : Tent) (s : Plane) :
    (u.catalyst s).profile 0 < 0 := by
  rw [catalyst, Mask.profile_cap]
  exact lt_of_le_of_lt (inf_le_left (α := ℝ)) u.mask_neg

public lemma Small.read_catalyst {u : Tent} {C : ℝ} (hu : u.Small C)
    {s : Plane} {j : u.mask.Y → X} {w : L → R}
    (h : u.mask.Applied T j (Signal.C w))
    (c : L → R) {z : L → R}
    (hn : T.label.Has (-C • axis) c)
    (hp : T.label.Has (C • axis) c)
    (hs : T.label.Has s (z + c * w)) :
    T.Read (Signal.C z) (u.catalyst s).profile := by
  have tap {a : ℝ} (ha : |a| ≤ C) : T.Taps (Signal.C c) ⟨a • axis, 0⟩ :=
    axis_taps (.has hn.center) (.has hp.center) ha
  have hm : T.Read (Signal.C (c * w)) u.mask.profile := by
    rw [map_mul]
    refine mask_mul h (fun i => tap (hu.2.1 i)) ?_
    rintro y (_ | i)
    · exact tap hu.1
    · exact tap (hu.2.2 i)
  have hh := (Bose.Read.tap (.has hs.center)).sub hm
  rw [← map_sub, add_sub_cancel_right] at hh
  rwa [catalyst, Mask.profile_cap, inf_comm]

end Activation.Tent
end OAI.NumberTheory.ExtendedRiemannHypothesis

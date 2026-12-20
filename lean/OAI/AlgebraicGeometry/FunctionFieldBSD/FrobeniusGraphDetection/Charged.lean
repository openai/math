module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.FrobeniusGraphDetection.System

/-!
# Lower bound on the feasible space in the charged case

We have two sources of feasible vectors:

* The product of horizontals, plus the tails; then twisted.
* The product of verticals, plus the tails.

In the charged case these can't have much intersection: use a basis
adapted to the slot of nonzero charge, and triangularity of the twist.

We only need one-sided bounds (here and in vacuum). These let us bypass
the calculation of exact kernels and propagation of exactness.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Detection

open Module
open scoped TensorProduct

variable {k C ι : Type} [Field k] [CommRing C] [Algebra k C] {q : ℕ}

namespace Stage

variable (s : Stage k C q)
variable (S : Slots k C q ι)

private lemma sup_mono_mem {A B D : Submodule k (U k C q ι)} {x}
    (h : A ≤ B) (hx : x ∈ A ⊔ D) : x ∈ B ⊔ D :=
  (show A ⊔ D ≤ B ⊔ D from sup_le_sup h le_rfl) hx

section Sources

variable (ok : ∀ i, TwistsOK s (S i))

include ok

lemma vert_feasible {w : s.W ι} (hw : ∀ a, w a ∈ s.padV S a) :
    w ∈ s.answers S := by
  have hw0 : w 0 ∈ (box (fun i => (S i).H) ⊔ box (fun i => (S i).V)) ⊔ s.tail q := by
    have h := hw 0
    rw [padV, D.room_zero] at h
    exact sup_mono_mem le_sup_right h
  rw [s.mem_answers]
  intro c
  cases c with
  | pair j t u => exact s.pair_good j ok t u hw0
  | full t => exact s.full_good ok t hw0
  | cross i j a =>
    change s.undo i w a ∈ (strip i (S i).H ⊔ strip j.val (S j).V) ⊔ s.tail a.room
    have h : ∀ b : s.D, w b ∈ strip j.val (S j).V ⊔ s.tail b.room :=
      fun b => sup_mono_mem (le_strip (P := fun i => (S i).V) j.val) (hw b)
    exact sup_mono_mem le_sup_right (((s.upper_strip _ j.property).undo).maps h a)

lemma hor_feasible {w : s.W ι} (hw : ∀ a, w a ∈ s.padH S a) :
    s.twist Finset.univ w ∈ s.answers S := by
  have hw0 : w 0 ∈ (box (fun i => (S i).H) ⊔ box (fun i => (S i).V)) ⊔ s.tail q := by
    have h := hw 0
    rw [padH, D.room_zero] at h
    exact sup_mono_mem le_sup_left h
  rw [s.mem_answers]
  intro c
  cases c with
  | pair j t u => exact s.pair_twist j t u w (s.pair_good j ok t u hw0)
  | full t => exact (s.full_twist S t w).mpr (s.full_good ok t hw0)
  | cross i j a =>
    change s.undo i (s.twist Finset.univ w) a ∈
      (strip i (S i).H ⊔ strip j.val (S j).V) ⊔ s.tail a.room
    rw [s.undo_twist]
    have h : ∀ b : s.D, w b ∈ strip i (S i).H ⊔ s.tail b.room :=
      fun b => sup_mono_mem (le_strip (P := fun i => (S i).H) i) (hw b)
    have hu : Upper (fun b => strip i (S i).H ⊔ s.tail b.room)
        (s.twist (Finset.univ.erase i)) :=
      Upper.twist _ (fun r hr => s.upper_strip _ (Finset.mem_erase.mp hr).1.symm)
    exact sup_mono_mem le_sup_left (hu.maps h a)

end Sources

variable [Fintype ι] [FiniteDimensional k C]

lemma charged_meet (h : Charged s S) (a : s.D) :
    s.padH S a ⊓ s.padV S a ≤ s.tail a.room := by
  obtain ⟨i, bad⟩ := h.bad
  obtain ⟨d, dh, dv⟩ := Split.pair s (S i).H (S i).V
    (fun n h1 hn => (bad n h1 hn).trans le_sup_right)
  have meet : (S i).H ⊓ (S i).V ≤ ⊥ := by
    simpa [s.fil_end] using bad q s.pos le_rfl
  let u : Pos q → Split s ι := fun _ => d
  have t := coord_tail u a.room
  have le := (((coord_strip u i dh).sup t).inf ((coord_strip u i dv).sup t)).le t (by
    rintro b ⟨h₁ | h₁, h₂⟩
    · rcases h₂ with h₂ | h₂
      · exact False.elim (d.b.ne_zero (b i) (meet ⟨h₁, h₂⟩))
      · exact h₂
    · exact h₁)
  refine le_trans (inf_le_inf ?_ ?_) le
  · exact sup_le_sup (le_strip (P := fun j => (S j).H) i) le_rfl
  · exact sup_le_sup (le_strip (P := fun j => (S j).V) i) le_rfl

lemma charged_tail (h : Charged s S) {w}
    (hh : ∀ a, w a ∈ s.padH S a)
    (hv : ∀ a, s.twist Finset.univ w a ∈ s.padV S a) :
    ∀ a, w a ∈ s.tail a.room := by
  suffices ha : ∀ n, n ≤ q → ∀ a : s.D, n ≤ a.deg → w a ∈ s.tail a.room from
    fun a => ha _ a.deg_lt.le a le_rfl
  intro n hn
  induction hn using Nat.decreasingInduction with
  | self =>
    intro a ha
    exact (Nat.not_le.mpr a.deg_lt ha).elim
  | of_succ n hn ih =>
    intro a ha
    have t := Upper.twist Finset.univ (fun i _ => s.upper_tail i) w a
      (fun b hb => ih b (lt_of_le_of_lt ha hb))
    apply s.charged_meet S h a
    refine ⟨hh a, ?_⟩
    rw [← sub_sub_self (s.twist Finset.univ w a) (w a)]
    exact (s.padV S a).sub_mem (hv a) (Submodule.mem_sup_right t)

private lemma charged_bound_aux {M : Type} [AddCommGroup M] [Module k M]
    [FiniteDimensional k M] (A B R T : Submodule k M) (f : End k M)
    (hA : ∀ x ∈ A, f x ∈ R) (hB : B ≤ R)
    (h : ∀ x ∈ A, f x ∈ B → x ∈ T) :
    finrank k A + finrank k B ≤ finrank k R + finrank k T := by
  let g := f.domRestrict A
  rw [← finrank_range_sup g B]
  have hr : LinearMap.range g ⊔ B ≤ R :=
    sup_le (by rintro _ ⟨x, rfl⟩; exact hA x x.property) hB
  apply Nat.add_le_add (Submodule.finrank_mono hr)
  let l := A.subtype.comp (B.comap g).subtype
  let j := l.codRestrict T (fun x => h x.val x.val.property x.property)
  exact LinearMap.finrank_le_finrank_of_injective (f := j)
    (fun _ _ e => Subtype.ext (Subtype.ext (congrArg (Subtype.val (p := fun x => x ∈ T)) e)))

lemma charged_bound (h : Charged s S) :
    s.padding S ≤ finrank k (s.answers S) + s.tailDim ι := by
  rw [padding, tailDim, ← finrank_pi_space, ← finrank_pi_space, ← finrank_pi_space]
  apply charged_bound_aux _ _ _ _ (s.twist Finset.univ)
  · exact fun x hx => s.hor_feasible S h.twists (fun a => hx a trivial)
  · exact fun x hx => s.vert_feasible S h.twists (fun a => hx a trivial)
  · intro x hx hy a _
    exact s.charged_tail S h (fun b => hx b trivial) (fun b => hy b trivial) a

end Stage
end OAI.AlgebraicGeometry.FunctionFieldBSD.Detection

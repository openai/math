module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Ghost
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Matches
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.LoomTree

/-!
# Hearing ghosts on rectangular twists

* Forget any rectangular fee when comparing composites.
* On tree-like slots, same ghost implies matching.
* Conversely, matching implies same ghost when the fee difference is rectangular.
-/

@[expose] public section

noncomputable section



namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

variable {R : Type} [Ring R]

namespace Fabric

section

variable {D : Type} [AddCommGroup D] [PartialOrder D] [IsOrderedAddMonoid D]
  {F G H : Fabric R D} {K : Set D} {a b r s : D} {A : AddSubmonoid D}

theorem Ghost.matches_of {f : F.Op G K r} {g : F.Op G K s}
    (e : f.whisper A = g.whisper A) (m : ∀ d ∈ A, G.Floating K d) :
    f.Matches g :=
  Op.Matches.of_map fun _ _ => hear (fun d h => (m d h).monic) e

end

end Fabric

variable {P S : Type} [AddCommGroup P] [AddCommGroup S]

namespace Fabric

def hush : AddSubmonoid (Twist P S) where
  carrier := {d | d.2 = 0}
  zero_mem' := rfl
  add_mem' {a b} (ha : a.2 = 0) (hb : b.2 = 0) := show a.2 + b.2 = 0 by rw [ha,hb,zero_add]

end Fabric

variable [Lattice P] [PartialOrder S] [IsOrderedAddMonoid P] [IsOrderedAddMonoid S]
  {F G : Fabric R (Twist P S)} {K : Set (Twist P S)} {a b r s : Twist P S}

namespace Fabric

def Silent (G : Fabric R (Twist P S)) (K : Set (Twist P S)) : Prop :=
  ∀ d : Twist P S, d.2 = 0 → G.Floating K d


omit [IsOrderedAddMonoid P] [IsOrderedAddMonoid S] in
theorem Ghost.Step.hush (i : r ≤ s) (e : r.2 = s.2) : Step hush r s :=
  ⟨i, s-r, show s.2 - r.2 = 0 by rw [e,sub_self], by simp⟩

theorem Op.Matches.hush {f : F.Op G K r} {g : F.Op G K s}
    (h : f.Matches g) (e : r.2 = s.2) :
    f.whisper hush = g.whisper hush := by
  let t : Twist P S := (r.1 ⊔ s.1, s.2)
  exact Ghost.agree.mpr ⟨t,.hush ⟨le_sup_left,e.le⟩ e,.hush ⟨le_sup_right,le_rfl⟩ rfl,h _ _⟩

theorem Silent.matching (m : G.Silent K) {f : F.Op G K r} {g : F.Op G K s}
    (h : f.whisper hush = g.whisper hush) : f.Matches g :=
  Ghost.matches_of h m

theorem Silent.eq (m : G.Silent K) {f g : F.Op G K r}
    (h : f.whisper hush = g.whisper hush) : f = g :=
  (m.matching h).eq

end Fabric

theorem LoomTree.silent {B : Type} [AddCommGroup B] [Lattice B] [Turn S]
    {a : Roads S} {T : Finset ℕ} {t : Bed P S B}
    (tr : LoomTree a T K) (hl : F.Loom t a) : F.Silent K := by
  intro d h
  rw [← d.split,h,map_zero,add_zero]
  generalize d.1 = v
  induction v using Finsupp.induction with
  | zero => rw [map_zero]; exact .zero
  | single_add x p _ _ _ ih =>
    rw [map_add,rect_single]
    exact ((tr.monic_mark hl x (le_sup_right (a := p))).floating.mono
      (mark_le_mark.mpr le_sup_left)).add ih


end OAI.NumberTheory.Langlands.BlochKato.TP.Studio

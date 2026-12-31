module

public import OAI.NumberTheory.Langlands.BlochKato.Descent.EulerPaste

/-!
# Sensitivity to shrinking a slot

Variant of the Euler bound when a local change is supported on just part of a slot.
Useful when continuously tuning slot sizes.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

open Section Descent Function

variable {M : Type} [Lattice M] {D : DivSys} [Twists M D]
variable {adm : M → Prop} {χ : M → ℝ} {o x x' y z : M} {d e : D}
variable {ι : Type*} {i : ι} {s : Finset ι} {g g' : ι → D} {X : ι → M}

namespace Section

lemma Split.shrink (h : Split s g) (f : ∀ i∈s, 0 ≤ g' i ∧ g' i ≤ g i) : Split s g' :=
  ⟨fun i hi => (f i hi).1, fun i hi j hj ne =>
    ((h.apart hi hj ne).symm.mono (f j hj).1 (f j hj).2).symm.mono (f i hi).1 (f i hi).2⟩

variable [DecidableEq ι]

lemma near_paste_tail (h : Split s g) (hx : ∀ i∈s, Near (g i) o (X i)) (hi : i ∈ s) :
    Near (∑ j∈s.erase i,g j) (X i) (paste o s g X) := by
  obtain ⟨s,his,rfl⟩ : ∃ t : Finset ι, i ∉ t ∧ s = insert i t :=
    ⟨s.erase i, by simp, (Finset.insert_erase hi).symm⟩
  have a := paste_spec h.tail (fun j hj => hx j (Finset.mem_insert_of_mem hj))
  rw [Finset.erase_insert his,paste_insert his h hx]
  exact ((hx i hi).glue_spec a.near (h.head his).left (h.head his).right).1

omit [DecidableEq ι] in
lemma paste_widen (h : Split s g) (f : ∀ i∈s, 0 ≤ g' i ∧ g' i ≤ g i)
    (hx : ∀ i∈s, Near (g' i) o (X i)) : Paste o s g X (paste o s g' X) := by
  classical
  refine ⟨(paste_spec (h.shrink f) hx).near.mono (Finset.sum_le_sum (fun i hi => (f i hi).2)), ?_⟩
  intro i hi
  apply (near_paste_tail (h.shrink f) hx hi).here
  apply Separate.sum (h.nonneg _ hi)
  intro j hj
  obtain ⟨ne,hj⟩ := Finset.mem_erase.mp hj
  exact ((h.apart hj hi ne).mono (f j hj).1 (f j hj).2).symm

end Section

namespace Descent.EulerLaw

variable [DecidableEq ι] (L : EulerLaw adm χ) (h : Split s g) (ho : adm o)
include L h ho

lemma sharp (p : Mosaic adm o s g X) (hi : i ∈ s)
    (a : Patch adm o (g i) x) (a' : Patch adm o (g i) x')
    (hd : 0 ≤ d) (hle : d ≤ g i) (n : Near d x' x) :
    |(χ (paste o s g (update X i x)) - χ (paste o s g (update X i x'))) -
      (χ x - χ x')| ≤ ∑ j∈s, if j = i then 0 else
        radius χ d (g j) x x' * radius χ (g j) d (X j) o := by
  let k := update g i d
  have ki : k i = d := update_self ..
  have kj (j) (ne : j ≠ i) : k j = g j := update_of_ne ne ..
  have hk : ∀ j∈s, 0 ≤ k j ∧ k j ≤ g j := by
    intro j hj
    by_cases ne : j = i
    · rw [ne,ki]
      exact ⟨hd,hle⟩
    · rw [kj j ne]
      exact ⟨h.nonneg j hj,le_rfl⟩
  let Y := update (fun j => glue (g i) (g j) x' (X j)) i x'
  have gl {j} (hj : j ∈ s) (ne : j ≠ i) : Glue (g i) (g j) x' (X j) (Y j) := by
    unfold Y
    rw [update_of_ne ne]
    exact a'.2.glue_spec (p j hj).2 (h.nonneg i hi) (h.nonneg j hj)
  have q : Mosaic adm x' s k Y := by
    intro j hj
    by_cases e : j=i
    · subst j; simp [Y,Patch,a'.1]
    rw [kj j e]
    exact ⟨L.glued (gl hj e) (h.apart hi hj (Ne.symm e)) a'.1 (p j hj).1, (gl hj e).1⟩
  have base {u} (pu : Patch adm x' (k i) u) :
      paste o s g (update X i u) = paste x' s k (update Y i u) := by
    have w := paste_widen h hk (fun j hj => (q.update pu j hj).2)
    apply Paste.eq
    refine ⟨(a'.2.mono (h.le_total hi)).trans w.near, ?_⟩
    intro j hj
    refine Here.trans ?_ (w.here j hj)
    by_cases e : j=i
    · rw [e,update_self,update_self]
      exact .refl (h.nonneg _ hi) _
    · rw [update_of_ne e,update_of_ne e]
      exact (gl hj e).2.here (h.apart hj hi e)
  have b : Patch adm x' (k i) x := ⟨a.1,ki.symm ▸ n⟩
  have b' : Patch adm x' (k i) x' := ⟨a'.1,.refl _⟩
  rw [base b,base b']
  refine (L.change (h.shrink hk) a'.1 q hi b b').trans_eq ?_
  apply Finset.sum_congr rfl
  intro j hj
  split_ifs with e
  · rfl
  rw [ki,kj j e]
  congr 1
  unfold radius
  have sep := h.apart hj hi e
  rw [L.energy_here (q j hj).1 a'.1 (p j hj).1 ho
    ((gl hj e).2.symm.here sep) (a'.2.symm.here sep) (gl hj e).1.symm (p j hj).2.symm]

end Descent.EulerLaw
end OAI.NumberTheory.Langlands.BlochKato

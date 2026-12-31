module

public import OAI.NumberTheory.Langlands.BlochKato.Descent.EulerPaste

/-!
# Twist and paste
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

namespace Descent
open Section

variable {M : Type} [Lattice M] {D : DivSys} [Twists M D]
variable {adm : M → Prop} {χ : M → ℝ} {o : M}
variable {ι : Type*} {s : Finset ι} {g : ι → D} {X Y : ι → M}

theorem EulerLaw.still (L : EulerLaw adm χ) (ho : adm o)
    (h : Split s g) (x : Mosaic adm o s g X) (e)
    (base : ∀ i ∈ s, inc χ e (X i) = inc χ e o) :
    inc χ e (paste o s g X) = inc χ e o := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert i s hi ih =>
    have a := x i (Finset.mem_insert_self ..)
    have b := fun j (hj : j ∈ s) => x j (Finset.mem_insert_of_mem hj)
    have p := paste_spec h.tail (fun j hj => (b j hj).2)
    have r := h.head hi
    rw [paste_insert hi h (fun j hj => (x j hj).2)]
    have k := L.inc_glued ho a.1 (L.adm_paste ho h.tail b) a.2 p.near
      (a.2.glue_spec p.near r.left r.right) r e
    rw [base _ (Finset.mem_insert_self ..),
      ih h.tail b (fun _ hj => base _ (Finset.mem_insert_of_mem hj))] at k
    exact add_left_cancel k.symm

theorem near_sum_step (h : Split s g) (k : ι → ℝ) (x : M) :
    Near (∑ i ∈ s, g i) x (twist (∑ i ∈ s, k i • g i) x) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi,twist_add]
    have r := h.head hi
    exact ((ih h.tail).mono (le_add_of_nonneg_left r.left)).trans
      ((Near.step r.left _ _).mono (le_add_of_nonneg_right r.right))

theorem sum_step_paste (h : Split s g) (k : ι → ℝ)
    {x} (p : Paste o s g X x)
    (e : ∀ i ∈ s, Y i = twist (k i • g i) (X i)) :
    Paste o s g Y (twist (∑ i ∈ s, k i • g i) x) := by
  classical
  refine ⟨p.near.trans (near_sum_step h k x), ?_⟩
  intro i hi
  rw [e i hi]
  have t := Finset.insert_erase hi
  rw [← t,Finset.sum_insert (Finset.notMem_erase _ _),twist_add]
  rw [← t] at h
  exact ((p.here i hi).trans
    ((near_sum_step h.tail k x).here (h.head (Finset.notMem_erase _ _)))).tw _

end Descent
end OAI.NumberTheory.Langlands.BlochKato

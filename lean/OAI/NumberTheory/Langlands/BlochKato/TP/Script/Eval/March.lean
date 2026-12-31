module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Eval.Copies

/-!
# Column rank from exact detection by commuting entries

Auxiliary recurrence lemma for removing priors from Value comparison.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Script.Eval

open scoped Ac
open bipro

variable {C : Ac} [Abel C] {I J : Type}

structure March (C : Ac) [Abel C] (I J : Type) where
  State : Type
  next : State → State
  X : State → C
  bed : ∀ k, Sb (X k)
  m : ∀ k, J → I → Mor (X k) (X (next k))
  send : ∀ k j i, (m k j i).Sends (bed k) (bed (next k))
  detect (k x) : (∀ j i, m k j i x ∈ bed (next k)) → x ∈ bed k
  comm : ∀ k j i j' i', m k j i ≫ₐ m (next k) j' i' = m k j' i' ≫ₐ m (next k) j i

namespace March

variable (r : March C I J) [Fintype I]

lemma no_chain (d : I → ℕ) (hd : Function.Injective d)
    (k : r.State) (x : ℤ → El (r.X k)) (l : ℤ) (n : ℕ)
    (window : ∀ w, w < l ∨ l + n ≤ w → x w ∈ r.bed k)
    (recurrence : ∀ j (w : ℤ),
      ∑ i, r.m k j i (x (w - d i)) ∈ r.bed (r.next k)) :
    ∀ w, x w ∈ r.bed k := by
  classical
  induction n generalizing k l with
  | zero => exact fun w => window w (by omega)
  | succ n ih =>
    suffices hm : ∀ j i w, r.m k j i (x w) ∈ r.bed (r.next k) by
      exact fun w => r.detect _ _ (fun j i => hm _ _ _)
    intro j i
    induction i using (measure d).wf.induction with
    | h i hi =>
      apply ih (r.next k) (fun w => r.m k j i (x w)) (l+1)
      · intro w hw
        by_cases he : w = l
        swap
        · exact r.send _ _ _ (window w (by omega))
        subst w
        have h := recurrence j (l + d i)
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), add_sub_cancel_right] at h
        have cut (a b : El (r.X (r.next k))) (ha : a+b ∈ r.bed _) (hb : b ∈ r.bed _) :
            a ∈ r.bed _ := by simpa using (r.bed _).sub_mem ha hb
        apply cut _ _ h
        apply Sb.sum_mem
        intro i' hi'
        rcases lt_or_gt_of_ne (hd.ne (Finset.mem_erase.mp hi').1) with hlt|hlt
        · exact hi _ hlt _
        · exact r.send _ _ _ (window _ (by omega))
      · intro j' w
        convert r.send (r.next k) j i (recurrence j' w) using 1
        rw [Mor.map_sum]
        refine Finset.sum_congr rfl (fun i' _ => ?_)
        simpa using Mor.congr (r.comm k j i j' i') (x (w-d i'))

private def atPos (X : C) (n : ℕ) (w : ℤ) : Mor (copies (Fin n) X) X :=
  if h : 0 ≤ w ∧ w < n then proj _ ⟨w.toNat, by omega⟩ else 0

variable [Finite J] [Measured C]

lemma cost_bound (k : r.State) (n : ℕ) :
    n * gap ⊤ (r.bed k) ≤ (n + (Fintype.card I : ℝ)) * rate (r.m k) ⊤ (r.bed (r.next k)) := by
  let N := n + Fintype.card I
  let d : I → ℕ := fun i => (Fintype.equivFin I i).val
  let f := matrix (r.m k)
  let stage (w : ℤ) := lift (fun i => atPos (r.X k) n (w - d i)) ≫ₐ f
  let g := lift fun w : Fin N => stage w.val
  let S := rep J (r.bed (r.next k))
  have hg : g.pull (rep (Fin N) S) ≤ rep (Fin n) (r.bed k) := by
    intro x hx
    have step : ∀ w, atPos (r.X k) n w x ∈ r.bed k := by
      apply r.no_chain d (Fin.val_injective.comp (Fintype.equivFin I).injective)
        k (fun w => atPos (r.X k) n w x) 0 n
      · intro w hw
        simp [atPos, show ¬ (0 ≤ w ∧ w < n) by omega]
      · intro j w
        by_cases h : 0 ≤ w ∧ w < N
        · have h' : stage w x ∈ S := by
            have h1 := mem_rep.mp hx ⟨w.toNat, by omega⟩
            simpa [g, h.1] using h1
          simpa [stage, f, matrix_tuple] using mem_rep.mp h' j
        · apply Sb.sum_mem
          intro i _
          have hd : d i < Fintype.card I := Fin.isLt _
          rw [atPos, dite_eq_right (by omega)]
          simp
    exact mem_rep.mpr fun i => by simpa [atPos, i.isLt] using step i.val
  have hu : g.push ⊤ ≤ rep (Fin N) (f.push ⊤) := by
    rw [Mor.push_le_iff]
    intro x _
    change g x ∈ rep (Fin N) (f.push ⊤)
    apply mem_rep.mpr
    intro w
    simp only [g, lift_apply, proj_tuple, stage, Mor.seq_apply]
    exact ⟨_, trivial, rfl⟩
  have h := gap_anti_right hg ⊤
  rw [← g.gap_gc] at h
  replace h := h.trans (gap_mono_left hu _)
  rw [← rep_top, gap_rep, gap_rep] at h
  simpa [rate, S, f, N] using h

lemma cost (k : r.State) :
    gap ⊤ (r.bed k) ≤ rate (r.m k) ⊤ (r.bed (r.next k)) := by
  by_contra! h
  obtain ⟨n, hn⟩ := exists_nat_gt ((Fintype.card I : ℝ) * rate (r.m k) ⊤ (r.bed (r.next k)) /
    (gap ⊤ (r.bed k) - rate (r.m k) ⊤ (r.bed (r.next k))))
  rw [div_lt_iff₀ (sub_pos.mpr h)] at hn
  linarith [r.cost_bound k n]

end March

end OAI.NumberTheory.Langlands.BlochKato.TP.Script.Eval

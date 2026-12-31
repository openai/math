module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Studio.Song
public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Studio.Wave

/-!
Full wave and ceiling for a tuned script.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Torch

namespace Studio

open ArithmeticIntersections Toric Toric.Axis Filter Topology

variable {g : ℕ} {i j : Pool}
open Stage

variable {V W : Type} [AddCommGroup V] [AddCommGroup W]
variable {S S' : Script V} {T : Script W}

lemma wt_scale (g n : ℕ) : wt g n = (dialScale g).R n := by
  change (n.factorial : ℝ)^_ = n.factorial * (↑(n.factorial ^ g : ℕ) : ℝ)
  rw [pow_succ', Nat.cast_pow]

lemma Tuned.thrift (h : Tuned g S) {x : VecRun i V} (hx : Valid S x) :
    Thrift g (cost g S) x := by
  intro c hc
  obtain ⟨_,A,hA,he⟩ := h.small.ticket hc
  filter_upwards [he,sheet_sub.mp ((valid_iff.mp hx).trans hA)] with n hn hr
  have he' : Nat.card (ran x n) ≤ (A n).card :=
    (Nat.card_mono (A n).finite_toSet hr).trans (by simp)
  rw [wt_scale, mul_comm] at hn
  exact (div_le_iff₀ ((dialScale g).pos n)).mpr ((Real.log_le_iff_le_exp
    (Nat.cast_pos.mpr Nat.card_pos)).mpr ((Nat.cast_le.mpr he').trans hn))

lemma Tuned.shield (h : Tuned g S) : Shield (out g S) (cost g S) :=
  ⟨out_mono, fun z _ e => by
    obtain ⟨x,hx,hs⟩ := sung z
    exact (h.thrift hx).congr (hs.trans e.symm)⟩

open Classical in
private lemma insert_sub {A : ℕ → Finset V} (h : pile U.ultra A ⊆ ground S) :
    pile U.ultra (fun n => insert 0 (A n)) ⊆ ground S := by
  intro x
  induction x using Germ.inductionOn with
  | _ x =>
    intro hx
    by_cases he : ∀ᶠ n in U.ultra, x n = 0
    · rw [(Germ.coe_eq (g := 0)).mpr he]
      exact S.zero_mem
    apply h
    apply mem_pile.mpr
    filter_upwards [mem_pile.mp hx, Ultrafilter.eventually_not.mpr he] with n hn hn'
    exact (Finset.mem_insert.mp hn).resolve_left hn'

structure Peak (g : ℕ) (S : Script V) where
  i : Pool
  x : VecRun i V
  inj (n) : Function.Injective (x n)
  valid : Valid S x
  wave : Wave g i.seq (cost g S)

lemma Tuned.peak (h : Tuned g S) : Nonempty (Peak g S) := by
  classical
  obtain ⟨A,hA,ha⟩ := attained omega_free h.tame h.small ⟨_,S.zero_mem⟩
  let B n := insert 0 (A n)
  have hn (n) : Nonempty ↥(B n) := ⟨⟨_,Finset.mem_insert_self ..⟩⟩
  let i : Pool := ⟨fun n => B n⟩
  let x : VecRun i V := fun _ => Subtype.val
  have hx : Valid S x := fun a =>
    insert_sub hA (mem_pile.mpr (.of_forall fun n => (a n).property))
  refine ⟨⟨i,x,fun _ => Subtype.val_injective,hx,?_⟩⟩

  have hc : Ceiling g i.seq (cost g S) := Ceiling.mono (h.thrift hx)
    (.of_forall fun _ =>
      le_of_eq (logCard_congr (Equiv.ofInjective _ Subtype.val_injective)))
  refine hc.wave fun c he => ?_
  filter_upwards [ha c he] with n h'
  have hAB : (A n).card ≤ Nat.card (i n) := by
    change _ ≤ Nat.card ↥(B n)
    simp only [Nat.card_eq_fintype_card, Fintype.card_coe]
    exact Finset.card_le_card (Finset.subset_insert ..)
  rw [wt_scale, mul_comm] at h'
  exact (le_div_iff₀ ((dialScale g).pos n)).mpr ((Real.le_log_iff_exp_le
    (Nat.cast_pos.mpr Nat.card_pos)).mpr (h'.trans (Nat.cast_le.mpr hAB)))

end Studio
end OAI.NumberTheory.Langlands.BlochKato.TP.Torch

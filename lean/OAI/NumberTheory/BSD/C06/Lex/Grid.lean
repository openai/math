module

public import OAI.NumberTheory.BSD.AG.Widths.Sq
import OAI.NumberTheory.BSD.AG.Widths.Restrict
import OAI.NumberTheory.BSD.AG.FMat.Order

/-!
# Width grids

`DiagonalWidthIn J` is the predicate of valid nonnegative diagonal
widths in scope J. Includes the basic increments `2 • i.sq` for
`i ∈ J`.

`IsGrid J D`: D is nonempty, valid, forward stable under addition of
basic increments. We can use widths in D as probes for constructing
lex modules or natural transformations.

Meanwhile, for controlling *acyclicity*, we use the diagonal increments;
see the `LexMod.Good` predicate.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD

open scoped ComplexOrder

abbrev DiagonalWidthIn (J : Scope) (W : Width) : Prop :=
  DiagonalWidth W ∧ W.In J

variable {I J : Scope} {i : Axis} {A W V : Width}

namespace DiagonalWidthIn

theorem valid (h : DiagonalWidthIn J W) : GoodWidthIn J W :=
  ⟨h.1.toGoodWidth, h.2⟩

theorem nonneg (h : DiagonalWidthIn J W) : 0 ≤ W := h.1.nonneg

theorem off (h : DiagonalWidthIn J W) {i j : Axis} (ne : i ≠ j) :
    W i j = 0 :=
  h.1.off ne

theorem mono (h : DiagonalWidthIn I W) (hs : I ⊆ J) :
    DiagonalWidthIn J W :=
  ⟨h.1, h.2.mono hs⟩

theorem zero : DiagonalWidthIn J 0 :=
  ⟨.zero, .zero⟩

theorem add (h : DiagonalWidthIn J W) (g : DiagonalWidthIn J V) :
    DiagonalWidthIn J (W + V) :=
  ⟨h.1.add g.1, h.2.add g.2⟩

theorem sum {ι : Type*} {s : Finset ι} {f : ι → Width}
    (h : ∀ i ∈ s, DiagonalWidthIn J (f i)) :
    DiagonalWidthIn J (∑ i ∈ s, f i) :=
  ⟨.sum (fun _ hi => (h _ hi).1), .sum (fun _ hi => (h _ hi).2)⟩

theorem nsmul (h : DiagonalWidthIn J W) (n : ℕ) : DiagonalWidthIn J (n • W) :=
  ⟨h.1.nsmul n, h.2.smul n⟩

theorem sq (hi : i ∈ J) (hd : i.div = true) : DiagonalWidthIn J i.sq :=
  ⟨⟨i.goodWidth hd, (fun _ _ => i.sq_off), FMat.outer_nonneg _⟩, .sq hi⟩

theorem step (hi : i ∈ J) : DiagonalWidthIn J (2 • i.sq) :=
  ⟨⟨i.goodWidth_two_smul, (fun _ _ h => by rw [FMat.smul_apply, i.sq_off h, smul_zero]),
    nsmul_nonneg (FMat.outer_nonneg _) _⟩, (FMat.In.sq hi).smul _⟩

theorem proj (d : AllDiv J) : DiagonalWidthIn J (projW J) := by
  rw [← sum_sq]
  exact sum fun _ hi => sq hi (d hi)

theorem two_smul_proj : DiagonalWidthIn J (2 • projW J) := by
  rw [← sum_sq, Finset.smul_sum]
  exact sum fun _ => step

theorem qsmul (h : DiagonalWidthIn J W) (d : AllDiv J) {q : ℚ} (hq : 0 ≤ q) :
    DiagonalWidthIn J (q • W) :=
  ⟨⟨h.1.toGoodWidth.qsmul h.2 d _, (fun _ _ ne => by rw [FMat.smul_apply, h.off ne, smul_zero]),
    by
      rw [← Rat.cast_smul_eq_qsmul ℝ]
      exact ((FMat.nonneg_iff.mp h.nonneg).smul (by exact_mod_cast hq : (0 : ℝ) ≤ q)).nonneg⟩, h.2.smul q⟩

theorem pull (h : DiagonalWidthIn I W) (ha : GoodSubst A) (hs : A.Cols J)
    (hsparse : ∀ i ∈ I, ∀ j k, A i j ≠ 0 → A i k ≠ 0 → j = k) :
    DiagonalWidthIn J (pullW A W) := by
  have hv := h.valid.pullW ha hs
  refine ⟨⟨hv.1, ?_, ((FMat.nonneg_iff.mp h.nonneg).conj A).nonneg⟩, hv.2⟩
  intro i j ne
  rw [h.2.pullW_apply]
  refine Finset.sum_eq_zero fun k hk => Finset.sum_eq_zero fun l _ => ?_
  by_cases e : k = l
  · subst l
    by_cases hz : A k i = 0
    · simp [hz]
    rw [show A k j = 0 from by_contradiction fun nz => ne (hsparse k hk i j hz nz), mul_zero]
  · rw [h.off e, mul_zero, zero_mul]

theorem graph (h : DiagonalWidthIn I W) {s : Scope} {f : Axis → Axis}
    (ha : GoodSubst (graphW s f)) (hs : (graphW s f).Cols J) :
    DiagonalWidthIn J (pullW (graphW s f) W) := by
  apply h.pull ha hs
  intro i _ j k
  rw [FMat.graph_apply, FMat.graph_apply]
  split <;> split <;> simp_all

theorem rename (h : DiagonalWidthIn I W) {f : Axis → Axis} (hf : Renames I f) :
    DiagonalWidthIn (I.image f) (pullW (graphW I f) W) :=
  h.graph hf.goodSubst (graphW_cols ..)

theorem pull_proj (h : DiagonalWidthIn I W) (J : Scope) :
    DiagonalWidthIn J (pullW (projW J) W) :=
  h.graph (s := J) (f := id) .proj FMat.In.proj.2

theorem restrict (h : DiagonalWidthIn I W) (J : Scope) :
    DiagonalWidthIn J (W.restrict J J) :=
  pullW_proj J W ▸ h.pull_proj J

end DiagonalWidthIn

theorem GoodWidthIn.step (hi : i ∈ J) : GoodWidthIn J (2 • i.sq) :=
  (DiagonalWidthIn.step hi).valid

/-- A grid of width probes. -/
structure IsGrid (J : Scope) (D : Set Width) : Prop where
  nonempty : D.Nonempty
  valid : ∀ ⦃W⦄, W ∈ D → GoodWidthIn J W
  step : ∀ ⦃W⦄ ⦃i : Axis⦄, W ∈ D → i ∈ J → W + 2 • i.sq ∈ D

namespace IsGrid

variable {D D' : Set Width}

theorem all (J : Scope) : IsGrid J {W | GoodWidthIn J W} where
  nonempty := ⟨0, GoodWidthIn.zero⟩
  valid _ h := h
  step _ _ hw hi := GoodWidthIn.add hw (.step hi)

theorem diagonal (J : Scope) : IsGrid J {W | DiagonalWidthIn J W} where
  nonempty := ⟨0, DiagonalWidthIn.zero⟩
  valid _ h := DiagonalWidthIn.valid h
  step _ _ hw hi := DiagonalWidthIn.add hw (.step hi)

theorem pre_add (h : IsGrid J D) (v : GoodWidthIn J V) :
    IsGrid J {W | W + V ∈ D} where
  nonempty := by
    obtain ⟨w, hw⟩ := h.nonempty
    exact ⟨w - V, show _ + V ∈ D from by simpa⟩
  valid w hw := by simpa using (h.valid hw).sub v
  step w i hw hi := by
    change _ + V ∈ D
    rw [add_right_comm]
    exact h.step hw hi

theorem translate (h : IsGrid J D) (v : GoodWidthIn J V) :
    IsGrid J {W | W - V ∈ D} := by
  simp_rw [sub_eq_add_neg]
  exact h.pre_add v.neg

theorem diagonal_add (v : GoodWidthIn J V) :
    IsGrid J {W | DiagonalWidthIn J (W - V)} :=
  (diagonal J).translate v

theorem union (h : IsGrid J D) (g : IsGrid J D') : IsGrid J (D ∪ D') where
  nonempty := h.nonempty.mono Set.subset_union_left
  valid _ hw := Or.elim hw (fun v => h.valid v) (fun v => g.valid v)
  step _ _ hw hi := Or.imp (fun v => h.step v hi) (fun v => g.step v hi) hw

theorem inter (h : IsGrid J D) (g : IsGrid J D') (hne : (D ∩ D').Nonempty) :
    IsGrid J (D ∩ D') where
  nonempty := hne
  valid _ hw := h.valid hw.1
  step _ _ hw hi := ⟨h.step hw.1 hi, g.step hw.2 hi⟩

theorem pd (J : Scope) : IsGrid J {W | GoodWidthIn J W ∧ W.PD J} where
  nonempty := by
    refine ⟨_, GoodWidthIn.two_smul_proj, ?_⟩
    rw [two_smul]
    exact FMat.PD.proj.add .proj
  valid _ h := h.1
  step _ _ hw hi := by
    have hs := DiagonalWidthIn.step hi
    exact ⟨hw.1.add hs.valid, hw.2.add_psd hs.2 (FMat.nonneg_iff.mp hs.nonneg)⟩

theorem pd' (J : Scope) : IsGrid J {W | GoodWidth W ∧ W.PD J} := by
  convert pd J using 1
  exact Set.ext fun _ => ⟨fun h => ⟨⟨h.1, h.2.supp⟩, h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩

theorem pd_diagonal (J : Scope) : IsGrid J {W | DiagonalWidthIn J W ∧ W.PD J} where
  nonempty := by
    refine ⟨_, DiagonalWidthIn.two_smul_proj, ?_⟩
    rw [two_smul]
    exact FMat.PD.proj.add .proj
  valid _ h := h.1.valid
  step _ _ hw hi := by
    have hs := DiagonalWidthIn.step hi
    exact ⟨hw.1.add hs, hw.2.add_psd hs.2 (FMat.nonneg_iff.mp hs.nonneg)⟩

theorem step_nsmul (h : IsGrid J D) (hw : W ∈ D) (hi : i ∈ J) (n : ℕ) :
    W + n • (2 • i.sq) ∈ D := by
  induction n with
  | zero => simpa
  | succ n ih => rw [succ_nsmul, ← add_assoc]; exact h.step ih hi

theorem step_sum (h : IsGrid J D) (hw : W ∈ D) (hs : I ⊆ J) (n : Axis → ℕ) :
    W + ∑ i ∈ I, n i • (2 • i.sq) ∈ D := by
  induction I using Finset.induction with
  | empty => simpa
  | @insert i I hi ih =>
    rw [Finset.sum_insert hi, add_comm (_ • _), ← add_assoc]
    obtain ⟨hi', hs'⟩ := Finset.insert_subset_iff.mp hs
    exact h.step_nsmul (ih hs') hi' _

theorem step_proj (h : IsGrid J D) (hw : W ∈ D) (n : ℕ) :
    W + n • (2 • projW J) ∈ D := by
  rw [← sum_sq, Finset.smul_sum, Finset.smul_sum]
  exact h.step_sum hw (I := J) (fun _ => id) (fun _ => n)

end IsGrid

end OAI.NumberTheory.BSD

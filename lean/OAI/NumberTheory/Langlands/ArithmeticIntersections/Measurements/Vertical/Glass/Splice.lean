module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Glass.Pane
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Literal.Iso

/-!
Row permutations for feedback. Remove a zone, replace by a zone of
another cap, and give the old zone to the gate.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Glass

open OC Oscillator Literal Filter

variable {p : ℕ} [Fact p.Prime] {s : Scale} {N L : Type}

/-- Shuffle the new zone into the bank, giving old zone to gate. -/
private theorem braid {A A' U O Z : Bundle s} (G : Bundle s)
    (old : Iso A (U ⊗ᵦ O)) (new : Iso A' (U ⊗ᵦ Z)) :
    ∃ e : Iso ((A ⊗ᵦ G) ⊗ᵦ Z) (A' ⊗ᵦ G ⊗ᵦ O),
    (∀ k, (e.slot.symm (.inr k)).isLeft) ∧
    ∀ i a g z,
      new.row i (e.row i ((a,g),z)).1 = ((old.row i a).1,z) ∧
      (e.row i ((a,g),z)).2 = (g,(old.row i a).2) := by
  -- A G Z → A Z G
  let f {X Y W : Bundle s} : Iso ((X ⊗ᵦ Y) ⊗ᵦ W) ((X ⊗ᵦ W) ⊗ᵦ Y) :=
    (Iso.assoc ..).trans (((Iso.refl X).pair (Iso.comm ..)).trans (Iso.assoc ..).symm)
  let h : Iso (A ⊗ᵦ Z) (A' ⊗ᵦ O) :=
    (old.pair (.refl _)).trans (f.trans (new.symm.pair (.refl _)))
  refine ⟨f.trans ((h.pair (.refl _)).trans (f.trans (Iso.assoc ..))), ?_, ?_⟩
  · intro; rfl
  · intros; exact ⟨Equiv.apply_symm_apply ..,rfl⟩

private def slots {S T : Finset Var} (h : S ⊆ T) :
    (↥(T \ S : Finset Var) ⊕ S) ≃ T :=
  (Frame.unionEquiv Finset.sdiff_disjoint).trans
    (Equiv.subtypeEquiv (.refl _) (by rw [Finset.sdiff_union_of_subset h]; exact fun _ ↦ Iff.rfl))

private theorem splitZone (f : Frame s) (M : Osc p L) (d : Penalty) (low : Bool)
    (S : Finset Var) (h : S ⊆ M.dom)
    (a b n : Var → ℕ)
    (ha : ∀ o ∈ M.dom \ S, n o = a o)
    (hb : ∀ o ∈ S, n o = b o) :
    ∃ e : Iso (f.ports M d n low)
      (zone f M d low (M.dom \ S) a ⊗ᵦ zone f M d low S b),
      ∀ i x,
        f.foot _ _ _ (e.row i x).1 = keep (M.dom \ S) (f.foot _ _ _ x) ∧
        f.foot _ _ _ (e.row i x).2 = keep S (f.foot _ _ _ x) := by
  let e := mkIso (f.ports M d n low)
    (zone f M d low (M.dom \ S) a ⊗ᵦ zone f M d low S b)
    (slots h) (by rintro (_|_) <;> rfl) (by rintro (_|_) <;> rfl)
    (fun i ↦ Sum.rec
      (fun o ↦ finCongr (congrArg (fun k => k * f.k i + 1) (ha o o.2)))
      (fun o ↦ finCongr (congrArg (fun k => k * f.k i + 1) (hb o o.2))))
    (by rintro _ (_|_) <;> exact fun _ ↦ rfl)
  refine ⟨e, ?_⟩
  intro i x
  constructor
  · ext o
    rw [f.foot_apply, keep_apply]
    by_cases ho : o ∈ M.dom \ S
    · rw [dite_eq_left ho, ite_eq_left ho, f.foot_apply, dite_eq_left (Finset.mem_sdiff.mp ho).1]
      rfl
    · rw [dite_eq_right ho, ite_eq_right ho]
  · ext o
    rw [f.foot_apply, keep_apply]
    by_cases ho : o ∈ S
    · rw [dite_eq_left ho, ite_eq_left ho, f.foot_apply, dite_eq_left (h ho)]
      rfl
    · rw [dite_eq_right ho, ite_eq_right ho]

namespace Pane

variable (P : Pane) (f : Frame s) (M : Osc p L) (d : Penalty) (c : Caps)

/-- Active-side row permutation, expressed via footprints. -/
theorem active (h : P.bank ⊆ M.dom) (G : Bundle s) :
    ∃ e : Iso ((f.ports M d (P.old c) P.low ⊗ᵦ G) ⊗ᵦ P.band f M d P.new)
        (f.ports M d (P.raised (P.old c)) P.low ⊗ᵦ G ⊗ᵦ P.band f M d (P.old c)),
      (∀ k, (e.slot.symm (.inr k)).isLeft) ∧
      ∀ i x g z,
        let x' := e.row i ((x,g),z)
        f.foot _ _ _ x'.1 = put P.bank (f.foot _ _ _ x) (P.index f z) ∧
        x'.2.1 = g ∧ f.foot _ _ _ x'.2.2 = keep P.bank (f.foot _ _ _ x) := by
  obtain ⟨u,hu⟩ := splitZone f M d P.low _ h (P.old c) (P.old c) (P.old c)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  obtain ⟨v,hv⟩ := splitZone f M d P.low _ h (P.old c) P.new (P.raised (P.old c))
    (fun o ho ↦ ite_eq_right (Finset.mem_sdiff.mp ho).2) (fun _ ho ↦ ite_eq_left ho)
  obtain ⟨e,he,he'⟩ := braid G u v
  refine ⟨e,he,?_⟩
  intro i x g z
  obtain ⟨e₁,e₂⟩ := he' i x g z
  dsimp only
  rw [e₂]
  refine ⟨?_,rfl,(hu i x).2⟩
  have H := hv i (e.row i ((x,g),z)).1
  rw [e₁] at H
  ext o
  rw [put_apply]
  by_cases ho : o ∈ P.bank
  · rw [ite_eq_left ho]
    simpa only [keep_apply, ite_eq_left ho, index] using DFunLike.congr_fun H.2.symm o
  rw [ite_eq_right ho]
  by_cases h' : o ∈ M.dom
  · simpa only [keep_apply, ite_eq_left (Finset.mem_sdiff.mpr ⟨h',ho⟩)] using
      DFunLike.congr_fun (H.1.symm.trans (hu i x).1) o
  · simp [Frame.foot_apply,h']

end Pane
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Glass

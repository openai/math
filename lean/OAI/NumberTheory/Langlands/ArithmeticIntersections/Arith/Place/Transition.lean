module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Line
public import OAI.NumberTheory.Langlands.AFExact
public import OAI.NumberTheory.Langlands.AcReassociation

/-!
# Transitions and shift isomorphisms at a place
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place

open scoped Ac

variable {R : Arith} (v : Place R) {X Y : R.C} {a b c : ℝ}

theorem shift_obj (a : ℝ) (X : R.C) : v.shift a X = X ⊗ₒ v.line a := rfl

theorem shift_map (a : ℝ) (f : Mor X Y) :
    (v.shift a).map f = f ▷ₐ v.line a := rfl

theorem shift_exact (a : ℝ) : (v.shift a).Exact :=
  (R.exact_left' (v.line a) IsBundle.detectInto).of_iso
    ⟨tBraid (v.line a), fun f => tBraid_nat (aid (v.line a)) f⟩

theorem trans_def (a b : ℝ) (X : R.C) :
    v.trans a b X = X ◁ₐ v.step a b := rfl

@[simp] theorem trans_self (a : ℝ) (X : R.C) :
    v.trans a a X = aid _ := by
  change X ◁ₐ v.step a a = aid (X ⊗ₒ v.line a)
  rw [v.step_self, tMap_aid]

theorem trans_seq_trans (h : a ≤ b) (k : b ≤ c) (X : R.C) :
    v.trans a b X ≫ₐ v.trans b c X = v.trans a c X := by
  change X ◁ₐ v.step a b ≫ₐ X ◁ₐ v.step b c = X ◁ₐ v.step a c
  rw [← wl_seq, v.step_seq_step h k]

theorem trans_nat (a b : ℝ) (f : Mor X Y) :
    (v.shift a).map f ≫ₐ v.trans a b Y = v.trans a b X ≫ₐ (v.shift b).map f :=
  (wr_seq_wl f _).trans (wl_seq_wr f _).symm

theorem trans_tensor (a b : ℝ) (X Y : R.C) :
    v.trans a b (X ⊗ₒ Y) ≫ₐ (tAssoc X Y _).hom =
      (tAssoc X Y _).hom ≫ₐ X ◁ₐ v.trans a b Y := by
  have h := tAssoc_nat (aid X) (aid Y) (v.step a b)
  rw [tMap_aid] at h
  exact h

theorem shiftUnit_nat (f : Mor X Y) :
    (v.shift 0).map f ≫ₐ (v.shiftUnit Y).hom = (v.shiftUnit X).hom ≫ₐ f := by
  have k (g : Mor (v.line 0) (tUnit R.C)) :
      f ▷ₐ v.line 0 ≫ₐ Y ◁ₐ g ≫ₐ (tRUnit Y).hom =
        (X ◁ₐ g ≫ₐ (tRUnit X).hom) ≫ₐ f := by
    rw [raₐ% (wr_seq_wl f g), Mor.seq_assoc, ← tRUnit_nat,
      raₐ% (wl_seq_wr f g)]
  exact k v.lineUnit.hom

private theorem shiftMul_total {a' b' c' : ℝ}
    (h : a + b = c) (h' : a' + b' = c') (f : Mor X Y)
    (g : Mor (v.line a) (v.line a')) (k : Mor (v.line b) (v.line b'))
    (l : Mor (v.line c) (v.line c'))
    (comm : g ⊗ₐ k ≫ₐ (v.lineMul h').hom = (v.lineMul h).hom ≫ₐ l) :
    (f ⊗ₐ g) ⊗ₐ k ≫ₐ
          (tAssoc Y _ _).hom ≫ₐ Y ◁ₐ (v.lineMul h').hom =
      ((tAssoc X _ _).hom ≫ₐ X ◁ₐ (v.lineMul h).hom) ≫ₐ f ⊗ₐ l := by
  rw [raₐ% (tAssoc_nat f g k), Mor.seq_assoc, tMap_seq_tMap, tMap_seq_tMap,
    Mor.seq_aid, Mor.aid_seq, comm]

theorem shiftMul_nat (h : a + b = c) (f : Mor X Y) :
    (v.shift b).map ((v.shift a).map f) ≫ₐ (v.shiftMul h Y).hom =
      (v.shiftMul h X).hom ≫ₐ (v.shift c).map f :=
  v.shiftMul_total h h f (aid _) (aid _) (aid _) (by simp)

/-- Move in the first index. -/
theorem shift_trans {a' c' : ℝ} (h : a + b = c) (h' : a' + b = c')
    (ha : a ≤ a') (X : R.C) :
    (v.shift b).map (v.trans a a' X) ≫ₐ (v.shiftMul h' X).hom =
      (v.shiftMul h X).hom ≫ₐ v.trans c c' X :=
  v.shiftMul_total h h' (aid X) (v.step a a') (aid _) (v.step c c')
    (by simpa using v.step_tensor_step h h' ha le_rfl)

/-- Move in the second index. -/
theorem trans_shift {b' c' : ℝ} (h : a + b = c) (h' : a + b' = c')
    (hb : b ≤ b') (X : R.C) :
    v.trans b b' (v.shift a X) ≫ₐ (v.shiftMul h' X).hom =
      (v.shiftMul h X).hom ≫ₐ v.trans c c' X := by
  have ht := v.shiftMul_total h h' (aid X) (aid _) (v.step b b') (v.step c c')
    (by simpa using v.step_tensor_step h h' le_rfl hb)
  rw [tMap_aid] at ht
  exact ht

noncomputable def shiftUnitIso : AI (v.shift 0) (AF.id R.C) :=
  ⟨v.shiftUnit, v.shiftUnit_nat⟩

noncomputable def shiftMulIso (h : a + b = c) :
    AI ((v.shift a).seq (v.shift b)) (v.shift c) :=
  ⟨v.shiftMul h, v.shiftMul_nat h⟩

noncomputable def shiftCancel (a : ℝ) :
    AI ((v.shift a).seq (v.shift (-a))) (AF.id R.C) :=
  (v.shiftMulIso (add_neg_cancel a)).trans v.shiftUnitIso

theorem shift_faithful (a : ℝ) : (v.shift a).Faithful :=
  ((AF.Faithful.id _).of_iso (v.shiftCancel a).symm).of_seq

theorem shift_full (a : ℝ) : (v.shift a).Full :=
  ((AF.Full.id _).of_iso (v.shiftCancel a).symm).of_seq (v.shift_faithful _)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place

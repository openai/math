module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Literal.Bundle

/-!
# Row reconfiguration helpers
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Literal

open OC
variable {s : Scale} {A B C D : Bundle s}

namespace Route

lemma grades (r : Route A B) : A.grade = B.grade := by
  unfold Bundle.grade
  rw [← finsum_comp_equiv r.slot]
  exact finsum_congr r.grade

def refl (A : Bundle s) : Route A A where
  slot := .refl _
  grade _ := rfl
  time _ := rfl
  wire _ _ := id
  row _ := id
  reads _ _ _ := rfl

def trans (r : Route A B) (t : Route B C) : Route A C where
  slot := t.slot.trans r.slot
  grade _ := (r.grade _).trans (t.grade _)
  time _ := (r.time _).trans (t.time _)
  wire k i := t.wire k i ∘ r.wire k (t.slot i)
  row k := t.row k ∘ r.row k
  reads k a i := by simp [t.reads, r.reads]

def pair (r : Route A C) (t : Route B D) : Route (A ⊗ᵦ B) (C ⊗ᵦ D) where
  slot := .sumCongr r.slot t.slot
  grade := Sum.rec r.grade t.grade
  time := Sum.rec r.time t.time
  wire k := Sum.rec (r.wire k) (t.wire k)
  row k := Prod.map (r.row k) (t.row k)
  reads k a := Sum.rec (r.reads k a.1) (t.reads k a.2)

def rescore (A : Bundle s) (c) : Route (A.rescore c) A where
  slot := .refl _
  grade _ := rfl
  time _ := rfl
  wire _ _ := id
  row _ := id
  reads _ _ _ := rfl

end Route

namespace Iso

def route (e : Iso A B) : Route A B where
  slot := e.slot
  grade := e.grade
  time := e.time
  wire k i := e.wire k i
  row k := e.row k
  reads := e.reads

lemma grades (e : Iso A B) : A.grade = B.grade := e.route.grades

def refl (A : Bundle s) : Iso A A where
  slot := .refl _
  grade _ := rfl
  time _ := rfl
  wire _ _ := .refl _
  row _ := .refl _
  reads _ _ _ := rfl
  score _ _ := rfl

def trans (e : Iso A B) (f : Iso B C) : Iso A C where
  slot := f.slot.trans e.slot
  grade _ := (e.grade _).trans (f.grade _)
  time _ := (e.time _).trans (f.time _)
  wire k i := (e.wire k (f.slot i)).trans (f.wire k i)
  row k := (e.row k).trans (f.row k)
  reads k a i := by simp [f.reads, e.reads]; rfl
  score _ _ := (f.score ..).trans (e.score ..)

/-- Extending a tentative inverse row map. -/
theorem symm_aux (e : Iso A B) (k) (j : A.Slot) (i : B.Slot)
    (h : e.slot i = j) :
    ∃ w : (B.wire i).basis k ≃ (A.wire j).basis k, ∀ b,
      A.tuple k ((e.row k).symm b) j = w (B.tuple k b i) := by
  subst j
  refine ⟨(e.wire k i).symm, fun b => (e.wire k i).eq_symm_apply.mpr ?_⟩
  rw [← e.reads, Equiv.apply_symm_apply]

def symm (e : Iso A B) : Iso B A where
  slot := e.slot.symm
  grade _ := by rw [← e.grade, Equiv.apply_symm_apply]
  time _ := by rw [← e.time, Equiv.apply_symm_apply]
  wire k i := (e.symm_aux k i _ (e.slot.apply_symm_apply i)).choose
  row k := (e.row k).symm
  reads k b i := (e.symm_aux k i _ (e.slot.apply_symm_apply i)).choose_spec b
  score _ _ := by rw [← e.score, Equiv.apply_symm_apply]

def pair (e : Iso A C) (f : Iso B D) : Iso (A ⊗ᵦ B) (C ⊗ᵦ D) where
  slot := .sumCongr e.slot f.slot
  grade := Sum.rec e.grade f.grade
  time := Sum.rec e.time f.time
  wire k := Sum.rec (e.wire k) (f.wire k)
  row k := .prodCongr (e.row k) (f.row k)
  reads k a := Sum.rec (e.reads k a.1) (f.reads k a.2)
  score _ _ := by
    rw [Bundle.score_pair, Bundle.score_pair]
    exact congrArg₂ (· + ·) (e.score ..) (f.score ..)

def comm (A B : Bundle s) : Iso (A ⊗ᵦ B) (B ⊗ᵦ A) where
  slot := .sumComm ..
  grade := by rintro (_|_) <;> rfl
  time := by rintro (_|_) <;> rfl
  wire _ := Sum.rec (fun _ => .refl _) (fun _ => .refl _)
  row _ := .prodComm ..
  reads _ _ := by rintro (_|_) <;> rfl
  score _ _ := by rw [Bundle.score_pair, Bundle.score_pair]; exact add_comm ..

def assoc (A B C : Bundle s) : Iso ((A ⊗ᵦ B) ⊗ᵦ C) (A ⊗ᵦ B ⊗ᵦ C) where
  slot := (Equiv.sumAssoc ..).symm
  grade := by rintro (_|_|_) <;> rfl
  time := by rintro (_|_|_) <;> rfl
  wire _ := Sum.rec (fun _ => .refl _) (Sum.rec (fun _ => .refl _) (fun _ => .refl _))
  row _ := .prodAssoc ..
  reads _ _ := by rintro (_|_|_) <;> rfl
  score _ _ := by simp only [Bundle.score_pair]; exact (add_assoc ..).symm

def right (A : Bundle s) : Iso (A ⊗ᵦ .one) A where
  slot := (Equiv.sumEmpty A.Slot Empty).symm
  grade _ := rfl
  time _ := rfl
  wire _ _ := .refl _
  row _ := .prodPUnit ..
  reads _ _ _ := rfl
  score _ _ := by rw [Bundle.score_pair, Bundle.score_one, add_zero]; rfl

def left (A : Bundle s) : Iso (.one ⊗ᵦ A) A :=
  (comm ..).trans (right A)

end Iso

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Literal

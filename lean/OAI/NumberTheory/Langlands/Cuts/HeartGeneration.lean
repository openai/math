module

public import OAI.NumberTheory.Langlands.HeartDef
public import OAI.NumberTheory.Langlands.IsCharge
import OAI.NumberTheory.Langlands.PriceCuts
import OAI.NumberTheory.Langlands.TriCat.TriShift

/-!
# Generation by hearts

Every object is built from a given heart by shifts and extensions
(along cut triangles).

-/

public section

namespace OAI.NumberTheory.Langlands.Cuts

variable {C : TriCat.{0}} (P : Cuts C)

lemma heart_induction {R : C → Prop} (p)
    (base : ∀ X : P.heart p, R X.1)
    (susp : ∀ ⦃X Y⦄, C.susp X Y → (R X ↔ R Y))
    (ext : ∀ q A X B, P.IsCut q A X B → R A → R B → R X)
    (X : C) : R X := by
  have band (n : ℤ) : ∀ Y, P.Ioc (p+n) (p+n+1) Y → R Y := by
    revert n
    refine TriCat.shift_ind ?_ ?_
    · intro Y h
      exact base ⟨Y,by simpa using h⟩
    · intro i
      rw [Int.cast_add, Int.cast_one, ← add_assoc]
      constructor
      · intro ih Y h
        obtain ⟨Z,s⟩ := C.exists_loop Y
        exact (susp s).mp (ih Z ⟨(P.high_susp s).mp h.1,(P.low_susp s).mp h.2⟩)
      · intro ih Y h
        obtain ⟨Z,s⟩ := C.exists_susp Y
        exact (susp s).mpr (ih Z ⟨(P.high_susp s).mpr h.1,(P.low_susp s).mpr h.2⟩)
  refine P.induction (δ := 1) one_pos ?_ ext X
  intro a b Y _ w h
  let n := ⌊a-p⌋
  have le : (n:ℝ) ≤ a-p := Int.floor_le _
  have lt : a-p < n+1 := Int.lt_floor_add_one _
  have k := P.cut (p+n+1) Y
  obtain ⟨u,l⟩ := k.ioc h
  refine ext _ _ _ _ k (band (n+1) _ ?_) (band n _ ⟨P.high_mono l.1 (by linarith),l.2⟩)
  rw [Int.cast_add, Int.cast_one, ← add_assoc]
  exact ⟨u.1,P.low_mono u.2 (by linarith)⟩

lemma charge_ext_heart (p) {A : Type*} [AddCommGroup A] {U W : C → A}
    (u : IsCharge U) (w : IsCharge W)
    (e : ∀ X : P.heart p, U X.1 = W X.1) :
    U = W := by
  funext X
  refine P.heart_induction (R := fun Y => U Y = W Y) p e ?_ ?_ X
  · intro X Y s
    rw [u.susp s,w.susp s,neg_inj]
  · intro _ _ _ _ t a b
    rw [u t.ext,w t.ext,a,b]

end OAI.NumberTheory.Langlands.Cuts

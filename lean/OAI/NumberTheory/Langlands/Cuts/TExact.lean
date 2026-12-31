module

public import OAI.NumberTheory.Langlands.Heart
public import OAI.NumberTheory.Langlands.TriCat.TriShift
import OAI.NumberTheory.Langlands.PriceCuts
import OAI.NumberTheory.Langlands.Cuts.IntegralEuler

/-! # Exact functors on hearts -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Cuts

open CategoryTheory Limits

variable {C D : TriCat.{0}}

section

variable (P : Cuts C)

/-- Extension induction on shifted hearts (arbitrary predicate). -/
lemma by_hearts {R : C → Prop} (p)
    (base : ∀ (n : ℤ) (X : P.heart p) {Y}, (C.shift X.1 n ≅ Y) → R Y)
    (ext : ∀ q A X B, P.IsCut q A X B → R A → R B → R X)
    (X : C) : R X := by
  -- Similar to heart_induction, but no shift-stability needed
  have band (n : ℤ) (Y) (h : P.Ioc (p+n) (p+n+1) Y) : R Y := by
    have x := (P.high_shift_int (-n)).mpr h.1
    have y := (P.low_shift_int (-n)).mpr h.2
    rw [Int.cast_neg, add_neg_cancel_right] at x
    rw [Int.cast_neg, add_right_comm _ 1, add_neg_cancel_right] at y
    have t := C.shift_add Y (-n) n
    rw [neg_add_cancel, C.shift_zero] at t
    exact base n ⟨_,x,y⟩ t.some.symm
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

lemma by_high {R : C → Prop} (p) (k : ℤ)
    (base : ∀ (n : ℤ), k ≤ n → ∀ (X : P.heart p) {Y}, (C.shift X.1 n ≅ Y) → R Y)
    (zero : ∀ Y, IsZero Y → R Y)
    (ext : ∀ q A X B, P.IsCut q A X B → R A → R B → R X)
    {X : C} : P.High (p+k) X → R X := by
  refine P.by_hearts (R := fun Y => P.High (p+k) Y → R Y) p ?_ ?_ X
  · intro n Y Z e h
    by_cases kn : k ≤ n
    · exact base n kn Y e
    · have hnk : (n : ℝ)+1 ≤ k := by exact_mod_cast (show n+1 ≤ k by omega)
      exact zero _ (P.isZero h (P.low_iso (P.low_mono
        ((P.low_shift_int n).mpr Y.2.2) (by linarith)) e))
  · intro q A X B t a b h
    exact ext _ _ _ _ t (a (t.high_of_high h).1) (b (t.high_of_high h).2)

lemma by_low {R : C → Prop} (p) (k : ℤ)
    (base : ∀ (n : ℤ), n < k → ∀ (X : P.heart p) {Y}, (C.shift X.1 n ≅ Y) → R Y)
    (zero : ∀ Y, IsZero Y → R Y)
    (ext : ∀ q A X B, P.IsCut q A X B → R A → R B → R X)
    {X : C} : P.Low (p+k) X → R X := by
  refine P.by_hearts (R := fun Y => P.Low (p+k) Y → R Y) p ?_ ?_ X
  · intro n Y Z e h
    by_cases nk : n < k
    · exact base n nk Y e
    · exact zero _ (P.isZero (P.high_iso (P.high_mono
        ((P.high_shift_int n).mpr Y.2.1) (by gcongr; omega)) e) h)
  · intro q A X B t a b h
    exact ext _ _ _ _ t (a (t.low_of_low h).1) (b (t.low_of_low h).2)

end

/-- An exact functor preserving the chosen hearts. -/
structure TExact (P : Cuts C) (p : ℝ) (Q : Cuts D) (q : ℝ) (F : C ⥤ D) : Prop where
  exact : TriCat.Exact F
  band ⦃X⦄ : P.Ioc p (p+1) X → Q.Ioc q (q+1) (F.obj X)

namespace TExact

variable {P : Cuts C} {Q : Cuts D} {p q : ℝ} {F : C ⥤ D}
variable (h : TExact P p Q q F) {X : C}

include h

lemma high_n (k : ℤ) : P.High (p+k) X → Q.High (q+k) (F.obj X) := by
  refine P.by_high (R := fun Y => Q.High (q+k) (F.obj Y)) p k ?_ ?_ ?_
  · intro n kn Y Z e
    exact Q.high_iso (Q.high_mono ((Q.high_shift_int n).mpr (h.band Y.2).1)
      (by gcongr)) ((h.exact.shift _ _).some.symm ≪≫ F.mapIso e)
  · intro Y y; exact Q.high_zero _ (h.exact.isZero y)
  · intro t A X B u; exact Q.high_ext (u.ext.map h.exact)

lemma low_n (k : ℤ) : P.Low (p+k) X → Q.Low (q+k) (F.obj X) := by
  refine P.by_low (R := fun Y => Q.Low (q+k) (F.obj Y)) p k ?_ ?_ ?_
  · intro n nk Y Z e
    have hnk : (n:ℝ)+1 ≤ k := by exact_mod_cast (show n+1 ≤ k by omega)
    exact Q.low_iso (Q.low_mono ((Q.low_shift_int n).mpr (h.band Y.2).2)
      (by linarith)) ((h.exact.shift _ _).some.symm ≪≫ F.mapIso e)
  · intro Y y; exact Q.low_zero _ (h.exact.isZero y)
  · intro t A X B u; exact Q.low_ext (u.ext.map h.exact)

lemma high : P.High p X → Q.High q (F.obj X) := by simpa using h.high_n (X := X) 0
lemma low : P.Low p X → Q.Low q (F.obj X) := by simpa using h.low_n (X := X) 0
lemma high1 : P.High (p+1) X → Q.High (q+1) (F.obj X) := by simpa using h.high_n (X := X) 1
lemma low1 : P.Low (p+1) X → Q.Low (q+1) (F.obj X) := by simpa using h.low_n (X := X) 1

variable [F.Additive]

@[instance_reducible]
def heart : AF (P.heart p) (Q.heart q) where
  obj X := ⟨_, h.band X.2⟩
  map f := .heart (F.map f.unheart)
  map_aid X := F.map_id X.1
  map_seq f g := F.map_comp f.unheart g.unheart
  map_add f g := F.map_add (f := f.unheart) (g := g.unheart)

lemma heart_exact : h.heart.Exact :=
  fun _ _ _ _ _ e => shortExact_iff.mpr (h.exact (shortExact_iff.mp e))

end TExact
end OAI.NumberTheory.Langlands.Cuts

module

public import OAI.NumberTheory.Langlands.EN.ReadLine
public import OAI.NumberTheory.Langlands.EN.CapDefs

/-!
# Emissions and caps on reading lines

At nonnegative times. Includes the end of Paper 7
`Wv:gates:caps` (unit-time reading on an additive quotient).
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.EN

open Lab

variable {K : LabelKit} {A C D : Lab K} {B : ALab K}

section Quotient

/-- A reading of an additive quotient (property of the partition). -/
def IsQuotient (B : ALab K) (p : Piece B.lab D) : Prop :=
  ∀ a b c : B, p (a+c) = p (b+c) ↔ p a = p b

lemma IsQuotient.of_add (B E : ALab K) (p : Piece B.lab E.lab)
    (h : ∀ a b : B, p (a+b) = (p a : E) + (p b : E)) :
    IsQuotient B p := by
  intro a b c
  rw [h, h, add_left_inj]

lemma isQuotient_all (B : ALab K) : IsQuotient B (.all B.lab) :=
  .of_add B B _ (fun _ _ => rfl)

lemma isQuotient_empty (B : ALab K) : IsQuotient B (.empty B.lab) :=
  fun _ _ _ => Iff.rfl

variable {q : Piece B.lab D}

lemma IsQuotient.add_eq (h : IsQuotient B q) (x : B) {a b : B} (e : q a = q b) :
    q (x+a) = q (x+b) := by
  rw [add_comm x, add_comm x]
  exact (h ..).mpr e

lemma IsQuotient.add_iff (h : IsQuotient B q) (x y : B) {a b : B} (e : q a = q b) :
    q (x+a) = q (y+b) ↔ q x = q y := by
  rw [h.add_eq x e]
  exact h ..

lemma IsQuotient.neg (h : IsQuotient B q) (a b : B) :
    q (-a) = q (-b) ↔ q a = q b := by
  rw [← h _ _ (a+b), neg_add_cancel_left, add_comm a b, neg_add_cancel_left, eq_comm]

lemma IsQuotient.kernel (h : IsQuotient B q) (a b : B) :
    q a = q b ↔ q (a-b) = q (0 : B) := by
  rw [← h _ _ (-b), add_neg_cancel, sub_eq_add_neg]

end Quotient

section

variable (G : Geo K)

lemma emit_readLine (p : Piece A C) (B : ALab K) (q : Piece B.lab D) (hq : IsQuotient B q)
    (f : Map A B.lab) (hf : ∀ a b, p a = p b → q (f a) = q (f b))
    {t : ℝ} (ht : 0 ≤ t) :
    Emit B f (readLine G p t) (readLine G q t) := by
  rw [Emit, ← readLine_prod]
  refine push_readLine G _ _ _ (fun a b => ?_) ht
  simp only [Piece.prod_apply, shear_apply]
  rw [Prod.mk.injEq, Prod.mk.injEq]
  exact and_congr_right fun h => (hq.add_iff _ _ (hf _ _ h)).symm

lemma low_readLine (p : Piece A C) (B : ALab K) (f : Map A B.lab)
    {t : ℝ} (ht : 0 ≤ t) :
    Low B f (readLine G p t) 0 := by
  rw [Low, anchor_zero, ← readLine_empty G B.lab t]
  exact emit_readLine G p B _ (isQuotient_empty B) _ (fun _ _ _ => rfl) ht

lemma low_value_readLine (p : Piece A C) (B : ALab K) (f : Map A B.lab)
    (hf : ∀ a b, p a = p b → f a = f b) {t : ℝ} (ht : 0 ≤ t) :
    Low B f (readLine G p t) t := by
  rw [Low, ← readLine_all]
  exact emit_readLine G p B _ (isQuotient_all B) f hf ht

lemma high_readLine (p : Piece A C) (s : Shift A B)
    (hs : ∀ a b c, p (s a c) = p (s b c) ↔ p a = p b)
    {t : ℝ} (ht : 0 ≤ t) :
    High s (readLine G p t) t := by
  rw [High, ← readLine_all, ← readLine_prod]
  refine push_readLine G _ _ _ ?_ ht
  rintro ⟨c,a⟩ ⟨d,b⟩
  simp only [Piece.prod_apply, Piece.all_apply, Shift.gate_apply]
  rw [Prod.mk.injEq, Prod.mk.injEq]
  exact and_congr_right (by rintro rfl; exact (hs ..).symm)

lemma high_kernel_readLine (p : Piece A C) (s : Shift A B)
    (hs : ∀ a b, p (s a b) = p a)
    {t : ℝ} (ht : 0 ≤ t) :
    High s (readLine G p t) 0 := by
  rw [High, anchor_zero, ← readLine_empty G B.lab t, ← readLine_prod]
  refine push_readLine G _ _ _ ?_ ht
  intro a b
  simp only [Piece.prod_apply, Shift.gate_apply, hs]

lemma caps_readLine (B : ALab K) (q : Piece B.lab D) (hq : IsQuotient B q)
    {t : ℝ} (ht : 0 ≤ t) :
    Caps B (readLine G q t) 0 t :=
  ⟨ht, low_readLine G _ _ _ ht, high_readLine G q (.reg B) hq ht⟩

lemma isEven_readLine (B : ALab K) (q : Piece B.lab D) (hq : IsQuotient B q)
    {t : ℝ} (ht : 0 ≤ t) :
    IsEven B (readLine G q t) :=
  push_readLine G (negGate B) q q (fun a b => (hq.neg a b).symm) ht

lemma emit_tag (p : Piece A C) (B : ALab K) (q : Piece B.lab D) (hq : IsQuotient B q)
    (f : Map A B.lab) (hf : ∀ a b, p a = p b → q (f a) = q (f b)) :
    Emit B f (tag G p) (tag G q) :=
  emit_readLine G p B q hq f hf zero_le_one

lemma caps_tag (B : ALab K) (q : Piece B.lab D) (hq : IsQuotient B q) :
    Caps B (tag G q) 0 1 :=
  caps_readLine G B q hq zero_le_one

lemma emit_tag_hom (A B : ALab K) (p : Piece A.lab C) (q : Piece B.lab D)
    (hp : IsQuotient A p) (hq : IsQuotient B q)
    (f : A.Hom B) (hf : ∀ a : A, p a = p (0 : A) → q (f a) = q (0 : B)) :
    Emit B f.toMap (tag G p) (tag G q) := by
  refine emit_tag G p B q hq _ ?_
  intro a b
  rw [hp.kernel, hq.kernel, f.toMap_apply, f.toMap_apply, ← map_sub]
  exact hf _

end

end OAI.NumberTheory.Langlands.EN

module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Linearize.WireCases
public import OAI.NumberTheory.Langlands.Row.RowIso
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Elim.Symbols

/-!
# Extending label operations to the zero wires

Only coherence is used, no order structure.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Linearize

open Elim
open scoped Ac

/-- Coherence portion of an LMS (labels on positive rows). -/
structure RowSym (C : Ac.{0}) [Tensor C] [Rows C] where
  Pt : Row C → Type
  [zero {A} : Zero (Pt A)]
  act {A B} : Row.Iso A B → Pt A → Pt B
  sum {A B} (h : Row.Same A B) : Pt A → Pt B → Pt h.sum
  mul {A B} : Pt A → Pt B → Pt (A * B)
  -- Coherence
  act_refl {A} (x : Pt A) : act (.refl A) x = x
  act_trans {A B D} (e : Row.Iso A B) (f : B.Iso D) (x : Pt A) :
    act (e.trans f) x = act f (act e x)
  act_zero {A B} (e : Row.Iso A B) : act e 0 = 0
  act_sum {A B D E} (e : Row.Iso A D) (f : Row.Iso B E) (h : A.Same B)
      (x : Pt A) (y : Pt B) :
    act (e.sum f h) (sum h x y) = sum (h.via e f) (act e x) (act f y)
  act_sumAssoc {A B D} (h : Row.Same A B) (k : B.Same D)
      (x : Pt A) (y : Pt B) (z : Pt D) :
    act (.sumAssoc h k) (sum (h.sumLeft k) (sum h x y) z) =
      sum (h.sumRight k) x (sum k y z)
  act_sumComm {A B} (h : Row.Same A B) (x : Pt A) (y : Pt B) :
    act (.sumComm h) (sum h x y) = sum h.symm y x
  sum_zero_zero {A B} (h : Row.Same A B) : sum h 0 0 = 0
  act_mul {A B D E} (e : Row.Iso A D) (f : Row.Iso B E)
      (x : Pt A) (y : Pt B) :
    act (e.mul f) (mul x y) = mul (act e x) (act f y)
  act_mulAssoc {A B D} (x : Pt A) (y : Pt B) (z : Pt D) :
    act (.mulAssoc ..) (mul (mul x y) z) = mul x (mul y z)
  act_mulComm {A B} (x : Pt A) (y : Pt B) :
    act (.mulComm ..) (mul x y) = mul y x
  act_oneMul {A} (x : Pt A) : act (.oneMul A) (mul 0 x) = x
  act_mulOne {A} (x : Pt A) : act (.mulOne A) (mul x 0) = x
  act_sumMul {A B D} (h : Row.Same A B) (x : Pt A) (y : Pt B) (z : Pt D) :
    act (.sumMul h D) (mul (sum h x y) z) = sum (h.mul .rfl) (mul x z) (mul y z)
  act_mulSum {A B D} (h : Row.Same B D) (x : Pt A) (y : Pt B) (z : Pt D) :
    act (.mulSum A h) (mul x (sum h y z)) =
      sum ((Row.Same.refl A).mul h) (mul x y) (mul x z)
  mul_zero_zero (A B) : mul (0 : Pt A) (0 : Pt B) = 0

attribute [instance] RowSym.zero

namespace RowSym

variable {C : Ac.{0}} [Tensor C] [Rows C] [Rows.Regular C]
  (S : RowSym C) {X Y Z X' Y' : C} {A B : Row C}

/-- Labels on all wires. -/

def Sym (X : C) : Type := ∀ A : Row C, A.obj = X → S.Pt A

instance : Zero (S.Sym X) := ⟨fun _ _ => 0⟩

omit [Rows.Regular C] in
theorem uniq (h : IsZeroA X) (x y : S.Sym X) : x = y := by
  funext A hA
  exact (A.not_isZero (hA.symm ▸ h)).elim

/-- Relative to any row. -/
def val (A : Row C) : S.Sym A.obj ≃ S.Pt A where
  toFun x := x A rfl
  invFun y := fun _ h => Row.obj_injective h ▸ y
  left_inv x := by
    funext B h
    obtain rfl := Row.obj_injective h
    rfl
  right_inv _ := rfl

@[simp] theorem val_zero (A : Row C) : S.val A 0 = 0 := rfl

def rowiso (A B : Row C) (e : IsoA A.obj B.obj) : A.Iso B :=
  ⟨e, A.same B⟩

def actX : IsoA X Y → S.Sym X → S.Sym Y :=
  wireCases X (fun _ _ _ _ => 0) fun A =>
  wireCases Y (fun _ _ _ _ => 0) fun B e x =>
    (S.val B).symm (S.act (rowiso A B e) (S.val A x))

def sumX : S.Sym X → S.Sym Y → S.Sym (bip X Y) :=
  wireCases X (fun _ h _ y => S.actX (inrIso h Y) y) fun A =>
  wireCases Y (fun _ h x _ => S.actX (inlIso A.obj h) x) fun B x y =>
    (S.val (A + B)).symm (S.sum (A.same B) (S.val A x) (S.val B y))

def mulX : S.Sym X → S.Sym Y → S.Sym (X ⊗ₒ Y) :=
  wireCases X (fun _ _ _ _ => 0) fun A =>
  wireCases Y (fun _ _ _ _ => 0) fun B x y =>
    (S.val (A * B)).symm (S.mul (S.val A x) (S.val B y))

theorem val_act (A B : Row C) (e : IsoA A.obj B.obj) (x : S.Sym A.obj) :
    S.val B (S.actX e x) = S.act (rowiso A B e) (S.val A x) := by
  simp [actX]

theorem val_sum (A B : Row C) (x : S.Sym A.obj) (y : S.Sym B.obj) :
    S.val (A + B) (S.sumX x y) = S.sum (A.same B) (S.val A x) (S.val B y) := by
  simp [sumX]

theorem val_mul (A B : Row C) (x : S.Sym A.obj) (y : S.Sym B.obj) :
    S.val (A * B) (S.mulX x y) = S.mul (S.val A x) (S.val B y) := by
  simp [mulX]

theorem sum_zeroL (h : IsZeroA X) (x : S.Sym X) (y : S.Sym Y) :
    S.sumX x y = S.actX (inrIso h Y) y := by
  rw [sumX, wireCases_zero _ _ h]

theorem sum_zeroR (h : IsZeroA Y) (x : S.Sym X) (y : S.Sym Y) :
    S.sumX x y = S.actX (inlIso X h) x := by
  cases X using wireCases with
  | zero _ k => exact S.uniq (h.of_iso (inrIso k Y).symm) ..
  | row A => rw [sumX, wireCases_obj, wireCases_zero _ _ h]

theorem actX_refl (x : S.Sym X) : S.actX (.refl X) x = x := by
  cases X using wireCases
  · exact S.uniq ‹_› ..
  rename_i A
  apply (S.val A).injective
  rw [val_act]
  exact S.act_refl _

theorem actX_trans (e : IsoA X Y) (f : IsoA Y Z) (x : S.Sym X) :
    S.actX (e.trans f) x = S.actX f (S.actX e x) := by
  cases Z using wireCases
  · exact S.uniq ‹_› ..
  rename_i D
  cases Y using wireCases
  · rename_i h
    exact (D.not_isZero (h.of_iso f.symm)).elim
  rename_i B
  cases X using wireCases
  · rename_i h
    exact (B.not_isZero (h.of_iso e.symm)).elim
  rename_i A
  apply (S.val D).injective
  rw [S.val_act A D, S.val_act B D, S.val_act A B]
  exact S.act_trans (rowiso A B e) (rowiso B D f) _

theorem actX_base (e : IsoA X Y) : S.actX e 0 = 0 := by
  cases Y using wireCases
  · exact S.uniq ‹_› ..
  rename_i B
  cases X using wireCases
  · rename_i h
    exact (B.not_isZero (h.of_iso e.symm)).elim
  rename_i A
  apply (S.val B).injective
  rw [S.val_act A B, val_zero, val_zero, act_zero]

theorem sumX_base (X Y : C) : S.sumX (X := X) (Y := Y) 0 0 = 0 := by
  cases X using wireCases
  · rw [S.sum_zeroL ‹_›, actX_base]
  cases Y using wireCases
  · rw [S.sum_zeroR ‹_›, actX_base]
  rename_i A B
  apply (S.val (A + B)).injective
  rw [val_sum, val_zero, val_zero, val_zero, sum_zero_zero]

theorem mulX_base (X Y : C) : S.mulX (X := X) (Y := Y) 0 0 = 0 := by
  cases X using wireCases
  · exact S.uniq (zeroTensor ‹_› Y) ..
  cases Y using wireCases
  · exact S.uniq (tensorZero _ ‹_›) ..
  rename_i A B
  apply (S.val (A * B)).injective
  rw [val_mul, val_zero, val_zero, val_zero, mul_zero_zero]

theorem actX_congr {e f : IsoA X Y} {x : S.Sym X} (h : e.hom = f.hom) :
    S.actX e x = S.actX f x := by rw [IsoA.ext h]

theorem sumX_iso (e : IsoA X X') (f : IsoA Y Y')
    (x : S.Sym X) (y : S.Sym Y) :
    S.sumX (S.actX e x) (S.actX f y) = S.actX (bip.iso e f) (S.sumX x y) := by
  cases X using wireCases
  · rename_i h
    rw [S.sum_zeroL (h.of_iso e.symm), S.sum_zeroL h, ← actX_trans, ← actX_trans]
    apply actX_congr
    simp [bip.iso, inrIso]
  cases Y using wireCases
  · rename_i h
    rw [S.sum_zeroR (h.of_iso f.symm), S.sum_zeroR h, ← actX_trans, ← actX_trans]
    apply actX_congr
    simp [bip.iso, inlIso]
  rename_i A B
  cases X' using wireCases
  · rename_i h
    exact (A.not_isZero (h.of_iso e)).elim
  cases Y' using wireCases
  · rename_i h
    exact (B.not_isZero (h.of_iso f)).elim
  rename_i A' B'
  apply (S.val (A' + B')).injective
  rw [val_sum, S.val_act A A', S.val_act B B', S.val_act (A + B), val_sum]
  exact (S.act_sum _ _ _ _ _).symm

theorem mulX_iso (e : IsoA X X') (f : IsoA Y Y')
    (x : S.Sym X) (y : S.Sym Y) :
    S.mulX (S.actX e x) (S.actX f y) = S.actX (e.tensor f) (S.mulX x y) := by
  cases X' using wireCases
  · exact S.uniq (zeroTensor ‹_› _) ..
  cases Y' using wireCases
  · exact S.uniq (tensorZero _ ‹_›) ..
  rename_i A' B'
  cases X using wireCases
  · rename_i h
    exact (A'.not_isZero (h.of_iso e.symm)).elim
  cases Y using wireCases
  · rename_i h
    exact (B'.not_isZero (h.of_iso f.symm)).elim
  rename_i A B
  apply (S.val (A' * B')).injective
  rw [val_mul, S.val_act A A', S.val_act B B', S.val_act (A * B), val_mul]
  exact (S.act_mul _ _ _ _).symm

theorem sumX_iso_left (e : IsoA X X') (x : S.Sym X) (y : S.Sym Y) :
    S.sumX (S.actX e x) y = S.actX (bip.iso e (.refl Y)) (S.sumX x y) := by
  simpa only [actX_refl] using S.sumX_iso e (.refl Y) x y

theorem sumX_iso_right (e : IsoA Y Y') (x : S.Sym X) (y : S.Sym Y) :
    S.sumX x (S.actX e y) = S.actX (bip.iso (.refl X) e) (S.sumX x y) := by
  simpa only [actX_refl] using S.sumX_iso (.refl X) e x y

theorem mulX_iso_left (e : IsoA X X') (x : S.Sym X) (y : S.Sym Y) :
    S.mulX (S.actX e x) y = S.actX (e.tensor (.refl Y)) (S.mulX x y) := by
  simpa only [actX_refl] using S.mulX_iso e (.refl Y) x y

theorem mulX_iso_right (e : IsoA Y Y') (x : S.Sym X) (y : S.Sym Y) :
    S.mulX x (S.actX e y) = S.actX ((IsoA.refl X).tensor e) (S.mulX x y) := by
  simpa only [actX_refl] using S.mulX_iso (.refl X) e x y

open bip

theorem sumX_swap (x : S.Sym X) (y : S.Sym Y) :
    S.actX (swap X Y) (S.sumX x y) = S.sumX y x := by
  cases X using wireCases
  · rename_i h
    rw [S.sum_zeroL h, S.sum_zeroR h, ← actX_trans]
    apply actX_congr
    apply ext_in <;> simp [swap, inrIso, inlIso]
  cases Y using wireCases
  · rename_i h
    rw [S.sum_zeroR h, S.sum_zeroL h, ← actX_trans]
    apply actX_congr
    apply ext_in <;> simp [swap, inrIso, inlIso]
  rename_i A B
  apply (S.val (B + A)).injective
  rw [val_sum, S.val_act (A + B), val_sum]
  exact S.act_sumComm _ _ _

theorem sumX_assoc (x : S.Sym X) (y : S.Sym Y) (z : S.Sym Z) :
    S.actX (assoc X Y Z) (S.sumX (S.sumX x y) z) = S.sumX x (S.sumX y z) := by
  cases X using wireCases
  · rename_i h
    rw [S.sum_zeroL h, sumX_iso_left, ← actX_trans, S.sum_zeroL h]
    apply actX_congr
    apply ext_in
    · simp [assoc, iso, inrIso]
    · apply ext_in <;> simp [assoc, iso, inrIso]
  cases Y using wireCases
  · rename_i h
    rw [S.sum_zeroR h, S.sum_zeroL h, sumX_iso_left, ← actX_trans, sumX_iso_right]
    apply actX_congr
    apply ext_in
    · simp [assoc, iso, inrIso, inlIso]
    · apply ext_in <;> simp [assoc, iso, inrIso, inlIso]
  cases Z using wireCases
  · rename_i h
    rw [S.sum_zeroR h, S.sum_zeroR h, ← actX_trans, sumX_iso_right]
    apply actX_congr
    apply ext_in
    · simp [assoc, iso, inlIso]
    · apply ext_in <;> simp [assoc, iso, inlIso]
  rename_i A B D
  apply (S.val (A + (B + D))).injective
  rw [S.val_act (A + B + D), val_sum, val_sum, val_sum, val_sum]
  exact S.act_sumAssoc (A.same B) (B.same D) _ _ _

theorem mulX_comm (x : S.Sym X) (y : S.Sym Y) :
    S.actX (tBraid X Y) (S.mulX x y) = S.mulX y x := by
  cases X using wireCases
  · exact S.uniq (tensorZero _ ‹_›) ..
  cases Y using wireCases
  · exact S.uniq (zeroTensor ‹_› _) ..
  rename_i A B
  apply (S.val (B * A)).injective
  rw [val_mul, S.val_act (A * B), val_mul]
  exact S.act_mulComm _ _

theorem mulX_assoc (x : S.Sym X) (y : S.Sym Y) (z : S.Sym Z) :
    S.actX (tAssoc X Y Z) (S.mulX (S.mulX x y) z) = S.mulX x (S.mulX y z) := by
  cases X using wireCases
  · exact S.uniq (zeroTensor ‹_› _) ..
  cases Y using wireCases
  · exact S.uniq (tensorZero _ (zeroTensor ‹_› _)) ..
  cases Z using wireCases
  · exact S.uniq (tensorZero _ (tensorZero _ ‹_›)) ..
  rename_i A B D
  apply (S.val (A * (B * D))).injective
  rw [S.val_act (A * B * D), val_mul, val_mul, val_mul, val_mul]
  exact S.act_mulAssoc _ _ _

theorem mulX_lUnit (x : S.Sym X) :
    S.actX (tLUnit X) (S.mulX 0 x) = x := by
  cases X using wireCases
  · exact S.uniq ‹_› ..
  rename_i A
  apply (S.val A).injective
  rw [S.val_act (1 * A), val_mul, val_zero]
  exact S.act_oneMul _

theorem mulX_rUnit (x : S.Sym X) :
    S.actX (tRUnit X) (S.mulX x 0) = x := by
  cases X using wireCases
  · exact S.uniq ‹_› ..
  rename_i A
  apply (S.val A).injective
  rw [S.val_act (A * 1), val_mul, val_zero]
  exact S.act_mulOne _

theorem actX_bipIso (F : AF C C) (g : ∀ {X}, S.Sym X → S.Sym (F X))
    (nat : ∀ {X Y} (e : IsoA X Y) (x : S.Sym X),
      g (S.actX e x) = S.actX (F.iso e) (g x))
    (pos : ∀ (A B : Row C) (x : S.Sym A.obj) (y : S.Sym B.obj),
      S.actX (F.bipIso A.obj B.obj) (g (S.sumX x y)) = S.sumX (g x) (g y))
    (x : S.Sym X) (y : S.Sym Y) :
    S.actX (F.bipIso X Y) (g (S.sumX x y)) = S.sumX (g x) (g y) := by
  cases X using wireCases
  · rename_i h
    rw [S.sum_zeroL h, S.sum_zeroL (F.map_isZero h), nat, ← actX_trans]
    apply actX_congr
    exact F.bipIso_inr_hom _ _
  cases Y using wireCases
  · rename_i h
    rw [S.sum_zeroR h, S.sum_zeroR (F.map_isZero h), nat, ← actX_trans]
    apply actX_congr
    exact F.bipIso_inl_hom _ _
  exact pos ..

theorem actX_sumMul (x : S.Sym X) (y : S.Sym Y) (z : S.Sym Z) :
    S.actX ((tRight Z).bipIso X Y) (S.mulX (S.sumX x y) z) =
    S.sumX (S.mulX x z) (S.mulX y z) := by
  refine S.actX_bipIso (tRight Z) (fun a => S.mulX a z) (fun _ a => S.mulX_iso_left _ a z) ?_ x y
  cases Z using wireCases
  · rename_i h
    intro A B a b
    exact S.uniq ((tensorZero _ h).of_iso ((tRight _).bipIso _ _).symm) ..
  rename_i D
  intro A B a b
  apply (S.val (A * D + B * D)).injective
  erw [S.val_act ((A + B) * D), val_mul, val_sum, val_sum, val_mul, val_mul]
  exact S.act_sumMul (A.same B) _ _ _

theorem actX_mulSum (x : S.Sym X) (y : S.Sym Y) (z : S.Sym Z) :
    S.actX ((tLeft X).bipIso Y Z) (S.mulX x (S.sumX y z)) =
    S.sumX (S.mulX x y) (S.mulX x z) := by
  refine S.actX_bipIso (tLeft X) (fun a => S.mulX x a) (fun _ a => S.mulX_iso_right _ x a) ?_ y z
  cases X using wireCases
  · rename_i h
    intro A B a b
    exact S.uniq ((zeroTensor h _).of_iso ((tLeft _).bipIso _ _).symm) ..
  rename_i D
  intro A B a b
  apply (S.val (D * A + D * B)).injective
  erw [S.val_act (D * (A + B)), val_mul, val_sum, val_sum, val_mul, val_mul]
  exact S.act_mulSum (A.same B) _ _ _

/-- Extend to all wires. -/
def symbols : Symbols C where
  sym := S.Sym
  base _ := 0
  sum := S.sumX
  tensor := S.mulX
  Match e x y := S.actX e x = y
  sum_base := S.sumX_base
  tensor_base := S.mulX_base
  match_refl := S.actX_refl
  match_symm := by
    rintro _ _ _ _ _ rfl
    rw [← actX_trans, IsoA.self_trans_symm, actX_refl]
  match_trans h k := by rw [actX_trans, h, k]
  match_base := S.actX_base
  match_sum h k := by rw [← sumX_iso, h, k]
  match_tensor h k := by rw [← mulX_iso, h, k]
  match_swap := S.sumX_swap
  match_assoc := S.sumX_assoc
  match_tBraid := S.mulX_comm
  match_tAssoc := S.mulX_assoc
  match_tLUnit := S.mulX_lUnit
  match_tRUnit := S.mulX_rUnit
  match_bipIsoLeft := S.actX_mulSum
  match_bipIsoRight := S.actX_sumMul

/-- Label equivalence at a positive row. -/
def lab (A : Row C) : S.Pt A ≃ S.symbols.sym A.obj :=
  (S.val A).symm

theorem lab_zero (A : Row C) : S.lab A 0 = S.symbols.base _ :=
  (S.val A).symm_apply_eq.mpr (S.val_zero A).symm

theorem lab_match (e : A.Iso B) (x : S.Pt A) (y : S.Pt B) :
    S.symbols.Match e.toIsoA (S.lab A x) (S.lab B y) ↔ S.act e x = y := by
  change S.actX _ ((S.val A).symm x) = (S.val B).symm y ↔ _
  rw [Equiv.eq_symm_apply, S.val_act A B, Equiv.apply_symm_apply]
  exact Iff.rfl

theorem lab_sum (h : A.Same B) (x : S.Pt A) (y : S.Pt B) :
    S.lab h.sum (S.sum h x y) = S.symbols.sum (S.lab A x) (S.lab B y) := by
  change (S.val (A + B)).symm _ = S.sumX ((S.val A).symm x) ((S.val B).symm y)
  rw [Equiv.symm_apply_eq, val_sum, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

theorem lab_mul (x : S.Pt A) (y : S.Pt B) :
    S.lab _ (S.mul x y) = S.symbols.tensor (S.lab A x) (S.lab B y) := by
  change (S.val (A * B)).symm _ = S.mulX ((S.val A).symm x) ((S.val B).symm y)
  rw [Equiv.symm_apply_eq, val_mul, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

theorem match_inr (h : IsZeroA X) (x : S.symbols.sym X) (y : S.symbols.sym Y) :
    S.symbols.Match (inrIso h Y) y (S.symbols.sum x y) :=
  (S.sum_zeroL h x y).symm

theorem match_inl (h : IsZeroA Y) (x : S.symbols.sym X) (y : S.symbols.sym Y) :
    S.symbols.Match (inlIso X h) x (S.symbols.sum x y) :=
  (S.sum_zeroR h x y).symm

end RowSym

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Linearize

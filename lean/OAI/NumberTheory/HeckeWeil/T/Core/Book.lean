module
public import OAI.NumberTheory.HeckeWeil.T.Core.Local

/-!
# Unbundled rules

We often construct prices in stages. Separate pricing itself (`Book`),
basic `Rules`, and direct sum law (`Direct`).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.T

open OAI.NumberTheory.Transcendence Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis (View IsBlock soft)
open scoped Classical

variable {E K X Y : Type}

/-- Bare pricing data. -/
structure Book (E K : Type) where
  val {X : Type} [Finite X] (L : Layout E X) (T : X → K) : WithBot ℝ

lemma Book.ext {p q : Book E K}
    (h : ∀ {X : Type} [Finite X] (L : Layout E X) (T : X → K), p.val L T = q.val L T) : p = q := by
  have : @p.val = @q.val := by funext X _ L T; exact h L T
  cases p; cases q; congr

/-- Quote in ℝ (dummy zero for bottom). -/
def Book.real (p : Book E K) [Finite X] (L : Layout E X) (T) := (p.val L T).unbotD 0

/-- Quote for sparse tensor. -/
def Book.vval [Field K] (p : Book E K) [Finite X] (V : View E X) (T) :=
  p.val V.layout (V.expand T)

/-- Pull back by site map. -/
def Book.map {E' : Type} (p : Book E K) (f : E' → E) : Book E' K where
  val L T := p.val (L.map f) T

variable [Field K] [NormedAddCommGroup E]

/-- All rules except direct sum. -/
structure Rules (C : Tariff K) (p : Book E K) : Prop where
  val_eq_bot {X : Type} [Finite X] {L : Layout E X} {T : X → K} : p.val L T = ⊥ ↔ T = 0
  val_tmul {X Y : Type} [Finite X] [Finite Y] (L : Layout E X) (M : Layout E Y) (T U) :
    p.val (L.prod M) (tmul T U) = p.val L T + p.val M U
  val_smul {X : Type} [Finite X] (L : Layout E X) (a : K) (T) :
    p.val L (a • T) = C.scalar a + p.val L T
  val_mv {X Y : Type} [Finite X] [Finite Y] {L : Layout E X} {M : Layout E Y}
      {A : Matrix Y X K} (h : IsLocal L M A) (T) :
    p.val M (mv A T) ≤ p.val L T + C.feeOp A
  move {X Y : Type} [Finite X] [Finite Y] (L : Layout E Y) (a b : E) (T) :
    p.val ((Layout.atom b X).prod L) T ≤
      p.val ((Layout.atom a X).prod L) T + ↑(dist a b * Real.log (Nat.card X))

variable {C : Tariff K}

section Price
variable [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Direct sum rule. -/
structure Direct (C : Tariff K) (p : Book E K) : Prop where
  rule {X I : Type} [Finite X] [Fintype I] {s : Finset E} {L : Layout E X}
      {T : I → X → K} (hs : s.Nonempty) (hL : L.supp ⊆ s) (hT : IsBlock s L T) :
    p.val L (∑ i, T i) = soft (width s + C.c) (fun i => p.val L (T i))

/-- Bundle back up. -/
def Rules.price {p : Book E K} (h : Rules C p) (d : Direct C p) : Price E C where
  val := p.val
  val_eq_bot := h.val_eq_bot
  val_tmul := h.val_tmul
  val_smul := h.val_smul
  val_mv ha T := by rw [← Tariff.feeOp]; exact h.val_mv ha T
  direct := d.rule
  move := h.move

/-- Forget rules. -/
def Price.book (P : Price E C) : Book E K := ⟨P.val⟩

lemma Price.rules (P : Price E C) : Rules C P.book where
  val_eq_bot := P.val_eq_bot
  val_tmul := P.val_tmul
  val_smul := P.val_smul
  val_mv ha T := by rw [Tariff.feeOp]; exact P.val_mv ha T
  move := P.move

lemma Price.direct_book (P : Price E C) : Direct C P.book := ⟨P.direct⟩

@[simp] lemma Price.book_val (P : Price E C) [Finite X] (L : Layout E X) (T) :
    P.book.val L T = P.val L T := rfl

@[simp] lemma Price.book_real (P : Price E C) [Finite X] (L : Layout E X) (T) :
    P.book.real L T = P.real L T := rfl

@[simp] lemma Price.book_vval (P : Price E C) [Finite X] (V : View E X) (T) :
    P.book.vval V T = P.vval V T := rfl

end Price

variable [Finite X] [Finite Y]

lemma log_natCard_nonneg (I : Type) : 0 ≤ Real.log (Nat.card I) := by
  by_cases h : Nat.card I = 0
  · simp [h]
  exact Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h)

/-- Just charge mass, ignoring geometry. -/
def Tariff.massBook (C : Tariff K) (E : Type) : Book E K where
  val _ T := C.mass T

lemma Tariff.massRules (C : Tariff K) (E : Type) [NormedAddCommGroup E] :
    Rules C (C.massBook E) where
  val_eq_bot := C.mass_eq_bot
  val_tmul _ _ := C.mass_tmul
  val_smul _ := C.mass_smul
  val_mv _ T := C.mass_mv _ T
  move _ _ _ _ := le_add_of_nonneg_right
    (WithBot.coe_nonneg.mpr (mul_nonneg dist_nonneg (log_natCard_nonneg _)))

namespace Rules

variable {p : Book E K} (h : Rules C p)

include h

lemma map {F : Type} [NormedAddCommGroup F] {f : F → E}
    (hf : ∀ x y, dist (f x) (f y) ≤ dist x y) : Rules C (p.map f) where
  val_eq_bot := h.val_eq_bot
  val_tmul _ _ _ _ := by simp only [Book.map, Layout.map_prod, h.val_tmul]
  val_smul _ := h.val_smul _
  val_mv ha := h.val_mv (ha.map f)
  move _ _ _ _ := by
    simp only [Book.map, Layout.map_prod, Layout.map_atom]
    exact (h.move ..).trans (add_le_add le_rfl (WithBot.coe_le_coe.mpr
      (mul_le_mul_of_nonneg_right (hf ..) (log_natCard_nonneg _))))

lemma val_zero (L : Layout E X) : p.val L 0 = ⊥ := h.val_eq_bot.mpr rfl

lemma val_ne (L : Layout E X) {T} (hT : T ≠ 0) : p.val L T ≠ ⊥ :=
  mt h.val_eq_bot.mp hT

lemma coe_real (L : Layout E X) {T} (hT : T ≠ 0) : ↑(p.real L T) = p.val L T := by
  rw [Book.real]
  cases e : p.val L T with
  | bot => exact (h.val_ne L hT e).elim
  | coe _ => rfl

lemma real_zero (L : Layout E X) : p.real L 0 = 0 := by rw [Book.real, h.val_zero]; rfl

lemma mono_mv {L : Layout E X} {M : Layout E Y} {A : Matrix Y X K}
    (hA : IsLocal L M A) (ha : C.feeOp A ≤ 0) (T) :
    p.val M (mv A T) ≤ p.val L T :=
  (h.val_mv hA T).trans (add_le_of_nonpos_right ha)

end Rules

end OAI.NumberTheory.HeckeWeil.T

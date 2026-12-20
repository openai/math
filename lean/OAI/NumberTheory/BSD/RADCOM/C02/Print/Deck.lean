module

public import OAI.NumberTheory.BSD.RADCOM.C02.Print.Stack
public import OAI.NumberTheory.BSD.RADCOM.C02.Print.Center

/-!
# Deck algebra for inked printers

Some convenient lemmas. For more, in particular row push operations
on decks, use `F.table`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Print.Printer
open OAI.NumberTheory.HeckeWeil.T OAI.NumberTheory.HeckeWeil.G Stamp Filter Layout
open scoped Classical

variable {I : Type 1} [Nonempty I] {K τ : Type} [Field K] [CharZero K]
    {S : Setup K I} {D : Decor τ} (F : Printer S D) [F.Ink]
    {A B C C' : Rows I}

theorem le_of_before {x y : Slip K A} (h : Before S x y) : F.deck A x ≤ F.deck A y :=
  F.table.le_of_before h

theorem deck_iso {x y : Slip K A} (hx : Near S.u x)
    (h : ∀ᶠ i in S.u, ∃ e, (x i).Iso (y i) e) :
    F.deck A x = F.deck A y :=
  F.table.deck_iso hx h

theorem deck_eq_of_eventually {x y : Slip K A} (hx : Near S.u x)
    (h : ∀ᶠ i in S.u, x i = y i) : F.deck A x = F.deck A y :=
  F.table.deck_eq_of_eventually hx h

theorem perm_refl (x : F.X A) : F.perm (.refl A) x = x :=
  F.table.perm_refl x

theorem perm_trans (g : A.Gate B) (h : B.Gate C) (x : F.X A) :
    F.perm (g.trans h) x = F.perm h (F.perm g x) :=
  F.table.perm_trans g h x

theorem perm_cancel (g : A.Gate B) (x : F.X A) :
    F.perm g.symm (F.perm g x) = x :=
  F.table.perm_cancel g x

theorem perm_cancel' (g : A.Gate B) (x : F.X B) :
    F.perm g (F.perm g.symm x) = x :=
  F.table.perm_cancel' g x

theorem perm_of_eventually {g h : A.Gate B} (he : ∀ᶠ i in S.u, g i = h i) (x : F.X A) :
    F.perm g x = F.perm h x :=
  F.table.perm_of_eventually he x

theorem perm_o (g : A.Gate B) : F.perm g (F.X A).o = (F.X B).o :=
  F.table.perm_o g

theorem perm_lift (g : A.Gate B) (x : F.X A) (r : ℝ) :
    F.perm g ((F.X A).lift x r) = (F.X B).lift (F.perm g x) r :=
  F.table.perm_lift g x r

theorem perm_sup (g : A.Gate B) (x y : F.X A) :
    F.perm g (x ⊔ y) = F.perm g x ⊔ F.perm g y :=
  F.table.perm_sup g x y

theorem perm_mono (g : A.Gate B) : Monotone (F.perm g) :=
  F.table.perm_mono g

theorem prod_o :
    F.prod (F.X A).o (F.X B).o = (F.X (A.prod B)).o :=
  F.table.prod_o

theorem prod_perm (g : A.Gate C) (h : B.Gate C') (x : F.X A) (y : F.X B) :
    F.prod (F.perm g x) (F.perm h y) = F.perm (g.prod h) (F.prod x y) :=
  F.table.prod_perm g h x y

theorem prod_swap (x : F.X A) (y : F.X B) :
    F.perm (.swap A B) (F.prod x y) = F.prod y x :=
  F.table.prod_swap x y

theorem prod_assoc (x : F.X A) (y : F.X B) (z : F.X C) :
    F.perm (.assoc A B C) (F.prod (F.prod x y) z) = F.prod x (F.prod y z) :=
  F.table.prod_assoc x y z

theorem prod_runit (x : F.X A) : F.perm (.runit A) (F.prod x (F.X _).o) = x :=
  F.table.prod_runit x

theorem prod_exchange (x : F.X A) (y : F.X B) (z : F.X C) (w : F.X C') :
    F.perm (fun _ => Equiv.prodProdProdComm ..) (F.prod (F.prod x y) (F.prod z w)) =
      F.prod (F.prod x z) (F.prod y w) :=
  F.table.prod_exchange x y z w

theorem lift_prod (x : F.X A) (y : F.X B) (r : ℝ) :
    F.prod ((F.X A).lift x r) y = (F.X _).lift (F.prod x y) r :=
  F.table.lift_prod x y r

theorem prod_lift (x : F.X A) (y : F.X B) (r : ℝ) :
    F.prod x ((F.X B).lift y r) = (F.X _).lift (F.prod x y) r :=
  F.table.prod_lift x y r

theorem sup_prod (x x' : F.X A) (y : F.X B) :
    F.prod (x ⊔ x') y = F.prod x y ⊔ F.prod x' y :=
  F.table.sup_prod x x' y

theorem prod_sup (x : F.X A) (y y' : F.X B) :
    F.prod x (y ⊔ y') = F.prod x y ⊔ F.prod x y' :=
  F.table.prod_sup x y y'

theorem prod_mono {x x' : F.X A} {y y' : F.X B} (hx : x ≤ x') (hy : y ≤ y') :
    F.prod x y ≤ F.prod x' y' :=
  F.table.prod_mono hx hy

theorem mix_o (P : Slots) (g : P.GLQ) :
    F.mix P g (F.X (copies P A)).o = (F.X (copies P A)).o :=
  F.table.mix_o P g

theorem stk_o (P : Slots) :
    F.stk P (fun _ => (F.X A).o) = (F.X (copies P A)).o :=
  F.table.stk_o P

theorem stk_prod (P : Slots) (x : P → F.X A) (y : F.X B) :
    F.perm (.assoc _ _ _) (F.prod (F.stk P x) y) =
      F.stk P (fun j => F.prod (x j) y) :=
  F.table.stk_prod P x y

theorem mix_prod (P : Slots) (g : P.GLQ) (x : F.X (copies P A)) (y : F.X B) :
    F.perm (.assoc _ _ _) (F.prod (F.mix P g x) y) =
      F.mix P g (F.perm (.assoc _ _ _) (F.prod x y)) :=
  F.table.mix_prod P g x y

section

variable {x y : Slip K A} {r : ℝ}

theorem le_lift_of_gets (h : ∀ c : ℝ, r < c →
    ∀ᶠ a in pouch S.u, Gen.Gets (S.C a.1) 1 a.2 c (x a.1) (y a.1)) :
    F.deck A x ≤ (F.X A).lift (F.deck A y) r :=
  F.table.le_lift_of_gets h

theorem le_lift_of_pushes
    (h : ∀ c : ℝ, r < c → ∀ᶠ i in S.u, Gen.Pushes (S.C i) (y i) (x i) c) :
    F.deck A x ≤ (F.X A).lift (F.deck A y) r :=
  F.table.le_lift_of_pushes h

theorem close_deck (h : SeqClose S x y r) :
    F.deck A x ≤ (F.X A).lift (F.deck A y) r ∧ F.deck A y ≤ (F.X A).lift (F.deck A x) r :=
  F.table.close_deck h

theorem deck_scale (hx : Near S.u x) {a : I → K}
    (h : ∀ c : ℝ, r < c → ∀ᶠ i in S.u, (S.C i).scalar (a i) ≤ ↑c) :
    F.deck A (fun i => (x i).set (a i • (x i).T)) ≤
      (F.X A).lift (F.deck A x) r :=
  F.table.deck_scale hx h

theorem deck_copy (hx : Near S.u x) (hy : Near S.u y)
    (h : ∀ᶠ i in S.u, Copy (x i) (y i)) : F.deck A x = F.deck A y :=
  F.table.deck_copy hx hy h

end


variable {L M : Layout τ}

/-! ## Padding -/

abbrev _root_.OAI.NumberTheory.BSD.RADCOM.Stamp.Decor.alphabet (D : Decor τ) (I : Type 1) (L : Layout τ) : Rows I :=
  Rows.const I (D.Let L)

omit [F.Ink] in
theorem pad_def (L : Layout τ) (x : F.X A) :
    F.pad L x = F.prod x (F.X (D.alphabet I L)).o := rfl

theorem deck_stkY (P : Slots) (x : P → Slip K (D.rows A L)) (hx : ∀ j, Near S.u (x j)) :
    F.deck (D.rows (copies P A) L) (fun i => stackGenY P (fun j => x j i)) =
      F.stkY P (fun j => F.deck _ (x j)) := by
  rw [stkY, ← Ink.deck_stack P x hx]
  exact Ink.deck_perm (F := F) (shuffle D P A L) (.stack hx)

theorem deck_mixY (P : Slots) (g : P.GLQ) {x : Slip K (D.rows (copies P A) L)}
    (hx : Near S.u x) :
    F.deck (D.rows (copies P A) L) (fun i => mixGenY P g (x i)) =
      F.mixY P g (F.deck _ x) := by
  have h := hx.rows (fun i => ((shuffle D P A L).symm i).symm)
  rw [mixY, ← Ink.deck_perm _ hx, ← Ink.deck_mix P g h]
  exact Ink.deck_perm (F := F) (shuffle D P A L) (.mix g h)

theorem pad_o (L : Layout τ) : F.pad L (F.X A).o = (F.Y A L).o :=
  F.prod_o

theorem pad_deck (L : Layout τ) {x : Slip K A} (hx : Near S.u x) :
    F.pad L (F.deck A x) = F.deck _ (fun i => (x i).prod (Gen.wire K _ 0)) := by
  rw [pad, ← Ink.deck_wire, ← Ink.deck_prod hx .wire]

theorem pad_lift (L : Layout τ) (x : F.X A) (r : ℝ) :
    F.pad L ((F.X A).lift x r) = (F.Y A L).lift (F.pad L x) r :=
  F.lift_prod ..


theorem pad_sup (L : Layout τ) (x y : F.X A) :
    F.pad L (x ⊔ y) = F.pad L x ⊔ F.pad L y :=
  F.sup_prod ..

theorem pad_mono (L : Layout τ) : Monotone (F.pad (A := A) L) :=
  fun _ _ h => F.prod_mono h le_rfl

theorem pad_perm (g : A.Gate B) (h : Hom L M) (x : F.X A) :
    F.pad M (F.perm g x) = F.permY g h (F.pad L x) := by
  let e : (Rows.const I (D.Let L)).Gate (.const I (D.Let M)) := fun _ => h.relabel _
  rw [pad, ← F.perm_o e, F.prod_perm]
  rfl

theorem pad_stk (L : Layout τ) (P : Slots) (x : P → F.X A) :
    F.pad L (F.stk P x) = F.stkY P (fun j => F.pad L (x j)) := by
  unfold stkY pad
  rw [← F.stk_prod]
  exact (F.perm_cancel ..).symm

theorem pad_mix (L : Layout τ) (P : Slots) (g : P.GLQ) (x : F.X (copies P A)) :
    F.pad L (F.mix P g x) = F.mixY P g (F.pad L x) := by
  apply F.table.perm_injective (shuffle D P A L).symm
  change F.perm _ _ = F.perm _ _
  rw [mixY, F.perm_cancel]
  exact F.mix_prod ..


theorem pad_prod (L M : Layout τ) (x : F.X A) (y : F.X B) :
    F.pad (L ++ₗ M) (F.prod x y) = F.prodY (F.pad L x) (F.pad M y) := by
  let C := Rows.const I (D.Let L)
  let C' := Rows.const I (D.Let M)
  let e : (C.prod C').Gate (D.alphabet I (L ++ₗ M)) := fun _ => pack ..
  let g : ((A.prod C).prod (B.prod C')).Gate ((A.prod B).prod (C.prod C')) :=
    fun _ => Equiv.prodProdProdComm ..
  have ez : zip D A B L M = g.trans ((Rows.Gate.refl _).prod e) := rfl
  have h : F.perm g (F.prod (F.pad L x) (F.pad M y)) =
      F.prod (F.prod x y) (F.prod (F.X C).o (F.X C').o) :=
    F.prod_exchange x (F.X C).o y (F.X C').o
  rw [prodY, ez, F.perm_trans, h, F.prod_o]
  have h' := F.prod_perm (.refl _) e (F.prod x y) (F.X _).o
  rw [F.perm_refl, F.perm_o] at h'
  exact h'

end OAI.NumberTheory.BSD.RADCOM.Print.Printer

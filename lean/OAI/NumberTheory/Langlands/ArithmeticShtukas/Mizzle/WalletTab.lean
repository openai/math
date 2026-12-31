module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mizzle.Redeal
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mizzle.Lotto
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Row

/-!
# WalletTabed rows
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Mizzle

open CategoryTheory LatticeModifications.Cache

variable {M C D : Type*} [GeneralizedBooleanAlgebra M] [Category* C] [Category* D]

/-- Identification with common source. -/
structure WalletTab (P : M → Prop) (s : C) (r : M → Row M C) where
  e : ∀ {m}, P m → ((r m).src ≅ s)

namespace WalletTab

variable {P : M → Prop} {s : C} {r : M → Row M C}
  [Preadditive C] (k : WalletTab P s r)

open Classical in
def cash (m c : M) : s ⟶ (r m).tgt :=
  if p : P m then (k.e p).inv ≫ (r m).cash c else 0

omit [GeneralizedBooleanAlgebra M] in
lemma cash_of {m} (p : P m) (c) :
    k.cash m c = (k.e p).inv ≫ (r m).cash c := dite_eq_left p

/-- Epi into target t. -/
def Epic (v : Row M C) (t : C) : Prop :=
  ∀ f g : v.tgt ⟶ t, (∀ c, v.cash c ≫ f = v.cash c ≫ g) → f = g

lemma rich
    (lotto : Lotto P s (fun m => (r m).tgt) k.cash)
    (epi : ∀ {m n}, P m → P n → Epic (r m) (r n).tgt) :
    Rich P s (fun m => (r m).tgt) k.cash where
  add := lotto.add
  cut := lotto.cut
  null := lotto.null
  send := lotto.send
  epi p q _ _ w := epi p q _ _ (fun c => by
    rw [← cancel_epi (k.e p).inv, ← Category.assoc, ← Category.assoc, ← k.cash_of, w])

variable [Preadditive D]

abbrev Seen (F : C ⥤ D) :=
  Lotto P (F.obj s) (fun m => F.obj (r m).tgt) (fun m c => F.map (k.cash m c))

lemma seen_of_displays (F : C ⥤ D) {v : D} {w : M → D}
    {g : ∀ m, M → (v ⟶ w m)} (h : Lotto P v w g)
    (α : F.obj s ⟶ v)
    (display : ∀ {m} (p : P m), ∃ i : (r m).map F ≅ ⟨v,w m,g m⟩,
       i.hom.src = F.map (k.e p).hom ≫ α) :
    k.Seen F := by
  apply h.fold α
  intro m p
  obtain ⟨i,e⟩ := display p
  refine ⟨Row.tgtIso i, fun c => ?_⟩
  have t := i.hom.comm c
  change F.map _ ≫ (Row.tgtIso i).hom = _ ≫ g m c at t
  rw [k.cash_of p, F.map_comp, Category.assoc, t, e, Category.assoc,
    ← Category.assoc, ← F.map_comp, Iso.inv_hom_id, F.map_id, Category.id_comp]

end WalletTab

variable [Preadditive C] {P : M → Prop}

/-- Coordinate-compatibility along arrows suffices to deal. -/
lemma tinted_glance {B : Type*} [Category* B] [Preadditive B]
    (r : M → Row M B) (F : B ⥤ D ⥤ C) [F.Additive]
    (ff : ∀ {m n}, P m → P n →
      Function.Bijective (F.map (X := (r m).tgt) (Y := (r n).tgt)))
    (faith : ∀ i, P i → Function.Injective (F.map (X := (r i).src) (Y := (r i).tgt)))
    {u : D → C}
    (k : ∀ x, WalletTab P (u x) (fun m => ((r m).map F).app x))

    (lotto : ∀ x, Lotto P (u x) (fun m => (F.obj (r m).tgt).obj x)
      (k x).cash)
    (epi : ∀ {m n}, P m → P n → ∀ x y,
      WalletTab.Epic (((r m).map F).app x) ((F.obj (r n).tgt).obj y))
    (compat : ∀ {m n} (pm : P m) (pn : P n) {x y} (f : x ⟶ y),
      ((k x).e pm).inv ≫ (F.obj (r m).src).map f ≫ ((k y).e pm).hom =
        ((k x).e pn).inv ≫ (F.obj (r n).src).map f ≫ ((k y).e pn).hom) :
    Tinted P r := by
  apply Tinted.reflect F (fun _ _ => ff) faith
  constructor
  intro m hm
  exact tint_of_overlap (s := fun m => F.obj (r m).src)
      (t := fun m => F.obj (r m).tgt)
      (fun pn x => (k x).e pn) compat (fun m => ((r m).map F).cash)
      (fun x => (k x).cash) (fun x _ pn => (k x).cash_of pn)
      (fun x => (k x).rich (lotto x) (fun p q => epi p q x x))
      (fun p q _ _ => epi p q _ _) hm

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Mizzle

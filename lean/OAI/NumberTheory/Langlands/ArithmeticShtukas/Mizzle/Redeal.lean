module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mizzle.Rich.Deal
public import Mathlib.CategoryTheory.Preadditive.FunctorCategory

/-!
# Re-dealing the deck across functors
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Mizzle
open CategoryTheory

variable {M C D : Type*} [GeneralizedBooleanAlgebra M] [Category* C] [Preadditive C]
 [Category* D]
 {P : M → Prop}

lemma Rich.functor {s : D ⥤ C} {t : M → D ⥤ C} {cash : ∀ m, M → (s ⟶ t m)}
    (point : ∀ x, Rich P (s.obj x) (fun m => (t m).obj x)
      (fun m c => (cash m c).app x))
    (epi : ∀ {m n}, P m → P n → ∀ {x y} (f g : (t m).obj x ⟶ (t n).obj y),
      (∀ c, (cash m c).app x ≫ f = (cash m c).app x ≫ g) → f = g) :
    Rich P s t cash where
  add h := ⟨NatTrans.ext (funext fun x => ((point x).add h).bot),
    fun _ _ e => NatTrans.ext (funext fun x => ((point x).add h).add e)⟩
  cut h c := NatTrans.ext (funext fun x => (point x).cut h c)
  null h d l n c l2 := NatTrans.ext (funext fun x => (point x).null h d l n c l2)
  epi hm hn _ _ r := NatTrans.ext (funext fun x =>
    (point x).epi hm hn _ _ (fun c => NatTrans.congr_app (r c) x))
  send hm hn := by
    choose p w using fun x => (point x).send hm hn
    refine ⟨⟨p, fun x y f => epi hm hn _ _ (fun c => ?_)⟩, fun c =>
      NatTrans.ext (funext fun x => w x c)⟩
    rw [← NatTrans.naturality_assoc, ← Category.assoc ((cash _ c).app x), w, w, NatTrans.naturality]

lemma Rich.pre {s t : C} {v : M → C} {cash : ∀ m, M → (s ⟶ v m)} {g : ∀ m, M → (t ⟶ v m)}
    (h : Rich P s v cash) (e : t ≅ s)
    (w : ∀ {m}, P m → ∀ c, g m c = e.hom ≫ cash m c) :
    Rich P t v g where
  add p := ⟨by rw [w p, (h.add p).bot, Limits.comp_zero],
    fun _ _ d => by rw [w p, w p, w p, (h.add p).add d, Preadditive.comp_add]⟩
  cut p c := by rw [w p, h.cut p, ← w p]
  null p d l n c l2 := by rw [w p, h.null p d l n _ l2, Limits.comp_zero]
  epi p q _ _ r := h.epi p q _ _ fun c => by
    rw [← cancel_epi e.hom, ← Category.assoc, ← Category.assoc, ← w p, r c]
  send p q := by
    obtain ⟨f,u⟩ := h.send p q
    exact ⟨f, fun c => by rw [w p, w q, Category.assoc, u]⟩


/-- A dealer exercising names varying over a chart D. Each mask has a
source (functor); they are presented through a common source on objects,
and their transition arrows must agree there. -/
lemma tint_of_overlap {s t : M → D ⥤ C} {u : D → C}
    (e : ∀ {n}, P n → ∀ x, (s n).obj x ≅ u x)
    (compat : ∀ {n k} (pn : P n) (pk : P k) {x y} (f : x ⟶ y),
      (e pn x).inv ≫ (s n).map f ≫ (e pn y).hom =
        (e pk x).inv ≫ (s k).map f ≫ (e pk y).hom)
    (bill : ∀ m, M → (s m ⟶ t m))
    (cash : ∀ x m, M → (u x ⟶ (t m).obj x))
    (read : ∀ x {m} (pm : P m) c, cash x m c = (e pm x).inv ≫ (bill m c).app x)
    (point : ∀ x, Rich P (u x) (fun m => (t m).obj x) (cash x))
    (epi : ∀ {m n}, P m → P n → ∀ {x y} (f g : (t m).obj x ⟶ (t n).obj y),
      (∀ c, (bill m c).app x ≫ f = (bill m c).app x ≫ g) → f = g)
    {m} (hm : P m) :
    Tint P t m (bill m) := by
  classical
  have nat {n} (pos : P n) {x y} (f : x ⟶ y) :
      (s m).map f ≫ (e hm y).hom ≫ (e pos y).inv =
        ((e hm x).hom ≫ (e pos x).inv) ≫ (s n).map f := by
    rw [← Category.assoc]
    rw [Iso.comp_inv_eq, Category.assoc, Category.assoc, ← Iso.inv_comp_eq, compat hm pos]
  let move : ∀ n, s m ⟶ s n := fun n =>
    if pos : P n then ⟨_, fun _ _ f => nat pos f⟩ else 0
  have mv {n} (pos : P n) x : (move n).app x = (e hm x).hom ≫ (e pos x).inv := by
    simp [move,pos]
  suffices Rich P (s m) t (fun n c => move n ≫ bill n c) by
    have id : move m = 𝟙 _ := NatTrans.ext (funext fun x =>
      (mv hm x).trans (e hm x).hom_inv_id)
    simpa only [id,Category.id_comp] using this.tint hm
  refine Rich.functor (fun x => (point x).pre (e hm x) ?_) ?_
  · intro n pos c
    rw [read _ pos, NatTrans.comp_app, mv pos, Category.assoc]
  · intro n k pn pk x y f g w
    refine epi pn pk _ _ fun c => ?_
    specialize w c
    simpa only [NatTrans.comp_app,mv pn,Category.assoc,cancel_epi] using w

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Mizzle

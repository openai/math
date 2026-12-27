module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.PromoPair
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Carrier
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.Push

/-!
# Cheap splittings at basic budgets

Splittings in concrete coordinates give Promo for both component arrows.
Choose such splittings locally at the same budget.
At a basic budget this gives precisely ordinary tameness plus support
(given object tameness).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open Log Wide _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound _root_.CategoryTheory CategoryTheory

variable {I J : Type} {C : Context} {u : I → ℝ} {s : I → Set ℝ} {D : I → Dart}


section
variable (C)
variable {X Y Z : I → Raw C.R.A}

/-- Splitting whose two components are cheap at this budget. -/
def PromoSplit (b : Budget I) (s : I → Set ℝ)
    {f : ∀ i, X i ⟶ Y i} {g : ∀ i, Y i ⟶ Z i}
    (p : ∀ i, Splitting (f i) (g i)) : Prop :=
  Promo C b s (fun i => (p i).r) ∧ Promo C b s (fun i => (p i).s)

/-- Has some cheap splitting. -/
def PromoSplits (b : Budget I) (s : I → Set ℝ)
    (f : ∀ i, X i ⟶ Y i) (g : ∀ i, Y i ⟶ Z i) : Prop :=
  ∃ p : ∀ i, Splitting (f i) (g i), PromoSplit C b s p

/-- Has some cheap left inverse. -/
def PromoDetect (b : Budget I) (s : I → Set ℝ)
    (f : ∀ i, X i ⟶ Y i) : Prop :=
  ∃ p : ∀ i, SplitMono (f i), Promo C b s (fun i => (p i).retraction)

variable {C} {f : ∀ i, X i ⟶ Y i} {g : ∀ i, Y i ⟶ Z i} {b : Budget I}

lemma Promo.basic_map (h : Promo C (.basic u) s f) : C.tame.GoodMap u f :=
  Raw.goodMap h.good

lemma Promo.tame_test (h : Promo C (.basic u) s f)
    (r : J → I) {v} (l : Poly v (u ∘ r)) :
    C.tame.GoodMap v (fun i => f (r i)) :=
  (h.basic_map.reindex r).mono l

namespace PromoSplit

variable {p : ∀ i, Splitting (f i) (g i)}

lemma over (h : PromoSplit C b s p) (i) : (p i).Over (C.inBlock (s i)) :=
  ⟨h.1.over i,h.2.over i⟩

lemma tame_test (h : PromoSplit C (.basic u) s p)
    (r : J → I) {v} (l : Poly v (u ∘ r)) :
    Splitting.Tame C.tame v (fun i => p (r i)) :=
  ⟨h.1.tame_test r l,h.2.tame_test r l⟩

lemma enlarge (h : PromoSplit C b s p) {t} (e : ∀ i, s i ⊆ t i) :
    PromoSplit C b t p :=
  ⟨h.1.enlarge e,h.2.enlarge e⟩

lemma regional :
    Regional (fun r => PromoSplit C (b.comp r) (s ∘ r) (fun i => p (r i))) :=
  .and (Promo.regional (C:=C) (f:=fun i => (p i).r)) (Promo.regional (C:=C) (f:=fun i => (p i).s))

end PromoSplit

namespace PromoSplits

lemma enlarge (h : PromoSplits C b s f g) {t} (e : ∀ i, s i ⊆ t i) :
    PromoSplits C b t f g :=
  h.imp fun _ p => p.enlarge e

lemma regional :
    Regional (fun r => PromoSplits C (b.comp r) (s ∘ r) (fun i => f (r i)) (fun i => g (r i))) := by
  apply Regional.witness (fun i => Splitting (f i) (g i))
  intro J r p
  exact PromoSplit.regional (p:=p) (b:=b.comp r) (s:=s ∘ r)

lemma locally (h : Locally (fun r =>
    PromoSplits C (b.comp r) (s ∘ r) (fun i => f (r i)) (fun i => g (r i)))) :
    PromoSplits C b s f g :=
  regional.locally h

end PromoSplits

lemma PromoDetect.regional :
    Regional (fun r => PromoDetect C (b.comp r) (s ∘ r) (fun i => f (r i))) := by
  apply Regional.witness (fun i => SplitMono (f i))
  intro J r p
  exact Promo.regional (C:=C) (b:=b.comp r) (s:=s ∘ r) (f:=fun i => (p i).retraction)

lemma PromoDetect.locally (h : Locally (fun r =>
    PromoDetect C (b.comp r) (s ∘ r) (fun i => f (r i)))) :
    PromoDetect C b s f :=
  regional.locally h

end

variable {S : I → Set ℝ} {b : Budget I}
    {X Y Z : VP C.R.plot b (fun i => C.R.palette.live (S i))}
    {f : X ⟶ Y}

lemma PromoSplits.vp (e : ∀ i, S i = C.model.spread (s i))
    (hx : X.IsConcrete) (hy : Y.IsConcrete) (hz : Z.IsConcrete)
    {g : Y ⟶ Z} (h : Splits f g) :
    PromoSplits C b s f.raw g.raw :=
  let ⟨p⟩ := h
  ⟨fun i => p.map (VP.eval i), Promo.vp e hy hx p.r, Promo.vp e hz hy p.s⟩

lemma PromoDetect.vp (e : ∀ i, S i = C.model.spread (s i))
    (hx : X.IsConcrete) (hy : Y.IsConcrete)
    (h : IsSplitMono f) :
    PromoDetect C b s f.raw :=
  let ⟨⟨p⟩⟩ := h
  ⟨fun i => p.map (VP.eval i), Promo.vp e hy hx p.retraction⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

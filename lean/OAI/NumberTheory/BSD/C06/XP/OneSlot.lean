module

public import OAI.NumberTheory.BSD.C06.XP.SplitAction
public import OAI.NumberTheory.BSD.C06.XP.MarkPath
import OAI.NumberTheory.BSD.Cat.Exact
import OAI.NumberTheory.BSD.Cat.NaryBasic

/-!
# One-slot steps

From naturality on one-slot steps to pure sections, and from pure
sections to full naturality (by Künneth). Includes non-product
domains via one-slot monotone paths.
-/

-- See BSD.AG.Marks.Hom: for performance when synthesizing `Module Kalg`.
attribute [-instance] IntermediateField.instModuleSubtypeMem
  IntermediateField.instSMulSubtypeMem Subsemiring.instModuleSubtypeMem
@[expose] public section

noncomputable section
open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Stage

namespace OAI.NumberTheory.BSD
open LexMod
open AG
open RankCircuits.EC (Geo)

variable {C : Stage} {E : Geo}
variable {t : Scope} {G G' : LexMod (widthChart E t) C}

open scoped ComplexOrder

/-! ## From pure to all sections -/

section Nary
variable {ι : Type} [Fintype ι] {s : ι → Scope}

theorem FParts.natPure [MarkAPI] [Nonempty ι] (h : FParts s t)
    {U V : ι → Width} {B B' : Width}
    (hu : ∀ i, GoodWidthIn (s i) (U i)) (hv : ∀ i, GoodWidthIn (s i) (V i))
    (hb : B = ∑ i, U i) (hb' : B' = ∑ i, V i)
    {f : G.eval B ⟶ₒ G'.eval B} {f' : G.eval B' ⟶ₒ G'.eval B'}
    (pure : ∀ (a : ι → MarkVal) (_ : ∀ i, a i ∈ marks E (V i - U i)),
      f'.comp (G.act _ _ (∏ i, a i)) = (G'.act _ _ (∏ i, a i)).comp f) :
    ∀ r, r ∈ marks E (B' - B) → f'.comp (G.act _ _ r) = (G'.act _ _ r).comp f := by
  refine h.marksPure hu hv hb hb' _ pure ?_
  intro _ _ _ _ hx hy
  rw [act_add, act_add, Obj.Hom.comp_add, Obj.Hom.add_comp, hx, hy]

namespace LexMod.SplitNatural

variable {D : ι → Set Width} {f : ∀ (U : ι → Width) (_ : ∀ i, U i ∈ D i),
  G.eval (∑ i, U i) ⟶ₒ G'.eval (∑ i, U i)}

theorem act [MarkAPI] [Nonempty ι] (hf : SplitNatural D f) (h : FParts s t)
    (hD : ∀ i, IsGrid (s i) (D i))
    (U : ι → Width) (hU : ∀ i, U i ∈ D i)
    (V : ι → Width) (hV : ∀ i, V i ∈ D i) :
    ∀ r, r ∈ marks E ((∑ i, V i) - (∑ i, U i)) →
      (f V hV).comp (G.act _ _ r) = (G'.act _ _ r).comp (f U hU) :=
  h.natPure (fun i => (hD i).valid (hU i)) (fun i => (hD i).valid (hV i))
    rfl rfl (hf U hU V hV)

end LexMod.SplitNatural
end Nary

section Binary
variable {s₁ : Scope} {s₂ : Scope}

theorem FParts₂.natPure [MarkAPI] (h : FParts₂ s₁ s₂ t)
    {U₁ V₁ : Width} {U₂ V₂ : Width} {B B' : Width}
    (hu₁ : GoodWidthIn s₁ U₁) (hu₂ : GoodWidthIn s₂ U₂) (hv₁ : GoodWidthIn s₁ V₁) (hv₂ : GoodWidthIn s₂ V₂)
    (hb : B = U₁ + U₂) (hb' : B' = V₁ + V₂)
    {f : G.eval B ⟶ₒ G'.eval B} {f' : G.eval B' ⟶ₒ G'.eval B'}
    (pure : ∀ (a₁ : MarkVal) (a₂ : MarkVal) (_ : a₁ ∈ marks E (V₁ - U₁)) (_ : a₂ ∈ marks E (V₂ - U₂)),
      f'.comp (G.act _ _ (a₁ * a₂)) = (G'.act _ _ (a₁ * a₂)).comp f) :
    ∀ r, r ∈ marks E (B' - B) → f'.comp (G.act _ _ r) = (G'.act _ _ r).comp f := by
  refine h.marksPure hu₁ hu₂ hv₁ hv₂ hb hb' _ pure ?_
  intro _ _ _ _ hx hy
  rw [act_add, act_add, Obj.Hom.comp_add, Obj.Hom.add_comp, hx, hy]

namespace LexMod.SplitNatural₂

variable {D₁ : Set Width} {D₂ : Set Width} {f : ∀ (U₁ : Width) (U₂ : Width) (_ : U₁ ∈ D₁) (_ : U₂ ∈ D₂),
  G.eval (U₁ + U₂) ⟶ₒ G'.eval (U₁ + U₂)}

theorem act [MarkAPI] (hf : SplitNatural₂ D₁ D₂ f) (h : FParts₂ s₁ s₂ t)
    (hD₁ : IsGrid s₁ D₁) (hD₂ : IsGrid s₂ D₂)
    (U₁ : Width) (U₂ : Width) (hU₁ : U₁ ∈ D₁) (hU₂ : U₂ ∈ D₂)
    (V₁ : Width) (V₂ : Width) (hV₁ : V₁ ∈ D₁) (hV₂ : V₂ ∈ D₂) :
    ∀ r, r ∈ marks E ((V₁ + V₂) - (U₁ + U₂)) →
      (f V₁ V₂ hV₁ hV₂).comp (G.act _ _ r) = (G'.act _ _ r).comp (f U₁ U₂ hU₁ hU₂) :=
  h.natPure (hD₁.valid hU₁) (hD₂.valid hU₂) (hD₁.valid hV₁) (hD₂.valid hV₂)
    rfl rfl (hf U₁ U₂ hU₁ hU₂ V₁ V₂ hV₁ hV₂)

end LexMod.SplitNatural₂
end Binary

/-! ## One slot at a time -/

variable [EncodeAPI] [stage.GradeAPI]

omit [stage.GradeAPI] in
private theorem one_act (G : LexMod (widthChart E t) C) (U) :
    G.act U U 1 = (G.eval U).id := by
  rw [act, decodeHom_one, map_id]

private theorem mul_act (G : LexMod (widthChart E t) C)
    {U V W : Width} (hu : GoodWidthIn t U) (hv : GoodWidthIn t V) (hw : GoodWidthIn t W)
    {b a : MarkVal} (hb : b ∈ marks E (W - V)) (ha : a ∈ marks E (V - U)) :
    G.act U W (b*a) = G.act V W b ∘ₒ G.act U V a := by
  rw [← xp_realized_tag_sub hw hv] at hb
  rw [← xp_realized_tag_sub hv hu] at ha
  rw [act, decodeHom_mul hb ha, map_comp G _ (.ofTag V)]
  rfl

private theorem compose_nat {X Y Z : C.Obj} {U V W : Width}
    (hu : GoodWidthIn t U) (hv : GoodWidthIn t V) (hw : GoodWidthIn t W)
    {b a : MarkVal} (hb : b ∈ marks E (W - V)) (ha : a ∈ marks E (V - U))
    {x : G.eval U ⟶ₒ X} {y : G.eval V ⟶ₒ Y} {z : G.eval W ⟶ₒ Z}
    {g : Y ⟶ₒ Z} {f : X ⟶ₒ Y}
    (hg : z ∘ₒ G.act V W b = g ∘ₒ y)
    (hf : y ∘ₒ G.act U V a = f ∘ₒ x) :
    z ∘ₒ G.act U W (b*a) = (g ∘ₒ f) ∘ₒ x := by
  rw [mul_act G hu hv hw hb ha, ← Obj.Hom.assoc, hg, Obj.Hom.assoc, hf, ← Obj.Hom.assoc]

private theorem mul_nat {U V W : Width}
    (hu : GoodWidthIn t U) (hv : GoodWidthIn t V) (hw : GoodWidthIn t W)
    {b a : MarkVal} (hb : b ∈ marks E (W - V)) (ha : a ∈ marks E (V - U))
    {x : G.eval U ⟶ₒ G'.eval U} {y : G.eval V ⟶ₒ G'.eval V} {z : G.eval W ⟶ₒ G'.eval W}
    (hg : z ∘ₒ G.act V W b = G'.act V W b ∘ₒ y)
    (hf : y ∘ₒ G.act U V a = G'.act U V a ∘ₒ x) :
    z ∘ₒ G.act U W (b*a) = G'.act U W (b*a) ∘ₒ x := by
  rw [mul_act G' hu hv hw hb ha]
  exact compose_nat hu hv hw hb ha hg hf

variable [MarkAPI]

section Nary

variable {ι : Type} [Fintype ι] {s : ι → Scope}

theorem FParts.natPath [Nonempty ι] [MarkRR] (h : FParts s t)
    {I : Type*} {W : I → ι → Width}
    (hw : ∀ j i, GoodWidthIn (s i) (W j i))
    {B : I → Width} (hb : ∀ j, B j = ∑ i, W j i)
    (box : ∀ j k, W j ≤ W k → ∀ i, ∃ l, W l i = W k i ∧ ∀ p ≠ i, W l p = W j p)
    (f : ∀ j, G.eval (B j) ⟶ₒ G'.eval (B j))
    (step : ∀ j k, W j ≤ W k → ∀ i, (∀ p ≠ i, W k p = W j p) →
      ∀ a, a ∈ marks E (W k i - W j i) →
        (f k).comp (G.act _ _ a) = (G'.act _ _ a).comp (f j)) :
    ∀ j k a, a ∈ marks E (B k - B j) →
      (f k).comp (G.act _ _ a) = (G'.act _ _ a).comp (f j) := by
  have v (j) : GoodWidthIn t (B j) := hb j ▸ h.sumGoodWidthIn (hw j)
  refine h.marksPath hw hb box _ step ?_ ?_
    (fun j k l _ _ hm hn => mul_nat (v j) (v k) (v l) hm hn)
  · intro; simp
  · intro _ _ _ _ _ _ hx hy
    rw [act_add, act_add, Obj.Hom.comp_add, Obj.Hom.add_comp, hx, hy]

variable {J : ι → Type*} {U : ∀ i, J i → Width} {B : (∀ i, J i) → Width}

/-- Separate naturality suffices for pure naturality on products. -/
theorem FParts.natRectangle [Nonempty ι] (h : FParts s t)
    (hu : ∀ i j, GoodWidthIn (s i) (U i j))
    (hb : ∀ j, B j = ∑ i, U i (j i))
    (f : ∀ j, G.eval (B j) ⟶ₒ G'.eval (B j))
    (step : ∀ j k i, (∀ p ≠ i, k p = j p) →
      ∀ a, a ∈ marks E (U i (k i) - U i (j i)) →
        (f k).comp (G.act _ _ a) = (G'.act _ _ a).comp (f j)) :
    ∀ j k (a : ι → MarkVal), (∀ i, a i ∈ marks E (U i (k i) - U i (j i))) →
      (f k).comp (G.act _ _ (∏ i, a i)) = (G'.act _ _ (∏ i, a i)).comp (f j) := by
  have v (j) : GoodWidthIn t (B j) := hb j ▸ h.sumGoodWidthIn (fun i => hu i (j i))
  refine marksPathRectangle U _ ?_ ?_
  · intro j k i hi a ho ha
    rw [Finset.prod_eq_single_of_mem i (Finset.mem_univ i) (fun p _ hp => ho p hp)]
    exact step j k i hi _ (ha i)
  · intro j k l b a hm hn
    simp only [Pi.mul_apply, Finset.prod_mul_distrib]
    exact mul_nat (v j) (v k) (v l)
      (prod_mem_marks_sub (hb k) (hb l) hm) (prod_mem_marks_sub (hb j) (hb k) hn)

variable {D : ι → Set Width} {F : ∀ i, LexMod (widthChart E (s i)) C}

theorem LexMod.SplitNatural.mk [Nonempty ι] (h : FParts s t)
    (hD : ∀ i, IsGrid (s i) (D i))
    {f : ∀ (W : ι → Width) (_ : ∀ i, W i ∈ D i), G.eval (∑ i, W i) ⟶ₒ G'.eval (∑ i, W i)}
    (step : ∀ W hW V hV i, (∀ p ≠ i, V p = W p) →
      ∀ a, a ∈ marks E (V i - W i) →
        (f V hV).comp (G.act _ _ a) = (G'.act _ _ a).comp (f W hW)) :
    SplitNatural D f := by
  intro W hW V hV
  exact h.natRectangle (U := fun i => @Subtype.val _ (· ∈ D i))
    (fun i w => (hD i).valid w.2) (fun _ => rfl)
    (fun j => f _ (fun i => (j i).2))
    (fun j k i hi => step _ (fun p => (j p).2) _ (fun p => (k p).2) i
      (fun p hp => congrArg Subtype.val (hi p hp)))
    (fun i => ⟨W i, hW i⟩) (fun i => ⟨V i, hV i⟩)

variable [C.Tensor]

/-- Separate naturality suffices for pure naturality of split comparison,
for instance for constructing witnesses by upgrading grid data. -/
theorem FParts.boxRectangle [Nonempty ι] (h : FParts s t)
    (hu : ∀ i j, GoodWidthIn (s i) (U i j))
    (hb : ∀ j, B j = ∑ i, U i (j i))
    (f : ∀ j, G.eval (B j) ⟶ₒ Obj.tensor fun i => (F i).eval (U i (j i)))
    (step : ∀ j k i, (∀ p ≠ i, k p = j p) →
      ∀ (a : ι → MarkVal), (∀ p ≠ i, a p = 1) → a i ∈ marks E (U i (k i) - U i (j i)) →
        (f k).comp (G.act _ _ (a i)) =
          (Obj.Hom.tensor fun p => (F p).act _ _ (a p)).comp (f j)) :
    ∀ j k (a : ι → MarkVal), (∀ i, a i ∈ marks E (U i (k i) - U i (j i))) →
      (f k).comp (G.act _ _ (∏ i, a i)) =
        (Obj.Hom.tensor fun i => (F i).act _ _ (a i)).comp (f j) := by
  have v (j) : GoodWidthIn t (B j) := hb j ▸ h.sumGoodWidthIn (fun i => hu i (j i))
  refine marksPathRectangle U _ ?_ ?_
  · intro j k i hi a ho ha
    rw [Finset.prod_eq_single_of_mem i (Finset.mem_univ i) (fun p _ hp => ho p hp)]
    exact step j k i hi a ho (ha i)
  · intro j k l b a hm hn hb' ha'
    simp only [Pi.mul_apply, Finset.prod_mul_distrib]
    simp only [fun i => mul_act (F i) (hu i _) (hu i _) (hu i _) (hm i) (hn i), Obj.Hom.tensor_comp]
    exact compose_nat (v j) (v k) (v l)
      (prod_mem_marks_sub (hb k) (hb l) hm) (prod_mem_marks_sub (hb j) (hb k) hn) hb' ha'

end Nary

section Binary

variable {s₁ s₂ : Scope} {D₁ D₂ : Set Width}
variable {J : Type*} {K : Type*} {U : J → Width} {V : K → Width} {B : J → K → Width}

omit [MarkAPI] in
theorem FParts₂.natRectangle (h : FParts₂ s₁ s₂ t)
    (hu : ∀ j, GoodWidthIn s₁ (U j)) (hv : ∀ k, GoodWidthIn s₂ (V k))
    (hb : ∀ j k, B j k = U j + V k)
    (f : ∀ j k, G.eval (B j k) ⟶ₒ G'.eval (B j k))
    (left : ∀ j j' k a, a ∈ marks E (U j' - U j) →
      (f j' k).comp (G.act _ _ a) = (G'.act _ _ a).comp (f j k))
    (right : ∀ j k k' b, b ∈ marks E (V k' - V k) →
      (f j k').comp (G.act _ _ b) = (G'.act _ _ b).comp (f j k)) :
    ∀ j k j' k' a b, a ∈ marks E (U j' - U j) → b ∈ marks E (V k' - V k) →
      (f j' k').comp (G.act _ _ (a*b)) = (G'.act _ _ (a*b)).comp (f j k) := by
  have v (j k) : GoodWidthIn t (B j k) := hb j k ▸ h.addGoodWidthIn (hu j) (hv k)
  intro j k j' k' a b ha hb'
  exact mul_nat (v j k) (v j k') (v j' k')
    (by simpa [hb]) (by simpa [hb]) (left j j' k' a ha) (right j k k' b hb')

omit [MarkAPI] in
theorem LexMod.SplitNatural₂.mk (h : FParts₂ s₁ s₂ t)
    (hD₁ : IsGrid s₁ D₁) (hD₂ : IsGrid s₂ D₂)
    {f : ∀ x y, x ∈ D₁ → y ∈ D₂ → (G.eval (x + y) ⟶ₒ G'.eval (x + y))}
    (left : ∀ x x' y hx hx' hy a, a ∈ marks E (x' - x) →
      (f x' y hx' hy).comp (G.act _ _ a) = (G'.act _ _ a).comp (f x y hx hy))
    (right : ∀ x y y' hx hy hy' b, b ∈ marks E (y' - y) →
      (f x y' hx hy').comp (G.act _ _ b) = (G'.act _ _ b).comp (f x y hx hy)) :
    SplitNatural₂ D₁ D₂ f := by
  intro x y hx hy x' y' hx' hy'
  exact h.natRectangle (fun j : D₁ => hD₁.valid j.2) (fun k : D₂ => hD₂.valid k.2) (fun _ _ => rfl)
    (fun j k => f j.val k.val j.2 k.2)
    (fun j j' k => left _ _ _ j.2 j'.2 k.2)
    (fun j k k' => right _ _ _ j.2 k.2 k'.2)
    ⟨_, hx⟩ ⟨_, hy⟩ ⟨_, hx'⟩ ⟨_, hy'⟩

variable [C.Tensor] {F₁ : LexMod (widthChart E s₁) C} {F₂ : LexMod (widthChart E s₂) C}

omit [MarkAPI] in
theorem FParts₂.boxRectangle (h : FParts₂ s₁ s₂ t)
    (hu : ∀ j, GoodWidthIn s₁ (U j)) (hv : ∀ k, GoodWidthIn s₂ (V k))
    (hb : ∀ j k, B j k = U j + V k)
    (f : ∀ j k, G.eval (B j k) ⟶ₒ F₁.eval (U j) ⊗ₒ F₂.eval (V k))
    (left : ∀ j j' k a, a ∈ marks E (U j' - U j) →
      (f j' k).comp (G.act _ _ a) = (F₁.act _ _ a ⊗ₕ Obj.id _).comp (f j k))
    (right : ∀ j k k' b, b ∈ marks E (V k' - V k) →
      (f j k').comp (G.act _ _ b) = (Obj.id _ ⊗ₕ F₂.act _ _ b).comp (f j k)) :
    ∀ j k j' k' a b, a ∈ marks E (U j' - U j) → b ∈ marks E (V k' - V k) →
      (f j' k').comp (G.act _ _ (a*b)) = (F₁.act _ _ a ⊗ₕ F₂.act _ _ b).comp (f j k) := by
  have v (j k) : GoodWidthIn t (B j k) := hb j k ▸ h.addGoodWidthIn (hu j) (hv k)
  intro j k j' k' a b ha hb'
  have e := compose_nat (v j k) (v j k') (v j' k')
    (by simpa [hb]) (by simpa [hb]) (left j j' k' a ha) (right j k k' b hb')
  rwa [← Obj.Hom.tens_comp, Obj.Hom.comp_id, Obj.Hom.id_comp] at e

namespace LexMod.OnGrid₂
variable (x : OnGrid₂ D₁ D₂ F₁ F₂ G)
variable (W W' V V' : Width) (hW : W ∈ D₁) (hW' : W' ∈ D₁) (hV : V ∈ D₂) (hV' : V' ∈ D₂)

omit [stage.GradeAPI]

theorem naturality_left (a) (ha : a ∈ marks E (W' - W)) :
    (x.iso W' V hW' hV).hom.comp (G.act _ _ a) =
      (F₁.act _ _ a ⊗ₕ Obj.id _).comp (x.iso W V hW hV).hom := by
  have e := x.naturality _ _ hW hV _ _ hW' hV _ 1 ha (by rw [sub_self]; exact one_mem_sections ..)
  rwa [mul_one, one_act] at e

theorem naturality_right (a) (ha : a ∈ marks E (V' - V)) :
    (x.iso W V' hW hV').hom.comp (G.act _ _ a) =
      (Obj.id _ ⊗ₕ F₂.act _ _ a).comp (x.iso W V hW hV).hom := by
  have e := x.naturality _ _ hW hV _ _ hW hV' 1 _ (by rw [sub_self]; exact one_mem_sections ..) ha
  rwa [one_mul, one_act] at e

end LexMod.OnGrid₂

namespace LexMod.XP₂

variable (x : IsBox₂ F₁ F₂ G) (h : FParts₂ s₁ s₂ t)
variable (W W' V V' B₁ B₂ : Width)
variable (hW : GoodWidthIn s₁ W) (hW' : GoodWidthIn s₁ W')
  (hV : GoodWidthIn s₂ V) (hV' : GoodWidthIn s₂ V')

theorem split_naturality_left
    (a) (ha : a ∈ marks E (W' - W)) :
    (x.split h W' V hW' hV).hom.comp (G.act _ _ a) =
      (F₁.act _ _ a ⊗ₕ Obj.id _).comp (x.split h W V hW hV).hom :=
  (x.onGrid h (IsGrid.all _) (IsGrid.all _)).naturality_left
    _ _ _ hW hW' hV a ha

theorem splitTo_naturality_left
    (hb : B₁ = W + V) (hb' : B₂ = W' + V)
    (a) (ha : a ∈ marks E (W' - W)) :
    (x.splitTo h W' V B₂ hW' hV hb').hom.comp (G.act _ _ a) =
      (F₁.act _ _ a ⊗ₕ Obj.id _).comp (x.splitTo h W V B₁ hW hV hb).hom := by
  subst B₁ B₂
  exact x.split_naturality_left h _ _ _ hW hW' hV a ha

theorem split_naturality_right
    (a) (ha : a ∈ marks E (V' - V)) :
    (x.split h W V' hW hV').hom.comp (G.act _ _ a) =
      (Obj.id _ ⊗ₕ F₂.act _ _ a).comp (x.split h W V hW hV).hom :=
  (x.onGrid h (IsGrid.all _) (IsGrid.all _)).naturality_right
    _ _ _ hW hV hV' a ha

theorem splitTo_naturality_right
    (hb : B₁ = W + V) (hb' : B₂ = W + V')
    (a) (ha : a ∈ marks E (V' - V)) :
    (x.splitTo h W V' B₂ hW hV' hb').hom.comp (G.act _ _ a) =
      (Obj.id _ ⊗ₕ F₂.act _ _ a).comp (x.splitTo h W V B₁ hW hV hb).hom := by
  subst B₁ B₂
  exact x.split_naturality_right h _ _ _ hW hV hV' a ha

end LexMod.XP₂

end Binary

end OAI.NumberTheory.BSD

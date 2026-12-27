module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Promo
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Box.CapturesG.Lifts

/-!
# Transporting a pair of projections

`PromoPair C b s f g`: a pair giving a direct sum decomposition
with Promo on the two projections f,g and two inclusions.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open _root_.CategoryTheory CategoryTheory Limits Log

section
variable {A : Type*} [Category* A] [Preadditive A]
variable {X Y Z : A}

/-- Binary sum identities. -/
structure PairLaws (f : X ⟶ Y) (g : X ⟶ Z) (l : Y ⟶ X) (r : Z ⟶ X) : Prop where
  total : f ≫ l + g ≫ r = 𝟙 X
  ll : l ≫ f = 𝟙 Y
  rr : r ≫ g = 𝟙 Z
  lr : l ≫ g = 0
  rl : r ≫ f = 0

variable [HasBinaryBiproduct Y Z] {f : X ⟶ Y} {g : X ⟶ Z}

lemma PairLaws.isIso {l : Y ⟶ X} {r : Z ⟶ X} (h : PairLaws f g l r) :
    IsIso (biprod.lift f g) := by
  refine ⟨biprod.desc l r, ?_, ?_⟩
  · rw [biprod.lift_desc, h.total]
  · apply biprod.hom_ext <;> apply biprod.hom_ext'
    all_goals simp [h.ll,h.rr,h.lr,h.rl]

lemma PairLaws.of_isIso (h : IsIso (biprod.lift f g)) :
    ∃ l r, PairLaws f g l r := by
  let l := biprod.inl ≫ inv (biprod.lift f g)
  let r := biprod.inr ≫ inv (biprod.lift f g)
  have l' : l ≫ biprod.lift f g = biprod.inl := by simp [l]
  have r' : r ≫ biprod.lift f g = biprod.inr := by simp [r]
  refine ⟨l,r,?_,?_,?_,?_,?_⟩
  · rw [← biprod.lift_desc,
      show biprod.desc l r = inv (biprod.lift f g) by ext <;> simp [l,r], IsIso.hom_inv_id]
  · rw [← biprod.lift_fst f g, ← Category.assoc, l', biprod.inl_fst]
  · rw [← biprod.lift_snd f g, ← Category.assoc, r', biprod.inr_snd]
  · rw [← biprod.lift_snd f g, ← Category.assoc, l', biprod.inl_snd]
  · rw [← biprod.lift_fst f g, ← Category.assoc, r', biprod.inr_fst]

end

variable {I : Type}

section

variable (C : Context)

/-- Direct sum identification with Promo on projections and inclusions. -/
def PromoPair (b : Budget I) (s : I → Set ℝ)
    {X Y Z : I → Raw C.R.A} (f : ∀ i, X i ⟶ Y i) (g : ∀ i, X i ⟶ Z i) : Prop :=
  Promo C b s f ∧ Promo C b s g ∧
    ∃ l r, Promo C b s l ∧ Promo C b s r ∧ ∀ i, PairLaws (f i) (g i) (l i) (r i)

variable {C} {b : Budget I} {s : I → Set ℝ}
variable {X Y Z : I → Raw C.R.A} {f : ∀ i, X i ⟶ Y i} {g : ∀ i, X i ⟶ Z i}

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

lemma PromoPair.isIso (h : PromoPair C b s f g) (i) : IsIso (biprod.lift (f i) (g i)) :=
  let ⟨_,_,_,_,p⟩ := h.2.2
  (p i).isIso

lemma PromoPair.regional :
    Regional (fun r => PromoPair C (b.comp r) (s ∘ r) (fun i => f (r i)) (fun i => g (r i))) := by
  refine .and Promo.regional (.and Promo.regional ?_)
  apply Regional.witness (fun i => Y i ⟶ X i)
  intro J e l
  apply Regional.witness (fun i => Z (e i) ⟶ X (e i))
  intro K d r
  exact .and
    (Promo.regional (C := C) (b := b.comp (e ∘ d)) (s := s ∘ e ∘ d) (f := fun i => l (d i)))
    (.and (Promo.regional (C := C) (b := b.comp (e ∘ d)) (s := s ∘ e ∘ d) (f := r))
      (.pointwise (fun i => PairLaws (f (e (d i))) (g (e (d i))) (l (d i)) (r i))))

lemma PromoPair.locally
    (h : Locally (fun r => PromoPair C (b.comp r) (s ∘ r) (fun i => f (r i)) (fun i => g (r i)))) :
    PromoPair C b s f g :=
  regional.locally h

end

namespace WX.Box.CapturesG.Lifts

variable {C : Context} {W : WX C} {s : W.α → Set ℝ}
variable {X Y Z : W.α → Dress C} {x y z : W.Box}
variable {a : x.Captures X} {b : y.Captures Y} {c : z.Captures Z}
variable {F : x.sec ⟶ y.sec} {G : x.sec ⟶ z.sec}
variable {f : ∀ i, (X i).raw ⟶ (Y i).raw} {g : ∀ i, (X i).raw ⟶ (Z i).raw}

lemma promo (hf : a.Lifts b F f) (ax : a.Strict) (by' : b.Strict)
    (e : ∀ i, W.support i = C.model.spread (s i)) :
    Promo C W.b s f := Promo.vp e ax by' hf.hom

lemma eq_push {F' : x.sec ⟶ y.sec} {f' : ∀ i, (X i).raw ⟶ (Y i).raw}
    (hf : a.Lifts b F f) (hf' : a.Lifts b F' f') (eq : F = F') (i) :
    f i = f' i := by subst eq; exact (hf i).symm.trans (hf' i)

lemma promo_pair (hf : a.Lifts b F f) (hg : a.Lifts c G g)
    (sa : a.Strict) (sb : b.Strict) (sc : c.Strict)
    (e : ∀ i, W.support i = C.model.spread (s i))
    (h : IsIso (biprod.lift F G)) :
    PromoPair C W.b s f g := by
  obtain ⟨l,r,p⟩ := PairLaws.of_isIso h
  have hl := b.lifts_send a l
  have hr := c.lifts_send a r
  exact ⟨hf.promo sa sb e, hg.promo sa sc e, _, _, hl.promo sb sa e, hr.promo sc sa e, fun i =>
    ⟨((hf.comp hl).add (hg.comp hr)).eq_push a.lifts_id p.total i,
      (hl.comp hf).eq_push b.lifts_id p.ll i,
      (hr.comp hg).eq_push c.lifts_id p.rr i,
      (hl.comp hg).eq_push (b.lifts_zero c) p.lr i,
      (hr.comp hf).eq_push (c.lifts_zero b) p.rl i⟩⟩

end WX.Box.CapturesG.Lifts

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

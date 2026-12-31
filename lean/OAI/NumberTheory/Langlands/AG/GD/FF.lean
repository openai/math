module

public import OAI.NumberTheory.Langlands.AG.GD.GDRestrict

/-!
# Fully faithful maps of groupoids
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section
namespace OAI.NumberTheory.Langlands.AG

namespace GD

variable {k : Type} [CommRing k] {X Y Z : Space k} {G : GD X} {H : GD Y} {I : GD Z}
variable {f : X ⟶ Y} {F : Map G H f} {A : CommAlgCat.{0} k} {x y : X A}

/-- Pointwise fully faithful on arrows. -/
def Map.FF (F : Map G H f) : Prop :=
  ∀ ⦃A : CommAlgCat.{0} k⦄ ⦃x y : X A⦄ ⦃a⦄, H.Edge a (f.app x) (f.app y) →
    ∃! b, G.Edge b x y ∧ F.arr.app b = a

lemma ff_refl (G : GD X) : (refl G).FF :=
  fun _ _ _ _ h => ⟨_,⟨h,rfl⟩,fun _ e => e.2⟩

lemma ff_restrict (H : GD Y) (f : X ⟶ Y) : (H.restrictMap f).FF := by
  intro A x y a h
  exact ⟨⟨x,y,a,h⟩, ⟨⟨rfl,rfl⟩,rfl⟩,fun _ e => Restrict.Arrow.ext e.1.src e.1.tgt e.2⟩

namespace Map.FF

lemma surj (hf : F.FF) {a} (h : H.Edge a (f.app x) (f.app y)) :
    ∃ b, G.Edge b x y ∧ F.arr.app b = a :=
  (hf h).exists

lemma inj (hf : F.FF) {a b} (h : G.Edge a x y) (i : G.Edge b x y)
    (e : F.arr.app a = F.arr.app b) : a = b :=
  (hf (i.push F)).unique ⟨h,e⟩ ⟨i,rfl⟩

lemma trans {g : Y ⟶ Z} {U : Map H I g} (hf : F.FF) (hu : U.FF) :
    (F.trans U).FF := by
  intro A x y a h
  obtain ⟨_,hb₀,rfl⟩ := hu.surj (x := f.app x) (y := f.app y) h
  obtain ⟨b,hb,rfl⟩ := hf.surj hb₀
  exact ⟨b,⟨hb,rfl⟩,fun _ e => hf.inj e.1 hb (hu.inj (e.1.push F) (hb.push F) e.2)⟩

lemma of_trans {g : Y ⟶ Z} {U : Map H I g} (h : (F.trans U).FF) (hu : U.FF) :
    F.FF := by
  intro A x y a i
  obtain ⟨b,hb,e⟩ := h.surj (x := x) (y := y) (i.push U)
  have r := hu.inj (hb.push F) i e
  exact ⟨b,⟨hb,r⟩,fun _ l => h.inj l.1 hb (congrArg U.arr.app (l.2.trans r.symm))⟩

/-- Lifting groupoid maps along a fully faithful map, given a lift on objects. -/
lemma exists_lift (hf : F.FF) {g : Z ⟶ Y} (U : Map I H g)
    (p : Z ⟶ X) (e : p ≫ f = g) :
    ∃ L : Map I G p, L.arr ≫ F.arr = U.arr := by
  subst g
  choose l h e using fun A (a : I.arr A) =>
    hf.surj (x := p.app (I.src.app a)) (y := p.app (I.tgt.app a))
      (a := U.arr.app a) ⟨U.src _,U.tgt _⟩
  have nat {A B} (φ : A ⟶ B) (a : I.arr A) :
      l B (I.arr.map φ a) = G.arr.map φ (l A a) := by
    apply hf.inj (h _ _)
    · simpa using (h _ a).map φ
    · simp [e]
  have mul {A} (a b : I.arr A) (r s) :
      l A (I.comp a b r) = G.comp (l A a) (l A b) s := by
    apply hf.inj (h _ _)
    · exact ⟨by rw [G.src_comp,(h _ _).src,I.src_comp],
        by rw [G.tgt_comp,(h _ _).tgt,I.tgt_comp]⟩
    · simp [e]
  refine ⟨⟨⟨l _,nat⟩,fun a => (h _ a).src,fun a => (h _ a).tgt,
    fun a b r => mul a b r _⟩,?_⟩
  ext A a; exact e A a

end Map.FF
end GD
end OAI.NumberTheory.Langlands.AG

module

public import OAI.NumberTheory.Langlands.AG.MorphismsFpqc

/-! # Diagonal properties -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.AG

open _root_.CategoryTheory Space

variable {k : Type} [CommRing k] {W X Y Z : Space k}

namespace Space

lemma diagonal_injective (f : X ⟶ Y) {A} :
    Function.Injective ((diagonal f).app : X A → _) :=
  fun _ _ e => congrArg (·.val.1) e

instance (f : X ⟶ Y) [Mono f] : IsIso (diagonal f) :=
  (isIso_iff_bijective _).mpr fun _ => ⟨diagonal_injective f, fun ⟨(x, y), e⟩ => by
    obtain rfl : x = y := app_injective f e
    exact ⟨x, rfl⟩⟩

/-- Change the base over which the product is taken. -/
def pb.compareBase (f : X ⟶ Z) (g : Y ⟶ Z) (h : Z ⟶ W) :
    pb f g ⟶ pb (f ≫ h) (g ≫ h) :=
  pb.lift (pb.fst f g) (pb.snd f g) (by rw [← Category.assoc, pb.condition, Category.assoc])

lemma diagonal_compare (f : X ⟶ Z) (g : Y ⟶ Z) (h : Z ⟶ W) :
    ∃ j, IsPullback (pb.fst f g ≫ f) (pb.compareBase f g h) (diagonal h) j := by
  refine ⟨pb.lift (pb.fst _ _ ≫ f) (pb.snd _ _ ≫ g) (pb.condition (f ≫ h) (g ≫ h)),
    isPullback_of_app ?_ ?_ ?_⟩
  · exact hom_ext fun _ t => Subtype.ext (Prod.ext rfl t.property)
  · exact fun _ _ _ _ e => Subtype.ext (congrArg (·.val) e)
  · rintro A z ⟨⟨x, y⟩, _⟩ e
    have e₁ : z = f.app x := congrArg (·.val.1) e
    have e₂ : z = g.app y := congrArg (·.val.2) e
    exact ⟨⟨(x, y), e₁.symm.trans e₂⟩, e₁.symm, rfl⟩

lemma diagonal_graph {f : X ⟶ Z} {g : Y ⟶ Z}
    (a : X ⟶ Y) (e : f = a ≫ g) :
    ∃ j, IsPullback a (pb.lift (f := f) (g := g) (𝟙 X) a (by rw [Category.id_comp]; exact e))
      (diagonal g) j := by
  subst f
  refine ⟨pb.lift (pb.fst _ _ ≫ a) (pb.snd _ _) (pb.condition (a ≫ g) g),
    isPullback_of_app rfl (fun _ _ _ _ e => congrArg (·.val.1) e) ?_⟩
  rintro A z ⟨⟨x, y⟩, _⟩ e
  have e₁ : z = a.app x := congrArg (·.val.1) e
  have e₂ : z = y := congrArg (·.val.2) e
  exact ⟨x, e₁.symm, Subtype.ext (Prod.ext rfl (e₁.symm.trans e₂))⟩

def diagMap {a : W ⟶ X} {b : W ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
    (e : a ≫ f = b ≫ g) : pb b b ⟶ pb f f :=
  pb.lift (pb.fst b b ≫ a) (pb.snd b b ≫ a) (by rw [Category.assoc, Category.assoc, e, ← Category.assoc, pb.condition, Category.assoc])

lemma diag_sq {a : W ⟶ X} {b : W ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
    (e : a ≫ f = b ≫ g)
    (ext : ∀ {A} {u v : W A}, a.app u = a.app v → b.app u = b.app v → u = v) :
    IsPullback a (diagonal b) (diagonal f) (diagMap e) := by
  refine isPullback_of_app rfl (fun _ _ _ _ h => diagonal_injective b h) ?_
  rintro A x ⟨⟨u, v⟩, eb⟩ q
  have e₁ : x = a.app u := congrArg (·.val.1) q
  have e₂ : x = a.app v := congrArg (·.val.2) q
  obtain rfl := ext (e₁.symm.trans e₂) eb
  exact ⟨u, e₁.symm, rfl⟩

end Space

namespace Diag

open Langlands

variable (P : MorProp k) [BaseStable P]

lemma base {a : W ⟶ X} {b : W ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
    (h : P (diagonal f)) (sq : IsPullback a b f g) : P (diagonal b) :=
  BaseStable.base (P := P) h (diag_sq sq.w (fun ha => sq.app_ext ha))

variable {f : X ⟶ Y} {g : Y ⟶ Z}

lemma of_comp (h : P (diagonal (f ≫ g))) : P (diagonal f) :=
  BaseStable.base (P := P) h (diag_sq (Category.id_comp _) (fun h _ => h))

lemma compareBase {f : X ⟶ Z} {g : Y ⟶ Z} {s : Z ⟶ W}
    (h : P (diagonal s)) : P (pb.compareBase f g s) :=
  BaseStable.base (P := P) h (diagonal_compare f g s).choose_spec

lemma graph {a : X ⟶ Z} (h : P (diagonal g)) (e : a = f ≫ g) :
    P (pb.lift (f := a) (g := g) (𝟙 X) f (by rw [Category.id_comp]; exact e)) :=
  BaseStable.base (P := P) h (diagonal_graph _ e).choose_spec

lemma cancel [CompStable P] (h : P (f ≫ g)) (hg : P (diagonal g)) : P f :=
  CompStable.comp (P := P) (graph P (f := f) hg rfl) (BaseStable.pb_snd P h g)

lemma comp [CompStable P] (hf : P (diagonal f)) (hg : P (diagonal g)) :
    P (diagonal (f ≫ g)) :=
  CompStable.comp (P := P) hf (compareBase P (f := f) (g := f) hg)

lemma of_point {A} (z : pb f f A) {y : Y A} (ey : f.app z.val.1 = y)
    (h : P (diagonal (pb.snd f (ofPoint y)))) :
    P (pb.snd (diagonal f) (ofPoint z)) := by
  let s := pb.snd f (ofPoint y)
  let w : pb s s A :=
    ⟨(⟨(z.val.1, 𝟙 _), ey.trans (ofPoint_id y).symm⟩,
      ⟨(z.val.2, 𝟙 _), z.property.symm.trans (ey.trans (ofPoint_id y).symm)⟩), rfl⟩
  have sq := pb.isPullback f (ofPoint y)
  exact BaseStable.factor P (diag_sq sq.w (fun e => sq.app_ext e)) h
    (pb.isPullback ..) (ofPoint w) (by rw [ofPoint_comp]; rfl)

end Diag

lemma Representable.diag {f : X ⟶ Y} (h : Representable f) : Representable (diagonal f) := by
  apply Relative.of_points
  intro A z
  suffices H : ∀ y : Y A, Representable (diagonal (pb.snd f (ofPoint y))) from
    Diag.of_point Representable z rfl (H _)
  intro y
  have : IsScheme (pb f (ofPoint y)) := h.test _
  exact representable _

lemma RelZariski.diag {f : X ⟶ Y} (h : RelZariski f) : RelZariski (diagonal f) := by
  apply Relative.of_points
  intro A z
  suffices H : ∀ y : Y A, RelZariski (diagonal (pb.snd f (ofPoint y))) from
    Diag.of_point RelZariski z rfl (H _)
  intro y
  have : Zariski (pb f (ofPoint y)) := h.test _
  exact relZariski _

lemma Diag.zariski (P : MorProp k) [BaseStable P] [TargetLocal P]
    {f : X ⟶ Y} (hf : RelZariski f)
    (h : HoldsLocally (fun g => P (diagonal g)) f) : P (diagonal f) :=
  TargetLocal.mk_local (P := P) hf.diag fun _ z =>
    (h (f.app z.val.1)).mono fun φ h' => Diag.of_point P _ (f.naturality φ _) h'

lemma RelFpqc.diag {f : X ⟶ Y} (h : RelFpqc f) : RelFpqc (diagonal f) := by
  apply Relative.of_points
  intro A z
  suffices H : ∀ y : Y A, RelFpqc (diagonal (pb.snd f (ofPoint y))) from
    Diag.of_point RelFpqc z rfl (H _)
  intro y
  have : FpqcSheaf (pb f (ofPoint y)) := h.test _
  exact relFpqc _

lemma Diag.fpqc (P : MorProp k) [BaseStable P] [FpqcLocal P]
    {f : X ⟶ Y} (hf : RelFpqc f)
    (h : HoldsFpqc (fun g => P (diagonal g)) f) : P (diagonal f) :=
  FpqcLocal.mk_local (P := P) hf.diag fun _ z =>
    (h (f.app z.val.1)).mono fun φ h' => Diag.of_point P _ (f.naturality φ _) h'

end OAI.NumberTheory.Langlands.AG

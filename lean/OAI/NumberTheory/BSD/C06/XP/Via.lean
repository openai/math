module

public import OAI.NumberTheory.BSD.C06.XP.Defs
public import OAI.NumberTheory.BSD.C06.Lex.Basic
import OAI.NumberTheory.BSD.Cat.Exact

/-!
# External product comparison via a given bundle isomorphism

Repackage `x.iso` to ease calculation. One can compose the bundle-level
isomorphisms while applying XP operations; two calculations can then
be compared by coherence on bundles. Particularly useful on line
bundles where the isomorphisms are rigidified.
-/

@[expose] public section

noncomputable section
open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Stage
namespace OAI.NumberTheory.BSD.LexMod
open AG

variable {C : Stage} [C.Tensor]
variable {T : LexChart}

namespace XP

variable {ι : Type} [Finite ι] {S : ι → LexChart}
variable {p : ∀ i, AG.Hom T.X (S i).X}
variable {F F' : ∀ i, LexMod (S i) C} {G G' : LexMod T C}
variable (x : XP p F G)

def via (U : ∀ i, (S i).Obj) (V : T.Obj)
    (e : V.vb ≃ᵥ VB.prodTensor fun i => (U i).vb.pull (p i)) :
    G.obj V ≅ₒ Obj.tensor fun i => (F i).obj (U i) :=
  (G.mapIso V (.ofVB _) e).trans (x.iso U)

variable (U : ∀ i, (S i).Obj) (V : T.Obj)
  (e : V.vb ≃ᵥ VB.prodTensor fun i => (U i).vb.pull (p i))

theorem via_hom :
    (x.via U V e).hom = (x.iso U).hom.comp (G.map V (.ofVB _) e.hom) := rfl

theorem via_apply (a : G.obj V) :
    x.via U V e a = x.iso U (G.map V (.ofVB _) e.hom a) := rfl

theorem via_refl : x.via U (.ofVB _) (.refl _) = x.iso U := by
  rw [via, mapIso_refl]
  rfl

theorem via_trans (W : T.Obj) (d : W.vb ≃ᵥ V.vb) :
    x.via U W (d.trans e) = (G.mapIso W V d).trans (x.via U V e) := by
  rw [via, mapIso_trans G W V]
  rfl

theorem via_naturality
    (U' : ∀ i, (S i).Obj) (V' : T.Obj)
    (e' : V'.vb ≃ᵥ VB.prodTensor fun i => (U' i).vb.pull (p i))
    (f : ∀ i, (U i).vb ⟶ᵥ (U' i).vb) (g : V.vb ⟶ᵥ V'.vb)
    (comm : e'.hom.comp g = (VB.Hom.prodTensor fun i => (f i).pull (p i)).comp e.hom) :
    (x.via U' V' e').hom.comp (G.map V V' g) =
    (Obj.Hom.tensor fun i => (F i).map (U i) (U' i) (f i)).comp (x.via U V e).hom := by
  rw [via_hom, Obj.Hom.assoc, ← map_comp, comm, map_comp G V (.ofVB _)]
  exact congrArg (· ∘ₒ G.map V (.ofVB _) e.hom) (x.naturality U U' f)

theorem IsMap.via {x : XP p F G} {y : XP p F' G'} {f : ∀ i, (F i).Hom (F' i)}
    {g : G.Hom G'} (h : x.IsMap y f g) :
    (y.via U V e).hom.comp (g.app V) =
      (Obj.Hom.tensor fun i => (f i).app (U i)).comp (x.via U V e).hom := by
  rw [via_hom, Obj.Hom.assoc, ← g.naturality]
  exact congrArg (· ∘ₒ G.map V (.ofVB _) e.hom) (h U)

theorem via_eq_iff (y : XP p F G) :
    x.via U V e = y.via U V e ↔ x.iso U = y.iso U := by
  unfold via
  refine ⟨fun h => Obj.Iso.ext fun a => ?_, fun h => by rw [h]⟩
  obtain ⟨b, rfl⟩ := (G.mapIso V (.ofVB _) e).surjective a
  exact congrArg (fun z => z.hom b) h

theorem via_isMap_iff {y : XP p F' G'} (f : ∀ i, (F i).Hom (F' i)) (g : G.Hom G') :
    (y.via U V e).hom.comp (g.app V) =
      (Obj.Hom.tensor fun i => (f i).app (U i)).comp (x.via U V e).hom ↔
    (y.iso U).hom.comp (g.on _) = (Obj.Hom.tensor fun i => (f i).app (U i)).comp (x.iso U).hom := by
  rw [via_hom, via_hom, Obj.Hom.assoc, ← g.naturality, ← Obj.Hom.assoc, ← Obj.Hom.assoc]
  exact Obj.Hom.cancel_right (G.mapIso V (.ofVB _) e).surjective

end XP

namespace XP₂

variable {S₁ : LexChart} {S₂ : LexChart}
variable {p₁ : AG.Hom T.X S₁.X} {p₂ : AG.Hom T.X S₂.X}
variable {F₁ F₁' : LexMod S₁ C} {F₂ F₂' : LexMod S₂ C} {G G' : LexMod T C}
variable (x : XP₂ p₁ p₂ F₁ F₂ G)

def via (U₁ : S₁.Obj) (U₂ : S₂.Obj) (V : T.Obj)
    (e : V.vb ≃ᵥ (U₁.vb.pull p₁).tensor (U₂.vb.pull p₂)) :
    G.obj V ≅ₒ F₁.obj U₁ ⊗ₒ F₂.obj U₂ :=
  (G.mapIso V (.ofVB _) e).trans (x.iso U₁ U₂)

variable (U₁ : S₁.Obj) (U₂ : S₂.Obj) (V : T.Obj)
  (e : V.vb ≃ᵥ (U₁.vb.pull p₁).tensor (U₂.vb.pull p₂))

theorem via_hom :
    (x.via U₁ U₂ V e).hom = (x.iso U₁ U₂).hom.comp (G.map V (.ofVB _) e.hom) := rfl

theorem via_apply (a : G.obj V) :
    x.via U₁ U₂ V e a = x.iso U₁ U₂ (G.map V (.ofVB _) e.hom a) := rfl

theorem via_refl : x.via U₁ U₂ (.ofVB _) (.refl _) = x.iso U₁ U₂ := by
  rw [via, mapIso_refl]
  rfl

theorem via_trans (W : T.Obj) (d : W.vb ≃ᵥ V.vb) :
    x.via U₁ U₂ W (d.trans e) = (G.mapIso W V d).trans (x.via U₁ U₂ V e) := by
  rw [via, mapIso_trans G W V]
  rfl

theorem via_naturality
    (U₁' : S₁.Obj) (U₂' : S₂.Obj) (V' : T.Obj)
    (e' : V'.vb ≃ᵥ (U₁'.vb.pull p₁).tensor (U₂'.vb.pull p₂))
    (f₁ : U₁.vb ⟶ᵥ U₁'.vb) (f₂ : U₂.vb ⟶ᵥ U₂'.vb) (g : V.vb ⟶ᵥ V'.vb)
    (comm : e'.hom.comp g = ((f₁.pull p₁).tensor (f₂.pull p₂)).comp e.hom) :
    (x.via U₁' U₂' V' e').hom.comp (G.map V V' g) =
    (F₁.map U₁ U₁' f₁ ⊗ₕ F₂.map U₂ U₂' f₂).comp (x.via U₁ U₂ V e).hom := by
  rw [via_hom, Obj.Hom.assoc, ← map_comp, comm, map_comp G V (.ofVB _)]
  exact congrArg (· ∘ₒ G.map V (.ofVB _) e.hom) (x.naturality U₁ U₁' U₂ U₂' f₁ f₂)

theorem IsMap.via {x : XP₂ p₁ p₂ F₁ F₂ G} {y : XP₂ p₁ p₂ F₁' F₂' G'} {f₁ : F₁.Hom F₁'} {f₂ : F₂.Hom F₂'}
    {g : G.Hom G'} (h : x.IsMap y f₁ f₂ g) :
    (y.via U₁ U₂ V e).hom.comp (g.app V) =
      (f₁.app U₁ ⊗ₕ f₂.app U₂).comp (x.via U₁ U₂ V e).hom := by
  rw [via_hom, Obj.Hom.assoc, ← g.naturality]
  exact congrArg (· ∘ₒ G.map V (.ofVB _) e.hom) (h U₁ U₂)

theorem via_eq_iff (y : XP₂ p₁ p₂ F₁ F₂ G) :
    x.via U₁ U₂ V e = y.via U₁ U₂ V e ↔ x.iso U₁ U₂ = y.iso U₁ U₂ := by
  unfold via
  refine ⟨fun h => Obj.Iso.ext fun a => ?_, fun h => by rw [h]⟩
  obtain ⟨b, rfl⟩ := (G.mapIso V (.ofVB _) e).surjective a
  exact congrArg (fun z => z.hom b) h

theorem via_isMap_iff {y : XP₂ p₁ p₂ F₁' F₂' G'} (f₁ : F₁.Hom F₁') (f₂ : F₂.Hom F₂') (g : G.Hom G') :
    (y.via U₁ U₂ V e).hom.comp (g.app V) =
      (f₁.app U₁ ⊗ₕ f₂.app U₂).comp (x.via U₁ U₂ V e).hom ↔
    (y.iso U₁ U₂).hom.comp (g.on _) = (f₁.app U₁ ⊗ₕ f₂.app U₂).comp (x.iso U₁ U₂).hom := by
  rw [via_hom, via_hom, Obj.Hom.assoc, ← g.naturality, ← Obj.Hom.assoc, ← Obj.Hom.assoc]
  exact Obj.Hom.cancel_right (G.mapIso V (.ofVB _) e).surjective

end XP₂

end OAI.NumberTheory.BSD.LexMod

module
public import OAI.NumberTheory.BSD.AG.Space.Cart

/-!
# Spaces over a base ring

Compatibility and cartesian base change of the chosen base-ring
structures.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.AG

variable {A B C : Type} [CommRing A] [CommRing B] [CommRing C]
variable {T X Y Z : Space}

theorem base_spec (A : Type) [CommRing A] :
    base A (Spec A) = Hom.id _ := rfl

namespace Hom

def OverMap (f : Hom Y X) (σ : A →+* B) [Over A X] [Over B Y] : Prop :=
  ∀ a : A, f.reg (algebraMap A (O X) a) = algebraMap B (O Y) (σ a)

abbrev CartOver (f : Hom Y X) (σ : A →+* B) [Over A X] [Over B Y] : Prop :=
  Cart f (base B Y) (base A X) (Spec.map σ)

theorem overMap_iff (f : Hom Y X) (σ : A →+* B) [Over A X] [Over B Y] :
    f.OverMap σ ↔ (base A X).comp f = (Spec.map σ).comp (base B Y) := by
  constructor
  · intro h
    exact Hom.ext _ _ fun x => RingHom.ext fun a => congrArg (fun s => s.val x) (h a)
  intro h a
  exact congrArg (fun g => fromSpec g a) h

section
variable [Over A X] [Over B Y] [Over C Z]
variable {f : Hom Y X} {σ : A →+* B} {g : Hom Z Y} {τ : B →+* C}

theorem OverMap.comm (hf : f.OverMap σ) :
    (base A X).comp f = (Spec.map σ).comp (base B Y) :=
  (overMap_iff ..).mp hf


theorem CartOver.overMap (hf : f.CartOver σ) : f.OverMap σ :=
  (overMap_iff ..).mpr hf.comm

theorem OverMap.comp (hf : f.OverMap σ) (hg : g.OverMap τ) :
    (f.comp g).OverMap (τ.comp σ) :=
  fun a => (congrArg g.reg (hf a)).trans (hg (σ a))

theorem CartOver.comp (hf : f.CartOver σ) (hg : g.CartOver τ) :
    (f.comp g).CartOver (τ.comp σ) :=
  hg.paste hf

theorem CartOver.of_comp (h : (f.comp g).CartOver (τ.comp σ))
    (hf : f.CartOver σ) (hg : g.OverMap τ) : g.CartOver τ :=
  Cart.of_paste h hf hg.comm

theorem CartOver.exists_overMap_lift (hf : f.CartOver σ)
    {k : Hom Z X} (hk : k.OverMap (τ.comp σ)) :
    ∃ g : Hom Z Y, g.OverMap τ ∧ f.comp g = k := by
  obtain ⟨g,h,e⟩ := Cart.exists_lift hf k ((Spec.map τ).comp (base C Z)) hk.comm
  exact ⟨g,(overMap_iff ..).mpr e,h⟩

end

section
variable [Over A X] [Over A Y] [Over A Z] {f : Hom Y X} {g : Hom Z Y}

theorem IsOver.comm (hf : f.IsOver A) : (base A X).comp f = base A Y :=
  (isOver_iff ..).mp hf

theorem overMap_id : f.OverMap (RingHom.id A) ↔ f.IsOver A := Iff.rfl

theorem IsOver.overMap (hf : f.IsOver A) : f.OverMap (RingHom.id A) := hf

theorem IsOver.comp (hf : f.IsOver A) (hg : g.IsOver A) :
    (f.comp g).IsOver A := hf.overMap.comp hg.overMap


theorem IsOver.of_comp (hf : f.IsOver A) (h : (f.comp g).IsOver A) :
    g.IsOver A :=
  (isOver_iff ..).mpr ((congr_right hf.comm g).symm.trans h.comm)

theorem cartOver_id : f.CartOver (RingHom.id A) ↔ f.IsOver A ∧ f.IsIso :=
  ⟨fun h => ⟨h.overMap,h.isIso (isIso_id _)⟩,
   fun h => Cart.of_iso h.1.comm h.2 (isIso_id _)⟩

end

theorem isOver_base (A : Type) [CommRing A] (X : Space) [Over A X] :
    (base A X).IsOver A := fun _ => rfl

theorem isOver_id (A : Type) [CommRing A] (X : Space) [Over A X] :
    (Hom.id X).IsOver A := fun _ => rfl

end Hom

namespace Space

/-- Canonical base change of an A-space along σ. -/
@[implicit_reducible] def baseChange (σ : A →+* B) (X : Space) [Over A X] : Space :=
  FP (Spec.map σ) (base A X)

namespace baseChange
variable (σ : A →+* B) (X : Space) [Over A X]

instance : Over B (baseChange σ X) := overVia B (FP.fst _ _)

@[implicit_reducible] def proj : Hom (baseChange σ X) X := FP.snd _ _

theorem cartOver : (proj σ X).CartOver σ := (FP.cart _ _).flip

end baseChange
end Space
end OAI.NumberTheory.BSD.AG

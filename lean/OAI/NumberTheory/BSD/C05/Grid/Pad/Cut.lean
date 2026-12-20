module

public import OAI.NumberTheory.BSD.C05.Grid.Pad.Hom
public import OAI.NumberTheory.BSD.C05.Grid.Rep.Cut
import OAI.NumberTheory.BSD.Cat.TensorBasic
import OAI.NumberTheory.BSD.Cat.LinkCut
import OAI.NumberTheory.ShaFiniteness.Bundle.Stage.Transport

/-!
# Cuts of padded families

Bounded lattice operations, images and inverse images are tierwise `Rep`
operations. The flatness hypothesis ensures padding is exact.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C05.Family
open ShaFiniteness Stage

variable {Λ : PadShape} {C : Stage} [C.Tensor] {Q : FamShape Λ} {Y : Padding Λ C}
  {D E F G : Family Q Y}

namespace Cut

lemma ext_tier {U V : D.Cut} (h : ∀ i, U.tier i = V.tier i) : U = V := Cut.ext <| funext h

instance : PartialOrder D.Cut where
  le U V := ∀ i, U.tier i ≤ V.tier i
  le_refl _ _ := le_rfl
  le_trans _ _ _ h k i := le_trans (h i) (k i)
  le_antisymm _ _ h k := ext_tier fun i => (h i).antisymm (k i)

lemma le_def {U V : D.Cut} : U ≤ V ↔ ∀ i, U.tier i ≤ V.tier i := Iff.rfl

instance : BoundedOrder D.Cut where
  top := ⟨fun _ => ⊤, by
    intro e x y z s
    rw [Rep.Cut.top_app, Rep.Cut.top_app, Obj.Hom.map_top, AddFun.cut_top]
    exact Obj.Hom.range_eq_top.mpr (D.pads.split e s).surjective⟩
  bot := ⟨fun _ => ⊥, by intros; simp⟩
  le_top _ _ := le_top
  bot_le _ _ := bot_le

instance [C.TensorFlat] : Lattice D.Cut where
  sup U V := ⟨fun i => U.tier i ⊔ V.tier i, by
    intro e x y z s
    rw [Rep.Cut.sup_app, Rep.Cut.sup_app, Obj.Hom.map_sup,
      U.map_split, V.map_split, AddFun.cut_sup]⟩
  inf U V := ⟨fun i => U.tier i ⊓ V.tier i, by
    intro e x y z s
    rw [Rep.Cut.inf_app, Rep.Cut.inf_app,
      Obj.Hom.map_inf_of_injective (D.pads.split e s).injective,
      U.map_split, V.map_split, AddFun.cut_inf]⟩
  le_sup_left _ _ _ := le_sup_left
  le_sup_right _ _ _ := le_sup_right
  sup_le _ _ _ h k i := sup_le (h i) (k i)
  inf_le_left _ _ _ := inf_le_left
  inf_le_right _ _ _ := inf_le_right
  le_inf _ _ _ h k i := le_inf (h i) (k i)

@[simp] lemma bot_tier (i) : (⊥ : D.Cut).tier i = ⊥ := rfl
@[simp] lemma top_tier (i) : (⊤ : D.Cut).tier i = ⊤ := rfl

variable [C.TensorFlat]

@[simp] lemma sup_tier (U V : D.Cut) (i) : (U ⊔ V).tier i = U.tier i ⊔ V.tier i := rfl
@[simp] lemma inf_tier (U V : D.Cut) (i) : (U ⊓ V).tier i = U.tier i ⊓ V.tier i := rfl

end Cut

namespace Hom

variable (φ : D.Hom E)

@[implicit_reducible] def map (U : D.Cut) : E.Cut where
  tier i := (φ.tier i).map (U.tier i)
  map_split e {_ _ _} s := by
    rw [Rep.Hom.map_app, Rep.Hom.map_app, ← Obj.Hom.comp_map, φ.comm e s,
      Obj.Hom.comp_map, U.map_split, AddFun.cut_map]
    rfl

lemma map_tier (U : D.Cut) (i) : (φ.map U).tier i = (φ.tier i).map (U.tier i) := rfl

@[implicit_reducible] def range : E.Cut := φ.map ⊤

lemma range_tier (i) : φ.range.tier i = (φ.tier i).range := rfl

lemma map_mono : Monotone φ.map := fun _ _ h i => (φ.tier i).map_mono (h i)

@[simp] lemma map_bot : φ.map ⊥ = ⊥ := Cut.ext_tier fun i => (φ.tier i).map_bot

@[simp] lemma map_top : φ.map ⊤ = φ.range := rfl

lemma range_eq_top {φ : D.Hom E} : φ.range = ⊤ ↔ φ.Surjective := by
  constructor
  · intro h i
    rw [← Rep.Hom.range_eq_top, ← range_tier, h]
    rfl
  · intro h
    exact Cut.ext_tier fun i => Rep.Hom.range_eq_top.mpr (h i)

@[simp] lemma id_map (U : D.Cut) : D.id.map U = U :=
  Cut.ext_tier fun i => Rep.Hom.id_map (U.tier i)

lemma comp_map (ψ : E.Hom F) (φ : D.Hom E) (U : D.Cut) :
    (ψ.comp φ).map U = ψ.map (φ.map U) :=
  Cut.ext_tier fun i => Rep.Hom.comp_map (ψ.tier i) (φ.tier i) _

variable [C.TensorFlat]

@[implicit_reducible] def comap (V : E.Cut) : D.Cut where
  tier i := (φ.tier i).comap (V.tier i)
  map_split e {_ _ _} s := by
    rw [Rep.Hom.comap_app, Rep.Hom.comap_app,
      Obj.Hom.map_comap_eq (D.pads.split e s).surjective
        (E.pads.split e s).injective (φ.comm e s).symm,
      V.map_split, AddFun.cut_comap]
    rfl

lemma comap_tier (V : E.Cut) (i) : (φ.comap V).tier i = (φ.tier i).comap (V.tier i) := rfl

@[implicit_reducible] def ker : D.Cut := φ.comap ⊥

lemma ker_tier (i) : φ.ker.tier i = (φ.tier i).ker := rfl

lemma map_le {φ : D.Hom E} {U : D.Cut} {V : E.Cut} :
    φ.map U ≤ V ↔ U ≤ φ.comap V :=
  forall_congr' fun i => (φ.tier i).gc _ _

lemma gc : GaloisConnection φ.map φ.comap := fun _ _ => map_le

lemma comap_mono : Monotone φ.comap := φ.gc.monotone_u

@[simp] lemma comap_top : φ.comap ⊤ = ⊤ := φ.gc.u_top

@[simp] lemma comap_bot : φ.comap ⊥ = φ.ker := rfl

lemma map_sup (U W : D.Cut) : φ.map (U ⊔ W) = φ.map U ⊔ φ.map W := φ.gc.l_sup

lemma comap_inf (V Z : E.Cut) : φ.comap (V ⊓ Z) = φ.comap V ⊓ φ.comap Z := φ.gc.u_inf

lemma ker_eq_bot {φ : D.Hom E} : φ.ker = ⊥ ↔ φ.Injective := by
  constructor
  · intro h i
    rw [← Rep.Hom.ker_eq_bot, ← ker_tier, h]
    rfl
  · intro h
    exact Cut.ext_tier fun i => Rep.Hom.ker_eq_bot.mpr (h i)

lemma map_inf_comap (U : D.Cut) (V : E.Cut) :
    φ.map (U ⊓ φ.comap V) = φ.map U ⊓ V :=
  Cut.ext_tier fun i => (φ.tier i).map_inf_comap _ _

lemma comap_sup_map (V : E.Cut) (U : D.Cut) :
    φ.comap (V ⊔ φ.map U) = φ.comap V ⊔ U :=
  Cut.ext_tier fun i => (φ.tier i).comap_sup_map _ _

lemma map_comap (V : E.Cut) : φ.map (φ.comap V) = φ.range ⊓ V :=
  Cut.ext_tier fun i => (φ.tier i).map_comap _

lemma comap_map (U : D.Cut) : φ.comap (φ.map U) = φ.ker ⊔ U :=
  Cut.ext_tier fun i => (φ.tier i).comap_map _

@[simp] lemma id_comap (U : D.Cut) : D.id.comap U = U := rfl

lemma comp_comap (ψ : E.Hom F) (φ : D.Hom E) (W : F.Cut) :
    (ψ.comp φ).comap W = φ.comap (ψ.comap W) := rfl

lemma exact_iff {φ : D.Hom E} {ψ : E.Hom F} : φ.Exact ψ ↔ φ.range = ψ.ker :=
  ⟨fun h => Cut.ext_tier fun i => Rep.Hom.exact_iff.mp (h i),
   fun h i => Rep.Hom.exact_iff.mpr (congrArg (fun U : E.Cut => U.tier i) h)⟩

end Hom
end OAI.NumberTheory.BSD.C05.Family

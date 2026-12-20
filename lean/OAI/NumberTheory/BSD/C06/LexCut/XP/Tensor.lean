module
public import OAI.NumberTheory.BSD.C06.LexCut.RWidth
public import OAI.NumberTheory.BSD.C12.BLex.Tensor
public import OAI.NumberTheory.BSD.C12.BLex.Width
import OAI.NumberTheory.BSD.C03.Grid.Basic
public import OAI.NumberTheory.BSD.Cat.Grid.CutDefs
import OAI.NumberTheory.BSD.Cat.Grid.CutFlat

/-!
# Spectators

Pointwise tensors with a fixed cut. Uses tensor flatness.
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Stage Function

open OAI.NumberTheory.RankCircuits.EC (Geo)

namespace OAI.NumberTheory.BSD.LexMod.Cut

variable {S : LexChart} {C : Stage} [C.Tensor] [C.TensorFlat]
variable {F : LexMod S C} {K : C.Obj}

/-- Box tensor. -/
@[implicit_reducible] def tensRight (X : F.Cut) (U : K.Cut) : (F.tensRight K).Cut where
  obj V := X.obj V ⊗ₛ U
  le_comap V W f := by
    rw [tensRight_map, ← Obj.Hom.gc, Obj.Hom.map_tens, Obj.Hom.id_map]
    exact Obj.Cut.tens_mono (X.map_le ..) le_rfl
  comap_eq_ses V W Z f g h := by
    rw [tensRight_map, Obj.Hom.comap_tens_of_injective
      (F.map_ses V W (.ofVB Z) h).injective (show Injective K.id from injective_id),
      X.comap_eq_ses V W h, Obj.Hom.id_comap]

/-- Cross tensor, vanishing submodule for the product of packets. -/
@[implicit_reducible] def crossRight (X : F.Cut) (U : K.Cut) : (F.tensRight K).Cut where
  obj V := (X.obj V).cross U
  le_comap V W f := by
    rw [tensRight_map, Obj.Hom.comap_cross, Obj.Hom.id_comap]
    exact Obj.Cut.cross_mono (X.le_comap ..) le_rfl
  comap_eq_ses V W Z f g h := by
    rw [tensRight_map, Obj.Hom.comap_cross, X.comap_eq_ses V W h, Obj.Hom.id_comap]

theorem tensRight_obj (X : F.Cut) (U : K.Cut) (V : S.Obj) :
    (X.tensRight U).obj V = X.obj V ⊗ₛ U := rfl

theorem crossRight_obj (X : F.Cut) (U : K.Cut) (V : S.Obj) :
    (X.crossRight U).obj V = (X.obj V).cross U := rfl

theorem tensRight_mono {X Y : F.Cut} {U V : K.Cut} (h : X ≤ Y) (g : U ≤ V) :
    X.tensRight U ≤ Y.tensRight V :=
  fun W => Obj.Cut.tens_mono (h W) g

theorem crossRight_mono {X Y : F.Cut} {U V : K.Cut} (h : X ≤ Y) (g : U ≤ V) :
    X.crossRight U ≤ Y.crossRight V :=
  fun W => Obj.Cut.cross_mono (h W) g

theorem bot_tensRight (U : K.Cut) : (⊥ : F.Cut).tensRight U = ⊥ :=
  Cut.ext fun _ => Obj.Cut.bot_tens U

theorem top_tensRight_top : (⊤ : F.Cut).tensRight (⊤ : K.Cut) = ⊤ :=
  Cut.ext fun _ => Obj.Cut.top_tens_top

theorem tensRight_bot (X : F.Cut) : X.tensRight (⊥ : K.Cut) = ⊥ :=
  Cut.ext fun _ => Obj.Cut.tens_bot _

theorem crossRight_top (X : F.Cut) : X.crossRight (⊤ : K.Cut) = ⊤ :=
  Cut.ext fun _ => Obj.Cut.cross_top _

theorem top_crossRight (U : K.Cut) : (⊤ : F.Cut).crossRight U = ⊤ :=
  Cut.ext fun _ => Obj.Cut.top_cross _

theorem crossRight_bot (X : F.Cut) : X.crossRight (⊥ : K.Cut) = X.tensRight ⊤ :=
  Cut.ext fun _ => Obj.Cut.cross_bot _

theorem bot_crossRight (U : K.Cut) : (⊥ : F.Cut).crossRight U = (⊤ : F.Cut).tensRight U :=
  Cut.ext fun _ => Obj.Cut.bot_cross _

theorem tensRight_inf_inf (X Y : F.Cut) (U V : K.Cut) :
    (X ⊓ Y).tensRight (U ⊓ V) = X.tensRight U ⊓ Y.tensRight V :=
  Cut.ext fun _ => Obj.Cut.tens_inf_inf ..

theorem inf_crossRight (X Y : F.Cut) (U : K.Cut) :
    (X ⊓ Y).crossRight U = X.crossRight U ⊓ Y.crossRight U :=
  Cut.ext fun _ => Obj.Cut.inf_cross ..

theorem crossRight_inf (X : F.Cut) (U V : K.Cut) :
    X.crossRight (U ⊓ V) = X.crossRight U ⊓ X.crossRight V :=
  Cut.ext fun _ => Obj.Cut.cross_inf ..

variable {F' : LexMod S C} {K' : C.Obj}

theorem comap_crossRight (f : F.Hom F') (g : K ⟶ₒ K') (X : F'.Cut) (U : K'.Cut) :
    (f.tensRight g).comap (X.crossRight U) = (f.comap X).crossRight (g.comap U) :=
  Cut.ext fun _ => Obj.Hom.comap_cross ..

theorem comap_tensRight {f : F.Hom F'} {g : K ⟶ₒ K'}
    (hf : ∀ V, Injective (f.app V)) (hg : Injective g)
    (X : F'.Cut) (U : K'.Cut) :
    (f.tensRight g).comap (X.tensRight U) = (f.comap X).tensRight (g.comap U) :=
  Cut.ext fun V => Obj.Hom.comap_tens_of_injective (hf V) hg _ _

theorem tensRight_le_comap (f : F.Hom F') (g : K ⟶ₒ K') (X : F'.Cut) (U : K'.Cut) :
    (f.comap X).tensRight (g.comap U) ≤ (f.tensRight g).comap (X.tensRight U) := by
  intro V
  change _ ≤ (f.app V ⊗ₕ g).comap (X.obj V ⊗ₛ U)
  rw [Obj.Hom.comap_tens]
  exact le_sup_right

variable {X : F.Cut} {A : AG.VB S.X}

theorem tensRight_acyclic (U : K.Cut) (h : X.Acyclic A) :
    (X.tensRight U).Acyclic A := by
  apply (acyclic_iff _).mpr
  intro B D f g s
  change (F.hom g ⊗ₕ K.id).map (X.on B ⊗ₛ U) = X.on D ⊗ₛ U
  rw [Obj.Hom.map_tens, Obj.Hom.id_map, X.acyclic_iff.mp h s]

theorem crossRight_acyclic (U : K.Cut) (h : X.Acyclic A) (ha : F.Acyclic A) :
    (X.crossRight U).Acyclic A := by
  apply (acyclic_iff _).mpr
  intro B D f g s
  have epi : Surjective (F.hom g) :=
    (ha.map_ses (.ofVB A) (.ofVB B) (.ofVB D) s).surjective
  change (F.hom g ⊗ₕ K.id).map ((X.on B).cross U) = (X.on D).cross U
  rw [Obj.Hom.map_cross_of_surjective epi (show Surjective K.id from surjective_id),
    Obj.Hom.id_map, X.acyclic_iff.mp h s]

theorem tensRight_exact (U : K.Cut) (h : X.Exact) : (X.tensRight U).Exact :=
  fun _ => tensRight_acyclic U (h _)

theorem crossRight_exact (U : K.Cut) (h : X.Exact) (ha : F.Exact) : (X.crossRight U).Exact :=
  fun _ => crossRight_acyclic U (h _) (ha _)

section

variable {E : Geo} {J : Scope} {F : LexMod (widthChart E J) C} {X : F.Cut}

theorem tensRight_eval (X : F.Cut) (U : K.Cut) (W : Width) :
    (X.tensRight U).eval W = X.eval W ⊗ₛ U := rfl

theorem crossRight_eval (X : F.Cut) (U : K.Cut) (W : Width) :
    (X.crossRight U).eval W = (X.eval W).cross U := rfl

theorem tensRight_good (U : K.Cut) {W : Width} (h : X.Good W) :
    (X.tensRight U).Good W :=
  ⟨h.valid, fun d => tensRight_acyclic U (h.acyclic_add d)⟩

theorem crossRight_good (U : K.Cut) {W : Width} (h : X.Good W) (ha : F.Good W) :
    (X.crossRight U).Good W :=
  ⟨h.valid, fun d => crossRight_acyclic U (h.acyclic_add d) (ha.acyclic_add d)⟩

end

end OAI.NumberTheory.BSD.LexMod.Cut

namespace OAI.NumberTheory.BSD.BLex

variable {A : AC} [A.Tensor] {S : LexChart} {F : BLex S A} {K : A.Bundle} {U : K.Cut}

theorem Rational.tensRight {X : F.gen.Cut} (hx : F.Rational X) (hu : K.Good U) :
    (F.tensRight K).Rational (X.tensRight U) :=
  fun V => (hx V).tens hu

theorem Rational.crossRight {X : F.gen.Cut} (hx : F.Rational X) (hu : K.Good U) :
    (F.tensRight K).Rational (X.crossRight U) :=
  fun V => (hx V).cross hu

namespace RCut

/-- Box tensor, rational. -/
@[implicit_reducible] def tensRight (X : F.RCut) (hu : K.Good U) : (F.tensRight K).RCut :=
  ⟨X.toCut.tensRight U, X.isRational.tensRight hu⟩

/-- Cross tensor, rational. -/
@[implicit_reducible] def crossRight (X : F.RCut) (hu : K.Good U) : (F.tensRight K).RCut :=
  ⟨X.toCut.crossRight U, X.isRational.crossRight hu⟩

theorem tensRight_toCut (X : F.RCut) (hu : K.Good U) :
    (X.tensRight hu).toCut = X.toCut.tensRight U := rfl

theorem crossRight_toCut (X : F.RCut) (hu : K.Good U) :
    (X.crossRight hu).toCut = X.toCut.crossRight U := rfl

variable {E : Geo} {J : Scope} {F : BLex (widthChart E J) A}
variable (X : F.RCut) (hu : K.Good U) (W : Width)

theorem tensRight_good (h : X.Good W) : (X.tensRight hu).Good W :=
  LexMod.Cut.tensRight_good U h

theorem crossRight_good (h : X.Good W) (ha : F.gen.Good W) :
    (X.crossRight hu).Good W :=
  LexMod.Cut.crossRight_good U h ha

theorem len_tensRight : (X.tensRight hu).len W = X.len W * HeckeWeil.AR.len U :=
  Obj.Cut.len_tens ..

theorem len_crossRight :
    (X.crossRight hu).len W =
      X.len W * K.rank + (F.eval W).rank * HeckeWeil.AR.len U - X.len W * HeckeWeil.AR.len U :=
  Obj.Cut.len_cross ..

theorem degree_tensRight :
    (X.tensRight hu).degree W =
      X.degree W * HeckeWeil.AR.len U + X.len W * K.price U :=
  (F.eval W).price_tens K (X.rational_eval W) hu

theorem mass_sub_degree_crossRight :
    ((F.tensRight K).eval W).mass - (X.crossRight hu).degree W =
      ((F.eval W).mass - X.degree W) * (K.rank - HeckeWeil.AR.len U)
      + ((F.eval W).rank - X.len W) * (K.mass - K.price U) :=
  (F.eval W).mass_sub_price_cross K (X.rational_eval W) hu

end RCut
end OAI.NumberTheory.BSD.BLex

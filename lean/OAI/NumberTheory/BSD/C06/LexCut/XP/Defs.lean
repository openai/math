module
public import OAI.NumberTheory.BSD.C06.XP.Defs
public import OAI.NumberTheory.BSD.C06.LexCut.Defs
public import OAI.NumberTheory.BSD.Cat.Grid.CutDefs
import OAI.NumberTheory.BSD.Cat.Grid.CutFlat
import OAI.NumberTheory.ShaFiniteness.Bundle.Stage.Transport

@[expose] public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Stage Function

namespace OAI.NumberTheory.BSD.LexMod.XP₂

variable {S₁ S₂ T : LexChart}
variable {p : AG.Hom T.X S₁.X} {q : AG.Hom T.X S₂.X}
variable {C : Stage} [C.Tensor]
variable {F F' : LexMod S₁ C} {G G' : LexMod S₂ C} {H H' : LexMod T C}

section Defs

variable (x : XP₂ p q F G H)

/-- Split formula for `Z` to be the external product of cuts `X`, `Y`. -/
def IsCut (X : F.Cut) (Y : G.Cut) (Z : H.Cut) : Prop :=
  ∀ (U : S₁.Obj) (V : S₂.Obj),
    (x.iso U V).hom.map (Z.on _) = X.obj U ⊗ₛ Y.obj V

/-- External product of two cuts w.r.t. a given product structure.
Junk if not available. -/
def cut (X : F.Cut) (Y : G.Cut) : H.Cut :=
  Classical.epsilon (x.IsCut X Y)

/-- Left cylinder. -/
abbrev cyl (X : F.Cut) := x.cut X ⊤

/-- Right cylinder. -/
abbrev cyl' (Y : G.Cut) := x.cut ⊤ Y

lemma isCut_of_exists {X : F.Cut} {Y : G.Cut}
    (h : ∃ Z, x.IsCut X Y Z) : x.IsCut X Y (x.cut X Y) :=
  Classical.epsilon_spec h

/-- Cut extension and detection hold. -/
structure CutOK : Prop where
  isCut (X : F.Cut) (Y : G.Cut) : x.IsCut X Y (x.cut X Y)
  detect {Z Z' : H.Cut} :
    (∀ (U : S₁.Obj) (V : S₂.Obj), Z.on ((U.vb.pull p).tensor (V.vb.pull q)) ≤ Z'.on _) →
    Z ≤ Z'

end Defs

variable {x : XP₂ p q F G H} {x' : XP₂ p q F' G' H'}
variable {X : F.Cut} {Y : G.Cut} {Z : H.Cut}

namespace CutOK

variable (h : x.CutOK)

include h

lemma detect_map {Z Z' : H.Cut}
    (le : ∀ (U : S₁.Obj) (V : S₂.Obj),
      (x.iso U V).hom.map (Z.on _) ≤ (x.iso U V).hom.map (Z'.on _)) :
    Z ≤ Z' :=
  h.detect fun U V => (Obj.Hom.map_le_map_iff (x.iso U V).injective).mp (le U V)

lemma eq_of_map {Z Z' : H.Cut}
    (eq : ∀ (U : S₁.Obj) (V : S₂.Obj),
      (x.iso U V).hom.map (Z.on _) = (x.iso U V).hom.map (Z'.on _)) :
    Z = Z' :=
  le_antisymm (h.detect_map fun U V => (eq U V).le) (h.detect_map fun U V => (eq U V).ge)

lemma cut_eq (e : x.IsCut X Y Z) : x.cut X Y = Z :=
  h.eq_of_map fun U V => (h.isCut X Y U V).trans (e U V).symm

lemma map_cyl (X : F.Cut) (U : S₁.Obj) (V : S₂.Obj) :
    (x.iso U V).hom.map ((x.cyl X).on _) = X.obj U ⊗ₛ ⊤ :=
  h.isCut X ⊤ U V

lemma map_cyl' (Y : G.Cut) (U : S₁.Obj) (V : S₂.Obj) :
    (x.iso U V).hom.map ((x.cyl' Y).on _) = ⊤ ⊗ₛ Y.obj V :=
  h.isCut ⊤ Y U V

lemma cut_mono {X' : F.Cut} {Y' : G.Cut} (hx : X ≤ X') (hy : Y ≤ Y') :
    x.cut X Y ≤ x.cut X' Y' :=
  h.detect_map fun U V => by
    rw [h.isCut, h.isCut]
    exact Obj.Cut.tens_mono (hx U) (hy V)

lemma cut_top : x.cut ⊤ ⊤ = ⊤ :=
  h.cut_eq fun U V => by
    change (x.iso U V).hom.map ⊤ = _
    simp

lemma cut_bot_left (Y : G.Cut) : x.cut ⊥ Y = ⊥ :=
  h.cut_eq fun U V => by
    change (x.iso U V).hom.map ⊥ = _
    simp

lemma cut_bot_right (X : F.Cut) : x.cut X ⊥ = ⊥ :=
  h.cut_eq fun U V => by
    change (x.iso U V).hom.map ⊥ = _
    simp

lemma cyl_mono : Monotone x.cyl := fun _ _ hu => h.cut_mono hu le_rfl
lemma cyl'_mono : Monotone x.cyl' := fun _ _ hu => h.cut_mono le_rfl hu
lemma cyl_top : x.cyl ⊤ = ⊤ := h.cut_top
lemma cyl'_top : x.cyl' ⊤ = ⊤ := h.cut_top
lemma cyl_bot : x.cyl ⊥ = ⊥ := h.cut_bot_left ⊤
lemma cyl'_bot : x.cyl' ⊥ = ⊥ := h.cut_bot_right ⊤

section Maps

variable {f : F.Hom F'} {g : G.Hom G'} {k : H.Hom H'}
variable {X' : F'.Cut} {Y' : G'.Cut}

omit h in
private lemma map_comap_cut (h' : x'.CutOK) (m : x.IsMap x' f g k)
    (X' : F'.Cut) (Y' : G'.Cut) (U : S₁.Obj) (V : S₂.Obj) :
    (x.iso U V).hom.map ((k.comap (x'.cut X' Y')).on _) =
      (f.app U ⊗ₕ g.app V).comap (X'.obj U ⊗ₛ Y'.obj V) := by
  rw [← h'.isCut]
  exact Obj.Hom.map_comap_eq (x.iso U V).surjective (x'.iso U V).injective
    (m U V).symm _

lemma le_comap (h' : x'.CutOK) (m : x.IsMap x' f g k)
    (hx : X ≤ f.comap X') (hy : Y ≤ g.comap Y') :
    x.cut X Y ≤ k.comap (x'.cut X' Y') := by
  refine h.detect_map fun U V => ?_
  rw [h.isCut, map_comap_cut h' m, ← Obj.Hom.gc, Obj.Hom.map_tens]
  exact Obj.Cut.tens_mono (Obj.Hom.map_le.mpr (hx U)) (Obj.Hom.map_le.mpr (hy V))

variable [C.TensorFlat]

lemma comap_cut (h' : x'.CutOK) (m : x.IsMap x' f g k)
    (hf : ∀ U, Injective (f.app U)) (hg : ∀ V, Injective (g.app V))
    (X' : F'.Cut) (Y' : G'.Cut) :
    k.comap (x'.cut X' Y') = x.cut (f.comap X') (g.comap Y') := by
  refine Eq.symm (h.cut_eq fun U V => ?_)
  rw [map_comap_cut h' m]
  exact Obj.Hom.comap_tens_of_injective (hf U) (hg V) _ _

lemma comap_cyl (h' : x'.CutOK) (m : x.IsMap x' f g k)
    (hg : ∀ V, Injective (g.app V)) (X' : F'.Cut) :
    k.comap (x'.cyl X') = x.cyl (f.comap X') := by
  unfold cyl
  refine Eq.symm (h.cut_eq fun U V => ?_)
  rw [map_comap_cut h' m, Cut.top_obj, ← Obj.Cut.cross_bot, Obj.Hom.comap_cross,
    Obj.Hom.comap_bot, Obj.Hom.ker_eq_bot.mpr (hg V), Obj.Cut.cross_bot]
  rfl

lemma comap_cyl' (h' : x'.CutOK) (m : x.IsMap x' f g k)
    (hf : ∀ U, Injective (f.app U)) (Y' : G'.Cut) :
    k.comap (x'.cyl' Y') = x.cyl' (g.comap Y') := by
  unfold cyl'
  refine Eq.symm (h.cut_eq fun U V => ?_)
  rw [map_comap_cut h' m, Cut.top_obj, ← Obj.Cut.bot_cross, Obj.Hom.comap_cross,
    Obj.Hom.comap_bot, Obj.Hom.ker_eq_bot.mpr (hf U), Obj.Cut.bot_cross]
  rfl

end Maps

variable [C.TensorFlat]

lemma cut_inf (X X' : F.Cut) (Y Y' : G.Cut) :
    x.cut (X ⊓ X') (Y ⊓ Y') = x.cut X Y ⊓ x.cut X' Y' := by
  refine h.cut_eq fun U V => ?_
  change (x.iso U V).hom.map ((x.cut _ _).on _ ⊓ (x.cut _ _).on _) = _
  rw [Obj.Hom.map_inf_of_injective (x.iso U V).injective, h.isCut, h.isCut]
  exact (Obj.Cut.tens_inf_inf ..).symm

lemma cyl_inf (X X' : F.Cut) :
    x.cyl (X ⊓ X') = x.cyl X ⊓ x.cyl X' := by
  unfold cyl; rw [← h.cut_inf, inf_idem]

lemma cyl'_inf (Y Y' : G.Cut) :
    x.cyl' (Y ⊓ Y') = x.cyl' Y ⊓ x.cyl' Y' := by
  unfold cyl'; rw [← h.cut_inf, inf_idem]

lemma cut_eq_inf (X : F.Cut) (Y : G.Cut) :
    x.cut X Y = x.cyl X ⊓ x.cyl' Y := by
  unfold cyl cyl'; rw [← h.cut_inf, inf_top_eq, top_inf_eq]

end CutOK

/-! ### Restriction to submodules -/

omit [C.Tensor] in
private lemma exists_iso_of_range_eq {A B D : C.Obj} {f : A ⟶ₒ D} {g : B ⟶ₒ D}
    (hf : Injective f) (hg : Injective g) (h : f.range = g.range) :
    ∃ e : A ≅ₒ B, f = g.comp e.hom := by
  let a := f.subIso hf h
  let b := g.subIso hg rfl
  refine ⟨a.trans b.symm, Obj.Hom.ext fun x => ?_⟩
  change g.range.incl (a x) = g.range.incl (b (b.symm (a x)))
  rw [b.apply_symm_apply]

/-- Restrict an external product structure along three inclusion maps, assuming
the range identity on splits (and monos there). -/
theorem exists_restrict (x : XP₂ p q F G H)
    (i : F'.Hom F) (j : G'.Hom G) (k : H'.Hom H)
    (mono₁ : ∀ (U : S₁.Obj) (V : S₂.Obj),
      Injective (k.on ((U.vb.pull p).tensor (V.vb.pull q))))
    (mono₂ : ∀ U V, Injective (i.app U ⊗ₕ j.app V))
    (image : ∀ U V, (x.iso U V).hom.map (k.on _).range =
      (i.app U).range ⊗ₛ (j.app V).range) :
    ∃ y : XP₂ p q F' G' H', y.IsMap x i j k := by
  have (U : S₁.Obj) (V : S₂.Obj) :
      ∃ e : H'.on ((U.vb.pull p).tensor (V.vb.pull q)) ≅ₒ F'.obj U ⊗ₒ G'.obj V,
        (x.iso U V).hom ∘ₒ k.on _ = (i.app U ⊗ₕ j.app V) ∘ₒ e.hom := by
    refine exists_iso_of_range_eq ((x.iso U V).injective.comp (mono₁ U V)) (mono₂ U V) ?_
    rw [Obj.Hom.range_comp, image, Obj.Hom.range_tens]
  choose e he using this
  refine ⟨⟨e, ?_⟩, he⟩
  intro U U' V V' f g
  have si : Sq (i.app U) (i.app U') (F'.map U U' f) (F.map U U' f) := ⟨i.naturality ..⟩
  have sj : Sq (j.app V) (j.app V') (G'.map V V' g) (G.map V V' g) := ⟨j.naturality ..⟩
  apply Sq.w
  refine Sq.of_bot ?_ (si.tens sj) (mono₂ U' V')
  rw [← he, ← he]
  let t := (f.pull p).tensor (g.pull q)
  have sk : Sq (k.on _) (k.on _) (H'.hom t) (H.hom t) := ⟨k.naturality ..⟩
  exact sk.vert ⟨x.naturality U U' V V' f g⟩

variable [C.TensorFlat]

lemma IsCut.exists_subXP (e : x.IsCut X Y Z) :
    ∃ y : XP₂ p q X.sub Y.sub Z.sub, y.IsMap x X.incl Y.incl Z.incl := by
  refine x.exists_restrict _ _ _ (fun U V => Z.incl_injective _) ?_ ?_
  · intro U V
    exact Obj.Hom.tens_injective (X.incl_injective U) (Y.incl_injective V)
  · intro U V
    change (x.iso U V).hom.map (Z.on _).incl.range =
      (X.obj U).incl.range ⊗ₛ (Y.obj V).incl.range
    rw [Obj.Cut.range_incl, Obj.Cut.range_incl, Obj.Cut.range_incl, e]

namespace CutOK

variable (h : x.CutOK)

/-- External product of both submodules. -/
def subXP (X : F.Cut) (Y : G.Cut) : XP₂ p q X.sub Y.sub (x.cut X Y).sub :=
  (h.isCut X Y).exists_subXP.choose

lemma subXP_incl (X : F.Cut) (Y : G.Cut) :
    (h.subXP X Y).IsMap x X.incl Y.incl (x.cut X Y).incl :=
  (h.isCut X Y).exists_subXP.choose_spec

include h in
lemma exists_cylXP (X : F.Cut) :
    ∃ y : XP₂ p q X.sub G (x.cyl X).sub,
      y.IsMap x X.incl G.id (x.cyl X).incl := by
  refine x.exists_restrict _ _ _ (fun U V => Cut.incl_injective ..) ?_ ?_
  · intro U V
    exact Obj.Hom.tens_injective (X.incl_injective U) (fun _ _ => id)
  · intro U V
    change (x.iso U V).hom.map ((x.cyl X).on _).incl.range =
      (X.obj U).incl.range ⊗ₛ (G.obj V).id.range
    rw [Obj.Cut.range_incl, Obj.Cut.range_incl, Obj.Hom.range_id, h.map_cyl]

/-- External product on left cylinder. -/
def cylXP (X : F.Cut) : XP₂ p q X.sub G (x.cyl X).sub :=
  (h.exists_cylXP X).choose

lemma cylXP_incl (X : F.Cut) :
    (h.cylXP X).IsMap x X.incl G.id (x.cyl X).incl :=
  (h.exists_cylXP X).choose_spec

include h in
lemma exists_cyl'XP (Y : G.Cut) :
    ∃ y : XP₂ p q F Y.sub (x.cyl' Y).sub,
      y.IsMap x F.id Y.incl (x.cyl' Y).incl := by
  refine x.exists_restrict _ _ _ (fun U V => Cut.incl_injective ..) ?_ ?_
  · intro U V
    exact Obj.Hom.tens_injective (fun _ _ => id) (Y.incl_injective V)
  · intro U V
    change (x.iso U V).hom.map ((x.cyl' Y).on _).incl.range =
      (F.obj U).id.range ⊗ₛ (Y.obj V).incl.range
    rw [Obj.Cut.range_incl, Obj.Cut.range_incl, Obj.Hom.range_id, h.map_cyl']

/-- External product on right cylinder. -/
def cyl'XP (Y : G.Cut) : XP₂ p q F Y.sub (x.cyl' Y).sub :=
  (h.exists_cyl'XP Y).choose

lemma cyl'XP_incl (Y : G.Cut) :
    (h.cyl'XP Y).IsMap x F.id Y.incl (x.cyl' Y).incl :=
  (h.exists_cyl'XP Y).choose_spec

end CutOK

end OAI.NumberTheory.BSD.LexMod.XP₂

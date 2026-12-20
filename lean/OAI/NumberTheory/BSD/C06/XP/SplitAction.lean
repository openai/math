module

public import OAI.NumberTheory.BSD.C06.XP.Split
public import OAI.NumberTheory.BSD.C06.XP.GridDefs
public import OAI.NumberTheory.BSD.C06.XP.Decode
public import OAI.NumberTheory.BSD.C06.XP.Existence
import OAI.NumberTheory.BSD.Cat.Exact

/-!
# Naturality of split comparisons

For the action of pure sections. Also extension of an external
product witness from width data at cogenerating families.
-/

-- See BSD.AG.Marks.Hom: for performance when synthesizing `Module Kalg`.
attribute [-instance] IntermediateField.instModuleSubtypeMem
  IntermediateField.instSMulSubtypeMem Subsemiring.instModuleSubtypeMem

@[expose] public section

noncomputable section
open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Stage

namespace OAI.NumberTheory.BSD.LexMod
open AG
open RankCircuits.EC (Geo)

variable {C : Stage} [C.Tensor] {E : Geo}

theorem mapIso_change_square {D : Stage} {T : LexChart} (G : LexMod T D)
    {X X' : D.Obj} {U U' V V' : T.Obj}
    (e : U.vb ≃ᵥ V.vb) (e' : U'.vb ≃ᵥ V'.vb)
    (f : U.vb ⟶ᵥ U'.vb) {g : V.vb ⟶ᵥ V'.vb}
    (sq : e'.hom.comp f = g.comp e.hom)
    {x : G.obj U ≅ₒ X} {x' : G.obj U' ≅ₒ X'} {r : X ⟶ₒ X'}
    (h : x'.hom ∘ₒ G.map U U' f = r ∘ₒ x.hom) :
    ((G.mapIso U' V' e').symm.trans x').hom ∘ₒ G.map V V' g =
      r ∘ₒ ((G.mapIso U V e).symm.trans x).hom := by
  have sq' : G.map V V' g ∘ₒ (G.mapIso U V e).hom =
      (G.mapIso U' V' e').hom ∘ₒ G.map U U' f := by
    rw [mapIso_hom, mapIso_hom, ← map_comp, ← sq, map_comp G U U']
  apply (Obj.Hom.cancel_right (G.mapIso U V e).surjective).mp
  simp only [Obj.Iso.trans_hom, Obj.Hom.assoc, sq', Obj.Iso.symm_hom_comp, Obj.Hom.comp_id]
  rw [← Obj.Hom.assoc (G.mapIso U' V' e').symm.hom, Obj.Iso.symm_hom_comp, Obj.Hom.id_comp, h]

variable [stage.GradeAPI]

theorem xp_realized_tag_sub [EncodeAPI] {s : Scope} {U V : Width}
    (hu : GoodWidthIn s U) (hv : GoodWidthIn s V) :
    realized (tagLine E s U - tagLine E s V) = marks E (U - V) := by
  rw [hu.tagLine_eq, hv.tagLine_eq]
  exact realized_good_sub E hu hv

omit [stage.GradeAPI] in
theorem xp_act_encode [EncodeAPI] {D : Stage} {t : Scope}
    (G : LexMod (widthChart E t) D) (W V : Width)
    (f : (tagLine E t W).vb ⟶ᵥ (tagLine E t V).vb) :
    G.act W V (encodeHom _ _ f) = G.map (.ofTag W) (.ofTag V) f := by
  rw [act, decodeHom_encodeHom]

section Nary

variable {ι : Type} [Fintype ι] {s : ι → Scope} {t : Scope}
variable {F F' : ∀ i, LexMod (widthChart E (s i)) C}
  {G G' : LexMod (widthChart E t) C}

namespace XP
variable [EncodeAPI]
variable (x : IsBox F G) (h : FParts s t)

theorem split_naturality
    (U : ι → Width) (hU : ∀ i, GoodWidthIn (s i) (U i))
    (V : ι → Width) (hV : ∀ i, GoodWidthIn (s i) (V i))
    (a : ι → MarkVal) (ha : ∀ i, a i ∈ marks E (V i - U i)) :
    (x.split h V hV).hom.comp (G.act _ _ (∏ i, a i)) =
      (Obj.Hom.tensor fun i => (F i).act (U i) (V i) (a i)).comp (x.split h U hU).hom := by
  let f : ∀ i, (tagLine E (s i) (U i)).vb ⟶ᵥ (tagLine E (s i) (V i)).vb :=
    fun i => decodeHom _ _ (a i)
  have eq : (∏ i, a i) = ∏ i, encodeHom _ _ (f i) :=
    Finset.prod_congr rfl fun i _ => (encodeHom_decodeHom (by
      rw [xp_realized_tag_sub (hV i) (hU i)]
      exact ha i)).symm
  rw [eq]
  refine x.via_naturality (fun i => .ofTag (U i)) _ _ (fun i => .ofTag (V i)) _ _ f _ ?_
  exact decodeHom_parts h.sub (tagLine_eq h U _ hU rfl) (tagLine_eq h V _ hV rfl) f _ _

theorem splitTo_naturality
    (U : ι → Width) (B : Width) (hU : ∀ i, GoodWidthIn (s i) (U i)) (hu : B = ∑ i, U i)
    (V : ι → Width) (B' : Width) (hV : ∀ i, GoodWidthIn (s i) (V i)) (hv : B' = ∑ i, V i)
    (a : ι → MarkVal) (ha : ∀ i, a i ∈ marks E (V i - U i)) :
    (x.splitTo h V B' hV hv).hom.comp (G.act _ _ (∏ i, a i)) =
      (Obj.Hom.tensor fun i => (F i).act (U i) (V i) (a i)).comp (x.splitTo h U B hU hu).hom := by
  subst B B'
  exact x.split_naturality h U hU V hV a ha

variable {D : ι → Set Width}

/-- Restrict to any family of valid widths. -/
def onValid (hD : ∀ i, ∀ ⦃w⦄, w ∈ D i → GoodWidthIn (s i) w) :
    OnGrid D F G where
  iso U hU := x.split h U (fun i => hD i (hU i))
  naturality U hU V hV := x.split_naturality h U (fun i => hD i (hU i)) V (fun i => hD i (hV i))

def onGrid (hD : ∀ i, IsGrid (s i) (D i)) :
    OnGrid D F G :=
  x.onValid h (fun i => (hD i).valid)

theorem onGrid_iso (hD : ∀ i, IsGrid (s i) (D i))
    (U : ι → Width) (hU : ∀ i, U i ∈ D i) :
    (x.onGrid h hD).iso U hU = x.split h U (fun i => (hD i).valid (hU i)) := rfl

end XP

namespace XP

variable [XPUpgradeAPI] {J : ι → Type} (h : FParts s t)
variable (W : ∀ i, J i → Width)
  (hW : ∀ i, ∀ j, GoodWidthIn (s i) (W i j))
  (cg : ∀ i, Cogen (fun j => widthTag E (s i) (W i j)))

include cg

/-- Upgrade pure data on cogenerating probes. -/
theorem splitUpgrade [EncodeAPI]
    (flat : ∀ i, ∀ X, ((F i).obj X).Flat)
    (B : ∀ (_ : ∀ i, J i), Width)
    (hb : ∀ j, B j = ∑ i, W i (j i))
    (e : ∀ (j : ∀ i, J i), G.eval (B j) ≅ₒ Obj.tensor fun i => (F i).eval (W i (j i)))
    (nat : ∀ (j : ∀ i, J i) (k : ∀ i, J i)
      (a : ι → MarkVal) (_ : ∀ i, a i ∈ marks E (W i (k i) - W i (j i))),
      (e k).hom.comp (G.act _ _ (∏ i, a i)) =
        (Obj.Hom.tensor fun i => (F i).act (W i (j i)) (W i (k i)) (a i)).comp (e j).hom) :
    ∃ x : IsBox F G, ∀ j,
      x.splitTo h (fun i => W i (j i)) (B j) (fun i => hW i (j i)) (hb j) = e j := by
  let p := (fun i => boxProj E t (s i))
  let L := (fun i => fun j => tagLine E (s i) (W i j))
  let fr (j : ∀ i, J i) :=
    splitFrame E h (fun i => W i (j i)) (B j) (fun i => hW i (j i)) (hb j)
  let viaMap (j : ∀ i, J i) := G.mapIso (.ofTag (B j)) (.ofVB _) (fr j).iso
  refine (upgrade p F G flat (fun i => fun j => .ofTag (W i j)) cg
    (fun j => (viaMap j).symm.trans (e j)) ?_).imp ?_
  · intro j k f
    have enc := decodeHom_parts h.sub
      (tagLine_eq h (fun i => W i (j i)) (B j) (fun i => hW i (j i)) (hb j))
      (tagLine_eq h (fun i => W i (k i)) (B k) (fun i => hW i (k i)) (hb k))
      f (fr j) (fr k)
    refine G.mapIso_change_square _ _ _ enc ?_
    have hn := nat j k (fun i => encodeHom (L i (j i)) (L i (k i)) (f i))
      (fun i => by
        rw [← xp_realized_tag_sub (hW i _) (hW i _)]
        exact encodeHom_mem (f i))
    simp only [L, xp_act_encode] at hn
    exact hn
  · intro x hx j
    unfold splitTo via
    rw [hx j]
    change (viaMap j).trans _ = _
    rw [← Obj.Iso.trans_assoc, Obj.Iso.trans_symm]
    rfl

/-- Detect equality on cogenerating probes. -/
theorem ext_of_split {x y : IsBox F G}
    (eq : ∀ (j : ∀ i, J i),
      x.split h (fun i => W i (j i)) (fun i => hW i (j i)) =
      y.split h (fun i => W i (j i)) (fun i => hW i (j i))) :
    x = y :=
  ext_of_cogen _ cg fun j => (via_eq_iff ..).mp (eq j)

theorem isMap_of_split {x : IsBox F G} {y : IsBox F' G'}
    {f : ∀ i, (F i).Hom (F' i)} {g : G.Hom G'}
    (eq : ∀ (j : ∀ i, J i),
      (y.split h (fun i => W i (j i)) (fun i => hW i (j i))).hom.comp (g.eval _) =
        (Obj.Hom.tensor fun i => (f i).eval (W i (j i))).comp
          (x.split h (fun i => W i (j i)) (fun i => hW i (j i))).hom) :
    x.IsMap y f g :=
  x.isMap_of_cogen y f g _ cg fun j => (via_isMap_iff ..).mp (eq j)

end XP
end Nary

section Binary

variable {s₁ : Scope} {s₂ : Scope} {t : Scope}
variable {F₁ F₁' : LexMod (widthChart E s₁) C} {F₂ F₂' : LexMod (widthChart E s₂) C}
  {G G' : LexMod (widthChart E t) C}

namespace XP₂
variable [EncodeAPI]
variable (x : IsBox₂ F₁ F₂ G) (h : FParts₂ s₁ s₂ t)

theorem split_naturality
    (U₁ : Width) (U₂ : Width) (hU₁ : GoodWidthIn s₁ U₁) (hU₂ : GoodWidthIn s₂ U₂)
    (V₁ : Width) (V₂ : Width) (hV₁ : GoodWidthIn s₁ V₁) (hV₂ : GoodWidthIn s₂ V₂)
    (a₁ : MarkVal) (a₂ : MarkVal) (ha₁ : a₁ ∈ marks E (V₁ - U₁)) (ha₂ : a₂ ∈ marks E (V₂ - U₂)) :
    (x.split h V₁ V₂ hV₁ hV₂).hom.comp (G.act _ _ (a₁ * a₂)) =
      (F₁.act U₁ V₁ a₁ ⊗ₕ F₂.act U₂ V₂ a₂).comp (x.split h U₁ U₂ hU₁ hU₂).hom := by
  let f₁ := decodeHom (tagLine E s₁ U₁) (tagLine E s₁ V₁) a₁
  let f₂ := decodeHom (tagLine E s₂ U₂) (tagLine E s₂ V₂) a₂
  have eq : (a₁ * a₂) = encodeHom _ _ f₁ * encodeHom _ _ f₂ := by
    symm
    congr 1
    · exact encodeHom_decodeHom (by rwa [xp_realized_tag_sub hV₁ hU₁])
    · exact encodeHom_decodeHom (by rwa [xp_realized_tag_sub hV₂ hU₂])
  rw [eq]
  refine x.via_naturality (.ofTag U₁) (.ofTag U₂) _ _ (.ofTag V₁) (.ofTag V₂) _ _ f₁ f₂ _ ?_
  exact decodeHom_parts₂ h.left h.right (tagLine_eq h U₁ U₂ _ hU₁ hU₂ rfl) (tagLine_eq h V₁ V₂ _ hV₁ hV₂ rfl) f₁ f₂ _ _

theorem splitTo_naturality
    (U₁ : Width) (U₂ : Width) (B : Width) (hU₁ : GoodWidthIn s₁ U₁) (hU₂ : GoodWidthIn s₂ U₂) (hu : B = U₁ + U₂)
    (V₁ : Width) (V₂ : Width) (B' : Width) (hV₁ : GoodWidthIn s₁ V₁) (hV₂ : GoodWidthIn s₂ V₂) (hv : B' = V₁ + V₂)
    (a₁ : MarkVal) (a₂ : MarkVal) (ha₁ : a₁ ∈ marks E (V₁ - U₁)) (ha₂ : a₂ ∈ marks E (V₂ - U₂)) :
    (x.splitTo h V₁ V₂ B' hV₁ hV₂ hv).hom.comp (G.act _ _ (a₁ * a₂)) =
      (F₁.act U₁ V₁ a₁ ⊗ₕ F₂.act U₂ V₂ a₂).comp (x.splitTo h U₁ U₂ B hU₁ hU₂ hu).hom := by
  subst B B'
  exact x.split_naturality h U₁ U₂ hU₁ hU₂ V₁ V₂ hV₁ hV₂ a₁ a₂ ha₁ ha₂

variable {D₁ : Set Width} {D₂ : Set Width}

/-- Restrict to any family of valid widths. -/
def onValid (hD₁ : ∀ ⦃w⦄, w ∈ D₁ → GoodWidthIn s₁ w) (hD₂ : ∀ ⦃w⦄, w ∈ D₂ → GoodWidthIn s₂ w) :
    OnGrid₂ D₁ D₂ F₁ F₂ G where
  iso U₁ U₂ hU₁ hU₂ := x.split h U₁ U₂ (hD₁ hU₁) (hD₂ hU₂)
  naturality U₁ U₂ hU₁ hU₂ V₁ V₂ hV₁ hV₂ := x.split_naturality h U₁ U₂ (hD₁ hU₁) (hD₂ hU₂) V₁ V₂ (hD₁ hV₁) (hD₂ hV₂)

def onGrid (hD₁ : IsGrid s₁ D₁) (hD₂ : IsGrid s₂ D₂) :
    OnGrid₂ D₁ D₂ F₁ F₂ G :=
  x.onValid h (hD₁.valid) (hD₂.valid)

theorem onGrid_iso (hD₁ : IsGrid s₁ D₁) (hD₂ : IsGrid s₂ D₂)
    (U₁ : Width) (U₂ : Width) (hU₁ : U₁ ∈ D₁) (hU₂ : U₂ ∈ D₂) :
    (x.onGrid h hD₁ hD₂).iso U₁ U₂ hU₁ hU₂ = x.split h U₁ U₂ (hD₁.valid hU₁) (hD₂.valid hU₂) := rfl

end XP₂

namespace XP₂

variable [XPUpgradeAPI] {J₁ : Type} {J₂ : Type} (h : FParts₂ s₁ s₂ t)
variable (W₁ : J₁ → Width) (W₂ : J₂ → Width)
  (hW₁ : ∀ j₁, GoodWidthIn s₁ (W₁ j₁)) (hW₂ : ∀ j₂, GoodWidthIn s₂ (W₂ j₂))
  (cg₁ : Cogen (fun j₁ => widthTag E s₁ (W₁ j₁))) (cg₂ : Cogen (fun j₂ => widthTag E s₂ (W₂ j₂)))

include cg₁ cg₂

/-- Upgrade pure data on cogenerating probes. -/
theorem splitUpgrade [EncodeAPI]
    (flat₁ : ∀ X, (F₁.obj X).Flat) (flat₂ : ∀ X, (F₂.obj X).Flat)
    (B : ∀ (_ : J₁) (_ : J₂), Width)
    (hb : ∀ j₁ j₂, B j₁ j₂ = W₁ j₁ + W₂ j₂)
    (e : ∀ (j₁ : J₁) (j₂ : J₂), G.eval (B j₁ j₂) ≅ₒ F₁.eval (W₁ j₁) ⊗ₒ F₂.eval (W₂ j₂))
    (nat : ∀ (j₁ : J₁) (j₂ : J₂) (k₁ : J₁) (k₂ : J₂)
      (a₁ : MarkVal) (a₂ : MarkVal) (_ : a₁ ∈ marks E (W₁ k₁ - W₁ j₁)) (_ : a₂ ∈ marks E (W₂ k₂ - W₂ j₂)),
      (e k₁ k₂).hom.comp (G.act _ _ (a₁ * a₂)) =
        (F₁.act (W₁ j₁) (W₁ k₁) a₁ ⊗ₕ F₂.act (W₂ j₂) (W₂ k₂) a₂).comp (e j₁ j₂).hom) :
    ∃ x : IsBox₂ F₁ F₂ G, ∀ j₁ j₂,
      x.splitTo h (W₁ j₁) (W₂ j₂) (B j₁ j₂) (hW₁ j₁) (hW₂ j₂) (hb j₁ j₂) = e j₁ j₂ := by
  let p₁ := boxProj E t s₁
  let L₁ (j₁ : J₁) := tagLine E s₁ (W₁ j₁)
  let p₂ := boxProj E t s₂
  let L₂ (j₂ : J₂) := tagLine E s₂ (W₂ j₂)
  let fr (j₁ : J₁) (j₂ : J₂) :=
    splitFrame E h (W₁ j₁) (W₂ j₂) (B j₁ j₂) (hW₁ j₁) (hW₂ j₂) (hb j₁ j₂)
  let viaMap (j₁ : J₁) (j₂ : J₂) := G.mapIso (.ofTag (B j₁ j₂)) (.ofVB _) (fr j₁ j₂).iso
  refine (upgrade₂ p₁ p₂ F₁ F₂ G flat₁ flat₂ (fun j₁ => .ofTag (W₁ j₁)) (fun j₂ => .ofTag (W₂ j₂)) cg₁ cg₂
    (fun j₁ j₂ => (viaMap j₁ j₂).symm.trans (e j₁ j₂)) ?_).imp ?_
  · intro j₁ k₁ j₂ k₂ f₁ f₂
    have enc := decodeHom_parts₂ h.left h.right
      (tagLine_eq h (W₁ j₁) (W₂ j₂) (B j₁ j₂) (hW₁ j₁) (hW₂ j₂) (hb j₁ j₂))
      (tagLine_eq h (W₁ k₁) (W₂ k₂) (B k₁ k₂) (hW₁ k₁) (hW₂ k₂) (hb k₁ k₂))
      f₁ f₂ (fr j₁ j₂) (fr k₁ k₂)
    refine G.mapIso_change_square _ _ _ enc ?_
    have hn := nat j₁ j₂ k₁ k₂ (encodeHom (L₁ j₁) (L₁ k₁) f₁) (encodeHom (L₂ j₂) (L₂ k₂) f₂)
      (by
        rw [← xp_realized_tag_sub (hW₁ _) (hW₁ _)]
        exact encodeHom_mem f₁) (by
        rw [← xp_realized_tag_sub (hW₂ _) (hW₂ _)]
        exact encodeHom_mem f₂)
    simp only [L₁, L₂, xp_act_encode] at hn
    exact hn
  · intro x hx j₁ j₂
    unfold splitTo via
    rw [hx j₁ j₂]
    change (viaMap j₁ j₂).trans _ = _
    rw [← Obj.Iso.trans_assoc, Obj.Iso.trans_symm]
    rfl

/-- Detect equality on cogenerating probes. -/
theorem ext_of_split {x y : IsBox₂ F₁ F₂ G}
    (eq : ∀ (j₁ : J₁) (j₂ : J₂),
      x.split h (W₁ j₁) (W₂ j₂) (hW₁ j₁) (hW₂ j₂) =
      y.split h (W₁ j₁) (W₂ j₂) (hW₁ j₁) (hW₂ j₂)) :
    x = y :=
  ext_of_cogen _ _ cg₁ cg₂ fun j₁ j₂ => (via_eq_iff ..).mp (eq j₁ j₂)

theorem isMap_of_split {x : IsBox₂ F₁ F₂ G} {y : IsBox₂ F₁' F₂' G'}
    {f₁ : F₁.Hom F₁'} {f₂ : F₂.Hom F₂'} {g : G.Hom G'}
    (eq : ∀ (j₁ : J₁) (j₂ : J₂),
      (y.split h (W₁ j₁) (W₂ j₂) (hW₁ j₁) (hW₂ j₂)).hom.comp (g.eval _) =
        (f₁.eval (W₁ j₁) ⊗ₕ f₂.eval (W₂ j₂)).comp
          (x.split h (W₁ j₁) (W₂ j₂) (hW₁ j₁) (hW₂ j₂)).hom) :
    x.IsMap y f₁ f₂ g :=
  x.isMap_of_cogen₂ y f₁ f₂ g _ _ cg₁ cg₂ fun j₁ j₂ => (via_isMap_iff ..).mp (eq j₁ j₂)

end XP₂
end Binary

end OAI.NumberTheory.BSD.LexMod

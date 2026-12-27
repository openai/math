module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Ultra.Into
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Ultra.Desc
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Ultra.Std

/-!
# Rank ultralimits: functoriality
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Ultra

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
open Filter
open scoped ENNReal Topology

universe w v u

variable {I : Type w} {C : I → Type u}
variable [∀ i, Category.{v} (C i)] [∀ i, Abelian (C i)]
variable (U : Ultra C)

variable {J : Type*} {D : J → Type*} [∀ j, Category* (D j)] [∀ j, Abelian (D j)]
variable (V : Ultra D) (r : J → I) (F : ∀ j, C (r j) ⥤ D j)

/-- Compatibility at ultralength zero. -/
def RespectsZero : Prop :=
  ∀ X, U.piLen X = 0 → V.piLen (fun j => (F j).obj (X (r j))) = 0

/-- Compatibility at ultralength zero and on boundedness. -/
structure Respects : Prop where
  zero : U.RespectsZero V r F
  bounded (X) : U.Bounded X → V.Bounded (fun j => (F j).obj (X (r j)))

/-- Preservation of ultralengths. -/
def SameLength : Prop :=
  ∀ X, V.piLen (fun j => (F j).obj (X (r j))) = U.piLen X

section Criteria

variable {U V r F}

lemma SameLength.respects (h : U.SameLength V r F) : U.Respects V r F where
  zero X hX := (h X).trans hX
  bounded X hX := by
    rw [V.bounded_iff, h]
    exact hX

lemma sameLength (hr : Tendsto r V.u U.u)
    (h : ∀ᶠ j in V.u, ∀ X, V.L j ((F j).obj X) = U.L (r j) X) :
    U.SameLength V r F :=
  fun X => tendsto_nhds_unique (V.tendsto_piLen _)
    (((U.tendsto_piLen X).comp hr).congr' (h.mono fun _ hi => (hi _).symm))

lemma respects_of_le {K : ℝ≥0∞} (hK : K ≠ ∞)
    (h : ∀ X, V.piLen (fun j => (F j).obj (X (r j))) ≤ K * U.piLen X) :
    U.Respects V r F where
  zero X hX := le_bot_iff.mp ((h X).trans (by rw [hX, mul_zero]; exact le_rfl))
  bounded X hX := ((h X).trans_lt (lt_top_iff_ne_top.mpr (ENNReal.mul_ne_top hK hX))).ne

lemma respects_of_bound (hr : Tendsto r V.u U.u)
    {K : ℝ≥0∞} (hK : K ≠ ∞)
    (h : ∀ᶠ j in V.u, ∀ X, V.L j ((F j).obj X) ≤ K * U.L (r j) X) :
    U.Respects V r F :=
  respects_of_le hK fun X => le_of_tendsto_of_tendsto (V.tendsto_piLen _)
    (ENNReal.Tendsto.const_mul ((U.tendsto_piLen X).comp hr) (.inr hK))
    (h.mono fun _ hi => hi _)

variable [∀ i, Length (C i)] [∀ j, Length (D j)]
    {u : Ultrafilter I} {v : Ultrafilter J}

lemma std_sameLength (hr : Tendsto r v u) (h : ∀ᶠ j in v, (F j).LenPres) :
    (std C u).SameLength (std D v) r F :=
  sameLength hr (h.mono fun _ hi X => by rw [std_L, std_L, hi])

end Criteria

attribute [local instance] comp_preservesFiniteLimits comp_preservesFiniteColimits

section

variable [∀ j, PreservesFiniteLimits (F j)] [∀ j, PreservesFiniteColimits (F j)]

section

variable (h : U.Respects V r F)

abbrev mapPre : U.Bdd ⥤ V.UL :=
  V.into (fun j => U.Bounded.ι ⋙ Pi.eval C (r j) ⋙ F j)
    (fun X => h.bounded X.obj X.property)

lemma mapPre_inverts :
    U.bddLen.null.isoModSerre.IsInvertedBy (U.mapPre V r F h) := by
  apply Serre.inverts_of_kills
  intro X hX
  change U.bddLen X = 0 at hX
  rw [← len_eq_zero,
    ← ENNReal.ofReal_eq_ofReal_iff (len_nonneg _) le_rfl, V.ofReal_len, ENNReal.ofReal_zero]
  apply h.zero X.obj
  rw [← U.ofReal_bddLen, hX, ENNReal.ofReal_zero]

/-- Map between bounded rank ultralimits. -/
@[instance_reducible]
def map : U.UL ⥤ V.UL where
  obj X := ⟨fun j => (F j).obj (X.rep (r j)), h.bounded _ X.bounded⟩
  map := (U.desc _ (U.mapPre_inverts V r F h)).map
  map_id := (U.desc _ (U.mapPre_inverts V r F h)).map_id
  map_comp := (U.desc _ (U.mapPre_inverts V r F h)).map_comp

instance : PreservesFiniteLimits (U.map V r F h) :=
  inferInstanceAs (PreservesFiniteLimits (U.desc _ (U.mapPre_inverts V r F h)))

instance : PreservesFiniteColimits (U.map V r F h) :=
  inferInstanceAs (PreservesFiniteColimits (U.desc _ (U.mapPre_inverts V r F h)))

instance : (U.map V r F h).Additive :=
  (U.map V r F h).additive_of_preserves_binary_products

@[simp] lemma map_obj_rep (X : U.UL) :
    ((U.map V r F h).obj X).rep = fun j => (F j).obj (X.rep (r j)) := rfl

lemma map_arrow (X Y : U.UL) (f) :
    (U.map V r F h).map (U.arrow X Y f) =
    V.arrow _ _ (fun j => (F j).map (f (r j))) :=
  U.desc_arrow _ (U.mapPre_inverts V r F h) X Y f

lemma fmap_map_cut (X : U.UL) (S) :
    (U.cut X S).fmap (U.map V r F h) =
      V.cut _ (fun j => (S (r j)).fmap (F j)) := by
  let Y : U.UL := ⟨fun i => S i, X.bounded.of_mono (fun i => (S i).arrow)⟩
  let f : ∀ i, Y.rep i ⟶ X.rep i := fun i => (S i).arrow
  have k : U.cut X S = imageSubobject (U.arrow Y X f) := by
    rw [← U.cut_image]
    exact congrArg _ (funext fun i =>
      ((imageSubobject_mono (S i).arrow).trans (Subobject.mk_arrow _)).symm)
  rw [k, Subobject.fmap_image, map_arrow, ← V.cut_image]
  rfl

variable {U V r F}

lemma SameLength.lenPres (s : U.SameLength V r F) :
    (U.map V r F s.respects).LenPres := by
  intro X
  rw [← ENNReal.ofReal_eq_ofReal_iff (len_nonneg _) (len_nonneg _),
    V.ofReal_len, U.ofReal_len]
  exact s X.rep

variable {G : ∀ j, C (r j) ⥤ D j}
    [∀ j, PreservesFiniteLimits (G j)] [∀ j, PreservesFiniteColimits (G j)]
    (k : U.Respects V r G)

/-- Action on transformations. -/
def mapTrans (f : ∀ j, F j ⟶ G j) : U.map V r F h ⟶ U.map V r G k where
  app X := V.arrow _ _ (fun j => (f j).app (X.rep (r j)))
  naturality _ _ := by
    refine U.naturality (U.map V r F h) (U.map V r G k)
      (fun X => V.arrow _ _ (fun j => (f j).app (X.rep (r j)))) ?_
    intro X Y g
    rw [map_arrow, map_arrow, arrow_comp_arrow, arrow_comp_arrow]
    exact congrArg _ (funext fun j => (f j).naturality _)

lemma mapTrans_app (f : ∀ j, F j ⟶ G j) (X) :
    (mapTrans h k f).app X =
      V.arrow _ _ (fun j => (f j).app (X.rep (r j))) := rfl

end

section

variable (h : U.RespectsZero V r F)

include h in
lemma rawMapPre_inverts :
    U.piLen.null.isoModSerre.IsInvertedBy (V.rawInto (fun j => Pi.eval C (r j) ⋙ F j)) := by
  apply Serre.inverts_of_kills
  intro X hX
  change IsZero (V.rawQ.obj (fun j => (F j).obj (X (r j))))
  rw [← elen_eq_zero, elen_rawQ]
  exact h X hX

/-- Map between unbounded rank ultralimits. -/
@[instance_reducible]
def rawMap : U.Raw ⥤ V.Raw where
  obj X := ⟨fun j => (F j).obj (X.rep (r j))⟩
  map := (U.rawDesc _ (U.rawMapPre_inverts V r F h)).map
  map_id := (U.rawDesc _ (U.rawMapPre_inverts V r F h)).map_id
  map_comp := (U.rawDesc _ (U.rawMapPre_inverts V r F h)).map_comp

instance : PreservesFiniteLimits (U.rawMap V r F h) :=
  inferInstanceAs (PreservesFiniteLimits (U.rawDesc _ (U.rawMapPre_inverts V r F h)))

instance : PreservesFiniteColimits (U.rawMap V r F h) :=
  inferInstanceAs (PreservesFiniteColimits (U.rawDesc _ (U.rawMapPre_inverts V r F h)))

instance : (U.rawMap V r F h).Additive :=
  (U.rawMap V r F h).additive_of_preserves_binary_products

@[simp] lemma rawMap_obj_rep (X : U.Raw) :
    ((U.rawMap V r F h).obj X).rep = fun j => (F j).obj (X.rep (r j)) := rfl

lemma rawMap_rawArrow (X Y : U.Raw) (f) :
    (U.rawMap V r F h).map (U.rawArrow X Y f) =
    V.rawArrow _ _ (fun j => (F j).map (f (r j))) :=
  U.rawDesc_rawArrow _ (U.rawMapPre_inverts V r F h) X Y f

lemma fmap_rawMap_rawCut (X : U.Raw) (S) :
    (U.rawCut X S).fmap (U.rawMap V r F h) =
      V.rawCut _ (fun j => (S (r j)).fmap (F j)) := by
  let Y : U.Raw := ⟨fun i => S i⟩
  let f : ∀ i, Y.rep i ⟶ X.rep i := fun i => (S i).arrow
  have k : U.rawCut X S = imageSubobject (U.rawArrow Y X f) := by
    rw [← U.rawCut_image]
    exact congrArg _ (funext fun i =>
      ((imageSubobject_mono (S i).arrow).trans (Subobject.mk_arrow _)).symm)
  rw [k, Subobject.fmap_image, rawMap_rawArrow, ← V.rawCut_image]
  rfl

variable {U V r F}

lemma SameLength.elen_rawMap (s : U.SameLength V r F) (X : U.Raw) :
    elen ((U.rawMap V r F s.respects.zero).obj X) = elen X :=
  (V.elen_rawQ _).trans ((s X.rep).trans (U.elen_rawQ X.rep).symm)

variable {G : ∀ j, C (r j) ⥤ D j}
    [∀ j, PreservesFiniteLimits (G j)] [∀ j, PreservesFiniteColimits (G j)]
    (k : U.RespectsZero V r G)

/-- Action on transformations. -/
def rawMapTrans (f : ∀ j, F j ⟶ G j) : U.rawMap V r F h ⟶ U.rawMap V r G k where
  app X := V.rawArrow _ _ (fun j => (f j).app (X.rep (r j)))
  naturality _ _ := by
    refine U.raw_naturality (U.rawMap V r F h) (U.rawMap V r G k)
      (fun X => V.rawArrow _ _ (fun j => (f j).app (X.rep (r j)))) ?_
    intro X Y g
    rw [rawMap_rawArrow, rawMap_rawArrow, rawArrow_comp_rawArrow, rawArrow_comp_rawArrow]
    exact congrArg _ (funext fun j => (f j).naturality _)

lemma rawMapTrans_app (f : ∀ j, F j ⟶ G j) (X) :
    (rawMapTrans h k f).app X =
      V.rawArrow _ _ (fun j => (f j).app (X.rep (r j))) := rfl

end

end

lemma sameLength_id : U.SameLength U (fun i => i) (fun _ => 𝟭 _) := fun _ => rfl

lemma map_id :
    U.map U (fun i => i) (fun _ => 𝟭 _) U.sameLength_id.respects = 𝟭 _ := by
  refine U.functor_ext (fun _ => rfl) (fun _ _ _ => ?_)
  erw [map_arrow, eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  rfl

lemma rawMap_id :
    U.rawMap U (fun i => i) (fun _ => 𝟭 _) U.sameLength_id.respects.zero = 𝟭 _ := by
  refine U.raw_functor_ext (fun _ => rfl) (fun _ _ _ => ?_)
  erw [rawMap_rawArrow, eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  rfl

variable {U V r F} {K : Type*} {E : K → Type*} [∀ k, Category* (E k)]
    [∀ k, Abelian (E k)] {W : Ultra E} {s : K → J} {G : ∀ k, D (s k) ⥤ E k}

lemma SameLength.comp (h : U.SameLength V r F) (k : V.SameLength W s G) :
    U.SameLength W (fun i => r (s i)) (fun i => F (s i) ⋙ G i) :=
  fun X => (k (fun j => (F j).obj (X (r j)))).trans (h X)

lemma RespectsZero.comp (h : U.RespectsZero V r F) (k : V.RespectsZero W s G) :
    U.RespectsZero W (fun i => r (s i)) (fun i => F (s i) ⋙ G i) :=
  fun X hX => k _ (h X hX)

lemma Respects.comp (h : U.Respects V r F) (k : V.Respects W s G) :
    U.Respects W (fun i => r (s i)) (fun i => F (s i) ⋙ G i) where
  zero := h.zero.comp k.zero
  bounded X hX := k.bounded _ (h.bounded X hX)

variable [∀ j, PreservesFiniteLimits (F j)] [∀ j, PreservesFiniteColimits (F j)]
    [∀ i, PreservesFiniteLimits (G i)] [∀ i, PreservesFiniteColimits (G i)]

lemma map_comp (h : U.Respects V r F) (k : V.Respects W s G) :
    U.map W _ _ (h.comp k) = U.map V r F h ⋙ V.map W s G k := by
  refine U.functor_ext (fun _ => rfl) (fun _ _ _ => ?_)
  rw [map_arrow, Functor.comp_map, map_arrow, map_arrow]
  erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  rfl

lemma rawMap_comp (h : U.RespectsZero V r F) (k : V.RespectsZero W s G) :
    U.rawMap W _ _ (h.comp k) = U.rawMap V r F h ⋙ V.rawMap W s G k := by
  refine U.raw_functor_ext (fun _ => rfl) (fun _ _ _ => ?_)
  rw [rawMap_rawArrow, Functor.comp_map, rawMap_rawArrow, rawMap_rawArrow]
  erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Ultra

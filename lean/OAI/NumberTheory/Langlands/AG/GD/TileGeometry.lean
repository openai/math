module

public import OAI.NumberTheory.Langlands.AG.GD.TileAPI
public import OAI.NumberTheory.Langlands.AG.DimAPI
public import OAI.NumberTheory.Langlands.AG.AmpleAPI
import OAI.NumberTheory.Langlands.AG.Trivial
import OAI.NumberTheory.Langlands.AG.Immersion

/-!
# Geometric helpers for tiles
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.AG.GD

open Set Function Filter _root_.CategoryTheory Space

variable {k : Type} [Field k] {X Y : Space k} {G : GD X} {H : GD Y}

variable {f : Y ⟶ X} {F : Map H G f} {r : EPicR G} {U : Set X.Pt}

lemma range_pt_eq {Z : Space k} {i : Z ⟶ X} (hi : Mono i)
    (g : Y ⟶ Z) (e : g ≫ i = f) :
    range (ptMap g) = ptMap i ⁻¹' range (ptMap f) := by
  rw [← e, ptMap_comp', range_comp, preimage_image_eq _ (injective_ptMap i)]

lemma onSet_lift (ho : IsOpen U) (f : Y ⟶ X) (h : range (ptMap f) ⊆ U) :
    ∃ g, g ≫ (X.onSet U).ι = f :=
  (openImm_onSet ho).exists_lift f (by rwa [range_ptMap_onSet])

lemma range_onSet_comp {V : Set Y.Pt} (f : Y ⟶ X) :
    range (ptMap ((Y.onSet V).ι ≫ f)) = ptMap f '' V := by
  rw [ptMap_comp', range_comp, range_ptMap_onSet]

lemma Map.Cart.factor_cart (hc : F.Cart) {Z : Space k} {I : GD Z} {i : Z ⟶ X}
    [Mono i] {D : Map I G i} (hd : D.Cart) (g : Y ⟶ Z) (e : g ≫ i = f) :
    ∃ E : Map H I g, E.Cart ∧ EPicR.pull (E.trans D) = EPicR.pull F := by
  obtain ⟨E, he⟩ := hd.factor F g e
  exact ⟨E, .of_trans (((E.trans D).cart_congr F e he).mpr hc) hd, pull_eq _ _ e he⟩

lemma Rich.factor {Z : Space k} {I : GD Z} {i : Z ⟶ X} [Mono i] {D : Map I G i}
    (h : I.Rich) (hd : D.Cart) (hc : F.Cart) (he : ∃ g, g ≫ i = f) : H.Rich := by
  obtain ⟨g, e⟩ := he
  obtain ⟨_, he, _⟩ := hc.factor_cart hd g e
  exact h.pull _ he

lemma rich_preimage (h : (G.onSet U).Rich) (ho : IsOpen U) (hs : G.Stable U) (hc : F.Cart)
    {V} (ht : H.Stable V) (hm : MapsTo (ptMap f) V U) :
    (H.onSet V).Rich :=
  h.factor hs.cart_onSet (ht.cart_onSet.trans hc)
    (onSet_lift ho _ (by rw [range_onSet_comp]; exact hm.image_subset))

variable [ChartDimAPI k] [AmpleAPI]

lemma ample_imm (hx : Charted X) {L : QC.Line X} (ha : Ample L) (hf : Immersion f) :
    Ample (L.pull f) := by
  obtain ⟨Z, i, j, hi, hj, rfl⟩ := hf
  have := (hx.openImm hj).noetherian
  exact (ha.pull_open hj inferInstance).pull_affine hi.affine

lemma quasi_imm (hx : Charted X) (hq : IsQuasiAffine X) (hf : Immersion f) :
    IsQuasiAffine Y :=
  ample_imm hx hq.ample_one hf

lemma ample_factor {Z : Space k} {i : Z ⟶ X} (hz : Charted Z)
    (hi : Immersion i) (hf : Immersion f) (e : ∃ g, g ≫ i = f)
    {L : QC.Line X} (ha : Ample (L.pull i)) : Ample (L.pull f) := by
  obtain ⟨g, rfl⟩ := e
  exact ample_imm hz ha (hf.of_comp hi.separated)

lemma quasi_factor {Z : Space k} {i : Z ⟶ X} (hz : Charted Z)
    (hi : Immersion i) (hf : Immersion f) (e : ∃ g, g ≫ i = f)
    (hq : IsQuasiAffine Z) : IsQuasiAffine Y :=
  ample_factor hz hi hf e (L := .one _) hq.ample_one

lemma quasi_shade (hx : Charted X) {L : ELine G} (ha : Ample L.val)
    (h : (EPicR.cls L).Shade U) (hf : Immersion f) (hr : range (ptMap f) ⊆ U) :
    IsQuasiAffine Y := by
  obtain ⟨n, hn, s, _, hs⟩ := EPicR.shade_cls.mp h
  have han : Ample (L.pow n).val := ha.pow (by exact_mod_cast hn)
  have ht : (s.pull f).nonvanishing = univ := by
    rw [s.nonvanishing_pull (L.pow n).val.isLine.isBundle, hs, preimage_eq_univ_iff]
    exact hr
  have : IsIso (s.pull f).hom := QC.Sec.isIso_hom_of_univ (L := (L.pow n).val.pull f) _ ht
  exact (ample_imm hx han hf).of_iso (M := .one _) (asIso (s.pull f).hom).symm

omit [ChartDimAPI k] in
lemma ample_rel (hq : IsQuasiAffine X) {L : QC.Line Y} (ha : RelAmple f L) : Ample L := by
  obtain ⟨n, hn⟩ := (ha.eventually_ample hq.ample_one).exists
  change Ample (L.mul ((QC.Line.one Y).pow n)) at hn
  exact hn.of_iso (((QC.Line.cls_eq_iff _ L).mp (by simp)).some)

lemma tileAmple_rel {L : QC.Line Y} (ha : RelAmple f L) (hx : Charted X) (hy : Charted Y)
    (G : GD X) : G.TileAmple f L := by
  intro x
  refine ⟨univ, isOpen_univ, G.stable_univ, mem_univ _, ?_⟩
  intro V hl _ _ _ _ hq
  let i := (X.red V).ι
  have hw := hy.pb (hx.red hl) hx f i
  have hamp := ample_rel hq (ha.base (pb.isPullback f i))
  have hl' := hl.preimage (continuous_ptMap f)
  refine ample_factor hw ((hx.red_immersion hl).pb_fst f) (hy.red_immersion hl') ?_ hamp
  let j := (Y.red (ptMap f ⁻¹' V)).ι
  obtain ⟨g, hg⟩ := (hy.red hl').reduced.exists_red_lift (T := V) (j ≫ f) (by
    rw [ptMap_comp', range_comp, range_red]
    exact image_preimage_subset _ _)
  exact ⟨pb.lift _ g hg.symm, pb.lift_fst ..⟩

omit [ChartDimAPI k] in
lemma tileAmple_id (G : GD X) (L : QC.Line X) : G.TileAmple (𝟙 _) L := by
  intro x
  refine ⟨univ, isOpen_univ, G.stable_univ, mem_univ _, ?_⟩
  intro V _ _ _ _ _ hq
  rw [show ptMap (𝟙 X) = _root_.id from funext ptMap_id, preimage_id]
  exact hq.ample _

lemma Patch.of_imm (h : G.Patch r U) (hx : Charted X)
    (hc : F.Cart) (hf : Immersion f) {s : EPicR H} {V} (hs : s.Shade V)
    (hm : MapsTo (ptMap f) V U) : H.Patch s V := by
  refine ⟨hs, ?_, rich_preimage h.rich h.isOpen h.stable hc hs.stable hm⟩
  have ho := openImm_onSet h.isOpen
  exact quasi_factor (hx.openImm ho) ho.immersion ((openImm_onSet hs.isOpen).immersion.comp hf)
    (onSet_lift h.isOpen _ (by rw [range_onSet_comp]; exact hm.image_subset)) h.quasi

lemma Patch.smaller (h : G.Patch r U) (hx : Charted X) {s : EPicR G} {V} (hs : s.Shade V)
    (hv : V ⊆ U) : G.Patch s V :=
  h.of_imm hx (cart_refl _) (.of_isIso _) hs (by simpa [MapsTo])

lemma Patch.imm (h : G.Patch r U) (hx : Charted X)
    (hc : F.Cart) (hf : Immersion f) :
    H.Patch (EPicR.pull F r) (ptMap f ⁻¹' U) :=
  h.of_imm hx hc hf (h.shade.pull F) (mapsTo_preimage _ _)

omit [AmpleAPI] in
lemma TileBase.red_factor (hb : G.TileBase) {S} (hs : G.Stable S) (hcl : IsClosed S)
    (hc : F.Cart) (hy : Charted Y) {y} (hp : H.PrincipalPoint y) (hyS : ptMap f y ∈ S) :
    ∃ g, g ≫ (X.red S).ι = f ∧
      ∃ D : Map H (G.red S) g, D.Cart ∧
        EPicR.pull (D.trans (G.redMap S)) = EPicR.pull F := by
  obtain ⟨g, e⟩ := hy.reduced.exists_red_lift f (hp.range_subset F hcl hs hyS)
  exact ⟨g, e, hc.factor_cart (hb.cart_red hs hcl.isLocallyClosed) g e⟩

lemma tile_hull (hb : G.TileBase) (hr : RealCoeff.Rational r)
    (h : ∀ x : X.Pt, ∃ U, U.Nonempty ∧
      (G.red (G.hull {x})).Patch (EPicR.pull (G.redMap _) r) U) :
    G.Tile r := by
  refine ⟨hr, ?_⟩
  intro Y H f F hc hy hf y hp
  let x := ptMap f y
  obtain ⟨U, hn, hU⟩ := h x
  have hl := G.isClosed_hull {x}
  obtain ⟨g, e, D, hd, eD⟩ := hb.red_factor (G.stable_hull _) hl hc hy hp
    (G.mem_hull_singleton x)
  have hg : Immersion g := Immersion.of_comp (by rw [e]; exact hf.immersion)
    (hb.obj.red_closed hl).immersion.separated
  rw [← eD, EPicR.pull_comp]
  refine ⟨_, ?_, hU.imm (hb.obj.red hl.isLocallyClosed) hd hg⟩
  obtain ⟨u, eu, hpu⟩ := hb.hull_point x
  have ee : ptMap g y = u := injective_ptMap (X.red _).ι (by rw [← ptMap_comp, e, eu])
  exact mem_preimage.mpr (ee.symm ▸ hpu.mem_of_isOpen hU.stable hU.isOpen hn)

end OAI.NumberTheory.Langlands.AG.GD

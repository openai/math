module

public import OAI.NumberTheory.Langlands.AG.GD.TileUniform
import OAI.NumberTheory.Langlands.AG.Immersion

/-!
# Transferring tile classes
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.AG.GD

open Set Function Filter _root_.CategoryTheory Space

variable {k : Type} [Field k] {X Y : Space k} {G : GD X} {H : GD Y}

/-- Clearing invariant cuts from an open restriction. -/
class Clear (k : Type) [Field k] : Prop where
  shade {X : Space k} {G : GD X} (hb : G.TileBase)
    {r : EPicR G} {U} (hu : r.Shade U)
    (L : ELine G) {V} (hv : (EPicR.cls (L.pull (G.onSetMap U))).Shade V) :
    ∀ᶠ n : ℕ in atTop, (EPicR.cls L + n • r).Shade (ptMap (X.onSet U).ι '' V)

variable [Clear k] [ChartDimAPI k] [AmpleAPI]
  {r : EPicR G} {U S : Set X.Pt} {x : X.Pt}

/-- Local perturbation. Requires a shade that restricts to a rich stage,
with the perturbing line ample there. -/
lemma patch_perturb (hb : G.TileBase) (hp : G.PrincipalPoint x)
    (hu : r.Shade U) (hxu : x ∈ U) (hr : (G.onSet U).Rich)
    (L : ELine G) (ha : Ample (L.val.pull (X.onSet U).ι))
    (hs : G.Stable S) (ho : IsOpen S) (hx : x ∈ S) :
    ∃ W, IsOpen W ∧ x ∈ W ∧ W ⊆ S ∧
      ∀ᶠ n : ℕ in atTop, G.Patch (EPicR.cls L + n • r) W := by
  let i := (X.onSet U).ι
  let F := G.onSetMap U
  have hi := openImm_onSet hu.isOpen
  have ch := hb.obj.openImm hi
  obtain ⟨u, eu⟩ := (range_ptMap_onSet U).symm.subset hxu
  have hpu : (G.onSet U).PrincipalPoint u :=
    hu.stable.cart_onSet.principal_open hi (by rwa [eu])
  obtain ⟨V, huv, hv, hs'⟩ := hr _ (cart_refl _) ch u hpu (L.pull F) ha _
    (ho.preimage (continuous_ptMap i)) (hs.preimage F) (mem_preimage.mpr (eu.symm ▸ hx))
  let W := ptMap i '' V
  have hw := hi.isOpenMap _ hv.isOpen
  refine ⟨W, hw, ⟨u, huv, eu⟩, image_subset_iff.mpr hs', ?_⟩
  filter_upwards [Clear.shade hb hu L hv] with n hn
  obtain ⟨g, e⟩ := hi.exists_lift (X.onSet W).ι (by rw [range_ptMap_onSet]; exact image_subset_range _ _)
  have hg : OpenImm g := .of_comp (g := i) (by rw [e]; exact openImm_onSet hw)
  refine ⟨hn, quasi_shade ch ha hv hg.immersion ?_,
    hr.factor hu.stable.cart_onSet hn.stable.cart_onSet ⟨g, e⟩⟩
  rw [range_pt_eq hi.mono g e, range_ptMap_onSet]
  exact (preimage_image_eq _ hi.injective).subset

lemma Patch.perturb (h : G.Patch r U) (hb : G.TileBase) (hp : G.PrincipalPoint x)
    (hxu : x ∈ U) (L : ELine G) :
    ∃ n : ℕ, ∃ W, x ∈ W ∧ (EPicR.cls L + n • r).Shade W := by
  obtain ⟨W, _, hx, _, he⟩ := patch_perturb hb hp h.shade hxu h.rich L
    (h.quasi.ample _) G.stable_univ isOpen_univ (mem_univ _)
  obtain ⟨n, hn⟩ := he.exists
  exact ⟨n, W, hx, hn.shade⟩

lemma tile_inside (h : G.Tile r) (hb : G.TileBase) (hp : G.PrincipalPoint x)
    (hs : G.Stable S) (ho : IsOpen S) (hx : x ∈ S) :
    ∃ W, x ∈ W ∧ G.Patch r W ∧ W ⊆ S := by
  obtain ⟨U, hu, hU⟩ := h.patch hb.obj hp
  obtain ⟨W, _, hw, hws, he⟩ := patch_perturb hb hp hU.shade hu hU.rich (.one _)
    (hU.quasi.ample _) hs ho hx
  obtain ⟨n, hn, p⟩ := ((eventually_gt_atTop (0:ℕ)).and he).exists
  rw [show EPicR.cls (.one G) = 0 from map_zero RealCoeff.of, zero_add] at p
  exact ⟨W, hw, ⟨(EPicR.Shade.nsmul_iff hn).mp p.shade, p.quasi, p.rich⟩, hws⟩

variable {f : Y ⟶ X}

omit [Clear k] in
lemma quasi_image_red (hx : Charted X) (hcl : IsClosed S)
    {V : Set (X.red S).space.Pt} (ho : IsOpen V)
    (hq : IsQuasiAffine ((X.red S).space.onSet V).space) :
    IsLocallyClosed (ptMap (X.red S).ι '' V) ∧
    IsQuasiAffine (X.red (ptMap (X.red S).ι '' V)).space := by
  let i := (X.red S).ι
  have cl := hx.red_closed hcl
  have hl := ho.isLocallyClosed.image cl.pt.isInducing cl.pt.isClosed_range.isLocallyClosed
  let j := (X.red (ptMap i '' V)).ι
  have hsub : ptMap i '' V ⊆ S :=
    (image_subset_range _ _).trans (range_red S).subset
  obtain ⟨g, e⟩ := (hx.red hl).reduced.exists_red_lift (T := S) j ((range_red _).subset.trans hsub)
  have hg : Immersion g := Immersion.of_comp (by rw [e]; exact hx.red_immersion hl)
    cl.immersion.separated
  have hv := openImm_onSet ho
  refine ⟨hl, quasi_factor ((hx.red hcl.isLocallyClosed).openImm hv)
    hv.immersion hg (onSet_lift ho _ ?_) hq⟩
  rw [range_pt_eq (by infer_instance) g e, range_red]
  exact (preimage_image_eq _ cl.pt.injective).subset

lemma tile_transfer (h : G.Tile r) (hb : G.TileBase) (F : Map H G f) (hc : F.Cart)
    (hy : Charted Y) (L : ELine H) (ha : TileAmple G f L.val) :
    ∀ᶠ n : ℕ in atTop, H.Tile (EPicR.cls L + n • EPicR.pull F r) := by
  refine tile_uniform (hb.pull F hc hy) _ (fun n => (RealCoeff.rational_of _).add ?_) ?_
  · rw [← Nat.cast_smul_eq_nsmul ℚ]
    exact (h.rational.map _).smul _
  intro Z I j D hd hz hj z hp
  -- Find a small patch on hull of x
  let x := ptMap (j ≫ f) z
  obtain ⟨S, ho, hs, hx, hS⟩ := ha x
  have cl := G.isClosed_hull {x}
  have st := G.stable_hull {x}
  obtain ⟨u, eu, hpu⟩ := hb.hull_point x
  let i := (X.red (G.hull {x})).ι
  obtain ⟨U, hu, hU, hsub⟩ := tile_inside (h.red hb st cl) (hb.red st cl.isLocallyClosed)
    hpu (hs.preimage (G.redMap _)) (ho.preimage (continuous_ptMap i))
    (mem_preimage.mpr (eu.symm ▸ hx))
  -- Obtain ampleness on preimage of U
  obtain ⟨hl, hq⟩ := quasi_image_red hb.obj cl hU.isOpen hU.quasi
  have hamp := hS _ hl ((hb.cart_red st cl.isLocallyClosed).image hU.stable)
    (image_subset_iff.mpr hsub)
    ((image_subset_range _ _).trans (range_red _).subset)
    ⟨u, hu, eu⟩ hq
  obtain ⟨g, e, B, hB, eB⟩ := hb.red_factor st cl (hd.trans hc) hz hp (G.mem_hull_singleton x)
  let T := ptMap g ⁻¹' U
  have amp : Ample (L.val.pull ((Z.onSet T).ι ≫ j)) := by
    have hl' := hl.preimage (continuous_ptMap f)
    have ht := openImm_onSet (hU.isOpen.preimage (continuous_ptMap g))
    refine ample_factor (hy.red hl') (hy.red_immersion hl') (ht.immersion.comp hj.immersion)
      ((hz.openImm ht).reduced.exists_red_lift _ ?_) hamp
    rw [range_onSet_comp]
    rintro _ ⟨v, hv, rfl⟩
    exact ⟨_, mem_preimage.mp hv, by rw [← ptMap_comp, e, ptMap_comp]⟩
  -- Apply perturbation lemma
  have shade := hU.shade.pull B
  rw [← EPicR.pull_comp, eB, EPicR.pull_comp] at shade
  have eq : ptMap g z = u := injective_ptMap i (by rw [← ptMap_comp, e, eu])
  have hzT : z ∈ T := mem_preimage.mpr (eq.symm ▸ hu)
  obtain ⟨W, hw, hzw, _, he⟩ := patch_perturb (hb.pull _ (hd.trans hc) hz) hp shade hzT
    (rich_preimage hU.rich hU.isOpen hU.stable hB shade.stable (mapsTo_preimage _ _))
    (L.pull D) amp I.stable_univ isOpen_univ (mem_univ _)
  exact ⟨W, hw, hzw, by simpa only [map_add, map_nsmul, EPicR.pull_cls]⟩

end OAI.NumberTheory.Langlands.AG.GD

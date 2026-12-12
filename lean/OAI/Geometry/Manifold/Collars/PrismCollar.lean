import OAI.Geometry.Manifold.Collars.PrismFaces

/-!
In a prism chart the collar agrees locally with the product collar along the open side.
Compactness gives a uniform collar depth near the equator.
-/

namespace OAI.Geometry.Manifold.Collars

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 2048

open Gluing Cutting
open Set Function Filter _root_.Topology
open TangentOrientation
open Sum (inl inr)

section
universe u
lemma PrismCollar.uniform {Y : Type u} [TopologicalSpace Y] [CompactSpace Y]
    {P : Half → Y → Prop} (h : ∀ y, ∀ᶠ z in 𝓝 ((0 : Half), y), P z.1 z.2) :
    ∀ᶠ t in 𝓝 (0 : Half), ∀ y, P t y := by
  have a : ∀ᶠ t in 𝓝 (0 : Half), ∀ y ∈ (univ : Set Y), P t y :=
    isCompact_univ.eventually_forall_of_forall_eventually fun y _ => h y
  exact a.mono fun _ g y => g y trivial

lemma PrismCollar.exists_depth_of_eventually {P : Half → Prop} (h : ∀ᶠ t in 𝓝 (0 : Half), P t) :
    ∃ d : Half, 0 < d ∧ ∀ t ≤ d, P t :=
  let ⟨d, g⟩ := Prism.halfWidth h
  ⟨toHalf d, d.prop.1, g⟩

namespace PrismCollar
variable {n : ℕ} {M : CompactPiece (n+1)} (T : Prism M)

abbrev openSide := T.side ∘ Prod.map id ClosedBand.into

lemma openSide_loc : (T.page.bd.atlas.prod bandAtlas).LocalDiffeo M.bd.atlas (openSide T) :=
  T.smoothCut.red

local instance trayDoubleCompact (K : OpenManifold n) [CompactSpace K.X] :
    CompactSpace (Cylinder.boundary K).X := inferInstanceAs (CompactSpace (K.X ⊕ K.X))

open Gluing.Rounding

lemma box_collar_germ (p) :
    ∀ᶠ z in 𝓝 ((0 : Half), p),
      T.productHomeo (T.page.toCollaredPiece.collar z.2.1 z.1, ClosedBand.into z.2.2) =
        M.toCollaredPiece.collar (openSide T z.2) z.1 := by
  let v := Prod.map (id (α := T.page.bd.X)) ClosedBand.into
  have germ := TripleGluing.Prism.tileGerm (P := T.slit) (.inl rfl) (v p)
    ((Cylinder.manifold T.page.bd).inner_not_boundary p)
  filter_upwards [
    (((continuous_id.prodMap ClosedBand.isOpenEmbedding_into.continuous).comp continuous_snd).prodMk
        continuous_fst).continuousAt.eventually germ,
    continuous_fst.continuousAt.eventually T.productHomeo_rounding] with ⟨d, w⟩ g h
  exact (congrArg T.productHomeo
    ((T.slit.rounding_red standard (CollaredCylinder.corner T.page.body) (v w, d)).symm.trans
      (congrArg T.rounding g))).trans (h _)

def absoluteHeight (d : Half) (y : M.bd.X) : ℝ :=
  |(T.productHomeo.symm (M.toCollaredPiece.collar y d)).2.val|

lemma absoluteHeight_openSide (p) : absoluteHeight T 0 (openSide T p) = |p.2.val| := by
  unfold absoluteHeight openSide; rw [comp_apply, ← T.productHomeo_side, T.productHomeo.symm_apply_apply]; rfl

lemma openSide_inj : Injective (openSide T) :=
  fun _ _ h =>
    let g := Prod.mk.inj (T.slit.pushout.closed_left.injective h)
    Prod.ext g.1 (ClosedBand.isOpenEmbedding_into.injective g.2)

lemma absoluteHeight_into (y) (h : absoluteHeight T 0 y < 1) : y ∈ range (openSide T) := by
  let p := T.productHomeo.symm (M.toCollaredPiece.collar y 0)
  let w : Band := ⟨p.2.val, abs_lt.mp h⟩
  have hw : T.productHomeo (p.1, ClosedBand.into w) = M.toCollaredPiece.collar y 0 :=
    T.productHomeo.apply_symm_apply _
  rcases T.page.body.inner_or_boundary p.1 with ⟨x,hx⟩|⟨x,hx⟩
  · erw [← hx, ← T.interiorDiffeo_productHomeo] at hw
    exact (M.body.inner_not_boundary _ ⟨y, hw.symm⟩).elim
  exact ⟨(x, w), M.body.collar.isClosedEmbedding_boundary.injective
    ((T.productHomeo_side x (ClosedBand.into w)).symm.trans (by rw [← hx] at hw; exact hw))⟩

lemma buffer :
    ∀ᶠ t in 𝓝 (0 : Half), ∀ y,
      min (absoluteHeight T t y) (absoluteHeight T 0 y) ≤ 1/2 →
      ∃ p, openSide T p = y ∧
         T.productHomeo (T.page.toCollaredPiece.collar p.1 t, ClosedBand.into p.2) =
           M.toCollaredPiece.collar y t := by
  refine uniform fun y => ?_
  by_cases h : absoluteHeight T 0 y < 1
  · obtain ⟨p, rfl⟩ := absoluteHeight_into T y h
    have m := (IsOpenEmbedding.id.prodMap
      (SmoothStructure.LocalDiffeo.isOpenEmbedding (openSide_loc T) (openSide_inj T))).map_nhds_eq ((0 : Half), p)
    change _ = 𝓝 (0, openSide T p) at m
    rw [← m, eventually_map]
    filter_upwards [box_collar_germ T p] with ⟨t, q⟩ e
    exact fun _ => ⟨q, rfl, e⟩

  have c : Continuous (uncurry (absoluteHeight T)) :=
    (continuous_subtype_val.comp (continuous_snd.comp
      (T.productHomeo.symm.continuous.comp (M.body.collar.emb.continuous.comp continuous_swap)))).abs
  have e := (c.min (c.comp (continuous_const (y := 0) |>.prodMk continuous_snd))).continuousAt
      (x := (0, y)) (U := Ioi (1/2))
  filter_upwards [e (lt_mem_nhds (lt_min (by change _ < absoluteHeight T 0 y; linarith)
    (by change _ < absoluteHeight T 0 y; linarith)))] with z hz using fun k => (not_le.mpr hz k).elim

lemma strip :
    ∀ᶠ t in 𝓝 (0:Half), ∀ (w : Gluing.Band), |w.val| ≤ 1/2 → ∀ x y,
      (T.productHomeo (x, ClosedBand.into w) = M.toCollaredPiece.collar y t ↔
        ∃ z, x = T.page.toCollaredPiece.collar z t ∧ y = openSide T (z,w)) := by
  filter_upwards [buffer T] with t k
  intro w h x y
  constructor
  · intro e
    obtain ⟨⟨z, v⟩, rfl, hz⟩ := k y ((min_le_left ..).trans (by
      unfold absoluteHeight
      rw [← e, T.productHomeo.symm_apply_apply]; exact h))
    have ⟨hx, hv⟩ := Prod.mk.inj (T.productHomeo.injective (e.trans hz.symm))
    obtain rfl := ClosedBand.isOpenEmbedding_into.injective hv
    exact ⟨z, hx, rfl⟩
  rintro ⟨z, rfl, rfl⟩
  obtain ⟨p, g, hp⟩ := k (openSide T (z, w)) ((min_le_right ..).trans (by rw [absoluteHeight_openSide]; exact h))
  obtain rfl := openSide_inj T g
  exact hp

end PrismCollar

end

end

end OAI.Geometry.Manifold.Collars

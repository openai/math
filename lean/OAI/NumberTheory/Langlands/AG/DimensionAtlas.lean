module

public import OAI.NumberTheory.Langlands.AG.DimensionRelative
public import OAI.NumberTheory.Langlands.AG.SmoothDefs
public import Mathlib.Topology.NoetherianSpace
public import Mathlib.Topology.Sober
import OAI.NumberTheory.Langlands.AG.Fibers
import OAI.NumberTheory.Langlands.AG.Formula
import OAI.NumberTheory.Langlands.AG.T0

/-!
# Dimension of algebraic spaces

We consider spaces admitting an étale surjection from a topologically
Noetherian scheme locally of finite expansion, with point fibers finite.
The function `dimCl` is preserved by étale morphisms and nonincreasing
under arbitrary morphisms.
-/

@[expose] public section

open CategoryTheory TopologicalSpace

namespace OAI.NumberTheory.Langlands.AG

open Langlands
open Space

variable {k : Type} [Field k] {X Y U V : Space k} {a : U ⟶ X} {f : X ⟶ Y}

structure DimAtlas (a : U ⟶ X) : Prop where
  lfe : LocallyFiniteExpansion (toPt U)
  noeth : NoetherianSpace U.Pt
  etale : Etale a
  surj : Function.Surjective (ptMap a)
  finite (x) : Set.Finite (ptMap a ⁻¹' {x})

def HasDimAtlas (X : Space k) : Prop := ∃ (U : Space k) (a : U ⟶ X), DimAtlas a

namespace DimAtlas

lemma goingDown (h : DimAtlas a) {u : U.Pt} {x : X.Pt} (he : x ≤ ptMap a u) :
    ∃ v ≤ u, ptMap a v = x := by
  have ho := h.etale.smooth.flat.isOpenMap h.etale.smooth.locallyFinitePresentation
  have : u ∈ closure (ptMap a ⁻¹' {x}) :=
    ho.preimage_closure_subset_closure_preimage (specializes_iff_mem_closure.mp he)
  rw [← Set.biUnion_of_singleton (ptMap a ⁻¹' {x}), (h.finite x).closure_biUnion] at this
  obtain ⟨v, hv, hs⟩ := Set.mem_iUnion₂.mp this
  exact ⟨v, specializes_iff_mem_closure.mpr hs, hv⟩

lemma same (h : DimAtlas a) {u v : U.Pt} (e : ptMap a u = ptMap a v) :
    dimCl u = dimCl v := by
  obtain ⟨z, rfl, rfl⟩ := (pb.isPullback a a).exists_pt u v e
  exact (Etale.dimCl_eq (h.etale.pb_fst a) h.lfe z).trans
    (Etale.dimCl_eq (h.etale.pb_snd a) h.lfe z).symm

lemma mono (h : DimAtlas a) {u v : U.Pt} (e : ptMap a u ≤ ptMap a v) :
    dimCl v ≤ dimCl u := by
  obtain ⟨w, hw, he⟩ := h.goingDown e
  exact (dimCl_le hw).trans_eq (h.same he)

lemma drop (h : DimAtlas a) {u v : U.Pt} (e : ptMap a u ≤ ptMap a v)
    (ne : ptMap a u ≠ ptMap a v) : dimCl v < dimCl u := by
  obtain ⟨w, hw, he⟩ := h.goingDown e
  rw [← h.same he]
  refine Order.coheight_strictAnti (lt_of_le_not_ge hw ?_) (h.lfe.dimCl_lt_top _)
  have := h.lfe.scheme
  exact fun he' => ne (he.symm.trans (congrArg _ (Specializes.antisymm hw he').eq))

lemma strictMono (h : DimAtlas a) : StrictMono (ptMap a) := by
  intro u v he
  have hlt := Order.coheight_strictAnti he (h.lfe.dimCl_lt_top _)
  exact lt_of_le_not_ge (Specializes.map he.le (continuous_ptMap a))
    (fun h' => hlt.not_ge (h.mono h'))

lemma dimCl_atlas (h : DimAtlas a) (u : U.Pt) :
    dimCl (ptMap a u) = dimCl u := by
  refine le_antisymm ?_ (Order.coheight_le_coheight_apply_of_strictMono _ h.strictMono u)
  let n := (dimCl u).toNat
  have he : dimCl u = (n : ℕ∞) := (ENat.natCast_toNat (h.lfe.dimCl_lt_top _).ne).symm
  generalize n = d at he
  induction d using Nat.strong_induction_on generalizing u with
  | h d ih =>
    rw [he]
    refine Order.coheight_le_coe_iff.mpr (fun y hy => ?_)
    obtain ⟨v, rfl⟩ := h.surj y
    have hv : dimCl v = ((dimCl v).toNat : ℕ∞) := (ENat.natCast_toNat (h.lfe.dimCl_lt_top _).ne).symm
    have hlt : dimCl v < d := (h.drop hy.le hy.ne).trans_eq he
    exact lt_of_le_of_lt (ih _ (Nat.cast_lt.mp (hv.symm.trans_lt hlt)) _ hv) hlt

end DimAtlas

namespace HasDimAtlas

lemma noetherian (h : HasDimAtlas X) : NoetherianSpace X.Pt := by
  obtain ⟨U, a, h⟩ := h
  have := h.noeth
  exact noetherianSpace_of_surjective _ (continuous_ptMap a) h.surj

lemma t0 (h : HasDimAtlas X) : T0Space X.Pt := by
  obtain ⟨U, a, h⟩ := h
  constructor
  intro x y e
  obtain ⟨u, rfl⟩ := h.surj x
  obtain ⟨v, rfl⟩ := h.surj y
  by_contra he
  exact (h.drop e.specializes he).not_ge (h.mono e.symm.specializes)

lemma dimCl_lt_top (h : HasDimAtlas X) (x : X.Pt) : dimCl x < ⊤ := by
  obtain ⟨U, a, h⟩ := h
  obtain ⟨u, rfl⟩ := h.surj x
  rw [h.dimCl_atlas]
  exact h.lfe.dimCl_lt_top _

lemma dim_lt_top (h : HasDimAtlas X) : dim X < ⊤ := by
  obtain ⟨U, a, h⟩ := h
  have := h.noeth
  refine lt_of_le_of_lt (dim_le_iff.mpr (fun x => ?_)) h.lfe.dim_lt_top
  obtain ⟨u, rfl⟩ := h.surj x
  rw [h.dimCl_atlas]
  exact dimCl_le_dim _

private lemma dimCl_map_aux (hx : HasDimAtlas X) (hy : HasDimAtlas Y) (f : X ⟶ Y) (x : X.Pt) :
    dimCl (ptMap f x) ≤ dimCl x ∧ (Etale f → dimCl (ptMap f x) = dimCl x) := by
  obtain ⟨U, a, ha⟩ := hx
  obtain ⟨V, b, hb⟩ := hy
  obtain ⟨u, rfl⟩ := ha.surj x
  rw [ha.dimCl_atlas, ← ptMap_comp]
  obtain ⟨v, hv⟩ := hb.surj (ptMap (a ≫ f) u)
  rw [← hv, hb.dimCl_atlas]
  obtain ⟨z, rfl, rfl⟩ := (pb.isPullback _ _).exists_pt _ _ hv
  have h : Etale (pb.snd b (a ≫ f)) := hb.etale.pb_snd _
  rw [Etale.dimCl_eq h ha.lfe]
  have h' : LocallyFiniteExpansion (toPt (pb b (a ≫ f))) :=
    h.locallyFiniteExpansion.comp ha.lfe
  exact ⟨h'.dimCl_image_le hb.lfe _ z, fun hf =>
    Etale.dimCl_eq ((ha.etale.comp hf).pb_fst _) hb.lfe z⟩

lemma dimCl_map_le (hx : HasDimAtlas X) (hy : HasDimAtlas Y) (f : X ⟶ Y) (x : X.Pt) :
    dimCl (ptMap f x) ≤ dimCl x :=
  (dimCl_map_aux hx hy f x).1

lemma dimCl_etale (hx : HasDimAtlas X) (hy : HasDimAtlas Y) (hf : Etale f) (x : X.Pt) :
    dimCl (ptMap f x) = dimCl x :=
  (dimCl_map_aux hx hy f x).2 hf

lemma goingDown (hy : HasDimAtlas Y) (hf : Flat f) {x : X.Pt} {y : Y.Pt}
    (he : y ≤ ptMap f x) : ∃ z ≤ x, ptMap f z = y := by
  obtain ⟨V, b, hb⟩ := hy
  have := hb.lfe.scheme
  obtain ⟨v, hv⟩ := hb.surj (ptMap f x)
  obtain ⟨u, hu, rfl⟩ := hb.goingDown (he.trans hv.symm.le)
  have sq := pb.isPullback f b
  obtain ⟨w, rfl, rfl⟩ := sq.exists_pt _ _ hv.symm
  obtain ⟨w', hw, rfl⟩ := Flat.goingDown (hf.base sq) hu
  exact ⟨_, hw.map (continuous_ptMap (pb.fst f b)), by rw [← ptMap_comp, sq.w, ptMap_comp]⟩

lemma isMin_etale (hx : HasDimAtlas X) (hy : HasDimAtlas Y) (hf : Etale f) (x : X.Pt) :
    IsMin (ptMap f x) ↔ IsMin x := by
  refine ⟨fun h z hz => ?_, fun h y he => ?_⟩
  · by_contra hn
    have hle := h (Specializes.map hz (continuous_ptMap f))
    have hle := dimCl_le hle
    rw [hx.dimCl_etale hy hf, hx.dimCl_etale hy hf] at hle
    exact (Order.coheight_strictAnti (lt_of_le_not_ge hz hn) (hx.dimCl_lt_top x)).not_ge hle
  · obtain ⟨z, hz, rfl⟩ := hy.goingDown hf.smooth.flat he
    exact Specializes.map (h hz) (continuous_ptMap f)

private lemma scheme_sober [IsScheme U] : QuasiSober U.Pt := by
  have h : IsOpenCover (fun c : Chart U => (⟨_, c.openImm.isOpen⟩ : Opens U.Pt)) :=
    top_unique fun x _ => Opens.mem_iSup.mpr (by
      obtain ⟨c, hc⟩ := Chart.cover x
      rw [← c.range_ptMap] at hc
      exact ⟨c, hc⟩)
  exact h.quasiSober_iff_forall.mpr fun c =>
    (c.openImm.pt.isEmbedding.toHomeomorph.symm.trans (ptSpec _)).isOpenEmbedding.quasiSober

lemma finite_dense (h : HasDimAtlas X) {S : Set X.Pt} (hS : IsClosed S) :
    ∃ T, T.Finite ∧ S = closure T := by
  obtain ⟨U, a, h⟩ := h
  have := h.noeth
  have := h.lfe.scheme
  have : QuasiSober U.Pt := scheme_sober
  obtain ⟨Z, hZ, hc, hi, e⟩ :=
    NoetherianSpace.exists_finite_set_isClosed_irreducible (hS.preimage (continuous_ptMap a))
  have := hZ.fintype
  choose g hg using fun z : Z => QuasiSober.sober (hi z z.property) (hc z z.property)
  refine ⟨Set.range (ptMap a ∘ g), Set.finite_range _, le_antisymm ?_ (closure_minimal ?_ hS)⟩
  · intro x hx
    obtain ⟨u, rfl⟩ := h.surj x
    obtain ⟨z, hz, hu⟩ := e.le hx
    exact ((hg ⟨z, hz⟩).specializes hu |>.map (continuous_ptMap a)).mem_closed isClosed_closure
      (subset_closure ⟨_, rfl⟩)
  · rintro _ ⟨z, rfl⟩
    exact e.ge ⟨z, z.property, (hg z).mem⟩

private lemma closure_lift {S : Set X.Pt} (hs : S.Finite) {x : X.Pt}
    (h : x ∈ closure S) : ∃ y ∈ S, y ≤ x := by
  rw [← Set.biUnion_of_singleton S, hs.closure_biUnion] at h
  obtain ⟨y, hy, he⟩ := Set.mem_iUnion₂.mp h
  exact ⟨y, hy, specializes_iff_mem_closure.mpr he⟩

lemma quasiSober (h : HasDimAtlas X) : QuasiSober X.Pt := by
  constructor
  intro S hi hc
  obtain ⟨T, ht, rfl⟩ := h.finite_dense hc
  have h' := ht.image (fun x => closure {x})
  obtain ⟨Z, hz, hZ⟩ := isIrreducible_iff_sUnion_isClosed.mp hi h'.toFinset
    (fun Z hz => by
      obtain ⟨x, _, rfl⟩ := h'.mem_toFinset.mp hz
      exact isClosed_closure)
    (fun y hy => by
      obtain ⟨x, hx, he⟩ := closure_lift ht hy
      exact ⟨closure {x}, h'.mem_toFinset.mpr ⟨x, hx, rfl⟩, specializes_iff_mem_closure.mp he⟩)
  obtain ⟨x, hx, rfl⟩ := h'.mem_toFinset.mp hz
  exact ⟨x, le_antisymm (closure_mono (Set.singleton_subset_iff.mpr hx)) hZ⟩

lemma dense_lift (hx : HasDimAtlas X) (hf : DenseRange (ptMap f)) (y : Y.Pt) :
    ∃ x, ptMap f x ≤ y := by
  obtain ⟨T, ht, he⟩ := hx.finite_dense isClosed_univ
  have hy : y ∈ closure (ptMap f '' T) := by
    refine closure_minimal ?_ isClosed_closure (hf y)
    rw [← Set.image_univ, he]
    exact image_closure_subset_closure_image (continuous_ptMap f)
  obtain ⟨_, ⟨x, _, rfl⟩, hx⟩ := closure_lift (ht.image _) hy
  exact ⟨x, hx⟩

variable {n : ℤ}

lemma top_unique (hx : HasDimAtlas X) (hd : DimLE X n)
    {x y : X.Pt} (he : x ≤ y) (hy : HasDim y n) : x = y := by
  have := hx.t0
  refine (Specializes.antisymm he ?_).eq
  by_contra hn
  have hlt : dimCl y < dimCl x :=
    Order.coheight_strictAnti (lt_of_le_not_ge he hn) (hx.dimCl_lt_top y)
  exact (WithBot.coe_lt_coe.mpr hlt).not_ge ((dim_le_iff.mp hd x).trans hy.ge)

lemma finite_hasDim (hx : HasDimAtlas X) (hd : DimLE X n) :
    Set.Finite {x : X.Pt | HasDim x n} := by
  obtain ⟨T, ht, e⟩ := hx.finite_dense isClosed_univ
  refine ht.subset (fun y hy => ?_)
  obtain ⟨x, hxt, he⟩ := closure_lift ht (e.le (Set.mem_univ y))
  exact hx.top_unique hd he hy ▸ hxt

end HasDimAtlas

lemma DimAtlas.of_relation (hl : LocallyFiniteExpansion (toPt U))
    (ha : Etale a) (hs : Function.Surjective (ptMap a))
    (hn : NoetherianSpace (pb a a).Pt) : DimAtlas a := by
  have := hl.scheme
  have he := ha.pb_fst a
  have := he.representable.scheme
  have sq := pb.isPullback a a
  refine ⟨hl, noetherianSpace_of_surjective _ (continuous_ptMap (pb.fst a a)) ?_,
    ha, hs, ?_⟩
  · intro u
    obtain ⟨z, hz, _⟩ := sq.exists_pt u u rfl
    exact ⟨z, hz⟩
  · intro x
    obtain ⟨u, rfl⟩ := hs x
    have := (fiber.embedding (pb.fst a a) u).isInducing.noetherianSpace
    have h := he.pb_snd (ofResidue u)
    have : DiscreteTopology (fiber (pb.fst a a) u).Pt :=
      FormallyUnramified.discrete h.formallyUnramified
        h.smooth.locallyFinitePresentation.locallyFiniteType (Field.toIsField _)
    have : Finite (fiber (pb.fst a a) u).Pt := NoetherianSpace.finite
    refine (Set.finite_range (ptMap (pb.snd a a) ∘ ptMap (fiber.ι (pb.fst a a) u))).subset
      (fun v hv => ?_)
    obtain ⟨z, hz, rfl⟩ := sq.exists_pt u v (Eq.symm hv)
    obtain ⟨w, rfl⟩ := fiber.exists_pt _ _ _ hz
    exact ⟨w, rfl⟩

end OAI.NumberTheory.Langlands.AG

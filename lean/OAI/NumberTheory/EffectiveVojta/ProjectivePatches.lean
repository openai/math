module

public import OAI.NumberTheory.EffectiveVojta.HomogeneousCoordinates
public import OAI.NumberTheory.EffectiveVojta.AffinePatch
import OAI.NumberTheory.Transcendence.Geo.Point.Density
import OAI.NumberTheory.Transcendence.Geo.Point.LocalYoneda

/-!
# Standard affine patches of a projective embedding

The homogeneous coordinates index an affine cover. On each patch the
coordinates are rescaled so the indexed component equals one.
-/

public section
noncomputable section

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.EffectiveVojta

variable {K : Type} [Field K] {X : Scheme.{0}} {π : X ⟶ Sp K}

namespace ProjectiveEmbedding

open CategoryTheory.Limits

variable (e : ProjectiveEmbedding π) (i : Fin e.n)

attribute [local instance] ProjectiveEmbedding.closed

@[expose] def stdOpen : X.Opens := e.j ⁻¹ᵁ PSpace.chart (e.index i)

lemma isAffineOpen_stdOpen : IsAffineOpen (e.stdOpen i) := by
  have h := (PSpace.isAffineOpen_relChart (Sp K) (e.index i)).preimage (prod.lift π e.j)
  change IsAffineOpen ((prod.lift π e.j ≫ prod.snd) ⁻¹ᵁ _) at h
  rwa [prod.lift_snd] at h

@[expose] def ratio (k : Fin e.n) : X.Raw :=
  e.j.rawMap ((PSpace e.ι).rawOf _ (PSpace.ratio (e.index i) (e.index k)))

lemma reg_ratio (k : Fin e.n) : X.RegOn (e.stdOpen i) (e.ratio i k) :=
  ((PSpace e.ι).regOn_rawOf _ _).map e.j

lemma reads_ratio {R : Type} [CommRing R] (x : X.pt R)
    (h : PSpace.InChart (e.j.pt x) (e.index i)) (k : Fin e.n) :
    x.Reads (e.ratio i k) (PSpace.normVec (e.index i) (e.j.pt x) (e.index k)) := by
  rw [ratio, ← Scheme.pt.reads_pt_iff, h.normVec_def]
  exact (e.j.pt x).rawMap_rawOf_appLE _ h _

lemma descends : AChart.Descends π (e.ratio i) (e.stdOpen i) := by
  intro C D _ _ f hf r u x hx
  have hc : PSpace.InChart (e.j.pt x) (e.index i) := fun t _ => hx.mem t

  -- Descend to C in the ambient projective space chart.
  let y := PSpace.ofChart (e.index i) (fun j => u (e.index.symm j))
  have hy : y.map f = e.j.pt x := by
    dsimp only [y]
    rw [PSpace.map_ofChart]
    refine Eq.trans ?_ hc.ofChart_normVec
    congr 1
    funext j
    simpa using (hx.reads (e.index.symm j)).unique (e.reads_ratio i x hc _)
  have hb : (Sp.pt r).map f = π.pt x := by
    apply Sp.ptEquiv.injective
    change ((Sp.pt r).map f).toRingHom = (π.pt x).toRingHom
    rw [Sp.toRingHom_map, Sp.toRingHom_pt, hx.base]

  -- Still lands in the closed subscheme by schematic density.
  let g := prod.lift (Sp.pt r).hom y.hom
  have : IsSchemeTheoreticallyDominant (Sp.map f) := dense_specMap _ hf
  have he : Sp.map f ≫ g = x.hom ≫ prod.lift π e.j := by
    apply prod.hom_ext <;> simp only [g, Category.assoc, prod.lift_fst, prod.lift_snd]
    · exact congrArg Scheme.pt.hom hb
    · exact congrArg Scheme.pt.hom hy
  obtain ⟨a, ha⟩ := IsSchemeTheoreticallyDominant.exists_lift _ _ _ _ he
  have haj : a ≫ e.j = y.hom := by
    simpa only [g, Category.assoc, prod.lift_snd] using ha =≫ prod.snd
  refine ⟨⟨a⟩, fun t => ?_, ?_⟩
  · change (a ≫ e.j) t ∈ PSpace.chart (e.index i)
    rw [haj]
    have hy' : PSpace.InChart y (e.index i) := PSpace.inChart_ofChart ..
    exact hy' trivial
  · apply Scheme.pt.ext
    change Sp.map f ≫ a = x.hom
    rw [← cancel_mono (prod.lift π e.j), Category.assoc, ha, he]

/-- Standard patch. -/
@[expose] def patch : Patch π where
  U := e.stdOpen i
  aff := e.isAffineOpen_stdOpen i
  n := e.n
  z := e.ratio i
  reg := e.reg_ratio i
  gen := AChart.gen_of_descends π (e.isAffineOpen_stdOpen i) _ (e.reg_ratio i)
    (e.descends i)

/-- Covering list in standard order. -/
@[expose] def patches : List (Patch π) := List.ofFn e.patch

theorem patches_cover (x : X) : ∃ p ∈ e.patches, x ∈ p.U := by
  obtain ⟨k, hk⟩ := PSpace.exists_mem_chart (e.j x)
  obtain ⟨i, rfl⟩ := e.index.surjective k
  exact ⟨e.patch i, List.mem_ofFn.mpr ⟨i, rfl⟩, hk⟩

variable {e i} {R : Type} [CommRing R] [IsLocalRing R] {x : X.pt R} {u : Fin e.n → R}

lemma mem_patch_iff :
    x.support ∈ (e.patch i).U ↔ PSpace.InChart (e.j.pt x) (e.index i) := by
  rw [PSpace.inChart_iff, Scheme.pt.support_pt]
  rfl

lemma Rep.mem_patch_iff (h : e.Rep x u) (i : Fin e.n) :
    x.support ∈ (e.patch i).U ↔ IsUnit (u i) :=
  ProjectiveEmbedding.mem_patch_iff.trans (h.inChart_iff i)

lemma patch_ev (hx : x.support ∈ (e.patch i).U) :
    (e.patch i).ev x = PSpace.normVec (e.index i) (e.j.pt x) ∘ e.index :=
  funext fun k => (e.reads_ratio i x (mem_patch_iff.mp hx) k).eval

lemma rep_patch (hx : x.support ∈ (e.patch i).U) : e.Rep x ((e.patch i).ev x) := by
  rw [patch_ev hx]
  exact rep_comp (mem_patch_iff.mp hx).rep

lemma patch_ev_self (hx : x.support ∈ (e.patch i).U) : (e.patch i).ev x i = 1 := by
  rw [patch_ev hx]
  exact (mem_patch_iff.mp hx).normVec_self

lemma Rep.mul_patch_ev (h : e.Rep x u) (hx : x.support ∈ (e.patch i).U) (k : Fin e.n) :
    u i * (e.patch i).ev x k = u k := by
  rw [patch_ev hx]
  simpa using PSpace.Rep.mul_normVec h (ProjectiveEmbedding.mem_patch_iff.mp hx) (e.index k)

theorem patch_iff :
    (x.support ∈ (e.patch i).U ∧ (e.patch i).ev x = u) ↔ (e.Rep x u ∧ u i = 1) := by
  constructor
  · rintro ⟨hx, rfl⟩
    exact ⟨rep_patch hx, patch_ev_self hx⟩
  · rintro ⟨h, hi⟩
    have hx := (h.mem_patch_iff i).mpr (by rw [hi]; exact isUnit_one)
    exact ⟨hx, funext fun k => by simpa only [hi, one_mul] using h.mul_patch_ev hx k⟩

end ProjectiveEmbedding

end OAI.NumberTheory.EffectiveVojta

namespace AlgebraicGeometry.PSpace

open MvPolynomial

-- The atlas identifies these homogeneous coordinates with the standard
-- Proj formulas via chart_ratio_eq_proj.
@[local instance] theorem coordinate_submodule_class (ι : Type) :
    AddSubgroupClass (Submodule ℤ (MvPolynomial ι ℤ)) (MvPolynomial ι ℤ) :=
  inferInstance

theorem variable_mem_powers {ι : Type} (i : ι) : X i ∈ Submonoid.powers (X i : MvPolynomial ι ℤ) :=
  Submonoid.mem_powers _

end AlgebraicGeometry.PSpace

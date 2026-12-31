module

public import OAI.NumberTheory.Langlands.AG.DimensionRelative
public import OAI.NumberTheory.Langlands.AG.SmoothDefs
public import OAI.NumberTheory.Langlands.AG.AffSpace.Basic
import Mathlib.RingTheory.Unramified.LocalStructure
import OAI.NumberTheory.Langlands.AG.DimensionExtension
import OAI.NumberTheory.Langlands.AG.FiniteType

/-!
# Étale coordinates

Every point on a smooth scheme has an open affine neighborhood étale
over affine space. If the fibers are pure-dimensional after base change to
some dense set, the number of coordinates is determined, and all fibers
are pure-dimensional.
-/

public section

namespace OAI.NumberTheory.Langlands.AG

open Langlands

open Space _root_.CategoryTheory

variable {k : Type} [CommRing k] {X Y Z : Space k} {f : X ⟶ Y}
    {A B : CommAlgCat.{0} k}

lemma Smooth.coordinates [IsScheme Y] (hf : Smooth f) (x : X.Pt) :
    ∃ (n : ℕ) (B : CommAlgCat.{0} k) (s : X B) (p : Spec B ⟶ AffSpace Y (Fin n)),
      IsChart s ∧ x ∈ Set.range (point s) ∧ Etale p ∧
      ofPoint s ≫ f = p ≫ AffSpace.π _ _ := by
  have := hf.representable.scheme
  obtain ⟨A, t, ht, h⟩ := IsScheme.exists_chart (ptMap f x)
  obtain ⟨B, s, hs, ⟨q, rfl⟩, a, e⟩ := chartAbove f ht x h
  let := a.hom.toRingHom.toAlgebra
  have : IsScalarTower k A B := .of_algebraMap_eq fun r => (a.hom.commutes r).symm
  have : Algebra.Smooth A B := hf.chart hs ht e
  obtain ⟨r, hr, n, _, _, _⟩ :=
    Algebra.IsSmoothAt.exists_isStandardEtale_mvPolynomial (R := A) (p := q.asIdeal)
  let b : AffSpace.Poly A (Fin n) ⟶ AwayAlg r :=
    CommAlgCat.ofHom ((IsScalarTower.toAlgHom A _ _).restrictScalars k)
  have eb : AffSpace.polyMap A _ ≫ b = a ≫ toAway r := by
    ext x
    exact (IsScalarTower.algebraMap_apply A (AffSpace.Poly A _) (AwayAlg r) x).symm.trans
      (IsScalarTower.algebraMap_apply A B (AwayAlg r) x)
  have hb : Etale (Spec.map b) :=
    locally_spec.mpr (RingHom.etale_algebraMap.mpr
      (inferInstance : Algebra.Etale (MvPolynomial (Fin n) A) (Localization.Away r)))
  refine ⟨n, _, X.map (toAway r) s, Spec.map b ≫ AffSpace.ofSpec _ _ ≫
    AffSpace.map (ofPoint t) _, ?_, ?_, ?_, ?_⟩
  · rw [IsChart, ofPoint_map]
    exact (openImm_toAway _).comp hs
  · obtain ⟨p, rfl⟩ := exists_primeMap_toAway hr
    exact ⟨p, point_map ..⟩
  · exact hb.comp ((BaseStable.of_iso Etale _).comp
      (ht.etale.base (AffSpace.isPullback ..).flip))
  · rw [Category.assoc, Category.assoc, AffSpace.map_π, ← Category.assoc (AffSpace.ofSpec ..),
      AffSpace.ofSpec_π, ← Category.assoc (Spec.map b), ofPoint_comp, f.naturality,
      ← e, ← Y.map_comp, ← eb, ofPoint_map]
    rfl

variable {d e : ℕ}

lemma FibersPureDim.unique (hd : FibersPureDim f d) (he : FibersPureDim f e)
    (hf : Representable f) (x : X.Pt) : d = e := by
  induction x using Pt.inductionField with
  | @point K _ _ x =>
    let y := ofPoint (f.app x)
    have sq := pb.isPullback f y
    have := hf sq
    obtain ⟨z, _⟩ := sq.exists_pt (point x ⊥) ((ptSpec _).symm ⊥) (by simp [y])
    obtain ⟨w, hw, _⟩ := pt_exists_isMin_scheme z
    exact Nat.cast_injective (R := ℕ∞) ((hd (Field.toIsField K) sq w hw).symm.trans
      (he (Field.toIsField K) sq w hw))

lemma Smooth.locallyFiniteExpansion (hf : Smooth f) : LocallyFiniteExpansion f :=
  hf.locallyFinitePresentation.locallyFiniteType.locallyFiniteExpansion

lemma Etale.coordinates {p : X ⟶ AffSpace Y (Fin d)} (hp : Etale p) :
    FibersPureDim (p ≫ AffSpace.π _ _) d := by
  simpa using (AffSpace.fibersPureDim_π _ _).etale
    (AffSpace.smooth_π Y (Fin d)).locallyFiniteExpansion hp

variable [IsScheme Y]

lemma Smooth.coordinates_dim (hf : Smooth f) (hd : FibersPureDim f d) (x : X.Pt) :
    ∃ (B : CommAlgCat.{0} k) (s : X B) (p : Spec B ⟶ AffSpace Y (Fin d)),
      IsChart s ∧ x ∈ Set.range (point s) ∧ Etale p ∧
      ofPoint s ≫ f = p ≫ AffSpace.π _ _ := by
  obtain ⟨n, B, s, p, hs, ⟨q, rfl⟩, hp, e⟩ := hf.coordinates x
  have hn : FibersPureDim (ofPoint s ≫ f) n := by rw [e]; exact hp.coordinates
  have en : n = d := hn.unique (hd.etale hf.locallyFiniteExpansion hs.etale)
    (hs.etale.representable.comp hf.representable) ((ptSpec _).symm q)
  subst n
  exact ⟨B, s, p, hs, ⟨q, rfl⟩, hp, e⟩

lemma Smooth.fibersPureDim_of_dense (hf : Smooth f) (η : Z ⟶ Y)
    (h : DenseRange (ptMap η)) (hd : FibersPureDim (pb.snd f η) d) :
    FibersPureDim f d := by
  apply FibersPureDim.of_etale_cover hf.locallyFiniteExpansion
  intro x
  obtain ⟨n, B, s, p, hs, ⟨q, rfl⟩, hp, e⟩ := hf.coordinates x
  have hn : FibersPureDim (ofPoint s ≫ f) n := by rw [e]; exact hp.coordinates
  refine ⟨_, ofPoint s, hs.etale, ?_, by rw [range_ptMap_ofPoint]; exact ⟨q, rfl⟩⟩
  have hg : Smooth (ofPoint s ≫ f) := hs.etale.smooth.comp hf
  suffices n = d by rwa [← this]
  have ho := hg.flat.isOpenMap hg.locallyFinitePresentation
  obtain ⟨z, v, hv⟩ := h.exists_mem_open ho.isOpen_range
    ⟨_, (ptSpec _).symm q, rfl⟩
  have sq := (pb.isPullback (ofPoint s) _).paste_vert (pb.isPullback f η)
  obtain ⟨t, _⟩ := sq.exists_pt v z hv
  exact (hn.base sq).unique
    (hd.etale (hf.locallyFiniteExpansion.pb_snd η) (hs.etale.pb_snd _))
    (hg.representable.base sq) t

end OAI.NumberTheory.Langlands.AG

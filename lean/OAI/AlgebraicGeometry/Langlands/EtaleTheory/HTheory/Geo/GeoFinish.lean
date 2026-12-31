module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory.Geometry
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory.GeoAPI
public import OAI.NumberTheory.Langlands.AG.Grass.API
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory.Geo.Peak.GeoContraction
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory.Geo.GeoPower
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory.Geo.GeoPoint
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory.Geo.GeoSmooth
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory.Geo.GeoGraph
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory.Geo.GeoCenter
import OAI.NumberTheory.Langlands.AG.QC.Spec
import OAI.NumberTheory.Langlands.AG.QC.FreeRank

/-! # Geometry: cone and assembly -/

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory.Geo

open NumberTheory.Langlands
open _root_.CategoryTheory AG Space QIdeal

variable {K : Type} [Field K] {X Y : Over (spec K)}

open QC
open Peak (Plus Head)

lemma from_points {A : CommAlgCat.{0} ℤ} {M N : QC (Spec A)}
    (e : M.obj (𝟙 A) ≃ₗ[A] N.obj (𝟙 A)) : Nonempty (M ≅ N) :=
  ⟨(specEv A).preimageIso e.toModuleIso⟩

lemma field_iso {d : ℕ} {M N : QC (spec K)} (hm : M.HasRank d) (hn : N.HasRank d) :
    Nonempty (M ≅ N) := by
  let A := CommAlgCat.of ℤ K
  have := (hm (𝟙 A)).finite
  have := (hn (𝟙 A)).finite
  change QC (Spec A) at M N
  change Nonempty (M ≅ N)
  apply from_points
  letI : Field A := inferInstanceAs (Field K)
  exact LinearEquiv.ofFinrankEq _ _ ((hm (𝟙 A)).finrank.trans (hn (𝟙 A)).finrank.symm)

lemma isoOver_comp {U V W : Space ℤ} {p : U ⟶ V} {I : QIdeal V}
    (hp : IsoOver p I.good) (e : V ≅ W) :
    IsoOver (p ≫ e.hom) (I.pull e.inv).good := by
  rw [good_pull]
  intro T f hf
  obtain ⟨a, ha, hu⟩ := hp (f ≫ e.inv) (by
    rintro _ ⟨t, rfl⟩; rw [ptMap_comp]; exact hf ⟨_, rfl⟩)
  refine ⟨a, ?_, fun b (hb : b ≫ _ = _) => hu b ?_⟩
  · change a ≫ _ = _
    rw [← Category.assoc, ha]; simp
  · simp [← hb]

variable [Grass.API]

lemma cone (d : ℕ) (hd : 0 < d) : Nonempty (Cone K d) := by
  let M := free (spec K) (Fin d)
  have h : (Plus M).HasRank (d+1) :=
    fun _ x => (free_fin_hasRank _ _ x).prod (HasRank.self _)
  obtain ⟨ε⟩ := field_iso h (free_fin_hasRank _ _)
  let L := Peak.Hx M
  let e := Grass.congr 1 ε
  have ep : Pic.pull e.hom (ProjB.O1 _).cls = (Peak.H M).cls :=
    Line.cls_eq (Grass.preIso 1 (Surjective.of_isIso ε.inv))
  exact ⟨{
    toLens := lens (X := proj K d) L (projCSP d hd).toSP
    pos := hd
    v := Over.homMk (Peak.v M ≫ e.hom) rfl
    π := Over.homMk (Peak.contract M ≫ e.hom) rfl
    I := (Peak.ideal M).pull e.inv
    stamp := Peak.stamp L
    stamp_line := Peak.stamp_cls L
    defines_s := Peak.stamp_defines L
    defines_v := (Peak.defines M).pull (a := 𝟙 _) (.of_horiz_isIso ⟨by
      change 𝟙 _ ≫ Peak.v M = (Peak.v M ≫ e.hom) ≫ e.inv
      simp⟩)
    sq := (Peak.sq M).of_iso (Iso.refl _) (Iso.refl _) (Iso.refl _) e rfl rfl rfl rfl
    isoOver := isoOver_comp (Peak.isoOver M) e
    pull := (congrArg (Pic.pull (Peak.contract M)) ep).trans (Peak.line M)
  }⟩

public lemma finish [IsAlgClosed K] : GeoAPI K where
  toForms := forms
  lens hx l := ⟨(lensPB hx l).choose⟩
  cone := cone
  etale_id := etale_id
  point_defines hx := point_defines hx.proper.separated
  point_disjoint hx := point_disjoint hx.proper.separated
  point_good := point_good
  slice S _ h := slice S h
  graph S _ h := graph S h
  power := by
    intro X Y _ _ p _ _ hp n _
    exact power hp
  diagonalCenter := diagonalCenter
  pointCenter := pointCenter
  lensPB := lensPB
  basePB := basePB 2
  pure := pure

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory.Geo

module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC.Geometry
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pivot
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Spread
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.TangentChart
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.DescentProps
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CurveAPI
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Ample
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC.Serial

/-!
Every internal geometric pencil occurs on a geometric input coming from
a number-field pencil.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC

open BSD Common Sch CategoryTheory AlgebraicGeometry

set_option backward.isDefEq.respectTransparency false

namespace Pencil

/-- Internal pencils which read the given input. -/
public abbrev palette (P : Pencil) : Set P2.Pencil :=
  P2.PencilCore.palette ⟨P.bar, P.line, P.z 0, P.z 1⟩

attribute [local instance] proper_curve smooth_dim_curve geomIntegral_curve

private lemma descend_dim {K L : Type} [Field K] [Field L] (j : K →+* L) (X : Sch K)
    (h : SmoothOfRelativeDimension 1 (X.bc j).scheme.hom) :
    SmoothOfRelativeDimension 1 X.scheme.hom := by
  have := descend_hom @Smooth (ff_field j) (SmoothOfRelativeDimension.smooth 1
    (X.bc j).scheme.hom)
  have := (X.fpqc_bcProj (ff_field j)).1.1
  apply smooth_dim_of_finrank_tangent
  intro k _ f x
  obtain ⟨c,n,t,hx,het⟩ := X.exists_etale_chart x
  obtain ⟨z,hz⟩ := (X.bcProj j).surjective (X.support x)
  obtain ⟨_,_,g,y,rfl⟩ := exists_support_field z
  rw [support_bc] at hz
  have hy : c.contains (f := g.comp j) y := by
    rwa [c.contains_iff, hz, ← c.contains_iff]
  rw [c.finrank_tangent hx t het, ← c.finrank_tangent hy t het]
  exact (X.bc j).finrank_tangent 1 y

variable (X : Common.Curve Qbar)

private abbrev line₀ := PS Qbar (Fin 2)

private def Listed (π : X.toSch ⟶ line₀) : Prop :=
  ∃ (Y : Curve) (p : Y.curve.toSch ⟶ PS Y.K (Fin 2))
    (e : Y.bar.toSch ≅ X.toSch), e.hom ≫ π = p.bc Y.j

private lemma listed_of {K : Type} [Field K] [NumberField K]
    (π : X.toSch ⟶ line₀) (Z : Sch K) (j : K →+* Qbar)
    (p : Z ⟶ PS K (Fin 2)) (e : Z.bc j ≅ X.toSch)
    (h : e.hom ≫ π = p.bc j) : Listed X π := by
  have : (Z.bc j).IsCurve := ⟨modelOfIso e X.model, X.smooth_dim_curve, X.proper_curve,
    X.geomIntegral_curve⟩
  let Y : Curve := ⟨K, j, Z.scheme,
    descend_dim j Z (Z.bc j).smooth_dim_curve,
    descend_hom @IsProper (ff_field j) (Z.bc j).proper_curve,
    descend_hom @GeometricallyIntegral (ff_field j) (Z.bc j).geomIntegral_curve⟩
  let r : Y.curve.toSch ≅ Z := (modelIso Z.model).symm
  refine ⟨Y, r.hom ≫ p, (Sch.baseChange j).mapIso r ≪≫ e, ?_⟩
  change (_ ≫ e.hom) ≫ _ = _
  rw [Category.assoc, h]
  rfl

private lemma listed (π : X.toSch ⟶ line₀) : Listed X π := by
  obtain ⟨F,_,Z,hZ,⟨e⟩⟩ := Sch.descend_finite ℚ X.toSch
  have := hZ.lfp
  have := hZ.qc
  obtain ⟨F',_,h,p,hp⟩ := Sch.exists_hom_finite
    (e.hom ≫ π : Z.HomOver (PS F (Fin 2)) Qbar)
  have := NumberField.of_module_finite ℚ F'
  exact listed_of X π (Z.bc (IntermediateField.inclusion h).toRingHom)
    (algebraMap F' Qbar) p e hp.symm

private def list (π : X.toSch ⟶ line₀) : Set P2.Pencil :=
  P2.PencilCore.palette ⟨X,_,(PS.coord Qbar 0).pull π,(PS.coord Qbar 1).pull π⟩

private def Moves (π : X.toSch ⟶ line₀) : Prop :=
  ∃ x y : X.pts Qbar, π.app _ x ≠ π.app _ y

private def make (Y : Curve) (p : Y.curve.toSch ⟶ PS Y.K (Fin 2))
    (h : Moves Y.bar (p.bc Y.j)) : Pencil where
  toCurve := Y
  pi x := ⟨(p.app _ x).ker, (p.app _ x).inv⟩
  natural i hi x := PS.Point.map_eq_iff.mp (p.naturality i hi x).symm
  nonconstant := by
    obtain ⟨x,y,hxy⟩ := h
    exact ⟨x,y,fun h => hxy (PS.Point.ext h)⟩

private lemma list_pull (Y : Common.Curve Qbar) (π : X.toSch ⟶ line₀)
    (e : Y.toSch ≅ X.toSch) :
    list Y (e.hom ≫ π) = list X π :=
  P2.PencilCore.palette_pull Y X e ((PS.coord Qbar 0).pull π) ((PS.coord Qbar 1).pull π)

private lemma reads (π : X.toSch ⟶ line₀) (m : Moves X π) :
    ∃ P : Pencil, P.palette = list X π := by
  obtain ⟨Y,p,e,h⟩ := listed X π
  have m' : Moves Y.bar (p.bc Y.j) := by
    rw [← h]
    obtain ⟨x,y,hxy⟩ := m
    obtain ⟨x,rfl⟩ := (isoPt e _).surjective x
    obtain ⟨y,rfl⟩ := (isoPt e _).surjective y
    exact ⟨x,y,hxy⟩
  refine ⟨make Y p m', ?_⟩
  rw [← list_pull X Y.bar π e, h]
  rfl

private lemma moves {L : LineBundle X.toSch} (s : Fin 2 → L.Section)
    (h : LineBundle.Generated s) (hd : 0 < L.degree) :
    Moves X h.toPS := by
  obtain ⟨x,hx⟩ := (s 0).exists_zero hd
  obtain ⟨y,hy⟩ := (s 1).exists_zero hd
  refine ⟨x,y,fun e => ?_⟩
  have hz (z) : (s 0).app z = 0 ↔ (h.toPS.app (algebraMap Qbar Qbar) z).coord 0 = 0 := by
    rw [← (h.rep z).equiv_coord, EmbeddingLike.map_eq_zero_iff]
  rw [hz, e, ← hz] at hx
  obtain ⟨i,hi⟩ := LineBundle.Generated.field h y
  fin_cases i
  · exact hi hx
  · exact hi hy

public theorem cover_geom {T : P2.Pencil} (ht : T.IsGeom) :
    ∃ P : Pencil, T ∈ P.palette := by
  obtain ⟨G,rfl⟩ := ht
  let s : Fin 2 → G.L.Section := ![G.x,G.y]
  have h : LineBundle.Generated s := LineBundle.generated_ac _ (fun x => by
    obtain h | h := G.generate x
    · exact ⟨0,h⟩
    · exact ⟨1,h⟩)
  have hd : 0 < G.L.degree := by
    rw [← G.deg_eq]
    exact Int.natCast_pos.mpr (@Fintype.card_pos _ _ ⟨G.P.unit⟩)
  obtain ⟨P,hP⟩ := reads G.X h.toPS (moves G.X s h hd)
  refine ⟨P,?_⟩
  rw [hP, list, P2.PencilCore.palette_bundle _ h.iso, h.iso_coord, h.iso_coord]
  exact ⟨G.toGPencilData,rfl⟩

/-! ## Compatibility of palette with pencil isomorphisms -/

private abbrev base (P : Pencil) := Spec (.of P.K)

private structure PairIso (P Q : Pencil) where
  i : base P ≅ base Q
  e : P.X.left ≅ Q.X.left
  hom : P.X.hom ≫ i.hom = e.hom ≫ Q.X.hom
  emb : spMap P.j ≫ i.hom = spMap Q.j
  kernel {S : Type} [CommRing S] {f : P.K →+* S} {g : Q.K →+* S}
    (x : P.Pt f) (y : Q.Pt g) :
    x.left ≫ e.hom = y.left → (P.pi x).kernel = (Q.pi y).kernel

variable {P Q R : Pencil}

private lemma iso : P.Isomorphic Q ↔ Nonempty (PairIso P Q) :=
  ⟨fun ⟨i,e,h,g,k⟩ => ⟨⟨i,e,h,g,@k⟩⟩, fun ⟨a⟩ => ⟨a.i,a.e,a.hom,a.emb,a.kernel⟩⟩

namespace PairIso

private def symm (a : PairIso P Q) : PairIso Q P where
  i := a.i.symm
  e := a.e.symm
  hom := by rw [← cancel_mono a.i.hom]; simp [a.hom]
  emb := by rw [← a.emb]; simp
  kernel x y h := (a.kernel y x (by rw [← h]; simp)).symm

private def trans (a : PairIso P Q) (b : PairIso Q R) : PairIso P R where
  i := a.i ≪≫ b.i
  e := a.e ≪≫ b.e
  hom := by rw [Iso.trans_hom, ← Category.assoc, a.hom]; simp [b.hom]
  emb := by rw [Iso.trans_hom, ← Category.assoc, a.emb, b.emb]
  kernel x z h := by
    let y := x.left ≫ a.e.hom
    let v : Q.Pt (spPreimage (y ≫ Q.X.hom)) := Over.homMk y (spMap_spPreimage _).symm
    exact (a.kernel x v rfl).trans (b.kernel v z ((Category.assoc ..).trans h))

private def app (a : PairIso P Q) : P.bar.toSch ⟶ Q.bar.toSch where
  app f x := Over.homMk (x.left ≫ a.e.hom) (by
    have hx : x.left ≫ P.X.hom = spMap (f.comp P.j) := Over.w x
    change (_ ≫ _) ≫ _ = spMap (f.comp Q.j)
    rw [Category.assoc, ← a.hom, ← Category.assoc, hx, spMap_comp, spMap_comp,
      Category.assoc, a.emb])
  naturality i hi x := by
    apply Over.OverMorphism.ext
    exact Category.assoc (spMap i) x.left _

private lemma app_symm (a : PairIso P Q) : a.app ≫ a.symm.app = 𝟙 _ := by
  ext S _ f x : 1
  apply Over.OverMorphism.ext
  change (x.left ≫ a.e.hom) ≫ a.e.inv = x.left
  simp

private def bar (a : PairIso P Q) : P.bar.toSch ≅ Q.bar.toSch :=
  ⟨a.app, a.symm.app, a.app_symm, a.symm.app_symm⟩

end PairIso

private abbrev π (P : Pencil) : P.bar.toSch ⟶ line₀ := P.proj.bc P.j

public theorem Isomorphic.palette (h : P.Isomorphic Q) : P.palette = Q.palette := by
  obtain ⟨a⟩ := iso.mp h
  have eq : P.π = a.bar.hom ≫ Q.π := by
    ext S _ f x : 1
    exact PS.Point.ext (a.kernel x (a.app.app f x) rfl)
  change list P.bar P.π = list Q.bar Q.π
  rw [eq, list_pull]

public theorem equivalence : Equivalence Pencil.Isomorphic where
  -- The slot numbering lemma in particular gives reflexivity.
  refl P := by
    obtain ⟨_, h⟩ := serial
    let s := Slot.mk P 1 one_pos 0
    exact (h s s rfl).2.2
  symm h := iso.mpr ⟨(iso.mp h).some.symm⟩
  trans h k := iso.mpr ⟨(iso.mp h).some.trans (iso.mp k).some⟩

end Pencil
end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC

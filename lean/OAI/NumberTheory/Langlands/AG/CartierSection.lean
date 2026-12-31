module

public import OAI.NumberTheory.Langlands.AG.CubeBar
public import OAI.NumberTheory.Langlands.AG.DimensionRelative
public import OAI.NumberTheory.Langlands.AG.Cartier
public import OAI.NumberTheory.Langlands.AG.ImIdeal

public import OAI.NumberTheory.Langlands.AG.SmoothDefs
import OAI.NumberTheory.Langlands.AG.Smooth
import OAI.NumberTheory.Langlands.AG.AffSpace.Geometry
import OAI.NumberTheory.Langlands.AG.Lyn.Graph
import OAI.NumberTheory.Langlands.AG.QIdeal.CartierLocal
import OAI.NumberTheory.Langlands.AG.ImClosed
import OAI.NumberTheory.Langlands.AG.Coordinates
import OAI.NumberTheory.Langlands.AG.Separated
import OAI.NumberTheory.Langlands.AG.ImageCover
import OAI.NumberTheory.Langlands.AG.UnramDiag

/-! # Sections of a smooth curve are effective Cartier -/

open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG

open Space

variable {k : Type} [CommRing k] {S T X Y : Space k}

namespace Bar

open Langlands

public lemma section_val {s : S ⟶ Bar S} (hs : s ≫ π S = 𝟙 S)
    {A : CommAlgCat.{0} k} (x : Bar S A) :
    (imIdeal s).val x = Ideal.span {x.2 () - (s.app x.1).2 ()} := by
  have e := Lyn.eq_graph_of_chart 0 hs
  have sq : IsPullback (𝟙 _) s _ _ :=
    (OpenImm.of_isIso _).isPullback_of_range ((Category.id_comp _).trans e.symm)
      (fun z _ => ⟨z,by simp⟩)
  rw [← (Lyn.graph_closed ..).pull_imIdeal sq, QIdeal.val_pull, Lyn.graph_val]
  rfl

public lemma section_cartier [IsScheme S] {s : S ⟶ Bar S} (hs : s ≫ π S = 𝟙 S) :
    (imIdeal s).Cartier := by
  intro z
  obtain ⟨A,x,hx,h⟩ := IsScheme.exists_chart (ptMap (π S) z)
  have he := pullback (ofPoint x)
  let y : Bar S (Poly A) := (S.map (C A) x, fun _ => Polynomial.X)
  have e : ofPoint y = ofSpec A ≫ map (ofPoint x) :=
    by erw [ofSpec,ofPoint_comp]; rfl
  refine ⟨Poly A, y, ?_, ?_, _, ?_, section_val hs y⟩
  · rw [IsChart,e]
    exact (OpenImm.of_isIso _).comp (hx.base he.flip)
  · rw [← range_ptMap_ofPoint,e]
    obtain ⟨w,rfl⟩ : z ∈ Set.range (ptMap (map (ofPoint x))) := by
      rwa [he.range_ptMap, range_ptMap_ofPoint]
    exact ⟨ptMap (inv (ofSpec A)) w, by rw [← ptMap_comp, IsIso.inv_hom_id_assoc]⟩
  · dsimp only [y]
    rw [s.naturality]
    exact (Polynomial.monic_X_sub_C ((s.app x).2 ())).isRegular

lemma etale_cartier [IsScheme S] [IsScheme X]
    {p : X ⟶ Bar S} (hp : Etale p)
    {s : S ⟶ X} (hs : (s ≫ p) ≫ π S = 𝟙 S) (hc : ClosedImm s) :
    (imIdeal s).Cartier := by
  have hs' : ClosedImm (s ≫ p) :=
    .of_comp (by rw [hs]; exact CompStable.id _) (AffSpace.affine_π ..).separated
  have sq := pb.isPullback (s ≫ p) p
  have h := (section_cartier hs).pull hp.smooth.flat
  rw [hs'.pull_imIdeal sq] at h
  obtain ⟨i,e,g⟩ := sq.exists_lift (𝟙 _) s (Category.id_comp _)
  have := mono_of_mono_fac e
  have hi : Etale i :=
    Locally.etale_cancel (by rw [e]; exact CompStable.id _) (hp.base sq.flip)
  rw [← g]
  exact h.open_sub (hs'.base sq) hi.etale_openImm (g.symm ▸ hc)

lemma near [IsScheme S] [IsScheme Y]
    {f : X ⟶ S} {s : S ⟶ X} (hs : s ≫ f = 𝟙 S) (hc : ClosedImm s)
    (x : S.Pt) {i : Y ⟶ X} (hi : OpenImm i) (hx : ptMap s x ∈ Set.range (ptMap i))
    {p : Y ⟶ Bar S} (hp : Etale p) (he : i ≫ f = p ≫ π S) :
    (imIdeal s).CartierAt (ptMap s x) := by
  let T := pb s i
  let t : T ⟶ S := pb.fst s i
  let b : T ⟶ Y := pb.snd s i
  have sq : IsPullback t b s i := pb.isPullback ..
  have ht := hi.base sq.flip
  have := ht.representable.scheme
  have r := pullback t
  have l := pb.isPullback p (map t)
  let d := pb.fst p (map t)
  have hd : OpenImm d := (ht.base r.flip).base l.flip
  have : IsScheme (pb p (map t)) := hd.representable.scheme
  obtain ⟨j,e,g⟩ := (l.paste_vert r).exists_lift b (𝟙 _) (by
    rw [← he, ← Category.assoc, ← sq.w, Category.assoc, hs, Category.id_comp,
      Category.comp_id])
  have sq' : IsPullback t j s (d ≫ i) := by
    have := (hd.comp hi).mono
    change j ≫ d = _ at e
    refine ht.isPullback_of_range (by rw [sq.w, ← Category.assoc, e]) ?_
    rintro z ⟨w,hw⟩
    rw [sq.range_ptMap]
    rw [ptMap_comp] at hw
    exact ⟨_,hw⟩
  obtain ⟨z,rfl⟩ : x ∈ Set.range (ptMap t) := sq.range_ptMap.symm ▸ hx
  rw [← ptMap_comp, sq'.w, ptMap_comp]
  apply QIdeal.CartierAt.map (hd.comp hi)
  rw [hc.pull_imIdeal sq']
  exact etale_cartier (hp.base l) ((Category.assoc ..).trans g) (hc.base sq') _

end Bar

def finBar (S : Space k) : AffSpace S (Fin 1) ≅ Bar S where
  hom := ⟨fun x => (x.1, fun _ => x.2 0), fun _ _ => rfl⟩
  inv := ⟨fun x => (x.1, fun _ => x.2 ()), fun _ _ => rfl⟩
  hom_inv_id := by
    ext A x
    exact Prod.ext rfl (funext fun i => congrArg x.2 (Subsingleton.elim 0 i))
  inv_hom_id := rfl

public lemma Smooth.curve_cartier [IsScheme S] {f : X ⟶ S}
    (h : Smooth f) (hd : FibersPureDim f 1)
    {s : S ⟶ X} (hs : s ≫ f = 𝟙 S) (hc : ClosedImm s) :
    (imIdeal s).Cartier := by
  have := h.representable.scheme
  apply QIdeal.cartier_support hc
  intro x
  obtain ⟨B,b,p,hb,hx,hp,e⟩ := h.coordinates_dim hd (ptMap s x)
  apply Bar.near hs hc x hb (by rwa [range_ptMap_ofPoint])
    (hp.comp (BaseStable.of_iso Etale (finBar S).hom))
  exact e

end OAI.NumberTheory.Langlands.AG

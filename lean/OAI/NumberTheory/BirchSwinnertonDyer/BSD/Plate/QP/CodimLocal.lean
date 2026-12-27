module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Codim
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.QuotientCharts
import Mathlib.AlgebraicGeometry.Morphisms.FlatMono

/-!
# Closed immersions locally transverse in coordinates
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD.Common AlgebraicGeometry CategoryTheory Limits

namespace BSD.Plate

variable {R S T U : Type} [CommRing R] [CommRing S] [CommRing T] [CommRing U]

variable {X Y Z W : QP R} {a : R →+* S} {b : R →+* T} {k : Type} [Field k] {e : R →+* k}


open Sch

namespace QP

lemma Hom.local_range (u : X ⟶ Z) (j : Z ⟶ Y)
    [Mono u.hom.scheme.left] [IsImmersion j.hom.scheme.left] (x : X.space.pt e)
    (h : X.rank x = Z.rank (u.hom.app e x)) :
    ∃ V : Y.space.OpenSub, V.contains (j.hom.app _ (u.hom.app e x)) ∧
      ∀ {S} [CommRing S] {a : R →+* S} (z : Z.space.pt a),
      V.contains (j.hom.app a z) → z ∈ Set.range (u.hom.app _) := by
  obtain ⟨A,hx,het⟩ := (u.hom.bijective_tangent_iff_chart x).mp (u.bijective_tangent h)
  let t := A.hom ≫ u.hom
  have : Mono t.scheme.left := by rw [scheme_comp,Over.comp_left]; infer_instance
  have : IsOpenImmersion t.scheme.left := IsOpenImmersion.of_flat_of_mono _
  obtain ⟨V,hV,h⟩ := j.hom.scheme.left.isEmbedding.isInducing.isOpen_iff.mp
    t.scheme.left.isOpenEmbedding.isOpen_range
  let W := OpenSub.ofOpens (X := Y.space) ⟨V,hV⟩
  have key {S} [CommRing S] {a : R →+* S} (z : Z.space.pt a) :
      W.contains (j.hom.app a z) ↔ z ∈ Set.range (t.app _) := by
    rw [W.contains_app_iff, t.range_app_of_open, ← h]
    simp only [W, OpenSub.opens_ofOpens]; rfl

  obtain ⟨x,rfl⟩ := (A.contains_iff_range _).mp hx
  exact ⟨W,(key _).mpr ⟨x,rfl⟩,fun z hz => by
    obtain ⟨y,rfl⟩ := (key z).mp hz
    exact ⟨A.hom.app _ y,rfl⟩⟩

@[instance_reducible]
def origin (R : Type) [CommRing R] (I : Type) [Finite I] :
    trivial R ⟶ affine R I :=
  ⟨⟨fun {S} _ _ _ _ => (0:S),fun i _ _ => funext fun _ => (map_zero i).symm⟩⟩

variable {I J : Type}

lemma origin_codim (R : Type) [CommRing R] (I : Type) [Finite I] :
    ClosedCodim (origin R I) (Nat.card I) := by
  have : SmoothOfRelativeDimension (Nat.card I) (affine R I).toTrivial.hom.scheme.left := by
    exact (prop_toTrivial _ _).mpr (affine_dim R I)
  exact section_codim _ (affine R I).toTrivial (Subsingleton.elim ..) _

@[instance_reducible]
def chartMap [Finite I] (Y : QP R) (A : Y.space.AffChart) (t : I → A.S) :
    Y.chart A ⟶ affine R I := ⟨A.toAffine t⟩

lemma coord_res {A B : Y.space.AffChart} (h : B ≤ A)
    {x : Y.space.pt a} (hx : B.contains x) (s : A.S) :
    B.coord (A.res h s) x = A.coord s x := by
  rw [B.coord_of_contains hx, A.coord_of_contains (AffChart.contains_mono h hx), AffChart.lift_mono h hx]
  rfl


namespace Hom

variable (i : X ⟶ Y) {A : Y.space.AffChart}

def Vanishes (A : Y.space.AffChart) (s : A.S) : Prop :=
  ∀ {S} [CommRing S] {a : R →+* S} (x : X.space.pt a), A.contains (i.hom.app _ x) →
    A.coord s (i.hom.app _ x) = 0

def Equations (A : Y.space.AffChart) (t : I → A.S) : Prop :=
  ∀ {S} [CommRing S] {a : R →+* S} (y : Y.space.pt a), A.contains y →
    (y ∈ Set.range (i.hom.app a) ↔ ∀ l, A.coord (t l) y = 0)

variable {i} {B : Y.space.AffChart}

lemma Equations.vanishes {t : I → A.S} (h : i.Equations A t) (l : I) :
    i.Vanishes A (t l) := fun x hx => (h _ hx).mp ⟨x,rfl⟩ l

lemma Vanishes.res {s : A.S} (h : i.Vanishes A s) (le : B ≤ A) :
    i.Vanishes B (A.res le s) := fun x hx =>
  (coord_res le hx s).trans (h x (AffChart.contains_mono le hx))

lemma Equations.res {t : I → A.S} (h : i.Equations A t) (le : B ≤ A) :
    i.Equations B (fun l => A.res le (t l)) := by
  intro S _ a y hy
  simp only [coord_res le hy]
  exact h y (AffChart.contains_mono le hy)


end Hom

@[instance_reducible]
def rangeLift (v : Y ⟶ Z) (u : X ⟶ Z) [Mono v.hom.scheme.left]
    (h : ∀ {S} [CommRing S] {a : R →+* S} (x : X.space.pt a),
      u.hom.app _ x ∈ Set.range (v.hom.app _)) : X ⟶ Y :=
  ⟨⟨fun _ x => (h x).choose, fun i w x => v.hom.app_injective_of_mono _ (by
    rw [(h _).choose_spec, v.hom.naturality, (h _).choose_spec, u.hom.naturality])⟩⟩

lemma rangeLift_comp (v : Y ⟶ Z) (u : X ⟶ Z) [Mono v.hom.scheme.left] (h) :
    rangeLift v u h ≫ v = u := QP.hom_ext (Sch.hom_ext fun _ x => (h x).choose_spec)

/-- Second closed immersion containing first; same dimension implies agree locally. -/
lemma local_contains {X Y Z P : QP R} (i : X ⟶ Y) (v : P ⟶ Y) (j : Z ⟶ P)
    [Mono i.hom.scheme.left] [IsOpenImmersion v.hom.scheme.left] {d : ℕ}
    (cj : ClosedCodim j d)
    (contains : ∀ {S} [CommRing S] {a : R →+* S} (p : P.space.pt a),
      v.hom.app _ p ∈ Set.range (i.hom.app _) → p ∈ Set.range (j.hom.app _))
    (x : X.space.pt e) (hd : Y.rank (i.hom.app _ x) = X.rank x + d)
    (hx : i.hom.app _ x ∈ Set.range (v.hom.app _)) :
    ∃ V : Y.space.OpenSub, V.contains (i.hom.app _ x) ∧
      ∀ {S} [CommRing S] {a : R →+* S} (p : P.space.pt a),
        V.contains (v.hom.app _ p) →
        (v.hom.app _ p ∈ Set.range (i.hom.app _) ↔ p ∈ Set.range (j.hom.app _)) := by
  have := cj.closed
  have h := fiberSmooth' i v inferInstance
  let fst := fiberFst h
  let snd := fiberSnd h
  have sq : PB fst snd i v := fiberSquare h
  have : IsOpenImmersion fst.hom.scheme.left := (PB.flip sq).prop _ inferInstance
  have inc {S} [CommRing S] {a : R →+* S} (w : (fiberProd i v h).space.pt a) :=
    contains (snd.hom.app _ w) ((sq.range _).mp ⟨w,rfl⟩)


  let u := rangeLift j snd (@inc)
  have eq : u ≫ j = snd := rangeLift_comp ..
  have : Mono u.hom.scheme.left := by
    have : Mono (u.hom.scheme.left ≫ j.hom.scheme.left) := by
      rw [← Over.comp_left, ← scheme_comp, ← comp_hom, eq]
      exact sq.scheme.mono_snd_of_mono
    exact mono_of_mono _ j.hom.scheme.left
  obtain ⟨p,hp⟩ := hx
  obtain ⟨w,rfl,rfl⟩ := sq.lift x p hp.symm
  have eu : j.hom.app _ (u.hom.app _ w) = snd.hom.app _ w := congr($(eq).hom.app _ w)
  rw [← hp, v.rank_etale, ← eu, cj.rank, fst.rank_etale, add_left_inj] at hd

  have : IsImmersion (j ≫ v).hom.scheme.left := by
    rw [comp_hom,scheme_comp,Over.comp_left]; infer_instance
  obtain ⟨V,hV,hV'⟩ := u.local_range (j ≫ v) w hd.symm
  rw [← hp,← eu]
  refine ⟨V,hV,fun p hp => ⟨contains p,?_⟩⟩
  rintro ⟨z,rfl⟩
  obtain ⟨w,rfl⟩ := hV' z hp
  exact (sq.range _).mp ⟨w, congr($(eq.symm).hom.app _ w)⟩

namespace Hom

variable {A : Y.space.AffChart} (i : X ⟶ Y) {x : X.space.pt e}

lemma origin_coords [Finite I] (t : I → A.S) (p : (Y.chart A).space.pt a) :
    (Y.chartMap A t).hom.app _ p ∈ Set.range ((origin R I).hom.app _) ↔
      ∀ l, A.coord (t l) ((Y.chartι A).hom.app _ p) = 0 := by
  simp only [show (Y.chartι A).hom = A.hom from rfl, A.coord_app]
  constructor
  · rintro ⟨_,h⟩ l; exact congrFun h.symm l
  · intro h; exact ⟨(Y.chart A).toTrivial.hom.app _ p,(funext h).symm⟩


lemma equations_shrink [Mono i.hom.scheme.left] [Finite I]
    (hx : A.contains (i.hom.app _ x))
    (t : I → A.S) (sm : Smooth (A.toAffine t).scheme.left)
    (hv : ∀ l, i.Vanishes A (t l))
    (hd : Y.rank (i.hom.app _ x) = X.rank x + Nat.card I) :
    ∃ (B : Y.space.AffChart) (le : B ≤ A), B.contains (i.hom.app _ x) ∧
      i.Equations B (fun l => A.res le (t l)) := by
  let v := Y.chartι A
  have : Smooth (Y.chartMap A t).hom.scheme.left := sm
  have g := fiberSmooth' (origin R I) _ this
  have sq := fiberSquare g
  obtain ⟨V,hV,hV'⟩ := local_contains i v (fiberSnd g)
      (sq.codim (origin_codim R I)) (fun p hp =>
        (sq.range p).mpr ((origin_coords t p).mpr (fun l => by
          obtain ⟨x,hx⟩ := hp
          rw [← hx]
          exact hv l x ((A.contains_iff_range _).mpr ⟨p,hx.symm⟩))))
      x hd ((A.contains_iff_range _).mp hx)
  obtain ⟨B,hx,hB⟩ := exists_affChart_contains_le (V := A.opens ⊓ V.opens)
    (x := i.hom.app _ x) ⟨(A.contains_iff _).mp hx, (V.contains_local _).mp hV⟩
  have le : B ≤ A := hB.trans inf_le_left
  refine ⟨B,le,hx,?_⟩
  intro S _ a y hy
  simp only [coord_res le hy]
  obtain ⟨p,rfl⟩ := (A.contains_iff_range _).mp (AffChart.contains_mono le hy)

  exact (hV' p ((V.contains_iff _).mpr fun _ hp => (hB (hy hp)).2)).trans
    ((sq.range p).trans (origin_coords t p))

lemma tangent_mem [IsClosedImmersion i.hom.scheme.left] (hx : A.contains (i.hom.app _ x))
    (v : Y.space.Tangent (i.hom.app _ x)) :
    v ∈ Set.range (i.hom.tangent x) ↔
      ∀ s, i.Vanishes A s → A.dcoord hx s v = 0 := by
  obtain ⟨J,hJ⟩ := closed_ideal i.hom A.pt
  have hj {S} [CommRing S] {a : R →+* S} (y : Y.space.pt a) (hy : A.contains y) :
      y ∈ Set.range (i.hom.app _) ↔ ∀ s ∈ J, A.coord s y = 0 := by
    simp only [A.coord_of_contains hy]
    convert (hJ (A.lift hy) (A.lift_a hy)) using 1
    rw [A.map_lift]
    exact ⟨fun h s hs => h s hs,fun h _ hs => h hs⟩
  have hcv := A.contains_split hx v
  constructor
  · rintro ⟨w,rfl⟩ s hs
    exact congrArg TrivSqZeroExt.snd (hs w.val hcv)
  · intro h
    obtain ⟨z,hz⟩ := (hj _ hcv).mpr (fun s hs => TrivSqZeroExt.ext
      ((A.fst_coord hx s v).trans ((hj _ hx).mp ⟨x,rfl⟩ s hs))
      (h s (fun y hy => (hj _ hy).mp ⟨y,rfl⟩ s hs)))
    refine ⟨⟨z,i.hom.app_injective_of_mono _ ?_⟩,Split.ext hz⟩
    rw [i.hom.naturality,hz,v.reduce]


lemma exists_vanishing [IsClosedImmersion i.hom.scheme.left]
    (hx : A.contains (i.hom.app _ x)) {d : ℕ}
    (hd : Y.rank (i.hom.app _ x) = X.rank x + d) :
    ∃ t : Fin d → A.S, (∀ l, i.Vanishes A (t l)) ∧
      Function.Surjective (A.dcoords hx t (M := k)) := by
  have := X.space.tangent_finite_local x
  have := Y.space.tangent_finite_local (i.hom.app _ x)
  obtain ⟨f,hf⟩ := LinearMap.exists_leftInverse_of_injective _
    (LinearMap.ker_eq_bot.mpr (i.injective_tangent x))
  have hf' (v) : f (i.hom.tangent x v) = v := DFunLike.congr_fun hf v
  have hr := f.finrank_range_add_finrank_ker
  rw [(LinearMap.range_eq_top (f := f)).mpr (fun v => ⟨_,hf' v⟩), finrank_top] at hr
  obtain ⟨t,ht⟩ := augment_coordinates (n := d)
      (p := (0 : f.ker →ₗ[k] Fin 0 → k))
      (q := fun s : {s // i.Vanishes A s} => (A.dcoord hx s.val).comp f.ker.subtype)
      (fun _ => ⟨0,Subsingleton.elim ..⟩) (fun v hv => by
        obtain ⟨w,hw⟩ := (i.tangent_mem hx v).mpr (fun s hs => hv ⟨s,hs⟩)
        have : w = 0 := (hf' w).symm.trans ((congrArg f hw).trans v.property)
        exact Subtype.ext (hw.symm.trans (by rw [this,map_zero]; rfl))) (by simp; unfold rank at hd; omega)
  refine ⟨fun l => (t l).val, fun l => (t l).property, fun y => ?_⟩
  obtain ⟨v,hv⟩ := ht.surjective (0,y)
  exact ⟨v,congrArg Prod.snd hv⟩

end Hom


lemma etale_res {A B : Y.space.AffChart} (le : B ≤ A) (t : I → A.S)
    (het : Etale (A.toAffine t).scheme.left) :
    Etale (B.toAffine (fun l => A.res le (t l))).scheme.left := by
  let u := specMap (A.res le) (A.res_a le)
  have e : u ≫ A.hom = B.hom := by
    refine Sch.hom_ext fun a x => ?_
    change Y.space.map (x.val.comp (A.res le)) _ A.pt = Y.space.map _ _ B.pt
    rw [← Y.space.map_map _ (A.res_a le) _ x.property, A.map_res]
  have : IsOpenImmersion (u.scheme.left ≫ A.hom.scheme.left) := by
    rw [← Over.comp_left, ← scheme_comp,e]; infer_instance
  have := IsOpenImmersion.of_comp u.scheme.left A.hom.scheme.left
  rw [show B.toAffine _ = u ≫ A.toAffine t from rfl, scheme_comp,Over.comp_left]
  infer_instance

lemma smooth_partial [Finite J] {A : Y.space.AffChart} {t : I → A.S} {u : J → A.S}
    (het : Etale (A.toAffine (Sum.elim t u)).scheme.left) :
    Smooth (A.toAffine t).scheme.left := by
  let s : affineSpace R (I ⊕ J) ⟶ (affineSpace R I).prod (affineSpace R J) :=
    Sch.prodLift (affineCoord Sum.inl) (affineCoord Sum.inr)
  have : IsIso s.scheme.left := (isIso_scheme_iff _).mpr
    ((isIso_iff_app _).mpr fun _ => (Equiv.sumArrowEquivProdArrow I J _).bijective)
  have : Smooth (Sch.prodFst (affineSpace R I) (affineSpace R J)).scheme.left :=
    prodFst_prop _ inferInstance

  rw [show A.toAffine t = A.toAffine (Sum.elim t u) ≫ s ≫ Sch.prodFst _ _ from rfl]
  simp only [scheme_comp,Over.comp_left]
  infer_instance

namespace Hom

variable {A : Y.space.AffChart} (i : X ⟶ Y) {x : X.space.pt e}

/-- Given vanishing functions with independent differentials,
if their number equals the codimension they already cut out the immersion
locally. They can be completed to étale coordinates. -/
lemma augment_equations [Mono i.hom.scheme.left] [Finite I]
    (hx : A.contains (i.hom.app _ x))
    (hd : Y.rank (i.hom.app _ x) = X.rank x + Nat.card I)
    (t : I → A.S) (hv : ∀ l, i.Vanishes A (t l))
    (hs : Function.Surjective (A.dcoords hx t (M := k))) :
    ∃ (B : Y.space.AffChart) (le : B ≤ A) (n : ℕ) (u : Fin n → B.S),
      B.contains (i.hom.app _ x) ∧ i.Equations B (A.res le ∘ t) ∧
      Etale (B.toAffine (Sum.elim (A.res le ∘ t) u)).scheme.left := by
  obtain ⟨B,le,n,u,hx,het⟩ := GeoOps.augment_shrink hx t hs
  obtain ⟨C,g,hx,he⟩ := i.equations_shrink hx _ (smooth_partial het)
    (fun l => Vanishes.res (hv l) le) hd
  refine ⟨C,g.trans le,n,B.res g ∘ u,hx,?_⟩
  rw [AffChart.res_trans le g]
  refine ⟨he,?_⟩
  convert etale_res g _ het using 4
  funext l; cases l <;> rfl


lemma exists_equations [IsClosedImmersion i.hom.scheme.left]
    (x : X.space.pt e) {V : Y.space.scheme.left.Opens}
    (hv : Y.space.support (i.hom.app _ x) ∈ V)
    {d : ℕ} (hd : Y.rank (i.hom.app _ x) = X.rank x + d) :
    ∃ (A : Y.space.AffChart) (t : Fin d → A.S) (n : ℕ) (u : Fin n → A.S),
      A.contains (i.hom.app _ x) ∧ A.opens ≤ V ∧ i.Equations A t ∧
      Etale (A.toAffine (Sum.elim t u)).scheme.left := by
  obtain ⟨A,hx,hA⟩ := exists_affChart_contains_le hv
  obtain ⟨t,ht,hs⟩ := i.exists_vanishing hx hd
  obtain ⟨B,g,n,u,hx,he,het⟩ := i.augment_equations hx (by simpa using hd) t ht hs
  have hB : B.opens ≤ A.opens := g
  exact ⟨B,_,n,u,hx,hB.trans hA,he,het⟩

end Hom

namespace ClosedCodim

variable {i : X ⟶ Y} {d : ℕ}

/-- Locally, a closed immersion of codimension d is the preimage of the origin
under a smooth map to affine d-space. This uses `exists_equations` (which
additionally provides étale coordinates). -/

lemma local_origin (h : ClosedCodim i d) (x : X.space.pt e) :
    ∃ (X' Y' : QP R) (p : X' ⟶ X) (q : Y' ⟶ Y) (i' : X' ⟶ Y')
      (f : Y' ⟶ affine R (Fin d)), IsOpenImmersion q.hom.scheme.left ∧
      Smooth f.hom.scheme.left ∧ x ∈ Set.range (p.hom.app e) ∧
      PB p i' i q ∧ PB X'.toTrivial i' (origin R (Fin d)) f := by
  have := h.closed
  obtain ⟨A,t,n,u,hx,_,he,het⟩ :=
    i.exists_equations x (V := ⊤) True.intro (h.rank x)
  let q := Y.chartι A
  have g := fiberSmooth' i q inferInstance
  have sq := fiberSquare g
  let f := Y.chartMap A t
  have key {S} [CommRing S] {a : R →+* S} (y : (Y.chart A).space.pt a) :
      y ∈ Set.range ((fiberSnd g).hom.app _) ↔
        f.hom.app _ y ∈ Set.range ((origin R (Fin d)).hom.app _) :=
    (sq.range y).trans ((he _ ((A.contains_iff_range _).mpr ⟨y,rfl⟩)).trans
      (Hom.origin_coords t y).symm)
  refine ⟨_,_,_,q,_,f,inferInstance,smooth_partial het,
    ((PB.flip sq).range x).mpr ((A.contains_iff_range _).mp hx), sq, ⟨?_,?_,?_⟩⟩
  · refine Sch.hom_ext fun _ z => ?_
    obtain ⟨_,eq⟩ := (key _).mp ⟨z,rfl⟩
    exact eq

  · have : Mono (fiberSnd g).hom.scheme.left := sq.scheme.mono_snd_of_mono
    intro S _ a z z' _ e; exact (fiberSnd g).hom.app_injective_of_mono _ e
  · intro S _ a w y e
    obtain ⟨z,rfl⟩ := (key y).mpr ⟨w,e⟩
    exact ⟨z,rfl,rfl⟩

end ClosedCodim
end QP
end BSD.Plate

end OAI.NumberTheory.BirchSwinnertonDyer

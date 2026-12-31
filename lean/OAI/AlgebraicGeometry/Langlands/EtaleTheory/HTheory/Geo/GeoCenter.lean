module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory.Geometry
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory.CenterAPI
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory.Geo.GeoSmooth
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory.Geo.GeoGraph
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory.Geo.GeoPoint
import OAI.NumberTheory.Langlands.AG.Coordinates
import OAI.NumberTheory.Langlands.AG.DimensionExtension
import OAI.NumberTheory.Langlands.AG.UnramDiag
import OAI.NumberTheory.Langlands.AG.UniversallyClosed
import OAI.NumberTheory.Langlands.AG.AffSpace.Affine
import OAI.NumberTheory.Langlands.AG.ImClosed
import OAI.NumberTheory.Langlands.AG.QIdeal.Defines.DefinedRange

/-! # Sections as smooth centers -/

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory.Geo

open NumberTheory.Langlands
open _root_.CategoryTheory AG Space QIdeal

variable {K : Type} [Field K] {X Y : Over (spec K)}

variable {U V W Z : Space ℤ} {ι : Type}

/-- If the locus of I is open inside the locus of J, the ideals coincide near it. -/
lemma local_eq {i : U ⟶ Z} {j : V ⟶ Z} {I J : QIdeal Z}
    (hi : I.Defines i) (hj : J.Defines j) {a : U ⟶ V} (ha : OpenImm a) (e : a ≫ j = i) :
    ∃ (W : Space ℤ) (s : W ⟶ Z),
      OpenImm s ∧ Set.range (ptMap i) ⊆ Set.range (ptMap s) ∧ I.pull s = J.pull s := by
  obtain ⟨S, op, hs⟩ := hj.closedImm.pt.isInducing.isOpen_iff.mp ha.isOpen
  refine ⟨_, _, openImm_onSet op, ?_, ideal_ext ?_⟩
  · rw [range_ptMap_onSet, ← e]
    rintro _ ⟨u, rfl⟩
    rw [ptMap_comp]
    exact hs.symm.subset ⟨u, rfl⟩
  · intro T f
    rw [← QIdeal.pull_comp, ← QIdeal.pull_comp, ← hi.lift, ← hj.lift, ← e]
    constructor
    · rintro ⟨g, hg⟩
      exact ⟨_, (Category.assoc ..).trans hg⟩
    · rintro ⟨g, hg⟩
      have h : Set.range (ptMap g) ⊆ Set.range (ptMap a) := by
        rw [← hs]
        rintro _ ⟨t, rfl⟩
        rw [Set.mem_preimage, ← ptMap_comp, hg, ptMap_comp]
        exact (range_ptMap_onSet S).subset ⟨ptMap f t, rfl⟩
      obtain ⟨w, rfl⟩ := ha.exists_lift g h
      exact ⟨w, by rwa [← Category.assoc]⟩

open AffSpace

def center (U : Space ℤ) (ι : Type) : U ⟶ AffSpace U ι :=
  AffSpace.lift (𝟙 _) (fun _ => 0)

lemma center_defines : (span (coord U)).Defines (center U ι) where
  mono := by
    have : Mono (center U ι ≫ π U ι) := inferInstanceAs (Mono (𝟙 U))
    exact mono_of_mono _ (π U ι)
  mem x := by
    rcases x with ⟨u, f⟩
    erw [val_span]
    change (∃ t, (t, fun _ => 0) = (u, f)) ↔ Ideal.span (Set.range f) = ⊥
    rw [Ideal.span_eq_bot]
    simp [funext_iff, eq_comm]

lemma local_etale_eq {i : U ⟶ Z} {I : QIdeal Z} (hi : I.Defines i)
    (g : Z ⟶ AffSpace U ι) (hg : Etale g) (e : i ≫ g = center U ι) :
    ∃ (W : Space ℤ) (s : W ⟶ Z), OpenImm s ∧
      Set.range (ptMap i) ⊆ Set.range (ptMap s) ∧
      I.pull s = (span (coord U)).pull (s ≫ g) := by
  have sq := pb.isPullback (center U ι) g
  let a := sq.lift (𝟙 _) i (by rw [e, Category.id_comp])
  have ho : OpenImm a := Diag.cancel OpenImm
    (by rw [show a ≫ pb.fst _ _ = 𝟙 _ from sq.lift_fst ..]; exact .of_isIso _)
    (hg.pb_fst (center U ι)).etale_diag
  exact local_eq hi (center_defines.pull sq) ho (sq.lift_snd ..)

/-- recenter coordinates by a translation -/
def sub (t : ι → (QC.unit U).Sec) : AffSpace U ι ⟶ AffSpace U ι :=
  AffSpace.lift (π U ι) (fun j => coord U j - (show (QC.unit _).Sec from (t j).pull (π U ι)))

lemma iso_sub (t : ι → (QC.unit U).Sec) : IsIso (sub t) := by
  refine ⟨sub (-t), Space.hom_ext (fun A x => Prod.ext rfl (funext fun j => ?_)),
    Space.hom_ext (fun A x => Prod.ext rfl (funext fun j => ?_))⟩
  · change x.2 j - (t j).eval x.1 - -(t j).eval x.1 = _
    rw [sub_neg_eq_add, sub_add_cancel]
    rfl
  · change x.2 j - -(t j).eval x.1 - (t j).eval x.1 = _
    rw [sub_neg_eq_add, add_sub_cancel_right]
    rfl

lemma recenter {i : U ⟶ Z} {g : Z ⟶ AffSpace U ι}
    (hg : Etale g) (e : i ≫ g ≫ π U ι = 𝟙 _) :
    ∃ h : Z ⟶ AffSpace U ι, h ≫ π U ι = g ≫ π U ι ∧ Etale h ∧ i ≫ h = center U ι := by
  let t (j : ι) : (QC.unit U).Sec := (coord U j).pull (i ≫ g)
  have := iso_sub t
  refine ⟨g ≫ sub t, rfl, hg.comp (OpenImm.of_isIso _).etale,
    Space.hom_ext fun A x => ?_⟩
  have a : (g.app (i.app x)).1 = x := congrArg (fun f => f.app x) e
  refine Prod.ext a (funext fun j => ?_)
  change (g.app (i.app x)).2 j - ((t j).eval (g.app (i.app x)).1 : A) = 0
  rw [a]
  exact sub_self _

lemma over_chart {t : U ⟶ V} {J : QIdeal V} (hJ : J.Defines t)
    {g : V ⟶ AffSpace X.left ι} (hg : Etale g) {b : U ⟶ X.left}
    (hb : OpenImm b) (eq : t ≫ g ≫ π _ _ = b) (hx : Smooth X.hom) :
    ∃ (W : Space ℤ) (s : W ⟶ V) (x : ι → (QC.unit W).Sec),
      OpenImm s ∧ Set.range (ptMap t) ⊆ Set.range (ptMap s) ∧
      J.pull s = span x ∧ Smooth (AffSpace.lift (s ≫ g ≫ π _ _ ≫ X.hom) x) := by
  let m := AffSpace.map b ι
  let l := pb.snd g m
  let q := pb.fst g m
  have sq : IsPullback q l g m := pb.isPullback _ _
  have sm := AffSpace.isPullback b ι
  have sq' : IsPullback q (l ≫ π _ _) (g ≫ π _ _) b := sq.paste_vert sm
  have oq : OpenImm q := hb.base sq'.flip
  have := oq.mono
  let k := sq'.lift t (𝟙 _) (by simpa)
  have kt : k ≫ q = t := sq'.lift_fst ..
  have hJ' : (J.pull q).Defines k := by
    apply hJ.pull (a := 𝟙 U)
    refine IsPullback.mk' (by rw [kt, Category.id_comp])
      (fun _ _ _ e _ => (cancel_mono _).mp e) fun T i j e => ⟨i, Category.comp_id _, ?_⟩
    rwa [← cancel_mono q, Category.assoc, kt]
  obtain ⟨h, ep, hh, eh⟩ := recenter (i := k) (hg.base sq) (sq'.lift_snd ..)
  obtain ⟨W, s, os, rs, eJ⟩ := local_etale_eq hJ' h hh eh
  refine ⟨W, s ≫ q, fun i => (coord U i).pull (s ≫ h),
    os.comp oq, ?_, eJ, ?_⟩
  · rw [← kt]
    rintro _ ⟨u, rfl⟩
    obtain ⟨w, hw⟩ := rs ⟨u, rfl⟩
    exact ⟨w, by rw [ptMap_comp, hw, ptMap_comp]⟩
  · have e : (s ≫ q) ≫ g ≫ π _ _ ≫ X.hom = (s ≫ h) ≫ π _ _ ≫ b ≫ X.hom := by
      simpa [reassoc_of% ep] using congrArg (fun a => s ≫ a ≫ X.hom) sq'.w
    rw [e]
    have hm : Smooth (AffSpace.map (b ≫ X.hom) ι) :=
      ((hb.locally _).comp hx).base (AffSpace.isPullback ..).flip
    exact ((os.locally _).comp hh.smooth).comp hm

lemma section_center {d : ℕ} (hd : 0 < d)
    (hx : SP X) (f : Y ⟶ X) (hf : Smooth f.left) (h : FibersPureDim f.left d)
    {i : X.left ⟶ Y.left} (wi : i ≫ f.left = 𝟙 _) {I} (hI : QIdeal.Defines I i) :
    IsCenter d Y I := by
  have := scheme hx
  refine ⟨hd, fun p hp => ?_⟩
  obtain ⟨A, c, g, hc, r, hg, e⟩ := hf.coordinates_dim h p
  let j := ofPoint c
  let t := pb.snd i j
  let b := pb.fst i j
  have sq : IsPullback b t i j := pb.isPullback _ _
  have oj : OpenImm j := hc
  have eq : t ≫ g ≫ π _ _ = b := by
    rw [← e, ← Category.assoc]
    change (t ≫ j) ≫ f.left = b
    rw [← sq.w, Category.assoc, wi, Category.comp_id]
  obtain ⟨W, s, x, os, rs, eJ, hs⟩ :=
    over_chart (hJ := hI.pull sq) hg (oj.base sq.flip) eq hx.smooth
  refine ⟨W, s ≫ j, x, os.comp oj, ?_, eJ, ?_⟩
  · rw [← range_ptMap_ofPoint] at r
    obtain ⟨z, rfl⟩ := r
    have rz : z ∈ Set.range (ptMap t) := by
      rwa [sq.flip.range_ptMap, hI.pt_range]
    obtain ⟨w, rfl⟩ := rs rz
    exact ⟨w, ptMap_comp ..⟩
  · rw [← Category.assoc g, ← e, Category.assoc, Over.w] at hs
    rw [Category.assoc]
    exact hs

lemma fibers (hx : CSP X) {d : ℕ} (h : dim X.left = d) :
    FibersPureDim X.hom d :=
  (fibersPureDim_spec_iff hx.smooth.locallyFiniteExpansion (Field.toIsField K) _).mpr (pure hx h)

public lemma diagonalCenter : DiagonalCenter K := by
  intro d X Y l r i h
  have hx : CSP X := ⟨h.spX, h.connected⟩
  have w : i.left ≫ r.left = 𝟙 _ := congrArg Over.Hom.left h.right
  have ci : ClosedImm i.left :=
    ClosedImm.of_comp (by rw [w]; exact .of_isIso _) (hx.proper.separated.base h.sq)
  exact ⟨_, imIdeal.defines ci, section_center h.pos h.spX r (hx.smooth.base h.sq)
    ((fibers hx h.dim_eq).base h.sq) w (imIdeal.defines ci)⟩

public lemma pointCenter (hx : CSP X) {d : ℕ} (h : dim X.left = d) (hd : 0 < d)
    (x : basePt K ⟶ X) : IsCenter d X (ptIdeal x) :=
  section_center hd spPoint (toBase X) hx.smooth (fibers hx h)
    (Over.w x) (point_defines hx.proper.separated x)

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory.Geo

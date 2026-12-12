import OAI.Geometry.ExoticSphere.Excision.RegularSlices

/-!
Height reparametrization straightens a family of tangles on a smaller seam collar.
-/

/-! ## Pulling through axial time -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Excision.SeamIsotopy
open Manifold.Gluing Manifold.Cutting
open Function Set Filter _root_.Topology

open Skein.EnhancedSewing hiding chargeDifference
open Skein.FramedFamily hiding derivAt
open Skein.BallGerm Skein.CylinderMovie Skein.PhasedTangle Skein Skein.TangleCategory
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

open Skein.BoundaryAction
open Skein.PrismEvaluation (SmoothProbe PointedManifold)

variable {W : Manifold.Collars.CompactPiece 3} {h : PhaseMode} {K : BallOperations}
  {s : Manifold.Collars.CornerCut W}

variable {d : OpenUnit} {c : Gluing} {p : Marks h s}
variable {l : LeftTangle s p} {n : RightTangle s p} {m : SeamTangle s p}
variable {a b : UnrestrictedSheet K W} {t : Band}
variable {w v : Sheet K (whole c l n)}

structure CollarReparam (d : OpenUnit) (f : Band → Band) : Prop where
  mono : Monotone f
  smoothAt : ∀ t, SmoothAt Manifold.Gluing.openBand Manifold.Gluing.openBand f t
  fixes : EqOn f id (SeamIsotopy.openBand d)ᶜ

structure AdmissibleReparam (s : Manifold.Collars.CornerCut W) (d : OpenUnit)
    (a : UnrestrictedSheet K W) (f : Band → Band) :
    Prop
    extends CollarReparam d f where
  positive_or_regular (t : Band) : Manifold.Orientation.PreservesOrientationAt Manifold.Orientation.bandOrientation Manifold.Orientation.bandOrientation f t ∨ RegularSlice s a (f t)

open scoped Classical in
def reparametrizeCollar (s : Manifold.Collars.CornerCut W) (f : Band → Band)
    (x : W.toCollaredPiece.inside.X) :=
  if h : x ∈ range (collar s) then
    collar s (h.choose.1, f h.choose.2)
  else x

lemma reparametrizeCollar_off {x} (hx : x ∉ range (collar s)) (f : Band → Band) :
    reparametrizeCollar s f x = x := dite_eq_right hx

lemma reparametrizeCollar_collar (s : Manifold.Collars.CornerCut W) (f : Band → Band) (z) :
    reparametrizeCollar s f (collar s z) = collar s (z.1, f z.2) := by
  have h : collar s z ∈ range (collar s) := mem_range_self z
  rw [reparametrizeCollar, dite_eq_left h, collar_inj s h.choose_spec]

lemma reparametrizeCollar_agrees (s : Manifold.Collars.CornerCut W) {f g : Band → Band}
    {T : Set Band}
    (h : EqOn f g Tᶜ) :
    EqOn (reparametrizeCollar s f) (reparametrizeCollar s g) (slab s T)ᶜ := by
  intro x hx
  by_cases hz : x ∈ range (collar s)
  · obtain ⟨z, rfl⟩ := hz
    rw [reparametrizeCollar_collar, reparametrizeCollar_collar, h (mt (slab_collar s z).mpr hx)]
  rw [reparametrizeCollar_off hz, reparametrizeCollar_off hz]

lemma reparametrizeCollar_id (s : Manifold.Collars.CornerCut W) :
    reparametrizeCollar s id = id := by
  funext x
  by_cases hx : x ∈ range (collar s)
  · obtain ⟨z, rfl⟩ := hx
    exact reparametrizeCollar_collar s id z
  exact reparametrizeCollar_off hx _

variable {f : Band → Band}

namespace CollarReparam

variable (hf : CollarReparam d f)
include hf

lemma from_left : f (depth false d) = depth false d :=
  hf.fixes (fun hx => lt_irrefl _ hx.1)

lemma from_right : f (depth true d) = depth true d :=
  hf.fixes (fun hx => lt_irrefl _ hx.2)

lemma maps : MapsTo f (closedBand d) (closedBand d) := fun _ h =>
  ⟨hf.from_left.symm.trans_le (hf.mono h.1), (hf.mono h.2).trans_eq hf.from_right⟩

lemma cont : Continuous f :=
  continuous_iff_continuousAt.mpr (fun t => (hf.smoothAt t).continuous)

lemma surj : Surjective f := by
  have : PreconnectedSpace Band := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Ioo
  intro y
  by_cases hy : y ∈ SeamIsotopy.openBand d
  · exact (isPreconnected_range hf.cont).Icc_subset
      ⟨_, hf.from_left⟩ ⟨_, hf.from_right⟩ (openBand_closedBand hy)
  exact ⟨y, hf.fixes hy⟩

lemma surjective_reparam (s : Manifold.Collars.CornerCut W) :
    Surjective (reparametrizeCollar s f) := by
  intro x
  by_cases hx : x ∈ range (collar s)
  · obtain ⟨⟨x, u⟩, rfl⟩ := hx
    obtain ⟨t, rfl⟩ := hf.surj u
    exact ⟨collar s (x, t), reparametrizeCollar_collar ..⟩
  exact ⟨x, reparametrizeCollar_off hx _⟩

lemma id_off_slab (s : Manifold.Collars.CornerCut W) :
    EqOn (reparametrizeCollar s f) id (slab s (closedBand d))ᶜ := by
  rw [←reparametrizeCollar_id s]
  exact reparametrizeCollar_agrees s (hf.fixes.mono (compl_subset_compl.mpr openBand_closedBand))

lemma locally_id {x} (hx : x ∉ slab s (closedBand d)) :
    reparametrizeCollar s f =ᶠ[𝓝 x] id :=
  Eventually.mono ((slab_closed s (closedBand_compact d)).isOpen_compl.mem_nhds hx)
    (hf.id_off_slab s)

private lemma eq_of_regularFiber {t} (hi : ∀ᶠ v in 𝓝 t, f t = f v → t = v)
    {u} (he : f t = f u) : t = u := by
  rcases lt_trichotomy t u with h|h|h
  · obtain ⟨v, hv, hj, hk⟩ := ((frequently_gt_nhds t).and_eventually
      (hi.and (eventually_lt_nhds h))).exists
    exact (hv.ne (hj (le_antisymm (hf.mono hv.le) ((hf.mono hk.le).trans_eq he.symm)))).elim
  · exact h
  · obtain ⟨v, hv, hj, hk⟩ := ((frequently_lt_nhds t).and_eventually
      (hi.and (eventually_gt_nhds h))).exists
    exact (hv.ne' (hj (le_antisymm (he.trans_le (hf.mono hk.le)) (hf.mono hv.le)))).elim

lemma unique_of_localDiffeo (s : Manifold.Collars.CornerCut W) :
    InjectiveAtRegularPoints (Interior W) (Interior W) (reparametrizeCollar s f) := by
  have hx (x) : reparametrizeCollar s f x ∈ range (collar s) ↔ x ∈ range (collar s) := by
    by_cases h : x ∈ range (collar s)
    · obtain ⟨z, rfl⟩ := h
      rw [reparametrizeCollar_collar]
      exact iff_of_true (mem_range_self _) (mem_range_self _)
    rw [reparametrizeCollar_off h]
  intro x y hr he
  have iff : x ∈ range (collar s) ↔ y ∈ range (collar s) := by rw [←hx,←hx y,he]
  by_cases h : x ∈ range (collar s)
  swap
  · rwa [reparametrizeCollar_off h, reparametrizeCollar_off (mt iff.mpr h)] at he
  obtain ⟨⟨b, u⟩, rfl⟩ := iff.mp h
  obtain ⟨⟨a, t⟩, rfl⟩ := h
  rw [reparametrizeCollar_collar, reparametrizeCollar_collar] at he
  obtain ⟨rfl, he⟩ := Prod.mk.inj (collar_inj s he)
  change f t = f u at he
  refine congrArg (fun t => collar s (a, t)) (hf.eq_of_regularFiber ?_ he)
  obtain ⟨N, hN, hi⟩ := hr.inj
  have h : Tendsto (fun v => collar s (a, v)) (𝓝 t) (𝓝 (collar s (a, t))) :=
    (collar_localDiffeo s (a, t)).continuous.tendsto.comp (tendsto_const_nhds.prodMk_nhds tendsto_id)
  filter_upwards [h.eventually hN] with v hv he
  have e : collar s (a, t) = collar s (a, v) := by
    apply hi (mem_of_mem_nhds hN) hv
    rw [reparametrizeCollar_collar, reparametrizeCollar_collar]
    exact congrArg (fun t => collar s (a, t)) he
  exact congrArg Prod.snd (collar_inj s e)

lemma smooth (s : Manifold.Collars.CornerCut W) (x) :
    SmoothAt (Inner W.toCollaredPiece) (Inner W.toCollaredPiece) (reparametrizeCollar s f) x := by
  by_cases hx : x ∈ range (collar s)
  · obtain ⟨z, rfl⟩ := hx
    have hn := collar_localDiffeo s z
    have h :
        SmoothAt (SeamCollar s) (Inner W.toCollaredPiece) (reparametrizeCollar s f ∘
            collar s) z := by
      rw [show reparametrizeCollar s f ∘ collar s = collar s ∘ Prod.map id f from funext
          (reparametrizeCollar_collar s f)]
      exact (collar_localDiffeo ..).smoothAt.comp (smoothAt_fst.pair
          ((hf.smoothAt _).comp smoothAt_snd))
    rw [←hn.at_inv] at h
    exact (h.comp hn.localDiffeoAt_inv.smoothAt).congr (hn.right.mono fun _ e => congrArg _ e)
  exact smoothAt_id.congr (hf.locally_id (fun h => hx (image_subset_range _ _ h))).symm

lemma positive_locallyId {x} (hx : x ∉ range (collar s)) :
    Manifold.Orientation.PreservesOrientationAt (Interior W).orientation (Interior W).orientation
      (reparametrizeCollar s f) x :=
  ((Manifold.Orientation.PreservesOrientation.identity _).pointwise _).germ
    (hf.locally_id (fun h => hx (image_subset_range _ _ h))).symm

end CollarReparam

lemma positive_collar_step (s : Manifold.Collars.CornerCut W) {t}
    (ht : Manifold.Orientation.PreservesOrientationAt Manifold.Orientation.bandOrientation
        Manifold.Orientation.bandOrientation f t) (x) :
    Manifold.Orientation.PreservesOrientationAt (Interior W).orientation (Interior W).orientation
      (reparametrizeCollar s f) (collar s (x, t)) := by
  apply ((positive_collar s).pointwise (x, t)).of_comp_right
  rw [show reparametrizeCollar s f ∘ collar s = collar s ∘ Prod.map id f from funext
      (reparametrizeCollar_collar s f)]
  exact (((Manifold.Orientation.PreservesOrientation.identity _).pointwise x).prod ht).comp
    ((positive_collar s).pointwise _)

abbrev pullField (s : Manifold.Collars.CornerCut W) (f : Band → Band) :=
  gaugePull (Inner W.toCollaredPiece) (reparametrizeCollar s f) (B := Inner W.toCollaredPiece) 1

lemma collarReparam_collar_pullback {D : PointedManifold} (x : SmoothProbe D (seamInterior s))
    (u : SmoothProbe D Manifold.Gluing.openBand)
    (hf : CollarReparam d f) (a : Field (Inner W.toCollaredPiece)) :
    (x.pair u).pullbackAt (collarField s (pullField s f a)) =
      (x.pair (u.via (hf.smoothAt _))).pullbackAt (collarField s a) := by
  erw [collar_pullback, collar_pullback, (collarPlot s (x.pair u)).pullbackAt_comp (hf.smooth s _)]
  exact SmoothProbe.germ _ _ (.of_forall fun z => reparametrizeCollar_collar s f _) _

lemma collarReparam_level (s : Manifold.Collars.CornerCut W) (hf : CollarReparam d f)
    (a : Field (Inner W.toCollaredPiece)) (t) :
    sliceField s (pullField s f a) t = sliceField s a (f t) := by
  funext x
  let P := SmoothProbe.self (seamInterior s) x
  apply P.recover localDiffeoAt_id
  erw [P.pullbackAt_comp (put_smoothAt ..), P.pullbackAt_comp (put_smoothAt ..)]
  exact collarReparam_collar_pullback P (SmoothProbe.fixed _ _ t) hf a

lemma AdmissibleReparam.positive_or_regularSlice (hf : AdmissibleReparam s d a f) (x) :
    Manifold.Orientation.PreservesOrientationAt (Interior W).orientation (Interior W).orientation
      (reparametrizeCollar s f) x ∨
    ∃ t, RegularSlice s a (f t) ∧ ∃ z, x = collar s (z, t) := by
  by_cases hx : x ∈ range (collar s)
  · obtain ⟨⟨z, t⟩, rfl⟩ := hx
    rcases hf.positive_or_regular t with ht|ht
    · exact .inl (positive_collar_step s ht z)
    · exact .inr ⟨t, ht, z, rfl⟩
  exact .inl (hf.toCollarReparam.positive_locallyId hx)

theorem AdmissibleReparam.admissible_pullback (hf : AdmissibleReparam s d a f)
    (ha : Admissible h 1 a) :
    AdmissiblePullback (U := Interior W) (reparametrizeCollar s f) a where
  smooth := hf.toCollarReparam.smooth s
  injectiveAtRegularPoints := hf.toCollarReparam.unique_of_localDiffeo s
  center x hx := by
    rcases hf.positive_or_regularSlice x with h | ⟨t,ht,z,rfl⟩
    · exact h
    rw [reparametrizeCollar_collar] at hx
    exact (ht.noLabels z hx).elim
  cross x hd hx := by
    rcases hf.positive_or_regularSlice x with h | ⟨t,ht,z,rfl⟩
    · exact ((ha.phaseCompatible _ hd).regularFrame.surjective hx).comp
        (LocalDiffeoAt.bij h.regular).2
    rw [reparametrizeCollar_collar] at hx
    have h : Surjective (sliceField s (pullField s f a.field) t z).frame := by
      rw [collarReparam_level s hf.toCollarReparam]
      exact ht.transverse z ((collar_localDiffeo ..).supp_iff.mpr hx)
    intro y
    obtain ⟨v, hv⟩ := h y
    exact ⟨_, hv⟩

lemma field_reparam_eq {a : Field (Inner W.toCollaredPiece)} (hf : CollarReparam d f)
    {x : (seamInterior s).X}
    (ht : AgreesWithSlice s a t t x) (hf' : AgreesWithSlice s a t (f t) x) :
    pullField s f a (collar s (x, t)) = a (collar s (x, t)) := by
  let P := SmoothProbe.self (SeamCollar s) (x, t)
  let Q := P.fst.pair (P.snd.via (hf.smoothAt _))
  apply (gaugePull_cancel (collar_localDiffeo s (x, t)).bij.2).mp
  change collarField s (pullField s f a) (x, t) = collarField s a (x, t)
  apply P.recover localDiffeoAt_id
  calc
    _ = Q.pullbackAt (collarField s a) := collarReparam_collar_pullback P.fst P.snd hf _
    _ = Q.pullbackAt (extendSlice s (sliceField s a t)) := Q.change hf'
    _ = P.pullbackAt (extendSlice s (sliceField s a t)) := by
      erw [Q.pullbackAt_comp smoothAt_fst, P.pullbackAt_comp smoothAt_fst]
      rfl
    _ = _ := P.change ht.symm

section Uniform
variable {ι : Type*} {I : Set ι} {a : ι → Field (Inner W.toCollaredPiece)}

lemma ProductBoundaryCollar.fixed_far (hd : ProductBoundaryCollar c l n d)
    (ha : UniformBoundaryCollar I (fun _ => whole c l n) a) :
    ∀ᶠ x in cocompact W.toCollaredPiece.inside.X, ∀ j ∈ I, ∀ f, CollarReparam d f →
      pullField s f (a j) x = a j x := by
  obtain ⟨K, hK, hk⟩ := mem_cocompact.mp (hd.agreesWithSlice ha)
  have hc := (hK.prod (closedBand_compact d)).image (collar_emb s).continuous
  filter_upwards [hc.compl_mem_cocompact] with x hx j hj f hf
  by_cases h : x ∈ slab s (closedBand d)
  · obtain ⟨⟨x, t⟩, ⟨_, ht⟩, rfl⟩ := h
    have hx : x ∉ K := fun h => hx ⟨(x, t), ⟨h, ht⟩, rfl⟩
    exact field_reparam_eq hf (hk hx j hj t ht t ht) (hk hx j hj t ht (f t) (hf.maps ht))
  exact (gaugePull_germ _ (hf.locally_id h) rfl).trans (congrFun (gaugePull_id _) _)

lemma ProductBoundaryCollar.pull_uniformBoundaryCollar (hd : ProductBoundaryCollar c l n d)
    (ha : UniformBoundaryCollar I (fun _ => whole c l n) a)
    {f : ι → Band → Band} (hf : ∀ j ∈ I, CollarReparam d (f j))
    {b : ι → Field (Inner W.toCollaredPiece)}
    (hb : ∀ j ∈ I, pullField s (f j) (a j) = b j) :
    UniformBoundaryCollar I (fun _ => whole c l n) b := by
  have e := (eventually_cocompact_iff_collar W).mp (hd.fixed_far ha)
  rw [nearBoundary_eq] at e
  exact (ha.and e).mono fun u hu j hj x =>
    (gaugePull_mono ((congrFun (hb j hj).symm _).trans (hu.2 x j hj _ (hf j hj)))).trans
      (hu.1 j hj x)

end Uniform

structure Retimed (s : Manifold.Collars.CornerCut W) (d : OpenUnit) (f : Band → Band)
    (a b : UnrestrictedSheet K W) :
    Prop
    extends AdmissibleReparam s d a f where
  field : pullField s f a.field = b.field
  pins : b.labeledGerms.map (LabeledGerm.map _ (reparametrizeCollar s f)) = a.labeledGerms

lemma CollarReparam.surjective_pins (s : Manifold.Collars.CornerCut W) (hf : CollarReparam d f)
    (a : UnrestrictedSheet K W) :
    a.marked (range (reparametrizeCollar s f)) = a.labeledGerms :=
  Algebra.KoszulSign.restrict_all fun i _ => hf.surjective_reparam s i.center

lemma Retimed.peel (h : Retimed s d f a b) :
    Restriction (reparametrizeCollar s f) 1 a b :=
  ⟨h.field, h.pins.trans (h.toCollarReparam.surjective_pins _ _).symm⟩

lemma Retimed.unique (h : Retimed s d f w.val v.val) {v' : Sheet K (whole c l n)}
    (h' : Retimed s d f w.val v'.val) : v = v' :=
  Subtype.ext ((h.toAdmissibleReparam.admissible_pullback w.thick).unique w.thick h.peel h'.peel)

lemma AdmissibleReparam.retime (hd : ProductBoundaryCollar c l n d)
    (hf : AdmissibleReparam s d w.val f) :
    ∃ v : Sheet K (whole c l n), Retimed s d f w.val v.val := by
  have h := hf.admissible_pullback w.thick
  have hb := h.isRestriction w.thick 1
  refine ⟨⟨_, hb.admissible h w.thick .refl, ?_⟩, hf, hb.pull_mark,
      hb.labeledGerms.trans (hf.toCollarReparam.surjective_pins _ _)⟩
  change Ends _ _
  rw [ Ends, nearBoundary_eq]
  exact (hd.pull_uniformBoundaryCollar (sheet_uniformBoundaryCollar w (univ : Set Unit))
      (f := fun _ => f)
    (b := fun _ => (restriction _ (reparametrizeCollar s f) 1 w.val).field)
    (fun _ _ => hf.toCollarReparam) (fun _ _ => hb.pull_mark)).mono fun _ h => h () trivial

lemma retimed_id (s : Manifold.Collars.CornerCut W) (d : OpenUnit) (a : UnrestrictedSheet K W) :
    Retimed s d id a a where
  mono := monotone_id
  smoothAt _ := smoothAt_id
  fixes := fun _ _ => rfl
  positive_or_regular _ := .inl ((Manifold.Orientation.PreservesOrientation.identity Manifold.Orientation.bandOrientation).pointwise _)
  field := by rw [pullField,reparametrizeCollar_id,gaugePull_id]
  pins := by rw [reparametrizeCollar_id,LabeledGerm.map_id,List.map_id]

lemma AdmissibleReparam.relist (hf : AdmissibleReparam s d a f) {z} (e : SignedPermutation a z b) :
    AdmissibleReparam s d b f :=
  ⟨hf.toCollarReparam, fun t => (hf.positive_or_regular t).imp_right (fun h => h.relist e)⟩

open Manifold.TransverseHeight Skein.SeparatingCut

lemma Retimed.via (hr : Retimed s d f a b) (ha : Admissible h 1 a)
    {l : List (LabeledGerm K (Interior W))} {z}
    (hv : SignedPerm LabeledGerm.gradeZ a.labeledGerms
        (l.map (LabeledGerm.map _ (reparametrizeCollar s f))) z) :
    SignedPerm LabeledGerm.gradeZ b.labeledGerms l z := by
  have hh := hr.toAdmissibleReparam.admissible_pullback ha
  refine Algebra.KoszulSign.signedPerm_of_map (e := LabeledGerm.gradeZ) (f := LabeledGerm.map _ (reparametrizeCollar s f)) (by rw [hr.pins]; exact hv) ?_
  intro i hi j hj e
  have : Nonempty (Interior W).X := ⟨i.center⟩
  have hit := hr.peel.hit hi
  exact (hh.left ha hit).symm.trans (by rw [e]; exact hh.left ha (e ▸ hit))

lemma Retimed.relist (hr : Retimed s d f a b) (ha : Admissible h 1 a)
    {a' b' : UnrestrictedSheet K W} {z} (e : SignedPermutation a z a') (hr' : Retimed s d f a' b') :
    SignedPermutation b z b' :=
  ⟨by rw [←hr.field,←hr'.field,e.1],
    hr.via ha (by rw [hr'.pins]; exact e.2)⟩

lemma Retimed.avoidsLabels (hr : Retimed s d f a b)
    (hd : ∀ x, collar s (x, f 0) ∉ a.centers) :
    Disjoint (range (centralSlice s)) b.centers := by
  rw [disjoint_left]
  rintro _ ⟨x, rfl⟩ ⟨i, hi, e⟩
  exact hd x ⟨_, hr.peel.hit hi, by rw [LabeledGerm.center_map, ← e]; exact (reparametrizeCollar_collar s f (x, 0)).symm⟩

lemma Retimed.center (hr : Retimed s d f a b) {x}
    (hc : AgreesAtSeam m a.field (x, f t)) :
    AgreesAtSeam m b.field (x, t) := by
  let P := SmoothProbe.self (SeamCollar s) (x, t)
  let Q := P.fst.pair (P.snd.via (hr.smoothAt _))
  rw [←hr.field]
  apply P.recover localDiffeoAt_id
  calc
    _ = Q.pullbackAt (collarField s a.field) := collarReparam_collar_pullback _ _ hr.toCollarReparam _
    _ = Q.pullbackAt (seamField m) := Q.change hc
    _ = _ := by erw [Q.pullbackAt_comp smoothAt_fst,P.pullbackAt_comp smoothAt_fst]; rfl

lemma Retimed.center_plateau (hr : Retimed s d f a b) (hm : RepresentsSlice m a t)
    {u} (hu : f =ᶠ[𝓝 u] fun _ => t) (x) :
    AgreesAtSeam m b.field (x, u) := by
  let P := SmoothProbe.self (SeamCollar s) (x, u)
  let Q := P.fst.pair (P.snd.via (hr.smoothAt _))
  rw [←hr.field]
  apply P.recover localDiffeoAt_id
  calc
    _ = Q.pullbackAt (collarField s a.field) := collarReparam_collar_pullback _ _ hr.toCollarReparam _
    _ = P.fst.pullbackAt (sliceField s a.field t) := by
      erw [P.fst.pullbackAt_comp (put_smoothAt ..)]
      exact Q.germ (P.fst.via (put_smoothAt s t _)) ((P.snd.tendsto_base.eventually hu).mono fun _
          he => Prod.ext rfl he) _
    _ = _ := by erw [P.pullbackAt_comp smoothAt_fst,hm]

lemma Retimed.straight (hr : Retimed s d f a b) (ht : RegularSlice s a t)
    (hm : RepresentsSlice m a t) (hf : f =ᶠ[𝓝 0] fun _ => t) :
    SeamIsotopy.Straight m b :=
  ⟨hr.avoidsLabels (by rw [hf.eq_of_nhds]; exact ht.noLabels),
    hf.eventuallyEq_nhds.mono fun _ hu => hr.center_plateau hm hu⟩

variable {k : ℕ} {P : OpenManifold k} {I : Set P.X}
variable {f : P.X → Band → Band}

abbrev SmoothReparamFamily (P : OpenManifold k) (I : Set P.X) (f : P.X → Band → Band) :=
  ∀ z : P.X × Band, z.1 ∈ I →
    SmoothGermWithin (P.prod Manifold.Gluing.openBand) Manifold.Gluing.openBand (uncurry f)
      (Prod.fst ⁻¹' I) z

lemma SmoothReparamFamily.smooth_reparam (h : SmoothReparamFamily P I f)
    (hf : ∀ q ∈ I, CollarReparam d (f q))
    (s : Manifold.Collars.CornerCut W) (z : P.X × W.toCollaredPiece.inside.X) (hz : z.1 ∈ I) :
    SmoothGermWithin (P.prod (Inner W.toCollaredPiece)) (Inner W.toCollaredPiece)
      (fun z => reparametrizeCollar s (f z.1) z.2) (Prod.fst ⁻¹' I) z := by
  obtain ⟨q, x⟩ := z
  by_cases hx : x ∈ range (collar s)
  · obtain ⟨y, rfl⟩ := hx
    have hn := collar_localDiffeo s y
    let e := hn.inv ∘ @Prod.snd P.X _
    have he : SmoothAt (P.prod (Inner W.toCollaredPiece)) (SeamCollar s) e (q, collar s y) :=
      hn.localDiffeoAt_inv.smoothAt.comp smoothAt_snd
    have hu : SmoothGermWithin (P.prod (Inner W.toCollaredPiece)) (SeamCollar s)
        (fun z => ((e z).1, f z.1 (e z).2)) (Prod.fst ⁻¹' I) (q, collar s y) :=
      he.fst.smoothGermWithin.pair ((h _ hz).comp (smoothAt_fst.pair he.snd).smoothGermWithin hz self_mem_nhdsWithin)
    refine (((collar_localDiffeo ..).smoothAt.smoothGermWithin (s := univ)).comp hu hz
      (.of_forall fun _ => trivial)).congr ?_
    filter_upwards [(continuous_snd.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually
        hn.right]
      with z hz
    exact (reparametrizeCollar_collar s (f z.1) (e z)).symm.trans (congrArg _ hz)
  apply smoothAt_snd.smoothGermWithin.congr
  have hx : x ∉ slab s (closedBand d) := fun h => hx (image_subset_range _ _ h)
  filter_upwards [self_mem_nhdsWithin,
    (continuous_snd.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually
      ((slab_closed s (closedBand_compact d)).isOpen_compl.mem_nhds hx)]
    with z hz he
  exact ((hf z.1 hz).id_off_slab s he).symm

variable {w v : P.X → Sheet K (whole c l n)}

theorem family_retime (hd : ProductBoundaryCollar c l n d) (hw : SheetFamily P I w)
    (hf : SmoothReparamFamily P I f)
    (hr : ∀ q, Retimed s d (f q) (w q).val (v q).val) :
    SheetFamily P I v := by
  have hg :
      PullbackFamily (U := Interior W) P I (fun q => reparametrizeCollar s (f q))
        (fun q => (w q).val) :=
    ⟨fun q _ => (hr q).toAdmissibleReparam.admissible_pullback (w q).thick,
      hf.smooth_reparam (fun q _ => (hr q).toCollarReparam) _,
      fun _ _ _ _ _ q _ _ => (hr q).toCollarReparam.surjective_reparam s _⟩
  refine ⟨?_, hg.diagramFamily hw.spread .refl (fun q _ => (hr q).peel), ?_⟩
  · exact hw.1
  · rw [nearBoundary_eq]
    exact hd.pull_uniformBoundaryCollar (uniformBoundaryCollar_breeze hw)
      (fun q _ => (hr q).toCollarReparam) (fun q _ => (hr q).field)

theorem straightFamily_plateau (hd : ProductBoundaryCollar c l n d) (hw : SheetFamily P I w)
    (hf : SmoothReparamFamily P I f)
    (hr : ∀ q, Retimed s d (f q) (w q).val (v q).val)
    (ht : t ∈ closedBand d) (hb : ∀ q, RegularSlice s (w q).val t)
    {m : P.X → SeamTangle s p} (hm : ∀ q, RepresentsSlice (m q) (w q).val t)
    (hp : ∀ᶠ u in 𝓝 (0 : Band), ∀ q, f q u = t) :
    StraightFamily s P I m v where
  toSheetFamily := family_retime hd hw hf hr
  straight q := (hr q).straight (hb q) (hm q) (hp.mono fun _ h => h q)
  uniformProductCollar := hp.eventually_nhds.mono fun _ h q _ =>
    (hr q).center_plateau (hm q) (h.mono fun _ h => h q)
  isFamily := representsSlice_wide hw hd ht hb hm

end Excision.SeamIsotopy

end

end OAI.Geometry.ExoticSphere

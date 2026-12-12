import OAI.Geometry.ExoticSphere.CuffActions.SimpleObjects
import OAI.Geometry.Skein.SeamAction.Attachment

/-!
Reparametrizing one input of a cuff placement preserves the binary action on disjoint cuffs.
-/

namespace OAI.Geometry.ExoticSphere

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option genInjectivity false
set_option backward.isDefEq.respectTransparency false

namespace CuffActions
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
open Skein.EnhancedSewing Decomposition Annulus.BandDuality

open Skein.PhasedTangle (both)
open OAI.CategoryTheory.BigradedDG.Morita.BundledCategory
  OAI.CategoryTheory.BigradedDG.Morita.BundledCategory.Multimap
attribute [local irreducible] Morita.QuasiFunctor.mapCohomology Morita.QuasiFunctor.compose
  Morita.QuasiFunctor.tensor Morita.Bimodule.comp

lemma comparison_commutes {I : Type} {S : I → Morita.BundledCategory} {T : Morita.BundledCategory}
    {f} (s : GradedMultimap S T f)
    {x₀ x₁ y₀ y₁ : ∀ i, S i}
    (p : ∀ i, (S i).Iso (x₀ i) (x₁ i)) (q : ∀ i, (S i).Iso (y₀ i) (y₁ i))
    {u : ∀ i, (S i).cohomology (x₀ i) (y₀ i)} {v : ∀ i, (S i).cohomology (x₁ i) (y₁ i)}
    (a : SingleActive u) (b : SingleActive v)
    (z : ∀ i, Morita.CohomologyIso.Square (p i) (q i) (u i) (v i)) :
    Morita.CohomologyIso.Square (s.iso p) (s.iso q) (s.map u) (s.map v) := by
  change s.map (fun i => (q i).val) ⋄ s.map u = s.map v ⋄ s.map (fun i => (p i).val)
  rw [← s.map_mul _ _ (a.commonActive_right (fun i => ⟨0, (q i).degree⟩)),
      ← s.map_mul _ _ (b.commonActive_left (fun i => ⟨0, (p i).degree⟩))]
  exact congrArg _ (funext z)

private abbrev extendByIdentity (S : Bool → Morita.BundledCategory)
    {x y : S false} (z : S true) (a : (S false).cohomology x y) :
    ∀ i, (S i).cohomology (@both (fun i => (S i).Obj) x z i) (@both (fun i => (S i).Obj) y z i) :=
  both a ((S true).one z)

private lemma bool_gentle {S : Bool → Morita.BundledCategory} {x y : ∀ i, S i}
    {u : ∀ i, (S i).cohomology (x i) (y i)} (g : HomologicalZero (u true)) :
    SingleActive u :=
  singleActive_at false (both (fun h => (h rfl).elim) (fun _ => g))

private lemma bi_left {S : Bool → Morita.BundledCategory} {U : Morita.BundledCategory} {f}
    {s : Multimap S U f}
    (b : s.Binary) (z : S true) {x y} (a : (S false).cohomology x y) :
    (b.bi.left z).mapCohomology a = s.map (extendByIdentity S z a) := by
  rw [QuasiFunctor.left_h]
  exact b.arrow_h _ _ (.inr ⟨0, (S true).underlying.one_degree _⟩)

private def postMatch {S : Bool → Morita.BundledCategory} {U V : Morita.BundledCategory} {f g}
    {s : Multimap S U f} {t : Multimap S V g}
    (p : U ⥤ₕ V) (b : s.Binary) (c : t.Binary) (m : PartialNatIso t (s.post p)) (z : S true) :
    CohomologyNatIso (c.bi.left z) (p.after (b.bi.left z)) where
  app x := m.app (both x z)
  naturality a := by
    rw [bi_left, QuasiFunctor.after_h, bi_left]
    exact m.square (extendByIdentity S z a) (bool_gentle ⟨0, (S true).underlying.one_degree _⟩)

section
variable {S T : Bool → Morita.BundledCategory} {U : Morita.BundledCategory} {f}
  (s : GradedMultimap T U f)
  (p : ∀ i, S i ⥤ₕ T i)
  (z : S true)

private def shuffle (x : S false) :
    U.Iso
      (f (fun i => (p i).obj (@both (fun i => (S i).Obj) x z i)))
      (f (both ((p false).obj x) ((p true).obj z))) :=
  s.iso (both (.refl _ _) (.refl _ _))

private lemma shuffle_square {x y : S false} (a : (S false).cohomology x y) :
    Morita.CohomologyIso.Square (shuffle s p z x) (shuffle s p z y)
      (s.map (fun i => (p i).mapCohomology (extendByIdentity S z a i)))
      (s.map (extendByIdentity T ((p true).obj z) ((p false).mapCohomology a))) := by
  refine comparison_commutes s _ _ (bool_gentle ?_) (bool_gentle ⟨0,
        (T true).underlying.one_degree _⟩) ?_
  · exact ⟨0, (p true).mapCohomology.map_degree ((S true).underlying.one_degree _)⟩
  · rintro (_|_)
    · exact .refl _
    · change Morita.CohomologyIso.Square _ _ ((p true).mapCohomology ((S true).one z)) _
      rw [(p true).h_one]; exact .refl _

private def preMatch {g} {t : Multimap S U g}
    (b : s.toMultimap.Binary) (c : t.Binary) (m : PartialNatIso t (s.toMultimap.pre p)) :
    CohomologyNatIso (c.bi.left z) ((b.bi.left ((p true).obj z)).after (p false)) where
  app x := (m.app (both x z)).trans (shuffle s p z x)
  naturality a := by
    rw [bi_left, QuasiFunctor.after_h, bi_left]
    exact (m.square (extendByIdentity S z a) (bool_gentle ⟨0,
            (S true).underlying.one_degree _⟩)).trans
      (shuffle_square s p z a)

end

variable {F : Skein.TangleOperad} {D : Bool → Manifold.Collars.CollaredPiece 2}
  {N : Manifold.Collars.CollaredPiece 2} {h : PhaseMode}
  (P : F.OperadLaws)

private abbrev binaryMap (h : PhaseMode) (v : DisjointPlacements D N) :
    (v.perfectMap P h).toMultimap.Binary :=
  P.binary _ _ _

def postLeft (v : DisjointPlacements D N) (X : Manifold.Collars.CollaredPiece 2)
    (j : Manifold.Collars.OrientedEmbedding N.inside X.inside)
    (z : F.nil h (D true)) :
    CohomologyNatIso (((v.post X j).bi P h).left z)
      ((P.into h N X j).after ((v.bi P h).left z)) :=
  postMatch _ (binaryMap P h v) (binaryMap P h (v.post X j)) (v.then_into P h X j) z

def preLeft (v : DisjointPlacements D N) (E : Bool → Manifold.Collars.CollaredPiece 2)
    (j : ∀ i, Manifold.Collars.OrientedEmbedding (E i).inside (D i).inside)
    (z : F.nil h (E true)) :
    let p := fun i => P.into h (E i) (D i) (j i)
    CohomologyNatIso (((v.pre E j).bi P h).left z)
      (((v.bi P h).left ((p true).obj z)).after (p false)) :=
  preMatch (v.perfectMap P h) _ z (binaryMap P h v) (binaryMap P h (v.pre E j))
    (v.from_into P h E j)

private def clipUnit {S T : Morita.BundledCategory} (d : S ⥤ₕ T) {p : S ⥤ₕ S}
    (c : CohomologyNatIso p S.identity) :
    CohomologyNatIso (d.after p) d := by
  refine (c.post d).trans ⟨fun _ => .refl _ _, fun a => ?_⟩
  rw [QuasiFunctor.after_h, identity_h]
  exact .refl _

/-- A place identity ``` ( Q M ) --v--> X i j p ( Q N ) --w--> Y ``` where i flows from identity
yields a natural isomorphism at fixed z on the right. -/
def acrossLeft {Q M X Y : Manifold.Collars.CollaredPiece 2}
    (v : DisjointPlacements (both Q M) X) (w : DisjointPlacements (both Q N) Y)
    {i} (flow : Isotopic (.refl Q.inside) i)
    (j : Manifold.Collars.OrientedEmbedding M.inside N.inside)
      (p : Manifold.Collars.OrientedEmbedding X.inside Y.inside)
    (e : v.post Y p = w.pre (both Q M) (both i j))
    (z : F.nil h M) :
    CohomologyNatIso ((P.into h X Y p).after ((v.bi P h).left z))
      ((w.bi P h).left ((P.into h M N j).obj z)) := by
  refine (postLeft P v Y p (h := h) z).symm.trans ?_
  rw [e]
  refine (preLeft P w (both Q M) (both i j) (h := h) z).trans ?_
  let c := (P.into_flows h Q Q flow).symm.trans (P.into_self ..)
  let d := (w.bi P h).left ((P.into h M N j).obj z)
  exact clipUnit d c

lemma injective_left {S T U : Morita.BundledCategory} (f : Bifunctor S T U)
    (ff : f.underlying.FullyFaithful)
    {z} (nz : T.one z ≠ 0) (x y) :
    Function.Injective ((f.left z).mapCohomology (x := x) (y := y)) := by
  intro a b h
  by_contra ne
  have e : (f.left z).mapCohomology (a - b) = 0 := by rw [map_sub,h,sub_self]
  rw [QuasiFunctor.left_h] at e
  have k :
      f.mapCohomology (x := (x, z)) (y := (y, z)) (Morita.crossProduct (a - b) (T.one z)) = 0 := e
  exact Morita.Kunneth.crossProduct_ne_zero_iff.mpr ⟨sub_ne_zero.mpr ne, nz⟩
    ((ff (x, z) (y, z)).injective (k.trans (map_zero _).symm))

lemma one_ne {S T : Morita.BundledCategory} (p : S ⥤ₕ T) {x y}
    (e : T.Isomorphic (p.obj x) y) (h : T.one y ≠ 0) : S.one x ≠ 0 := by
  intro z
  apply h
  refine e.some.transportHom_one.symm.trans ?_
  change e.some.transportHom e.some (T.one _) = _
  rw [← p.h_one, z, map_zero, map_zero]

end CuffActions

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option genInjectivity false
set_option backward.isDefEq.respectTransparency false

namespace CuffActions
open Skein.EnhancedSewing AnnularWords Pages.PlanarCurves PageResolution Annulus.BandDuality
  Annulus.SimpleObjects
open Manifold.PlanarMulticurve Skein.SeamGrammar Set Function Manifold.Collars.InteriorCuts
  Manifold.Gluing

structure TrimBound (d : ℝ) (j : RadialEmbedding) (u : SideAttachment true) : Prop where
  small (x : ℝ) : j x < d
  left (w : Band) : (deep true (u.intervalProfile.bandMap w)).val = j w.val
  fixes (w : Band) : d ≤ (deep true w).val → u.profile.bandMap w = w

private lemma exists_profile_fixed_above {a b : ℝ} (al : -1 < a) (ab : a < b) (bu : b < 1) :
    ∃ w : CollarProfile, w (-1) = a ∧ w.FixesEnd true 1 ∧ ∀ x, b ≤ x → w x = x := by
  let p := Manifold.Collars.IncreasingDiffeo.translate (a+1)
  have e : p (-1) = a := by change -1 + (a+1) = a; ring
  obtain ⟨q, f, g⟩ := p.splice' .refl (al.trans ab) (e.trans_lt ab)
  have qa := (f _ le_rfl).trans e
  refine ⟨⟨q, qa.symm ▸ al.le, (g 1 bu.le).le⟩, qa, ?_, g⟩
  rw [CollarProfile.fixesEnd_one_iff]
  filter_upwards [eventually_ge_nhds bu] with x hx
  exact g x hx

lemma exists_radialEmbedding_agreeOn_band (p : Manifold.Collars.IncreasingDiffeo) {d : ℝ}
    (lo : 0 < p (-1)) (hi : p 1 < d) (cap : d ≤ 8) :
    ∃ j : RadialEmbedding, (∀ x, j x < d) ∧ (∀ w : Band, p w.val = j w.val) := by
  obtain ⟨j, e, h⟩ := RadialEmbedding.squeeze le_rfl lo (p.mono (by norm_num)) hi cap
  let t := (IncreasingEmbedding.ofProfile p).trans j.toIncreasingEmbedding
  refine ⟨⟨t, fun x => j.span (p x)⟩, fun x => (h (p x)).2, ?_⟩
  exact fun w => (e ⟨p.mono w.prop.1.le, p.mono w.prop.2.le⟩).symm

private abbrev depthTripleCharge : Manifold.Collars.IncreasingDiffeo :=
  (contractProfile * halfProfile true).toIncreasingDiffeo

private lemma depthTripleCharge_apply (x : ℝ) :
    depthTripleCharge x = 3/4 * ((x + 1)/2) := rfl

private lemma make_step {e : ℝ} (ep : 0 < e) (eu : e ≤ 1) :
    ∃ u : SideAttachment true,
      0 < depthTripleCharge (u.intervalProfile (-1)) ∧ depthTripleCharge (u.intervalProfile 1) < e ∧
      ∀ w : Band, e ≤ (deep true w).val → u.profile.bandMap w = w := by
  let b := e - 1
  have bl : -1 < b := by unfold b; linarith
  have bu : b < 1 := by unfold b; linarith
  have bs : depthTripleCharge b < e := by rw [depthTripleCharge_apply]; unfold b; linarith
  obtain ⟨a, al, ab⟩ := exists_between bl
  obtain ⟨room, ra, rh, rf⟩ := exists_profile_fixed_above al ab bu
  obtain ⟨l, ll, la⟩ := exists_between al
  obtain ⟨p, pl, pa⟩ := Manifold.Collars.IncreasingDiffeo.through (by norm_num : (-1 : ℝ) < 1) la
  let s : CollarProfile := ⟨p, pl.symm ▸ ll.le, pa.le.trans (ab.trans bu).le⟩
  have sl : 0 < depthTripleCharge (s (-1)) := by
    change 0 < depthTripleCharge (p (-1))
    rw [pl, depthTripleCharge_apply]; linarith only [ll]
  have su : depthTripleCharge (s 1) < e :=
    (depthTripleCharge.strict (pa.trans_lt ab)).trans bs
  have before : s.Before room := pa.le.trans ra.ge

  refine ⟨⟨room, s, rh, before⟩, sl, su, ?_⟩
  intro w hw
  have : b < w.val := depthTripleCharge.strict.lt_iff_lt.mp (bs.trans_le hw)
  exact Subtype.ext (rf _ this.le)

lemma trimBound_exists {d : ℝ} (hd : 0 < d) :
    ∃ (j : RadialEmbedding) (u : SideAttachment true), TrimBound d j u := by
  let e := min d (1/2)
  have ep : 0 < e := lt_min hd (by norm_num)
  have eu : e ≤ 1/2 := min_le_right ..
  have ed : e ≤ d := min_le_left ..
  obtain ⟨u, lo, hi, fix⟩ := make_step ep (eu.trans (by norm_num))
  let p := u.intervalProfile.trans depthTripleCharge
  obtain ⟨j, sm, l⟩ := exists_radialEmbedding_agreeOn_band p lo hi (eu.trans (by norm_num))
  exact ⟨j, u, fun x => (sm x).trans_le ed,
    l, fun w hw => fix w (ed.trans hw)⟩

end CuffActions

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option genInjectivity false
set_option backward.isDefEq.respectTransparency false

namespace CuffActions
open Skein.EnhancedSewing AnnularWords Decomposition Pages.PlanarCurves PageResolution
  Annulus.BandDuality Annulus.SimpleObjects
open Manifold.Gluing Manifold.Cutting
open Manifold.Collars.InteriorCuts Manifold.PlanarMulticurve Skein.Cylinder Skein.CylinderReparam
  Set

private abbrev cuffInterior := cuffCylinder.inside

private def turnFn (z : cuffInterior.X) : cuffInterior.X :=
  ((z.1.1, (z.1.2.1 : Circle)⁻¹, z.2), z.1.2.2)

private lemma turn_sq (z) : turnFn (turnFn z) = z := by
  simp [turnFn]

private def back (z : annulusInterior.X) : annulusInterior.X :=
  (((z.1.1 : Circle)⁻¹, z.2), z.1.2)

private lemma back_pos :
    Manifold.Orientation.PreservesOrientation annulusInterior.orientation
      annulusInterior.orientation back := by
  change Manifold.Orientation.PreservesOrientation (Manifold.Collars.InteriorCuts.slab
      annulus).orientation (Manifold.Collars.InteriorCuts.slab annulus).orientation back
  rw [slab_dir]
  apply (Manifold.Orientation.positive_assoc Manifold.Orientation.circleOrientation
      Manifold.Orientation.bandOrientation Manifold.Orientation.bandOrientation).of_comp_left
    (Equiv.prodAssoc ..).injective
  have s :
      Manifold.Orientation.PreservesOrientation (Manifold.Orientation.rightFirst
          Manifold.Orientation.bandOrientation Manifold.Orientation.bandOrientation)
        (Manifold.Orientation.rightFirst Manifold.Orientation.bandOrientation
          Manifold.Orientation.bandOrientation).neg Prod.swap := by
    simpa using! Manifold.Orientation.positive_swap Manifold.Orientation.bandOrientation
      Manifold.Orientation.bandOrientation
  have h := Manifold.Orientation.negative_reflect_circ.prod s
  rw [Manifold.Orientation.rightFirst_neg_left, Manifold.Orientation.rightFirst_neg_right,
      Manifold.TangentOrientation.AtlasOrientation.neg_neg] at h
  exact (Manifold.Orientation.positive_assoc Manifold.Orientation.circleOrientation
      Manifold.Orientation.bandOrientation Manifold.Orientation.bandOrientation).comp h

private def turn : Manifold.Collars.OrientedEmbedding cuffInterior cuffInterior where
  f := turnFn
  inj := Function.LeftInverse.injective turn_sq
  preservesOrientation := by
    apply Manifold.Orientation.positive_of
    intro z
    let f := cuffPlacements.e z.1.1
    let w : annulusInterior.X := (z.1.2, z.2)
    exact (f.preservesOrientation.pointwise w).of_comp_right
      ((back_pos.comp f.preservesOrientation).pointwise w)

private def clip (a b : Interval) : Manifold.Collars.OrientedEmbedding cuffInterior cuffInterior :=
  ((turn.comp (stripEmbedding threeAnnuli a)).comp turn).comp (stripEmbedding threeAnnuli b)

private lemma clip_apply (a b : Interval) (i : Fin 3) (θ : Circle) (y w : Band) :
    (clip a b).f ((i, θ, y), w) = ((i, θ, a.bandMap y), b.bandMap w) :=
  congrArg (fun t => ((i, t, a.bandMap y), b.bandMap w)) (inv_inv _)

private lemma clip_refl : clip 1 1 = .refl cuffInterior := by
  unfold clip
  rw [stripEmbedding_one]
  exact Manifold.Collars.OrientedEmbedding.ext_fun (funext turn_sq)

private lemma clip_flows (a b : Interval) :
    Annulus.BandDuality.Isotopic (.refl cuffInterior) (clip a b) := by
  refine ⟨fun t => clip (Interval.slide 1 a t) (Interval.slide 1 b t), ?_, ?_, ?_⟩
  · dsimp only; rw [Interval.slide_zero, Interval.slide_zero, clip_refl]
  · dsimp only; rw [Interval.slide_one, Interval.slide_one]
  · exact (((PlacementFamily.const turn).thenP
      (stripEmbedding_wide (Interval.slide_high 1 a))).thenP
        (.const turn)).thenP (stripEmbedding_wide (Interval.slide_high 1 b))

private lemma rad_pos : 0 < 2 / Real.pi := by positivity

private lemma rad_lt : 2 / Real.pi < 1 :=
  (div_lt_one Real.pi_pos).mpr (lt_trans (by norm_num) Real.pi_gt_three)

private def collarScale : Interval :=
  ⟨⟨0, 2 / Real.pi, rad_pos⟩, by simpa using rad_lt.le⟩

private lemma collarScale_foot (y) : collarScale.bandMap y = thin y := Subtype.ext (zero_add _)

def trim : Manifold.Collars.OrientedEmbedding cuffCylinder.inside cuffCylinder.inside :=
  clip collarScale 1

lemma trim_flows : Annulus.BandDuality.Isotopic (.refl _) trim := clip_flows ..

lemma trim_apply (i : Fin 3) (θ : Circle) (y w : Band) :
    trim.f ((i, θ, y), w) = ((i, θ, thin y), w) := by
  rw [trim, clip_apply, collarScale_foot]
  exact Prod.ext rfl (Subtype.ext (LittleDisks.Homothety.one_f (E := ℝ) _))

variable {n : ℕ} (T : ThreeEnds n)

lemma trimmed_cuffAnnuli :
    ∃ (t : Manifold.Collars.OrientedEmbedding cuffCylinder.inside cuffCylinder.inside)
      (j : RadialEmbedding),
      Annulus.BandDuality.Isotopic (.refl _) t ∧
      cuffPlacements.post (Pages.PlanarCurves.slab n) (t.comp (cuffEmbedding T)) =
        harness (cuffAnnuli T j) := by
  let p := Manifold.Collars.IncreasingDiffeo.affine ((2 / Real.pi) / 4) (1/4) (by positivity)
  obtain ⟨j, _, e⟩ := exists_radialEmbedding_agreeOn_band p (d := 1)
    (by simp only [p, Manifold.Collars.IncreasingDiffeo.affine]; linarith only [rad_lt])
    (by simp only [p, Manifold.Collars.IncreasingDiffeo.affine]; linarith only [rad_lt]) (by norm_num)
  refine ⟨clip collarScale collarScale, j, clip_flows .., ?_⟩
  apply DisjointPlacements.ext
  intro i
  funext z
  let θ : Circle := z.1.1
  let y : Band := z.1.2
  let w : Band := z.2
  change (cuffEmbedding T).f ((clip collarScale collarScale).f ((i, θ, y), w)) = _
  rw [clip_apply, collarScale_foot, collarScale_foot, cuffEmbedding_apply, T.endCollar_apply]
  have k : (collarParameter (thin w)).val = j w.val := by
    rw [← e w]
    simp only [collarParameter, thin, p, Manifold.Collars.IncreasingDiffeo.affine]
    ring
  rw [k]
  exact Prod.ext
    (Subtype.ext (cuff_val T.numEnds_le_three (T.endIndex i) (p := (θ⁻¹, j w.val)) (j.span _))) rfl

open Skein.SeamGrammar

lemma apse_slot (x : threeAnnuli.X) (w) :
    (T.eastPage.window true).slot (x, w) = T.endCollar.innerCollar (x, deep true w) :=
  congrFun T.endCollar.innerCollar_cell _

lemma draft_slot (x : threeAnnuli.X) (w) :
    T.minDepth ((T.eastPage.window true).slot (x, w)).1 = (deep true w).val := by
  rw [apse_slot]
  exact T.minDepth_send ⟨(deep true w).prop.1,
    (deep true w).prop.2.le.trans (by norm_num)⟩

variable {T} {d : ℝ} {j : RadialEmbedding} {u : SideAttachment true}
    {l : Manifold.Collars.OrientedEmbedding cuffCylinder.inside (Pages.PlanarCurves.slab n).inside}
    {g : Manifold.Collars.OrientedEmbedding (Pages.PlanarCurves.slab n).inside
        (Pages.PlanarCurves.slab n).inside}

lemma trimBound_leg (h : TrimBound d j u)
    (k : Skein.SeamAction.AttachmentLaws T.eastPage u l g) :
    cuffPlacements.post (Pages.PlanarCurves.slab n) (trim.comp l) = harness (cuffAnnuli T j) := by
  apply DisjointPlacements.ext
  intro i
  funext z
  let θ : Circle := z.1.1
  let y : Band := z.1.2
  let w : Band := z.2
  change l.f (trim.f ((i, θ, y), w)) = _
  rw [trim_apply, k.left, apse_slot, T.endCollar_apply, h.left]
  exact Prod.ext
    (Subtype.ext (cuff_val T.numEnds_le_three (T.endIndex i) (p := (θ⁻¹, j w.val)) (j.span _))) rfl

lemma trimBound_deep (h : TrimBound d j u) (k : Skein.SeamAction.AttachmentLaws T.eastPage u l g)
    (x : (Pages.PlanarCurves.slab n).inside.X) (hx : d ≤ T.minDepth x.1) : g.f x = x := by
  by_cases e : x ∈ range (T.eastPage.window true).slot
  · obtain ⟨⟨y, w⟩, rfl⟩ := e
    rw [draft_slot] at hx
    rw [k.slot, h.fixes w hx]
  · exact k.core e

end CuffActions

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option genInjectivity false
set_option backward.isDefEq.respectTransparency false

namespace CuffActions
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
open Skein.EnhancedSewing AnnularWords Decomposition Pages.PlanarCurves PageResolution
  Annulus.BandDuality Annulus.SimpleObjects

open Manifold.Collars.InteriorCuts PageCuts OAI.CategoryTheory.BigradedDG.Morita.BundledCategory

variable {H : Morita.PerfectHulls} {R : PhasedCategories} {b : CylinderOps} {n : ℕ}
  {F : Skein.TangleOperad.PerfectAction H R} {P : F.action.OperadLaws}
  {k : AnnularModelAt R b models .bare} {l : AnnularModelAt R b models .lifted}
  {L : PageSummands H R n}

variable (T : ThreeEnds n)

private abbrev bareInsertion (P : F.action.OperadLaws) :
    cuffCategory H R .bare ⥤ₕ unphasedPageCategory H R n :=
  P.into .bare cuffCylinder (Pages.PlanarCurves.slab n) (cuffEmbedding T)

private def trimCmp (P : F.action.OperadLaws) {t} (flow : Annulus.BandDuality.Isotopic
      (.refl _) t) :
    CohomologyNatIso (P.into .bare cuffCylinder (Pages.PlanarCurves.slab n)
        (t.comp (cuffEmbedding T))) (bareInsertion T P) :=
  let c := (P.into_flows .bare cuffCylinder cuffCylinder flow).symm.trans (P.into_self ..)
  (P.into_seq ..).trans ((c.post _).trans (unital _))

private lemma cuffAnnuliCaps (F : Skein.TangleOperad.PerfectAction H R)
    (k : AnnularModelAt R b models .bare) (j) (a) :
    cuffPlacements.on F.action .bare (Caps k H (cuffAnnuli T j) a) = cuffSimple F k
      (cuffWeights T a) := by
  unfold Caps
  simp_rw [cuffAnnuli_strip]

private lemma bare_placement (D : CuffModel F P l k L)
    {a} (e : CuffCongruent T 0 a) :
    (unphasedPageCategory H R n).Isomorphic ((PageResolution.forgetPhase F n).obj (L.top a))
      ((bareInsertion T P).obj (cuffSimple F k (cuffWeights T a))) := by
  obtain ⟨t, j, f, g⟩ := trimmed_cuffAnnuli T
  refine (D.aligned.top _ a (cuffAnnuli_spans T j e)).trans ?_
  rw [← g]
  refine ((cuffPlacements.then_into P .bare (Pages.PlanarCurves.slab n)
        (t.comp (cuffEmbedding T))).isomorphic (Caps k H (cuffAnnuli T j) a)).trans ?_
  rw [← cuffAnnuliCaps T F k j]
  exact (trimCmp T P f).isomorphic _

private lemma bare_tests (D : CuffModel F P l k L)
    {a a'} (e : CuffCongruent T 0 a) (e' : CuffCongruent T 0 a') :
    InjectiveAtOne (bareInsertion T P) (cuffSimple F k (cuffWeights T a))
      (cuffSimple F k (cuffWeights T a')) := by
  obtain ⟨t, j, f, g⟩ := trimmed_cuffAnnuli T
  rw [← cuffAnnuliCaps T F k j, ← cuffAnnuliCaps T F k j]
  exact tests_fellow (trimCmp T P f) (D.placement_injective_at_one (short T) _ _ _
    (cuffAnnuli_spans T j e) (cuffAnnuli_spans T j e') cuffPlacements cuffPlacements_full _ g)

private def eraseCmp (P : F.action.OperadLaws) :
    CohomologyNatIso ((PageResolution.forgetPhase F n).after (phasedInsertion T F P))
      ((bareInsertion T P).after (CuffActions.forgetPhase F)) := by
  have c :=
    P.erase_one (.empty .lifted cuffCylinder) (.empty .lifted (Pages.PlanarCurves.slab n))
      ((cuffInsertion T).op .lifted)
  rw [DisjointPlacements.forget_op] at c
  exact c

lemma CuffModel.cuffSimples (D : CuffModel F P l k L) : CuffSimples T F P l L := by
  choose a e v using (fun i : TripleWeight .lifted => exists_matching_preimage T 0 (tripleWeightErase i) (fun j => by
    rw [cuffWeights_zero]
    exact (HighestWeight.charge_erase _).trans (HighestWeight.charge_nil).symm))
  have u : Function.Injective a := by
    intro i j h
    have eq := (v i).symm.trans ((congrArg _ h).trans (v j))
    funext r
    exact HighestWeight.ext ((HighestWeight.n_erase _).symm.trans
      ((congrArg HighestWeight.symmetricDegree (congrFun eq r)).trans (HighestWeight.n_erase _))) rfl
  have sh i :
      (cuffCategory H R .bare).Isomorphic ((CuffActions.forgetPhase F).obj (cuffSimple F l i))
        (cuffSimple F k (cuffWeights T (a i))) := by
    rw [v]; exact forgetPhase_cuffSimple P D.rowInvariance l k i
  have loc i :
      (pageCategory H R n).Isomorphic ((phasedInsertion T F P).obj (cuffSimple F l i))
        (L.top (a i)) :=
    Isomorphic.lift D.aligned.ff (((eraseCmp T P).isomorphic (cuffSimple F l i)).trans
      (((sh i).map (bareInsertion T P)).trans (bare_placement T D (e i)).symm))

  refine ⟨D.lit, vacuum_flat P l, ?_, fun i => ⟨_, loc i⟩, ?_, cuffSimple_nil P l, ?_⟩
  · intro i j
    refine gap_rays D.lit.positiveFamily ((D.top.positiveFamily.along a u).of_isomorphic
        (fun i => (loc i).symm)) ?_
    exact tests_of_after (tests_fellow (eraseCmp T P).symm
      (tests_after (tests_inj (D.forgetPhase_fullyFaithful ..).injective)
        (tests_isomorphic (bare_tests T D (e i) (e j)) (sh i) (sh j))))
  · rw [generator, generatorWire_zero]
    exact (cuffInsertion T).on_vacuum P (h := .lifted)
  · intro i
    obtain ⟨w, _, r⟩ := exists_wordObject P l i
    exact ⟨w, r⟩

end CuffActions

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option genInjectivity false
set_option backward.isDefEq.respectTransparency false

namespace CuffActions
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
open Skein.EnhancedSewing AnnularWords Decomposition Pages.PlanarCurves PageResolution
  Annulus.BandDuality Annulus.SimpleObjects

open Manifold.Collars.InteriorCuts PageCuts OAI.CategoryTheory.BigradedDG.Morita.BundledCategory
  Manifold.PlanarMulticurve Annulus.BandDuality.DisjointPlacements Skein.SeamGrammar
open Skein.PhasedTangle (both InputPartition)

abbrev PageActionPlacement (n : ℕ) :=
  DisjointPlacements (both cuffCylinder (Pages.PlanarCurves.slab n)) (Pages.PlanarCurves.slab n)

variable {n : ℕ} {T : ThreeEnds n} {I : Type} [Finite I]
    {a : MulticurveLabel n} {C : DisjointAnnuli n I} {d : ℝ} {j : RadialEmbedding}
      {u : SideAttachment true}
    (ha : ComplementaryAnnuli T a C d) (g : TrimBound d j u)

abbrev Laid (T : ThreeEnds n) (u : SideAttachment true) (v : PageActionPlacement n) :=
  Skein.SeamAction.AttachmentLaws T.eastPage u (v.e false) (v.e true)

namespace DisjointCuffs
variable (I)

private abbrev complement := disjointUnionInteriors (fun _ : I => annulusSlab)

private abbrev disjointUnion := disjointUnionInteriors (both cuffCylinder (complement I))

private abbrev rect := disjointUnionSlots (both cuffCylinder (complement I))

private abbrev two : Bool → Type := both (Fin 3) I

private local instance (b) : Finite (two I b) := by
  cases b
  · exact inferInstanceAs (Finite (Fin 3))
  exact inferInstanceAs (Finite I)

private abbrev index : ∀ b : Bool, two I b → Fin 3 ⊕ I :=
  both Sum.inl Sum.inr

omit [Finite I] in
private lemma split : InputPartition (index I) := by
  constructor
  · rintro ⟨(_|_),x⟩ ⟨(_|_),y⟩ h
    · cases Sum.inl.inj h; rfl
    · cases h
    · cases h
    · cases Sum.inr.inj h; rfl
  · rintro (x|y)
    · exact ⟨⟨false, x⟩, rfl⟩
    · exact ⟨⟨true, y⟩, rfl⟩

private abbrev embeddings :
    ∀ b : Bool, DisjointPlacements (fun _ : two I b => annulusSlab)
      (@both (fun _ => Manifold.Collars.CollaredPiece 2) cuffCylinder (complement I) b) :=
  both cuffPlacements (disjointUnionSlots _)

private abbrev placements :
    DisjointPlacements (fun _ : Fin 3 ⊕ I => annulusSlab) (disjointUnion I) :=
  (rect I).subst (split I) (DisjointCuffs.embeddings I)

private lemma placements_full : (placements I).Full :=
  ((rect I).full_subst (L := fun _ => annulusSlab) (split I) (DisjointCuffs.embeddings I)
      (both cuffPlacements_full (disjointUnion_slots (fun _ : I => annulusSlab)))).mpr
    (disjointUnion_slots (both cuffCylinder (complement I)))

variable {I}

private theorem dry_run (v : PageActionPlacement n) (w : Laid T u v) :
    ∃ (p : Manifold.Collars.OrientedEmbedding (disjointUnion I).inside
        (Pages.PlanarCurves.slab n).inside)
      (back : Manifold.Collars.OrientedEmbedding (complement I).inside
          (Pages.PlanarCurves.slab n).inside),
      (rect I).post (Pages.PlanarCurves.slab n) p =
        v.pre (both cuffCylinder (complement I)) (both trim back) ∧
      (placements I).post (Pages.PlanarCurves.slab n) p = harness (ha.combined g.small) := by

  let t := disjointUnion_slots (fun _ : I => annulusSlab)
  let back := t.desc (harness C).embeddings
  let h := v.pre (both cuffCylinder (complement I)) (both trim back)
  have r : (rect I).Full := disjointUnion_slots _
  let p := r.desc h.embeddings
  refine ⟨p, back, DisjointPlacements.ext (fun i => funext (r.desc_on h.embeddings i)), ?_⟩
  apply DisjointPlacements.ext
  intro k
  obtain ⟨b, i, rfl⟩ := (split I).cover k
  change p.f ∘ ((placements I).e (index I b i)).f = _
  rw [placements, e_subst]
  funext x
  refine (r.desc_on h.embeddings b (((DisjointCuffs.embeddings I b).e i).f x)).trans ?_
  cases b
  · exact congrArg (fun z : DisjointPlacements (fun _ : Fin 3 => annulusSlab)
        (Pages.PlanarCurves.slab n) => (z.e i).f x) (trimBound_leg g w)
  · refine (congrArg (v.e true).f (t.desc_on (harness C).embeddings i x)).trans ?_
    exact trimBound_deep g w _ (ha.deep_draft i _ (Set.mem_range_self x))

variable {H : Morita.PerfectHulls} {R : PhasedCategories} {b : CylinderOps}
  {F : Skein.TangleOperad.PerfectAction H R} {P : F.action.OperadLaws}
  {k : AnnularModelAt R b models .bare} {l : AnnularModelAt R b models .lifted}
  {L : PageSummands H R n}

private abbrev complementaryObject (F : Skein.TangleOperad.PerfectAction H R)
    (k : AnnularModelAt R b models .bare)
    (a : MulticurveLabel n) (C : DisjointAnnuli n I) :
    F.action.nil .bare (complement I) :=
  (disjointUnionSlots _).on F.action .bare (Caps k H C a)

private theorem pairing (P : F.action.OperadLaws) (k : AnnularModelAt R b models .bare) {x}
    (e : CuffCongruent T a x) :
    (F.action.nil .bare (disjointUnion I)).Isomorphic
      ((placements I).on F.action .bare (Caps k H (ha.combined g.small) x))
      (((rect I).bi P .bare).obj₂ (cuffSimple F k (cuffWeights T x))
          (complementaryObject F k a C)) := by
  let ys := Caps k H (ha.combined g.small) x
  refine ((rect I).on_subst (h := .bare) (L := fun _ => annulusSlab) (split I)
      (DisjointCuffs.embeddings I) P ys).trans ?_
  rw [← ap_bi (P := P)]
  have r (i) : ys (index I false i) = (k.simpleSystem H).simple (cuffWeights T x i) :=
    congrArg (fun w : Word .bare => (k.simpleSystem H).simple w.weightLabel) (cuffAnnuli_strip T j x i)
  have s (i) : ys (index I true i) = Caps k H C a i :=
    congrArg (fun w : Word .bare => (k.simpleSystem H).simple w.weightLabel) (ha.strip_cuffCongruent e i).symm
  simp_rw [r, s]
  exact Isomorphic.refl _ _

private abbrev pushForward (P : F.action.OperadLaws) (p : Manifold.Collars.OrientedEmbedding
      (disjointUnion I).inside (Pages.PlanarCurves.slab n).inside)
    (mate : F.action.nil .bare (complement I)) :
    cuffCategory H R .bare ⥤ₕ unphasedPageCategory H R n :=
  (P.into .bare (disjointUnion I) (Pages.PlanarCurves.slab n) p).after
    (((rect I).bi P .bare).left mate)

variable (D : CuffModel F P l k L)
    {p : Manifold.Collars.OrientedEmbedding (disjointUnion I).inside
        (Pages.PlanarCurves.slab n).inside}
    (plan : (placements I).post (Pages.PlanarCurves.slab n) p = harness (ha.combined g.small))

include D plan

private lemma image {x} (e : CuffCongruent T a x) :
    (unphasedPageCategory H R n).Isomorphic ((PageResolution.forgetPhase F n).obj (L.top x))
      ((pushForward P p (complementaryObject F k a C)).obj (cuffSimple F k (cuffWeights T x))) := by
  refine (D.aligned.top _ _ (ha.spans g.small e)).trans ?_
  rw [← plan]
  refine (((placements I).then_into P .bare (Pages.PlanarCurves.slab n) p).isomorphic
    (Caps k H (ha.combined g.small) x)).trans ?_
  exact (pairing ha g P k e).map (P.into .bare (disjointUnion I) (Pages.PlanarCurves.slab n) p)

private lemma injective_at_one {x y} (e : CuffCongruent T a x) (e' : CuffCongruent T a y) :
    InjectiveAtOne (pushForward P p (complementaryObject F k a C))
      (cuffSimple F k (cuffWeights T x)) (cuffSimple F k (cuffWeights T y)) := by
  apply tests_after
  · apply tests_inj
    apply injective_left
    · exact D.full.ff_two (fun _ => .empty _ _) (.empty _ _) ((rect I).op .bare)
        (disjointUnion_slots (both cuffCylinder (complement I)))
    · let q := (P.into .bare (disjointUnion I) (Pages.PlanarCurves.slab n) p).after
        (((rect I).bi P .bare).right (cuffSimple F k (cuffWeights T x)))
      exact one_ne q (y := (PageResolution.forgetPhase F n).obj (L.top x))
        (image ha g D plan e).symm
        ((rays_obj (PageResolution.forgetPhase F n) D.aligned.ff D.top.positiveFamily).nonzero x)
  · exact tests_isomorphic
      (D.placement_injective_at_one (short T) (ha.combined g.small) x y
        (ha.spans _ e) (ha.spans _ e') (placements I) (placements_full I) p plan)
      (pairing ha g P k e).symm (pairing ha g P k e').symm

end DisjointCuffs
open DisjointCuffs

variable {H : Morita.PerfectHulls} {R : PhasedCategories} {b : CylinderOps}
  {F : Skein.TangleOperad.PerfectAction H R} {P : F.action.OperadLaws}
  {k : AnnularModelAt R b models .bare} {l : AnnularModelAt R b models .lifted}
  {L : PageSummands H R n}

lemma saddle (T : ThreeEnds n) (D : CuffModel F P l k L) (a : MulticurveLabel n) :
    ∃ u, ∀ v : PageActionPlacement n, Laid T u v →
      ∃ mate : unphasedPageCategory H R n,
      (∀ x, CuffCongruent T a x → (unphasedPageCategory H R n).Isomorphic
          ((PageResolution.forgetPhase F n).obj (L.top x))
         ((v.bi P .bare).obj₂ (cuffSimple F k (cuffWeights T x)) mate)) ∧
      ∀ x y, CuffCongruent T a x → CuffCongruent T a y →
        InjectiveAtOne ((v.bi P .bare).left mate)
          (cuffSimple F k (cuffWeights T x)) (cuffSimple F k (cuffWeights T y)) := by
  obtain ⟨d, hd, C, ha⟩ := complementaryAnnuli_exists T a
  obtain ⟨j, u, g⟩ := trimBound_exists hd
  refine ⟨u, fun v w => ?_⟩
  obtain ⟨p, m, left, right⟩ := dry_run ha g v w
  let z := complementaryObject F k a C
  let c := acrossLeft P (rect (SideIndex T a)) v trim_flows m p left (h := .bare) z
  exact ⟨(P.into .bare (complement (SideIndex T a)) (Pages.PlanarCurves.slab n) m).obj z,
    fun x e => (image ha g D right e).trans (c.isomorphic _),
    fun x y e e' => tests_fellow c (injective_at_one ha g D right e e')⟩

end CuffActions

end

end OAI.Geometry.ExoticSphere

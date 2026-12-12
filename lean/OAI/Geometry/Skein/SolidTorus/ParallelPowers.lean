import OAI.Geometry.ExoticSphere.Annulus.AddingParallels
import OAI.Geometry.ExoticSphere.Annulus.Additivity
import OAI.Geometry.ExoticSphere.Annulus.MixedPlacement
import OAI.Geometry.ExoticSphere.Annulus.TensorDecomposition
import OAI.Geometry.Skein.PerfectActionComparison
import OAI.Geometry.Skein.SolidTorus.CableTriangles

/-!
Annular stacking and the charge shift identify powers of the core object with evaluations of
parallel longitudes.
-/

namespace OAI.Geometry.Skein.SolidTorus

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting Manifold.TorusGluing Manifold.Surface
open Set Function Filter _root_.Topology FramedFamily ExoticSphere.Decomposition FramedCurve
open ExoticSphere.AnnularWords EnhancedSewing Skein ExoticSphere.Holonomy
  ExoticSphere.Pages.PlanarCurves TangleCategory ExoticSphere.Annulus.MixedDiagrams
open _root_.OAI.Geometry.Skein.PhasedTangle hiding Fiber LocalPhases

private local instance : T2Space annulusInterior.X := annulusInterior.hausdorff

variable {R : PhasedCategories} {H : CategoryTheory.BigradedDG.Morita.PerfectHulls}
  {b : CylinderOps} (F : TangleOperad.PerfectAction H R)

def ParallelEvaluation (g : MixedEvaluation F.action) (k : AnnularModelAt R b models .bare) :
    Prop :=
  ∀ (i : ExoticSphere.Annulus.SimpleObjects.HighestWeight .bare) (a : SolidTorus.FramedLink),
    Parallel ExoticSphere.VertexCharge.orientedOpenDisk i.symmetricDegree a →
    (k.simpleSystem H).power i ∈ g.val AnnularUnit (chargeIso.symm i.charge) (a.place cylinderEquiv)

end

end OAI.Geometry.Skein.SolidTorus

namespace OAI.Geometry.Skein.SolidTorus

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting Manifold.TorusGluing Manifold.Surface
open Set Function Filter _root_.Topology FramedFamily ExoticSphere.Decomposition FramedCurve
open TorusSlopes

private local instance : T2Space ExoticSphere.VertexCharge.diskBundle.X := ExoticSphere.VertexCharge.diskBundle.hausdorff

open ExoticSphere.AnnularWords EnhancedSewing ExoticSphere.Annulus.MixedDiagrams
open _root_.OAI.Geometry.Skein.PhasedTangle hiding Fiber LocalPhases
open ExoticSphere.Charge.Collar
open OAI.Algebra.BigradedComplex

namespace ParallelReduction

/-! ## Half-stack on height-sorted input -/

section
open ExoticSphere.Annulus.BandDuality Cylinder CylinderReparam
variable {Y : Manifold.Collars.OrientedManifold 2}

private abbrev CylinderLink (Y : Manifold.Collars.OrientedManifold 2) := Ribbon (Inner Y.cylinder)

private def Below (a c : CylinderLink Y) : Prop :=
  ∀ x ∈ a.s, ∀ z ∈ c.s, x.1 = z.1 → x.2 < z.2

private abbrev compression (Y : Manifold.Collars.OrientedManifold 2) (g : Interval) (t : ℝ) :=
  stripEmbedding Y (g.slide 1 (Real.smoothTransition t))

private lemma compression_longitudes (g : Interval) (a : CylinderLink Y) :
    Ribbon.SmoothFamily R seg (fun t => a.place (compression Y g t)) := by
  have s : PlacementFamily R univ (compression Y g) :=
    stripEmbedding_wide (Interval.slide_family (.const g) (.const 1)
      (fun _ _ => (smoothAt_of_global Real.smoothTransition.contDiff.contMDiff _).smoothGermWithin)
      (fun _ _ => ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩))
  obtain ⟨b, h, e⟩ := Ribbon.SmoothFamily.map
    (f := fun z => (compression Y g z.1).f z.2)
    (Ribbon.smoothFamily_const (P := R) compact_seg a)
    (fun _ _ _ _ => (s _ trivial).smoothAt univ_mem)
    (fun _ _ _ _ => (placeHere (compression _ _ _) _).immersionAt)
    (fun _ _ => (compression _ _ _).inj.injOn)
  exact h.congr (fun t ht => e t ht)

private lemma compression_lt (d : OrderedPair) (t : ℝ) {x z : Y.cylinder.inside.X}
    (h : x.2 < z.2) :
    ((compression Y d.l t).f x).2 < ((compression Y d.r t).f z).2 := by
  have h' : d.l.f x.2.val < d.r.f z.2.val :=
    ((d.l.mono x.2.property.2).trans_le d.le).trans (d.r.mono z.2.property.1)
  change x.2.val < z.2.val at h
  change (d.l.slide 1 (Real.smoothTransition t)).f x.2.val <
    (d.r.slide 1 (Real.smoothTransition t)).f z.2.val
  rw [Interval.slide_f, Interval.slide_f, LittleDisks.LittleDisk.one_f,
      LittleDisks.LittleDisk.one_f]
  rcases (cutoff_nonneg (Real.smoothTransition t)).eq_or_lt with h|p
  · rw [← h]; simpa using h'
  exact add_lt_add_of_le_of_lt
    (mul_le_mul_of_nonneg_left h'.le (sub_nonneg.mpr (cutoff_le _)))
    (mul_lt_mul_of_pos_left h p)

variable {a c : CylinderLink Y}

private lemma Below.disj (h : Below a c) : Disjoint a.s c.s :=
  disjoint_left.mpr (fun _ m n => lt_irrefl _ (h _ m _ n rfl))

private lemma compression_disj (d : OrderedPair) (h : Below a c) (t) :
    Disjoint (a.place (compression Y d.l t)).s (c.place (compression Y d.r t)).s := by
  rw [Ribbon.place_s, Ribbon.place_s]
  apply disjoint_left.mpr
  rintro _ ⟨x, m, rfl⟩ ⟨z, n, e⟩
  have q := congrArg Prod.fst e.symm
  exact (compression_lt d t (h _ m _ n q)).ne (congrArg Prod.snd e.symm)

private lemma compression_move (d : OrderedPair) (h : Below a c)
    (sep : Disjoint (a.place (stripEmbedding Y d.l)).s (c.place (stripEmbedding Y d.r)).s) :
    Ribbon.Isotopic
      ((a.place (stripEmbedding Y d.l)).union (c.place (stripEmbedding Y d.r)) sep)
      (a.union c h.disj) := by
  obtain ⟨x, r, e⟩ :=
    Ribbon.smoothFamily_union (compression_longitudes d.l a) (compression_longitudes d.r c)
    (fun t _ => compression_disj d h t)
  refine ⟨x, ?_, ?_, r⟩
  · rw [e _ seg_zero]
    simp only [compression, Real.smoothTransition.zero, Interval.slide_zero]
  rw [e _ seg_one]
  simp only [compression, Real.smoothTransition.one, Interval.slide_one, stripEmbedding_one,
      Ribbon.place_refl]

private lemma Below.insert (h : Below a c)
    {F : TangleOperad} {g : MixedEvaluation F} {ℓ : PhaseMode} (b : CylinderOps) {u v x z}
    (hx : x ∈ g.val (TangleOperad.Color.empty ℓ Y.cylinder) u a)
    (hz : z ∈ g.val (TangleOperad.Color.empty ℓ Y.cylinder) v c) :
    F.insertTwo (stackingOperation b Y ℓ) x z ∈
      g.val (TangleOperad.Color.empty ℓ Y.cylinder) (u+v) (a.union c h.disj) := by
  have hl : (stackingOperation b Y ℓ).leftEmbedding = stripEmbedding Y OrderedPair.half.l :=
    Manifold.Collars.OrientedEmbedding.ext_fun ((b.stack_maps ..).1.trans join_l.symm)
  have hr : (stackingOperation b Y ℓ).rightEmbedding = stripEmbedding Y OrderedPair.half.r :=
    Manifold.Collars.OrientedEmbedding.ext_fun ((b.stack_maps ..).2.trans join_r.symm)
  have y :=
    g.val_two (stackingOperation b Y ℓ) (binary_forget _ (ExoticSphere.Holonomy.pair_vacuum ..)) hx
      hz
  simp only [hl, hr] at y
  erw [stripEmbedding_push, stripEmbedding_push] at y
  rw [g.val_move _ _ (compression_move .half h _)] at y
  exact y

end

private abbrev annularLayers (s) := (layers s).place cylinderEquiv

private def longitude : FramedSlope :=
  ⟨firstSlope, (1, -1), 0, 1, primitive_firstSlope, by norm_num⟩

private lemma below_longitude {s : OrderedSlopes} (lt : s.Fits (Iio 0)) :
    Below (annularLayers (OrderedSlopes.one longitude)) (annularLayers s) := by
  rintro _ ⟨z, k, rfl⟩ _ ⟨x, h, rfl⟩ e
  have b : z.2 = polar (-1, 0) := by
    rw [layers, OrderedSlopes.link_one, radial_longitude (a := longitude) rfl, axisAt_s] at k
    exact k
  have c : z.2.val = -(level 0 : ℂ) := by
    rw [b]; change level 0 • ((-1 : Circle) : ℂ) = _
    simp
  have l : ‖x.2.val‖ < level 0 := by
    obtain ⟨p, m, w, rfl⟩ := (mem_layers _).mp h
    rw [radial_apply, polar_norm]
    exact level_strict (lt p m)
  have j := congrArg Prod.snd e.symm
  change verticalCoord x.2 = verticalCoord z.2 at j
  change z.2.val.re / halfWidth (verticalCoord z.2) <
      x.2.val.re / halfWidth (verticalCoord x.2)
  rw [j, c, Complex.neg_re, Complex.ofReal_re]
  exact div_lt_div_of_pos_right
    (neg_lt.mp ((neg_le_abs _).trans_lt ((Complex.abs_re_le_norm _).trans_lt l)))
    (halfWidth_pos _)

private lemma append_longitude {qs} (h : qs = [] ∨ qs = [firstSlope]) {s : OrderedSlopes}
    (l : s.Fits (Iio 0)) :
    ∃ t, HasSlopes t qs ∧ s.Before t ∧ Below (annularLayers t) (annularLayers s) := by
  rcases h with rfl|rfl
  · refine ⟨OrderedSlopes.nil, hasSlopes_self
        _, by simp [OrderedSlopes.Before, OrderedSlopes.nil], ?_⟩
    rw [annularLayers, layers_nil, Ribbon.place_empty]
    exact fun _ n => n.elim
  refine ⟨OrderedSlopes.one longitude, hasSlopes_self _, ?_, below_longitude l⟩
  intro p m z n
  simp [OrderedSlopes.one] at n; subst z
  exact l p m

variable {H : CategoryTheory.BigradedDG.Morita.PerfectHulls} {R : PhasedCategories}
  {F : TangleOperad.PerfectAction H R} (P : F.action.OperadLaws)
variable (b : CylinderOps)
variable {g : MixedEvaluation F.action}

abbrev stackProduct :
    CategoryTheory.BigradedDG.Morita.BundledCategory.Binary (annularCategory F.action)
      (annularCategory F.action) (annularCategory F.action) :=
  (P.inducedFunctorTwo (stackingOperation b models.annulus .bare)).binary

lemma bind_slopeValues {ps qs i j x y}
    (h : qs = [] ∨ qs = [firstSlope])
    (hx : x ∈ slopeValues g i ps)
    (hy : y ∈ slopeValues g j qs) :
    stackProduct P b y x ∈ slopeValues g (i+j) (ps ++ qs) := by
  obtain ⟨s, p, l⟩ := negative_stack ps
  obtain ⟨t, r, d, o⟩ := append_longitude h l
  rw [p.slopeValues] at hx
  rw [r.slopeValues] at hy
  rw [(p.join (l := d) r).slopeValues, chargeClass, map_add, layers_join, Ribbon.place_union]
  have v := o.insert b hy hx
  rw [add_comm] at v
  have e : (annularLayers t).union (annularLayers s) o.disj =
      (annularLayers s).union (annularLayers t) o.disj.symm := by
    apply Ribbon.graph_inj
    rw [Ribbon.graph_union, Ribbon.graph_union, union_comm]
  rwa [e] at v

open OAI.CategoryTheory.BigradedDG ExoticSphere.Annulus.SimpleObjects

private lemma across_of {S U : Morita.BundledCategory} (B : S.tensorProduct S ⥤ₕ S)
    (C : U.tensorProduct U ⥤ₕ U)
    (J : S ⥤ₕ U)
    (e : Morita.BundledCategory.CohomologyNatIso (C.after (J.tensor J)) (J.after B)) :
    Across J B.binary C.binary := by
  intro x y
  refine ⟨e.app (x, y), ?_⟩
  intro f g'
  change Morita.CohomologyIso.Square (e.app (x, y)) (e.app (x, y))
    (C.mapCohomology₂ (J.mapCohomology f) (J.mapCohomology g')) (J.mapCohomology (B.mapCohomology₂ f g'))
  rw [← Morita.BundledCategory.QuasiFunctor.plug_mapCohomology₂,
      ← Morita.BundledCategory.QuasiFunctor.after_mapCohomology₂]
  exact e.naturality (x := (x, y)) (y := (x, y)) (Morita.crossProduct f g')

variable {b}

theorem wordProduct (fits : F.Comparison P) (k : AnnularModelAt R b models .bare) :
    TensorDecomposition (k.simpleSystem H) (stackProduct P b) :=
  k.tensor_on_simples H (stackProduct P b)
    (across_of _ _ _ (fits.compareBinary _))

private lemma unshift {S : Morita.BundledCategory} {ℓ : PhaseMode} {obj : Word ℓ → S}
    (v : SimpleDecomposition obj)
    {w u z t} (c : S.ShiftedIso (obj w) z (writheShift t))
    (r : S.Retract z (obj u)) :
    S.Isomorphic z (obj w) := by
  have ne : S.one (obj w) ≠ 0 := by
    obtain ⟨q⟩ := v.retract_word w
    intro e; apply v.zero_of_ne w.weightLabel
    have h := congrArg (fun a => q.out ⋄ a ⋄ q.inl) e
    simpa [Morita.BundledCategory.one, Morita.id_cohomComp, q.id] using h
  have i : (c.inv ⋄ r.out) ⋄ (r.inl ⋄ c.val) ≠ 0 := by
    rw [Morita.cohomComp_assoc, ← Morita.cohomComp_assoc r.out, r.id, Morita.id_cohomComp,
        c.cancel.2]
    exact ne
  have l := v.left (r.inl ⋄ c.val) (r.deg_inl.mul c.gr)
    (fun h => i (by rw [h, map_zero]))
  have m := v.left (c.inv ⋄ r.out) (c.grInv.mul r.deg_out)
    (fun h => i (by rw [h, map_zero, LinearMap.zero_apply]))
  rw [zero_add] at l
  rw [add_zero] at m
  change t ≤ 0 at l
  change -t ≤ 0 at m
  obtain rfl : t = 0 := by omega
  exact ⟨(Morita.BundledCategory.ShiftedIso.iso c).symm⟩

private lemma product_retract {S : Morita.BundledCategory} {ℓ : PhaseMode} {obj : Word ℓ → S}
    (v : SimpleDecomposition obj) {B : Morita.BundledCategory.Binary S S S}
      (d : TensorDecomposition v B)
    {x} {i : HighestWeight ℓ} {w u : Word ℓ} {t z}
    (e : i.join w.weightLabel = u.weightLabel)
    (r : S.Retract x (obj z))
    (c : S.ShiftedIso (obj u) (B x (obj w)) (writheShift t)) :
    S.Isomorphic x (v.power i) := by
  have l : S.Isomorphic (B (obj z) (obj w)) (obj (z.append w)) := by
    refine (d.congr (v.word_eq_power z).symm (v.word_eq_power w).symm).trans ((d.join _ _).trans ?_)
    rw [← Word.weightLabel_append]
    exact v.word_eq_power _
  have a := (B.retract r (.refl _ _)).trans l.some.retract
  refine d.cancel r i w.weightLabel (.inl
    ((d.congr (.refl ..) (v.word_eq_power _)).trans ((unshift v c a).trans ?_)))
  rw [e]
  exact (v.word_eq_power _).symm

open ExoticSphere.Annulus.ParallelCores

private lemma empty_of_parallel_pair (s : VacuumSummand.Split g)
    {n w} (e : n = w+w) (y) (h : y ∈ slopeValues g n (longitudes 2)) :
    ∃ x ∈ slopeValues g n [], Nonempty ((annularCategory F.action).Retract x y) := by
  have t : (slopeValues g n []).Nonempty := by
    rw [slopeValues_nil, e, chargeClass, map_add, g.val_ne]
    refine ⟨g.live_bare (i := AnnularUnit.background) rfl _, ?_⟩
    simpa only [zero_add] using Ribbon.AdmitsFraming.even Ribbon.accept_empty (chargeClass w)
  obtain ⟨z, f⟩ := t
  let r : EmbeddedSolidTorus AnnularDomain.inside :=
    ⟨Ribbon.empty _, cylinderEquiv, empty_disjoint ..⟩
  have a : r.act VacuumSummand.pairFrame = VacuumSummand.pairFrame.place cylinderEquiv := by
    apply Ribbon.graph_inj
    rw [EmbeddedSolidTorus.act, Ribbon.graph_union]
    change ((Ribbon.empty _).penGraph ∪ _) = _
    rw [Ribbon.graph_empty, empty_union]
  obtain ⟨q, b, ⟨d⟩⟩ :=
    s (i := AnnularUnit) (u := chargeClass n) r free z ((slopeValues_nil g n) ▸ f)
  have m (i) : Parallel ExoticSphere.VertexCharge.orientedOpenDisk 1 (VacuumSummand.component i) :=
    .axial _ _ Complex.I_ne_zero
  have j :=
    parallel_slopeValues g n (show Parallel ExoticSphere.VertexCharge.orientedOpenDisk 2
        VacuumSummand.pairFrame
    from (m 0).union (m 1) VacuumSummand.component_support_disjoint)
  rw [a, ← j] at b
  obtain ⟨u, ⟨c⟩⟩ := slopeValues_unique b h
  have k := (F.action.shift AnnularUnit).iso (writheShift u) z
  exact ⟨_, slopeValues_shift f k, ⟨d.shift k c⟩⟩

variable (g) (fits : F.Comparison P) (k : AnnularModelAt R b models .bare)
variable (sp : VacuumSummand.Split g)

private theorem word_mem_slopeValues (y : Word .bare) {j : HighestWeight .bare}
    (e : y.weightLabel = j) :
    k.wordInHull H y ∈ slopeValues g j.charge (longitudes j.symmetricDegree) := by
  rw [← e, Word.weightLabel_charge, Word.weightLabel_n]
  exact ⟨0, coil_gradedSlopeValues g k.straight y⟩

private def ParallelRealization (i : HighestWeight .bare) :=
  (k.simpleSystem H).power i ∈ slopeValues g i.charge (longitudes i.symmetricDegree)

include P fits sp

private lemma realizesParallel_det (r : ℤ) (e : r = 1 ∨ r = -1) :
    ParallelRealization g k (.bare 0 r) := by
  let i := HighestWeight.bare 0 r
  let j := HighestWeight.bare 1 ((-r-1)/2)
  let z := HighestWeight.bare 2 (r-1)
  have eq : z.charge = i.charge := by
    simp [z, i, HighestWeight.charge]
    omega
  obtain ⟨y, fy⟩ := z.exists_word (by
    change |(↑(2:ℕ):ℤ) + 2*(r-1)| ≤ ↑(2:ℕ)
    rw [abs_le]; omega)
  obtain ⟨w, fw⟩ := j.exists_word (by
    change |(↑(1:ℕ):ℤ) + 2*((-r-1)/2)| ≤ ↑(1:ℕ)
    rw [abs_le]; omega)
  obtain ⟨u, fu⟩ := (i.join j).exists_word (by
    rw [HighestWeight.charge_join, HighestWeight.n_join]
    change |((↑(0:ℕ):ℤ) + 2*r) + (↑(1:ℕ) + 2*((-r-1)/2))| ≤ ↑(1:ℕ)
    rw [abs_le]; omega)
  have h := word_mem_slopeValues g k _ fy
  rw [eq] at h
  have dbl : i.charge = r+r := by
    change ↑(0 : ℕ) + 2*r = _
    omega
  obtain ⟨x, hx, ⟨ret⟩⟩ := empty_of_parallel_pair sp dbl _ h
  have hu := word_mem_slopeValues g k _ fu
  have t := bind_slopeValues P b (.inl rfl) (word_mem_slopeValues g k _ fw) hx
  rw [add_comm, ← HighestWeight.charge_join, List.append_nil] at t
  obtain ⟨a, ⟨c⟩⟩ := slopeValues_unique hu t
  exact slopeValues_like hx
    (product_retract (k.simpleSystem H) (wordProduct P fits k) (by rw [fw, fu]) ret c)

private lemma shift_charge {n : ℕ} {r : ℤ} (h : ParallelRealization g k (.bare n r)) (a : ℤ)
    (e : a = 1 ∨ a = -1) :
    ParallelRealization g k (.bare n (r+a)) := by
  let i := HighestWeight.bare 0 a
  let j := HighestWeight.bare n r
  have d : HighestWeight.bare n (r+a) = i.join j := by
    change _ = HighestWeight.bare (0+n) (a+r)
    rw [zero_add, add_comm]
  rw [d, ParallelRealization, HighestWeight.n_join, HighestWeight.charge_join, add_comm i.charge]
  change _ ∈ slopeValues g _ (longitudes (0+j.symmetricDegree))
  rw [zero_add]
  have t := bind_slopeValues P b (.inl rfl) h (realizesParallel_det P g fits k sp _ e)
  rw [List.append_nil] at t
  exact slopeValues_like t ((wordProduct P fits k).join _ _)

theorem realizes_parallel (i : HighestWeight .bare) :
    (k.simpleSystem H).power i ∈ slopeValues g i.charge (longitudes i.symmetricDegree) := by
  obtain ⟨n, r⟩ := i
  change ParallelRealization g k (.bare n r)
  induction r using Int.induction_on with
  | zero =>
    obtain ⟨x, e⟩ := (HighestWeight.bare n 0).exists_word (by
      change |(n:ℤ) + 2*0| ≤ n; simp)
    rw [← e]
    exact slopeValues_like (word_mem_slopeValues g k x rfl)
      ((k.simpleSystem H).word_eq_power x).symm
  | succ _ ih => exact shift_charge P g fits k sp ih _ (.inl rfl)
  | pred _ ih => exact shift_charge P g fits k sp ih _ (.inr rfl)

theorem parallelEvaluation : ParallelEvaluation F g k := by
  intro i a h
  rw [← parallel_slopeValues g _ h]
  exact realizes_parallel P g fits k sp i

end ParallelReduction

end

end OAI.Geometry.Skein.SolidTorus

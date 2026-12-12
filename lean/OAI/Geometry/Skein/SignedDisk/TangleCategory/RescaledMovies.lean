import OAI.Geometry.Skein.SignedDisk.TangleCategory.FramingComparison
import OAI.Geometry.Skein.SignedDisk.Writhe.RegularDiagrams

/-!
Rescaling a movie into the box identifies the Euler degree and the framing correction of the two
presentations.
-/

namespace OAI.Geometry.Skein.SignedDisk.TangleCategory

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 60000

open Function Set Filter
open scoped Classical _root_.Topology ContDiff _root_.Manifold
open Projection
open Lee.Diagram (OrientedBoundary)
open Manifold.Gluing Manifold.Cutting

open MovieMap SignedDisk _root_.OAI.Geometry.Skein.SignedDisk.TangleCategory Skein

open OAI.Topology.AlexanderSpanier (χ)

private lemma trimInterior {X : Type} [TopologicalSpace X] {S U : Set X}
    (c : IsClosed S) (u : U ⊆ S)
    (F : unitInterval × X → X) (cf : Continuous F)
    (atZero : ∀ x ∈ S, F (0, x) = x)
    (push : ∀ r : unitInterval, 0 < r → ∀ x ∈ S, F (r, x) ∈ U) :
    χ U = χ S ∧ closure U = S := by
  have inside {r x} (h : x ∈ S) : F (r, x) ∈ S := by
    rcases eq_or_lt_of_le (show (0:unitInterval) ≤ r from r.2.1) with g|g
    · subst r; rwa [atZero _ h]
    · exact u (push _ g _ h)
  have stays {r x} (h : x ∈ U) : F (r, x) ∈ U := by
    rcases eq_or_lt_of_le (show (0:unitInterval) ≤ r from r.2.1) with g|g
    · subst r; rwa [atZero _ (u h)]
    · exact push _ g _ (u h)
  constructor
  · exact Topology.AlexanderSpanier.Euler.invariant_of_homotopyEquiv {
      toFun := ⟨inclusion u, continuous_inclusion u⟩
      invFun := ⟨fun x => ⟨_, push 1 (show (0 : ℝ) < 1 by norm_num) _ x.2⟩,
        (cf.comp (continuous_const.prodMk continuous_subtype_val)).subtype_mk _⟩
      left_inv := .symm ⟨⟨⟨fun z => ⟨F (z.1, z.2), stays z.2.2⟩,
        (cf.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _⟩,
        fun x => Subtype.ext (atZero _ (u x.2)), fun _ => rfl⟩⟩
      right_inv := .symm ⟨⟨⟨fun z => ⟨F (z.1, z.2), inside z.2.2⟩,
        (cf.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _⟩,
        fun x => Subtype.ext (atZero _ x.2), fun _ => rfl⟩⟩ }
  · refine Subset.antisymm (closure_minimal u c) fun x hx => ?_
    have q : Continuous fun r => F (r, x) := cf.comp (continuous_id.prodMk continuous_const)
    rw [← atZero x hx]
    exact (MapsTo.closure (s := Ioi 0) (fun r h => push _ h _ hx) q)
      (by rw [closure_Ioi' (a := (0 : unitInterval)) ⟨1, show (0 : unitInterval) < 1 from zero_lt_one⟩]; exact le_refl (0 : unitInterval))

private lemma deform_collars_inward {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : ConormalField (ℝ × E)} (h : ProductEnds (fun (_ : ℝ) => s)) :
    ∃ f : unitInterval × ℝ → ℝ, Continuous f ∧
      (∀ x ∈ Icc (-1) 1, f (0, x) = x) ∧
      (∀ r : unitInterval, 0 < r → ∀ x, f (r, x) ∈ Band) ∧
      ∀ r x y, s (f (r, x), y) = s (x, y) := by
  obtain ⟨d, l, hd, hu⟩ := h
  obtain ⟨ε, a, b⟩ := exists_between (show (0 : ℝ) < min (1-d) 1 by simp; linarith)
  obtain ⟨b₁, b₂⟩ := lt_min_iff.mp b
  let v (r : unitInterval) := 1 - ε * r.val
  have lo (r) : max d 0 < v r := by
    have : ε * r.val ≤ ε := mul_le_of_le_one_right a.le r.2.2
    unfold v; rw [max_lt_iff]
    constructor <;> linarith
  refine ⟨fun z => max (-(v z.1)) (min (v z.1) z.2), by unfold v; fun_prop, ?_, ?_, ?_⟩
  · rintro x ⟨c, e⟩
    simpa [v, e] using max_eq_right c
  · intro r pos x
    have up : v r < 1 := sub_lt_self _ (mul_pos a (show 0 < r.val from pos))
    have low := (max_lt_iff.mp (lo r)).2
    exact ⟨lt_max_of_lt_left (neg_lt_neg up),
      max_lt (by linarith) (lt_of_le_of_lt (min_le_left ..) up)⟩
  · intro r x y
    dsimp only
    obtain ⟨g, i⟩ := max_lt_iff.mp (lo r)
    rcases le_total (v r) x with k|k
    · rw [min_eq_left k, max_eq_right (by linarith)]
      exact (hu 0 _ g y).trans (hu 0 _ (g.trans_le k) y).symm
    rw [min_eq_right k]
    rcases le_total (-v r) x with p|p
    · rw [max_eq_right p]
    rw [max_eq_left p]
    exact (hd 0 _ (neg_lt_neg g) y).trans (hd 0 _ (p.trans_lt (neg_lt_neg g)) y).symm

variable {K : BallOperations} {p q : OrderedConfig} {a b : DiskTangle p q}

abbrev movieSupport (d : Skein.TangleCategory.UnlabelledFilm K a b) :=
  movieChart.map '' TangleCategory.support d.val.val.w

lemma movieSupport_eq (d : Skein.TangleCategory.UnlabelledFilm K a b) :
    movieSupport d = MovieMap.support (movieEquiv d).field ∩ {z | z.1 ∈ Band ∧ z.2.1 ∈ Band} := by
  have h :
      TangleCategory.support d.val.val.w = movieChart.map ⁻¹' MovieMap.support
        (movieEquiv d).field := by
    change TangleCategory.support (CylinderMovie.clearFrame d) = _
    rw [← movieEquiv_crop]
    exact Set.ext fun z => movieChart.crop_mark _ z
  unfold movieSupport
  rw [h, image_preimage_eq_inter_range]
  ext ⟨t, x, v⟩
  simp only [mem_inter_iff, film_mem, mem_gap, mem_ofPred_eq]
  exact and_congr_right fun e => and_congr_right fun _ =>
    and_iff_left ((movieEquiv d).inDisk e)

lemma euler_support_eq (d : Skein.TangleCategory.UnlabelledFilm K a b) :
    χ (movieSupport d) = χ (area (movieEquiv d).wall full) ∧
    closure (movieSupport d) = area (movieEquiv d).wall full := by
  rw [movieSupport_eq]
  obtain ⟨f, cf, zf, pf, ef⟩ := deform_collars_inward (movieEquiv d).movieFamily.productEnds
  obtain ⟨g, cg, zg, pg, eg⟩ := deform_collars_inward (movieEquiv d).movieFamily.side
  refine trimInterior ?_ ?_ (fun z =>
    (f (z.1,z.2.1), g (z.1,z.2.2.1), z.2.2.2)) (by fun_prop) ?_ ?_
  · exact ((isClosed_Icc.preimage continuous_fst).inter
      (RegularField.closed (movieEquiv d).movieFamily.regularFamily)).inter
        (isClosed_Icc.preimage (continuous_fst.comp continuous_snd))
  · exact fun _ h => ⟨⟨Ioo_subset_Icc_self h.2.1, h.1⟩, Ioo_subset_Icc_self h.2.2⟩
  · intro z h
    exact Prod.ext (zf _ h.1.1) (Prod.ext (zg _ h.2) rfl)
  · rintro r hr ⟨t, x, v⟩ h
    have i : (movieEquiv d).field (t, g (r, x), v) = (movieEquiv d).field (t, x, v) :=
      congrArg (· ∘L swapTimeSpace) (eg r x (t, v))
    refine ⟨?_, pf _ hr _, pg _ hr _⟩
    change (movieEquiv d).field (f (r, t), g (r, x), v) ≠ 0
    rw [ef, i]; exact h.1.2

open OAI.Geometry.Skein.Lee.Diagram (Word)

lemma boundary_shift_eq {A B : OrientedBoundary} (w : Word A B) :
    boundaryCard A B = ((A.n : ℤ) + B.n)/2 := by
  have size (D : OrientedBoundary) :
      Fintype.card D.basedBoundary.incoming + Fintype.card D.basedBoundary.outgoing = D.n := by
    let e : D.basedBoundary.incoming ⊕ D.basedBoundary.outgoing ≃ Fin D.n := Equiv.sumCompl _
    simpa only [Fintype.card_sum, Fintype.card_fin] using Fintype.card_congr e
  let loom := w.basedComplex.complex.gradedSum.resolution w.basedComplex.baseState.val.1
  have e := Fintype.card_congr loom.strands
  change Fintype.card ((A.basedBoundary.incoming ⊕ B.basedBoundary.outgoing) ⊕ loom.Interior) =
    Fintype.card ((B.basedBoundary.incoming ⊕ A.basedBoundary.outgoing) ⊕ loom.Interior) at e
  change (Fintype.card (A.basedBoundary.incoming ⊕ B.basedBoundary.outgoing) : ℤ) = _
  simp only [Fintype.card_sum] at e ⊢
  have aux (a b c d e f g : ℕ) (h : a+d+e = c+b+e)
      (i : a+b = f) (j : c+d = g) :
      ((a+d:ℕ) : ℤ) = ((f:ℤ)+g)/2 := by omega
  exact aux _ _ _ _ _ _ _ e (size A) (size B)

lemma feet_num (p q : OrderedConfig) :
    (TangleCategory.support (p.config.ends q.config).w).ncard = p.signedBoundary.n +
      q.signedBoundary.n := by
  have size (p : OrderedConfig) : p.config.sites.card = p.signedBoundary.n := by
    have i : Injective p.ord.atIndex :=
      fun _ _ h => p.ord.inc.injective (congrArg yc h)
    rw [← Set.ncard_coe_finset, Set.ext p.ord.hits,
      Set.ncard_range_of_injective i, Nat.card_eq_fintype_card, Fintype.card_fin]
    rfl
  rw [FramedFamily.spot_support, ncard_coe_finset]
  exact (Finset.card_disjSum ..).trans (congrArg₂ (· + ·) (size p) (size q))

lemma degree_eq (d : Skein.TangleCategory.UnlabelledFilm K a b) :
    TangleCategory.degree d.val = (0, (movieEquiv d).degree) := by
  have e : χ d.val.val.exteriorSurface = χ (area (movieEquiv d).wall full) := by
    have i : d.val.val.exteriorSurface = TangleCategory.support d.val.val.w := by simp [TangleCategory.Filling.exteriorSurface, TangleCategory.Filling.exterior,d.prop]
    rw [i]
    exact (Topology.AlexanderSpanier.Euler.invariant_of_homotopyEquiv (movieChart.emb.isEmbedding.homeomorphImage
          _).toHomotopyEquiv).trans
      (euler_support_eq d).1
  rw [TangleCategory.degree, TangleCategory.Filling.degree, d.prop, e, List.map_nil, List.sum_nil, zero_add]
  change (0, -_) + (0, ((TangleCategory.support (p.config.ends q.config).w).ncard : ℤ)/2) =
    ((0, boundaryCard p.signedBoundary q.signedBoundary - χ (area (movieEquiv d).wall full)) : ℤ × ℤ)
  rw [feet_num, @boundary_shift_eq p.signedBoundary q.signedBoundary
      (tangleEquiv a).sharpPresentation.word, Nat.cast_add]
  exact Prod.ext (add_zero _) (by dsimp; rw [sub_eq_neg_add])

end

end OAI.Geometry.Skein.SignedDisk.TangleCategory

namespace OAI.Geometry.Skein.SignedDisk.TangleCategory

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 60000

open Function Set Filter
open scoped Classical _root_.Topology ContDiff _root_.Manifold
open Projection
open Lee.Diagram (OrientedBoundary)
open Manifold.Gluing Manifold.Cutting

open MovieMap SignedDisk _root_.OAI.Geometry.Skein.SignedDisk.TangleCategory Skein

private lemma box_continuous {W : FramedSurface} {s : Box}
    (h : RegularBox W s) : ContinuousOn W.conormal (area W s) := by
  rintro ⟨t, x, v⟩ ⟨⟨i, m⟩, j⟩
  obtain ⟨f, a, _, b⟩ := (h t i x j).implicitSurface v m
  have d : ContDiffAt ℝ ∞ (fun y => f (0, y)) (t, x, v) :=
    a.self_of_nhds.comp _ (contDiffAt_const.prodMk contDiffAt_id)
  refine (d.continuousAt_fderiv (by simp)).continuousWithinAt.congr_of_eventuallyEq ?_ ?_
  · filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds
        ((continuousAt_const.prodMk continuousAt_id).eventually b)]
      with y i e
    exact (e i.1.2).symm
  · exact (b.self_of_nhds m).symm

private def halfTime : Subinterval :=
  ⟨⟨1/2, 1/2, by norm_num⟩,
    by norm_num [Scale.lo,Scale.atX], by norm_num [Scale.hi,Scale.atX]⟩

private lemma read_half (t : ℝ) : halfTime.read t = 2*t-1 := by
  unfold Scale.read Scale.atX
  norm_num [Scale.inv, halfTime]
  ring

private def unhalf : SpaceTime ≃ₜ SpaceTime where
  toFun := halfTime.arg
  invFun z := ((z.1+1)/2, z.2)
  left_inv _ := Prod.ext (by dsimp [Scale.arg]; rw [read_half]; ring) rfl
  right_inv _ := Prod.ext (by dsimp [Scale.arg]; rw [read_half]; ring) rfl
  continuous_toFun := by unfold Scale.arg; simp only [read_half]; fun_prop
  continuous_invFun := by fun_prop

private lemma unhalf_boxInterior (z : filmAmbient.X) : unhalf (filmCoords z) = movieChart.map z :=
  Prod.ext (read_half _) rfl

private lemma dunhalf_boxInterior (v : filmAmbient.atlas.E) :
    halfTime.inverseDerivative (modelCoords v) = movieChart.tangentEquiv v := by
  have e : halfTime.inv.radius = 2 := by norm_num [Scale.inv,halfTime]
  rcases v with ⟨⟨y, x⟩, t⟩
  change ℝ at t
  exact Prod.ext (show halfTime.inv.radius * t = 2*t by rw [e]) rfl

variable {K : BallOperations} {p q : OrderedConfig} {a b : DiskTangle p q} {x y : TangleWord p q}

def rescaledMovie (d : Skein.TangleCategory.UnlabelledFilm K a b) := (movieEquiv d).toMovie.time halfTime

lemma rescaledMovie_trim (d : Skein.TangleCategory.UnlabelledFilm K a b) :
    CollaredAt (rescaledMovie d) standardBox := by
  have e : standardBox = Box.mk halfTime.lo halfTime.hi (-1) 1 := by
    norm_num [standardBox, halfTime, Scale.lo, Scale.hi, Scale.atX]
  rw [e]
  exact (movieEquiv d).time_collaredAt halfTime

lemma rescaledMovie_support (d : Skein.TangleCategory.UnlabelledFilm K a b) :
    area (rescaledMovie d).wall standardBox = closure (filmCoords '' TangleCategory.support
        d.val.val.w) := by
  calc
    _ = unhalf ⁻¹' area (movieEquiv d).wall full := by
      ext ⟨t, x, v⟩
      refine and_congr (and_congr ?_ (halfTime.support_send)) Iff.rfl
      change (0 ≤ t ∧ t ≤ 1) ↔ (-1 ≤ halfTime.read t ∧ halfTime.read t ≤ 1)
      rw [read_half]
      constructor <;> rintro ⟨i, j⟩ <;> constructor <;> linarith
    _ = _ := by
      rw [← (euler_support_eq d).2, unhalf.preimage_closure]
      unfold movieSupport
      rw [← show unhalf ∘ filmCoords = movieChart.map from funext unhalf_boxInterior,
        image_comp, preimage_image_eq _ unhalf.injective]

lemma rescaledMovie_frame (d : Skein.TangleCategory.UnlabelledFilm K a b) (z : filmAmbient.X) (v) :
    (rescaledMovie d).field (filmCoords z) (modelCoords v) = yz (d.val.val.w z v) := by
  change (movieEquiv d).field (unhalf (filmCoords z)) (halfTime.inverseDerivative (modelCoords v)) =
    _
  rw [unhalf_boxInterior, dunhalf_boxInterior]
  rcases z with ⟨⟨y, x⟩, t⟩
  rcases v with ⟨⟨q, w⟩, s⟩
  exact movieEquiv_frame d y x t q w s

variable {d : Skein.TangleCategory.UnlabelledFilm K a b} {f : Film standardBox x y}

lemma rescaledMovie_exact (h : Represents d f) :
    area (rescaledMovie d).wall standardBox = f.support ∧
    EqOn (rescaledMovie d).field f.w.conormal f.support := by
  have e := (rescaledMovie_support d).trans h.1.symm
  refine ⟨e, EqOn.of_subset_closure (s := filmCoords '' TangleCategory.support d.val.val.w) ?_
    (e ▸ box_continuous ((rescaledMovie d).regular _))
    (box_continuous (regularBox f.picture)) ?_ h.1.subset⟩
  · rintro _ ⟨z, m, rfl⟩
    refine ContinuousLinearMap.ext fun v => ?_
    obtain ⟨v, rfl⟩ := cylinderChart.tangentEquiv.surjective v
    exact (rescaledMovie_frame d z v).trans (h.2 z m v).symm
  · rw [h.1]
    exact subset_closure

lemma rescaledMovie_reads (h : Represents d f) :
    RepresentsMap resolutionCubes (movieEquiv d).toMovie (movieClass resolutionCubes f) := by
  obtain ⟨e, j⟩ := rescaledMovie_exact h
  have l :
      RepresentsLocalMap resolutionCubes (rescaledMovie d).wall standardBox
        (movieClass resolutionCubes f) := by
    refine (movieClass_ok resolutionCubes f).unframed ((rescaledMovie d).regular _) ⟨e.subset, ?_⟩ e
    intro z m
    exact ⟨LinearMap.id, by simp, DFunLike.congr_fun (j (e.subset m)).symm⟩
  have g : RepresentsMap resolutionCubes (rescaledMovie d) (movieClass resolutionCubes f) := by
    refine l.expand ((rescaledMovie_trim d).regularWithEnds ?_ ?_)
      (Inside.mk' (by norm_num [standardBox, full]) le_rfl le_rfl le_rfl)
    · have z := l.picture.regularFamily.bottom
      unfold FramedSurface.genericOn at z
      rw [((rescaledMovie_trim d).bot _ le_rfl).leaf] at z
      exact (tangleEquiv a).toTangle.sharp_of_range z
    · have z := l.picture.regularFamily.top
      unfold FramedSurface.genericOn at z
      rw [((rescaledMovie_trim d).top _ le_rfl).leaf] at z
      exact (tangleEquiv b).toTangle.sharp_of_range z
  exact g.deform (Deform.time ..)

lemma rescaledMovie_source (h : Represents d f) :
    (tangleEquiv a).diagramLink.support = (edge f 0).support ∧
      EqOn (tangleEquiv a).diagramLink.conormal (edge f 0).conormal (edge f 0).support := by
  obtain ⟨e, j⟩ := rescaledMovie_exact h
  have m := (rescaledMovie_trim d).bot _ le_rfl
  constructor
  · ext z
    change _ ↔ (standardBox.a, z) ∈ f.support
    rw [← e]
    exact and_congr ((and_iff_right (show standardBox.a ∈ Icc standardBox.a standardBox.b by
      norm_num [standardBox])).trans m.mem).symm Iff.rfl
  · intro z i
    apply ContinuousLinearMap.ext
    intro v
    exact (m.apply z (0, v)).symm.trans
      (DFunLike.congr_fun (j (show (standardBox.a, z) ∈ f.support from i)) _)

end

end OAI.Geometry.Skein.SignedDisk.TangleCategory

namespace OAI.Geometry.Skein.SignedDisk.TangleCategory

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 360000

open Function Set Filter
open scoped Classical _root_.Topology ContDiff _root_.Manifold
open Projection
open Lee.Diagram (OrientedBoundary)
open Manifold.Gluing Manifold.Cutting

open MovieMap SignedDisk _root_.OAI.Geometry.Skein.SignedDisk.TangleCategory Skein

variable [FramingLaws]

section

open Framing

omit [FramingLaws] in
private lemma transfer_framingIndex {L M : FramedCurve} (e : L.support = M.support)
    (g : EqOn L.conormal M.conormal L.support)
    (u : Framing.Tracks L) :
    ∃ v : Framing.Tracks M, spin v = spin u := by
  rcases L with ⟨S, r⟩
  rcases M with ⟨S', s⟩
  change S = S' at e; subst S'
  change EqOn r s S at g
  have mem (t : Framing.Track ⟨S, r⟩) (a : ℝ) (i : a ∈ Icc (0 : ℝ) 1) : t.path a ∈ S := by
    obtain ⟨x, _, h⟩ := t.comp
    exact connectedComponentIn_subset _ _ (h.subset (mem_image_of_mem _ i))
  let tr (t : Framing.Track ⟨S, r⟩) : Framing.Track ⟨S, s⟩ :=
    ⟨t.path, t.cont, t.inj, t.comp,
      fun a i => by dsimp; rw [← g (mem t a (Ioo_subset_Icc_self i))]; exact t.pos a i,
      t.angle, t.liftCont,
      fun a i => by dsimp; rw [← g (mem t a i)]; exact t.lift a i,
      t.windingNumber, t.diff⟩
  refine ⟨⟨u.n, fun i => tr (u.track i), u.range, u.disjoint_paths⟩, congrArg₂ (· + ·) ?_ rfl⟩
  unfold writhe
  apply finsum_congr
  intro i
  let f (x y : Space) : ℤ := if 0 < x.1*y.2.1 - y.1*x.2.1 then 1 else -1
  exact congrArg₂ f (congrArg tangent (g i.prop.1).symm)
    (congrArg tangent (g i.prop.2.1).symm)

lemma framingIndex_eq_omega {p q : Boundary} (u : BasedTangle p q) (h : u.Sharp)
    {L : FramedCurve} (e : u.diagramLink.support = L.support)
      (g : EqOn u.diagramLink.conormal L.conormal L.support) :
    u.framingIndex = Framing.omega L := by
  obtain ⟨n, c⟩ := u.hasBlackboardEnds.framingIndex_diagram (Writhe.regularProjection_neat h)
  obtain ⟨t, -⟩ := transfer_framingIndex e (e.symm ▸ g) n.some
  rw [Framing.omega, dite_eq_left (show Nonempty _ from ⟨t⟩)]
  obtain ⟨s, k⟩ := transfer_framingIndex e.symm g.symm (Classical.choice (show Nonempty _ from ⟨t⟩))
  rw [← k, c s]

end

open OAI.Algebra.BigradedComplex ResolutionCube

variable {K : BallOperations} {T : TangleCategory.TangleOperations} {p q : OrderedConfig}
  {V : TangleAction K T webSector}

def reducedObject (a : DiskTangle p q) : webSectors.zero.toSector.field p q :=
  reducedTangle (tangleEquiv a)

def FramingComparison.diagramMaps (G : FramingComparison V) (a : DiskTangle p q) :
    (webSectors.zero.field p q).cohomology (reducedObject a) (V.obj a) := G.shiftMap a

abbrev formalSector (p q : OrderedConfig) :=
  webSectors.formal.port p.signedBoundary q.signedBoundary

abbrev reduceSector (p q : OrderedConfig) :=
  webSectors.reduce (boundaryList p.signedBoundary) (boundaryList q.signedBoundary)

def formalObject (a : DiskTangle p q) : formalSector p q := (tangleEquiv a).formalComplex

def formalDiagramIso {a : DiskTangle p q} {x : TangleWord p q}
    (n : ReadsWord (tangleEquiv a).toTangle x) :
    (formalSector p q).Iso (resolutionCubes.cube x) (formalObject a) := n.diagramIso

def formalMovieMap {a b : DiskTangle p q} (d : Skein.TangleCategory.UnlabelledFilm K a b) :
    (formalSector p q).cohomology (formalObject a) (formalObject b) := (movieEquiv d).formalMap

omit [FramingLaws] in
lemma formalObject_moviePresentation {a b : DiskTangle p q} {x y : TangleWord p q}
    (d : Skein.TangleCategory.UnlabelledFilm K a b)
    (l : ReadsWord (tangleEquiv a).toTangle x) (r : ReadsWord (tangleEquiv b).toTangle y)
    (f : Film standardBox x y)
    (t : RepresentsMap resolutionCubes (movieEquiv d).toMovie (movieClass resolutionCubes f)) :
    CategoryTheory.BigradedDG.Morita.CohomologyIso.Square (formalDiagramIso l) (formalDiagramIso r)
      (movieMaps.eval f) (formalMovieMap d) :=
  ((l.square r _ _).mp t)

def diagramIso {a : DiskTangle p q} {x : TangleWord p q}
    (n : ReadsWord (tangleEquiv a).toTangle x) :
    (webSectors.zero.field p q).Iso (resolutionCubes.reducedWord x) (reducedObject a) :=
      (formalDiagramIso n).mapFunctor (reduceSector p q)

def reducedMovieMap {a b : DiskTangle p q} (d : Skein.TangleCategory.UnlabelledFilm K a b) :
    (webSectors.zero.field p q).cohomology (reducedObject a) (reducedObject b) :=
  reduceMap (movieEquiv d).formalMap

omit [FramingLaws] in
lemma FramingComparison.diagramMaps_movieMap (G : FramingComparison V)
    {a b : DiskTangle p q} (d : Skein.TangleCategory.UnlabelledFilm K a b) :
    V.eval d ⋄ G.diagramMaps a = G.diagramMaps b ⋄ reducedMovieMap d :=
  G.moviePresentation d

def FramingComparison.cubeMaps (G : FramingComparison V) (a : DiskTangle p q) (x : TangleWord p q) :
    (webSectors.zero.field p q).cohomology (resolutionCubes.reducedWord x) (V.obj a) :=
  if n : ReadsWord (tangleEquiv a).toTangle x then G.diagramMaps a ⋄ (diagramIso n).val else 0

omit [FramingLaws] in
lemma FramingComparison.cubeMaps_good (G : FramingComparison V) {a : DiskTangle p q}
    {x : TangleWord p q}
    (n : ReadsWord (tangleEquiv a).toTangle x) :
    CategoryTheory.BigradedDG.Morita.Homogeneous (0, -(tangleEquiv a).framingIndex)
      (G.cubeMaps a x) ∧ CategoryTheory.BigradedDG.Morita.IsInvertible (G.cubeMaps a x) := by
  rw [FramingComparison.cubeMaps, dite_eq_left n]
  let g : (webSectors.zero.field p q).ShiftedIso (reducedObject a) (V.obj a) _ := G.shift a
  let j := (diagramIso n).change.trans g
  exact ⟨by rw [← add_zero (M := Degree) (0, -(tangleEquiv a).framingIndex)]; exact j.gr, _, j.cancel⟩

omit [FramingLaws] in
private lemma compose_squared {I : Type} {A : CategoryTheory.BigradedDG.Morita.IndexedCategory I}
    {x y l m a b : I} {p : A.cohomHom x l} {q : A.cohomHom y m}
    {r : A.cohomHom l a} {s : A.cohomHom m b} {f : A.cohomHom x y} {g : A.cohomHom l m}
      {h : A.cohomHom a b}
    (i : q ⋄ f = g ⋄ p) (j : h ⋄ r = s ⋄ g) :
    h ⋄ (r ⋄ p) = (s ⋄ q) ⋄ f := by
  rw [← CategoryTheory.BigradedDG.Morita.cohomComp_assoc, j,
      CategoryTheory.BigradedDG.Morita.cohomComp_assoc,
      CategoryTheory.BigradedDG.Morita.cohomComp_assoc, i]

omit [FramingLaws] in
lemma lowerMovieMap {a b : DiskTangle p q} (d : Skein.TangleCategory.UnlabelledFilm K a b) :
    reducedMovieMap d = CategoryTheory.BigradedDG.Morita.BundledCategory.StrictFunctor.mapCohomology
      (reduceSector p q) (formalMovieMap d) := rfl

omit [FramingLaws] in
lemma linkMovieMap
    {a b : DiskTangle p q} {x y : TangleWord p q}
    (d : Skein.TangleCategory.UnlabelledFilm K a b)
    (l : ReadsWord (tangleEquiv a).toTangle x) (r : ReadsWord (tangleEquiv b).toTangle y)
    (f : Film standardBox x y)
    (t : RepresentsMap resolutionCubes (movieEquiv d).toMovie (movieClass resolutionCubes f)) :
    (diagramIso r).val ⋄ movieMaps.reducedWord f = reducedMovieMap d ⋄ (diagramIso l).val := by
  rw [lowerMovieMap]
  have k := (formalObject_moviePresentation d l r f t).mapFunctor (reduceSector p q)
  exact k

omit [FramingLaws] in
set_option maxHeartbeats 140000 in
lemma FramingComparison.cubeMaps_moviePresentation (G : FramingComparison V)
    {a b : DiskTangle p q} {x y : TangleWord p q}
    (d : Skein.TangleCategory.UnlabelledFilm K a b)
    (l : ReadsWord (tangleEquiv a).toTangle x) (r : ReadsWord (tangleEquiv b).toTangle y)
    (f : Film standardBox x y)
    (t : RepresentsMap resolutionCubes (movieEquiv d).toMovie (movieClass resolutionCubes f)) :
    V.eval d ⋄ G.cubeMaps a x = G.cubeMaps b y ⋄ movieMaps.reducedWord f := by
  rw [FramingComparison.cubeMaps, FramingComparison.cubeMaps, dite_eq_left l, dite_eq_left r]
  have z := compose_squared (linkMovieMap d l r f t) (G.diagramMaps_movieMap d)
  exact z

def FramingComparison.categories (G : FramingComparison V) : DiagramComparison K T movieMaps where
  tangleAction := V
  windingNumber a := (tangleEquiv a).framingIndex
  comparison := G.cubeMaps
  natural {p q a b x y} d f h := by
    have t := rescaledMovie_reads h
    refine ⟨framingIndex_eq_omega _ t.bot.sharp (rescaledMovie_source h).1
        (rescaledMovie_source h).2,
      (movieEquiv d).framingIndex_eq.symm, (G.cubeMaps_good t.bot).1, (G.cubeMaps_good t.bot).2,
      (G.cubeMaps_good t.top).1, (G.cubeMaps_good t.top).2, ?_⟩
    exact G.cubeMaps_moviePresentation d t.bot t.top f t

end

end OAI.Geometry.Skein.SignedDisk.TangleCategory

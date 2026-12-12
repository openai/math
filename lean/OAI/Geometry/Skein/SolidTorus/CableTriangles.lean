import OAI.Geometry.Skein.SolidTorus.EmbeddedTori
import OAI.Geometry.Skein.SolidTorus.MeridianTwist
import OAI.Geometry.Skein.SolidTorus.ParallelValues
import OAI.Geometry.Skein.TorusSlopes.CrossingExchange

/-!
Generation by parallel cores and the two resolution triangles specify the two-strand cable
calculation.
-/

/-! ## Tube lemmas for cable -/

namespace OAI.Geometry.Skein.SolidTorus

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting Manifold.TorusGluing Manifold.Surface
open Set Function Filter _root_.Topology FramedFamily ExoticSphere.Decomposition FramedCurve
open ExoticSphere.AnnularWords EnhancedSewing Skein ExoticSphere.Holonomy
  ExoticSphere.Pages.PlanarCurves TangleCategory ExoticSphere.Annulus.MixedDiagrams
open OAI.Geometry.Skein.PhasedTangle hiding Fiber LocalPhases
open OAI.Algebra.BigradedComplex Manifold.Collars.CollaredPiece TorusSlopes

private local instance : T2Space annulusInterior.X := annulusInterior.hausdorff

variable {F : TangleOperad}

/-- A negative-tube normal form. -/
def NegativeCabling (b : SolidTorus.FramedLink) : Prop :=
  ∃ (f : Bool) (s : OrderedSlopes), b = coreWithLayers f s ∧
    ∀ p ∈ s.framedSlopes, p.slope = (2, -1)

def GenerationBy (g : MixedEvaluation F) (good : SolidTorus.FramedLink → Prop) : Prop :=
  ∀ {h : PhaseMode} {M : Manifold.Collars.CollaredPiece 2} {i : TangleOperad.Color h M} {u}
    (P : EmbeddedSolidTorus M.inside)
      (a : SolidTorus.FramedLink),
    NoTwoTorsion M.inside.X →
    ∀ x ∈ g.val i u (P.act a),
      GeneratedBy g i u (fun ink _ => ∃ b, good b ∧ ink = P.act b) x

structure ParallelAndCableGeneration (g : MixedEvaluation F) : Prop where
  parallel : GenerationBy g (fun b => ∃ n, Parallel ExoticSphere.VertexCharge.orientedOpenDisk n b)
  negativeCabling : GenerationBy g NegativeCabling

def ShiftedSum (S : CategoryTheory.BigradedDG.Morita.BundledCategory) (q : ℤ) (e m : S) : Prop :=
  ∃ z, Nonempty (S.ShiftedIso e z (0, q)) ∧ Nonempty (S.Biproduct ![e, z] m)

/-- Pair triangles with centered regular layer x. -/
structure TwoResolutionTriangles (S : CategoryTheory.BigradedDG.Morita.BundledCategory)
    (e zz yy x : S) :
    Prop where
  left :
    ∃ t m, Nonempty (S.ShiftedIso yy t (1, -2)) ∧ ShiftedSum S (-2) e m ∧
      S.FormsTriangle t x m
  right :
    ∃ t m, Nonempty (S.ShiftedIso zz t (-1, 2)) ∧ ShiftedSum S 2 e m ∧
      S.FormsTriangle m x t

abbrev AnnularValues (g : MixedEvaluation F) (a : SolidTorus.FramedLink) :
    Set (F.category AnnularUnit) :=
  g.normalizedValues AnnularUnit 0 (a.place cylinderEquiv) 0

def TwoStrandResolution (g : MixedEvaluation F) : Prop :=
  ∀ {a}, Parallel ExoticSphere.VertexCharge.orientedOpenDisk 2 a →
    ∀ zz ∈ AnnularValues g a, ∃ r : CategoryTheory.BigradedDG.Morita.BundledCategory.QuasiFunctor
      (F.category AnnularUnit) (F.category AnnularUnit),
      r.underlying.FullyFaithful ∧ (F.category AnnularUnit).Isomorphic
        (r.obj (F.objectOfBasedTangle EnhancedSewing.emptyTangle))
        (F.objectOfBasedTangle EnhancedSewing.emptyTangle) ∧
      ∀ p : FramedSlope, p.slope = (2, -1) →
      let t := AnnularValues g (layers (OrderedSlopes.one p))
      t.Nonempty ∧ ∀ x ∈ t, TwoResolutionTriangles (F.category AnnularUnit)
        (F.objectOfBasedTangle EnhancedSewing.emptyTangle) zz (r.obj zz) x

end

end OAI.Geometry.Skein.SolidTorus

/-! A small slope calculus for the solid torus. -/

namespace OAI.Geometry.Skein.SolidTorus

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting Manifold.TorusGluing Manifold.Surface
open Set Function Filter _root_.Topology FramedFamily ExoticSphere.Decomposition FramedCurve
open TorusSlopes

private local instance : T2Space ExoticSphere.VertexCharge.diskBundle.X := ExoticSphere.VertexCharge.diskBundle.hausdorff

open ExoticSphere.AnnularWords EnhancedSewing ExoticSphere.Annulus.MixedDiagrams
open OAI.Geometry.Skein.PhasedTangle hiding Fiber LocalPhases
open ExoticSphere.Charge.Collar
open OAI.Algebra.BigradedComplex

namespace ParallelReduction

abbrev SlopePair := ℤ × ℤ

open Classical in
def primitiveOrMeridian (p : SlopePair) : SlopePair := if Primitive p then p else secondSlope

theorem primitiveOrMeridian_primitive (p) : Primitive (primitiveOrMeridian p) := by
  unfold primitiveOrMeridian; split; assumption; exact primitive_secondSlope

theorem primitiveOrMeridian_eq {p} (h : Primitive p) : primitiveOrMeridian p = p := ite_eq_left h

variable {p q : SlopePair} {ps qs : List SlopePair}

theorem primitiveOrMeridian_valid (l : List SlopePair) :
    OrderedSlopes.Valid (l.map primitiveOrMeridian) := by
  intro p m; obtain ⟨_, _, rfl⟩ := List.mem_map.mp m; exact primitiveOrMeridian_primitive _

def chooseStack (ps : List SlopePair) : OrderedSlopes :=
  (primitiveOrMeridian_valid ps).orderedSlopes.choose

def HasSlopes (s : OrderedSlopes) (ps : List SlopePair) := s.slopes = ps.map primitiveOrMeridian

theorem choose_hasSlopes (ps) : HasSlopes (chooseStack ps) ps :=
  (primitiveOrMeridian_valid ps).orderedSlopes.choose_spec

theorem primitiveOrMeridian_id (h : OrderedSlopes.Valid ps) : ps.map primitiveOrMeridian = ps :=
  (List.map_congr_left (g := id) (fun p m => primitiveOrMeridian_eq (h p m))).trans (List.map_id ..)

theorem hasSlopes_of_eq {s : OrderedSlopes} (e : s.slopes = ps) : HasSlopes s ps :=
  by subst ps; exact (primitiveOrMeridian_id s.valid).symm

theorem hasSlopes_self (s) : HasSlopes s s.slopes := hasSlopes_of_eq rfl

variable {s t : OrderedSlopes}

theorem HasSlopes.eq (a : HasSlopes s ps) (b : HasSlopes t ps) : s.slopes = t.slopes :=
  a.trans b.symm

theorem HasSlopes.join (a : HasSlopes s ps) (b : HasSlopes t qs) {l} :
    HasSlopes (s.join t l) (ps ++ qs) := by
  rw [HasSlopes, OrderedSlopes.slopes_join, a, b, List.map_append]

theorem HasSlopes.cons (b : HasSlopes t qs) {p : SlopePair} {x : FramedSlope} (e : x.slope = p)
    {l} :
    HasSlopes ((OrderedSlopes.one x).join t l) (p :: qs) :=
  (hasSlopes_of_eq (ps := [p]) (by subst p; rfl)).join b

theorem exists_stack_with_slopes {I : Set Band} (o : IsOpen I) (h : I.Nonempty)
    (l : List SlopePair) :
    ∃ s, HasSlopes s l ∧ s.Fits I :=
  (primitiveOrMeridian_valid l).fill o h

theorem positive_stack (l : List SlopePair) : ∃ s, HasSlopes s l ∧ s.Fits (Ioi 0) :=
  exists_stack_with_slopes isOpen_Ioi (exists_gt _) l

theorem negative_stack (l : List SlopePair) : ∃ s, HasSlopes s l ∧ s.Fits (Iio 0) :=
  exists_stack_with_slopes isOpen_Iio (exists_lt _) l

private structure IntervalEmbedding (I : Set Band) where
  f : Manifold.Collars.OrientedEmbedding thickenedTorus thickenedTorus
  range_f : range f.f ⊆ Prod.snd ⁻¹' I
  fits (s : OrderedSlopes) :
    ∃ t : OrderedSlopes, t.slopes = s.slopes ∧ s.link.place f = t.link

private lemma intervalEmbedding_half {c : ℝ} (lo : -1 ≤ c) (hi : c ≤ 1) {I : Set Band}
    (h : ∀ x : Band, x.val ∈ Ioo ((-1+c)/2) ((1+c)/2) → x ∈ I) :
    Nonempty (IntervalEmbedding I) := by
  let a (x : Band) : Band := ⟨(x.val+c)/2, by
    obtain ⟨l, r⟩ := x.property; constructor <;> linarith⟩
  have lt : StrictMono a := by
    intro x y e; change (x.val+c)/2 < (y.val+c)/2; gcongr
  have pos :
      Manifold.Orientation.PreservesOrientation Manifold.Orientation.bandOrientation
        Manifold.Orientation.bandOrientation a :=
    Manifold.Orientation.positive_band_val.of_comp_left Subtype.val_injective
      (Manifold.Orientation.positive_band_val.comp (Manifold.Orientation.positive_real (f := fun x => (x+c)/2)
        (by fun_prop) (by intro x; norm_num)))
  let f : Manifold.Collars.OrientedEmbedding thickenedTorus thickenedTorus :=
    ⟨Prod.map id a,
     by rw [Manifold.Collars.cylinder_orientation]; exact (Manifold.Orientation.PreservesOrientation.identity _).prod pos,
     injective_id.prodMap lt.injective⟩
  refine ⟨f, ?_, ?_⟩
  · rintro _ ⟨⟨z, x⟩, rfl⟩
    exact h (a x) (by
      change (x.val+c)/2 ∈ _
      obtain ⟨l, r⟩ := x.property; constructor <;> linarith)
  · intro s
    exact ⟨_, TorusReparametrization.level_slopes _,
      (TorusReparametrization.level a lt pos.regular).orderedSlopes_place TorusReparametrization.level_fn.symm _⟩

private def Cut (l m r : List SlopePair) :=
  ∃ a b d, HasSlopes a l ∧ HasSlopes b m ∧ HasSlopes d r ∧
    ExoticSphere.Diagram.Exchange thickenedTorus a.link b.link d.link

private lemma cut_lift {l m r} (c : ParallelReduction.Cut l m r)
    (f : Manifold.Collars.OrientedEmbedding thickenedTorus thickenedTorus) (t : OrderedSlopes)
      (d : Disjoint (range f.f) t.link.s)
    (act : List SlopePair → List SlopePair)
    (h : ∀ (s : OrderedSlopes) (ps), HasSlopes s ps →
      ∃ b, HasSlopes b (act ps) ∧ b.link =
        (s.link.place f).union t.link (ExoticSphere.Diagram.Exchange.place_apart f d)) :
    ParallelReduction.Cut (act l) (act m) (act r) := by
  obtain ⟨a, b, k, al, bm, kr, e⟩ := c
  obtain ⟨_, a', x⟩ := h _ _ al
  obtain ⟨_, b', y⟩ := h _ _ bm
  obtain ⟨_, k', z⟩ := h _ _ kr
  exact ⟨_, _, _, a', b', k', by rw [x, y, z]; exact e.place_union _ _ d⟩

private lemma IntervalEmbedding.pick {I} (f : IntervalEmbedding I) (h : HasSlopes s ps) :
    ∃ t, HasSlopes t ps ∧ t.Fits I ∧ s.link.place f.f = t.link := by
  obtain ⟨t, e, i⟩ := f.fits s
  exact ⟨t, e.trans h, OrderedSlopes.fits_iff.mpr (by
    rw [← i]; rintro _ ⟨_, _, rfl⟩; exact f.range_f (mem_range_self _)), i⟩

private lemma cut_left {l m r} (c : ParallelReduction.Cut l m r) (ps : List SlopePair) :
    ParallelReduction.Cut (ps ++ l) (ps ++ m) (ps ++ r) := by
  obtain ⟨f⟩ := intervalEmbedding_half (c := 1) (I := Ioi 0) (by norm_num) le_rfl
    (fun _ h => by norm_num at h; exact h.1)
  obtain ⟨t, p, h⟩ := negative_stack ps
  refine cut_lift c f.f t (disjoint_left.mpr (fun z x y =>
    lt_asymm (show (0 : Band) < z.2 from f.range_f x) (OrderedSlopes.fits_iff.mp h y))) (ps ++ ·) ?_
  intro s qs b
  obtain ⟨u, q, k, i⟩ := f.pick b
  have lt : t.Before u := fun a m _ j => lt_trans (show a.height < 0 from h _ m) (k _ j)
  refine ⟨_, p.join (l := lt) q, ?_⟩
  rw [OrderedSlopes.link_join]
  apply Ribbon.graph_inj
  rw [Ribbon.graph_union, Ribbon.graph_union, i, union_comm]

private lemma cut_right {l m r} (c : ParallelReduction.Cut l m r) (ps : List SlopePair) :
    ParallelReduction.Cut (l ++ ps) (m ++ ps) (r ++ ps) := by
  obtain ⟨f⟩ := intervalEmbedding_half (c := -1) (I := Iio 0) le_rfl (by norm_num)
    (fun _ h => by norm_num at h; exact h.2)
  obtain ⟨t, p, h⟩ := positive_stack ps
  refine cut_lift c f.f t (disjoint_left.mpr (fun z x y =>
    lt_asymm (show z.2 < (0 : Band) from f.range_f x) (OrderedSlopes.fits_iff.mp h y))) (· ++ ps) ?_
  intro s qs b
  obtain ⟨u, q, k, i⟩ := f.pick b
  have lt : u.Before t := fun a m _ j => lt_trans (show a.height < 0 from k _ m) (h _ j)
  refine ⟨_, q.join (l := lt) p, ?_⟩
  rw [OrderedSlopes.link_join]
  apply Ribbon.graph_inj
  rw [Ribbon.graph_union, Ribbon.graph_union, i]

abbrev SkeinTriple (p q l r : SlopePair) : Prop :=
  intersectionNumber q p = 1 ∧ l = p+q ∧ (r = p-q ∨ r = q-p) ∨
  intersectionNumber q p = -1 ∧ r = p+q ∧ (l = p-q ∨ l = q-p)

theorem skeinTriple_swap {l r} (h : ParallelReduction.SkeinTriple p q l r) :
    ParallelReduction.SkeinTriple q p r l := by
  unfold ParallelReduction.SkeinTriple
  rw [meet_skew, add_comm, or_comm (a := (_ = q-p)), or_comm (a := (_ = q-p))]
  rcases h with ⟨e,a,b⟩ | ⟨e,a,b⟩
  · exact Or.inr ⟨by omega, a, b⟩
  exact Or.inl ⟨by omega, a, b⟩

private lemma signed_stack (x : FramedSlope) {p} (h : p = x.slope ∨ p = -x.slope) :
    ∃ s, HasSlopes s [p] ∧ s.link = x.link := by
  rcases h with rfl|rfl
  · exact ⟨OrderedSlopes.one x, hasSlopes_self _, OrderedSlopes.link_one x⟩
  exact ⟨OrderedSlopes.one x.rev, hasSlopes_self _, (OrderedSlopes.link_one _).trans x.link_rev⟩

private lemma hit {l r} (h : ParallelReduction.SkeinTriple p q l r) :
    ParallelReduction.Cut [l] [p, q] [r] := by
  have j : Primitive p ∧ Primitive q ∧ Primitive (p+q) ∧ Primitive (p-q) := by
    rcases h with ⟨k,-⟩|⟨k,-⟩
    · exact ⟨primitive_right k, primitive_left k, primitive_sum k, primitive_diff k⟩
    have e : intersectionNumber (-q) p = 1 := by rw [meet_neg_left,k,neg_neg]
    exact ⟨primitive_right e, primitive_neg.mp (primitive_left e),
      by simpa using primitive_diff e,by rw [sub_eq_add_neg]; exact primitive_sum e⟩
  let a := { CrossingResolution.low with slope := p, primitive := j.1 }
  let b := { CrossingResolution.high with slope := q, primitive := j.2.1 }
  let x := { a with slope := p+q, primitive := j.2.2.1 }
  let y := { a with slope := p-q, primitive := j.2.2.2 }
  have lt : a.height < b.height := CrossingResolution.rises
  have k : (OrderedSlopes.one a).Before (OrderedSlopes.one b) := by
    simpa [OrderedSlopes.Before, OrderedSlopes.one] using lt

  have med : HasSlopes ((OrderedSlopes.one a).join _ k) [p, q] := hasSlopes_self _
  have sum : HasSlopes (OrderedSlopes.one x) [p+q] := hasSlopes_self _
  have dif {z} (d : z = p-q ∨ z = q-p) :
      ∃ s, HasSlopes s [z] ∧ s.link = y.link :=
    signed_stack y (d.imp id (fun g => g.trans (neg_sub ..).symm))
  rcases h with ⟨e,rfl,d⟩|⟨e,rfl,d⟩
  · obtain ⟨_, m, h⟩ := dif d
    exact ⟨_, _, _, sum, med, m, by
      rw [h, OrderedSlopes.link_join]; simp only [OrderedSlopes.link_one]
      exact det_stroke b a x y e lt rfl rfl⟩
  obtain ⟨_, m, h⟩ := dif d
  exact ⟨_, _, _, m, med, sum, by
    rw [h, OrderedSlopes.link_join]; simp only [OrderedSlopes.link_one]
    exact det_stroke_neg b a y x e lt rfl rfl⟩

lemma free : NoTwoTorsion AnnularDomain.inside.X := by
  intro u h
  apply chargeIso.injective
  have g := congrArg chargeIso h
  rw [map_add, map_zero] at g
  rw [map_zero]; omega

abbrev chargeClass (n : ℤ) : Charge AnnularDomain.inside := chargeIso.symm n

lemma chargeClass_zero : chargeClass 0 = 0 := map_zero _

def slopeLink (l : List SlopePair) : FramedLink := layers (chooseStack l)

variable {F : TangleOperad}

abbrev annularCategory (F : TangleOperad) : CategoryTheory.BigradedDG.Morita.BundledCategory := F.category AnnularUnit

def gradedSlopeValues (g : MixedEvaluation F) (n) (l) :=
  g.normalizedValues AnnularUnit (chargeClass n) ((slopeLink l).place cylinderEquiv)

def slopeValues (g : MixedEvaluation F) (n) (l) :=
  g.val AnnularUnit (chargeClass n) ((slopeLink l).place cylinderEquiv)

variable (g : MixedEvaluation F)

theorem HasSlopes.gradedSlopeValues (a : HasSlopes s ps) (n) :
    gradedSlopeValues g n ps = g.normalizedValues AnnularUnit (chargeClass n)
      ((layers s).place cylinderEquiv) :=
  g.move _ _ ((layers_move ((choose_hasSlopes _).eq a)).place cylinderEquiv)

theorem HasSlopes.slopeValues (a : HasSlopes s ps) (n) :
    slopeValues g n ps = g.val AnnularUnit (chargeClass n) ((layers s).place cylinderEquiv) :=
  g.val_move _ _ ((layers_move ((choose_hasSlopes _).eq a)).place cylinderEquiv)

variable (n : ℤ)

private lemma cut_tube {l r} (ps qs) (h : ParallelReduction.SkeinTriple p q l r) :
    ExoticSphere.Diagram.Exchange AnnularDomain.inside
      ((slopeLink (ps ++ l :: qs)).place cylinderEquiv)
      ((slopeLink (ps ++ p :: q :: qs)).place cylinderEquiv)
      ((slopeLink (ps ++ r :: qs)).place cylinderEquiv) := by
  obtain ⟨a, b, c, u, v, w, x⟩ := cut_left (cut_right (hit h) qs) ps
  exact ((x.place radial).place cylinderEquiv).move
    ((layers_move (u.eq (choose_hasSlopes _))).place cylinderEquiv)
    ((layers_move (v.eq (choose_hasSlopes _))).place cylinderEquiv)
    ((layers_move (w.eq (choose_hasSlopes _))).place cylinderEquiv)

theorem cross {l r} (ps qs) (h : ParallelReduction.SkeinTriple p q l r) :
    ResolutionCube.CrossingTriangle (gradedSlopeValues g n (ps ++ l :: qs))
      (gradedSlopeValues g n (ps ++ p :: q :: qs))
      (gradedSlopeValues g n (ps ++ r :: qs)) := by

  obtain ⟨_, t, a, b, c⟩ := cut_tube ps qs h
  have x := g.cross AnnularUnit (chargeClass n) t
  rw [g.move _ _ a, g.move _ _ b, g.move _ _ c] at x
  exact x

theorem triple {l r} (ps qs) (h : ParallelReduction.SkeinTriple p q l r) :
    ResolutionCube.FormsTriangles (slopeValues g n (ps ++ l :: qs))
      (slopeValues g n (ps ++ p :: q :: qs))
      (slopeValues g n (ps ++ r :: qs)) := by
  obtain ⟨_, t, a, b, c⟩ := cut_tube ps qs h
  have x := g.val_cross AnnularUnit (chargeClass n) t
  rw [g.val_move _ _ a, g.val_move _ _ b, g.val_move _ _ c] at x
  exact x

theorem twistedCoreWithLayers_gradedSlopeValues (h : HasSlopes s ps) (z) :
    gradedSlopeValues g n ((1, z)::ps) =
      g.normalizedValues AnnularUnit (chargeClass n) ((twistedCoreWithLayers z s).place
          cylinderEquiv) := by
  obtain ⟨t, e, m⟩ := exists_twistedCoreStack z s
  have b : Primitive (1, z) := t.valid _ (e.symm ▸ List.mem_cons_self)
  have a : HasSlopes t ((1, z)::ps) := by
    rw [HasSlopes, e, h, List.map_cons, primitiveOrMeridian_eq b]
  rw [a.gradedSlopeValues, g.move _ _ (m.place cylinderEquiv)]

theorem curl (ps) (z w) :
    Curl (annularCategory F) (gradedSlopeValues g n ((1, z)::ps)) (gradedSlopeValues g n
        ((1, w)::ps)) (w-z) := by
  rw [twistedCoreWithLayers_gradedSlopeValues g n (choose_hasSlopes _),
      twistedCoreWithLayers_gradedSlopeValues g n (choose_hasSlopes _)]
  exact g.curl _ _ (twist_twistedCoreWithLayers ..)

theorem peel (ps) {k x} :
    x ∈ gradedSlopeValues g n (secondSlope::ps) k ↔ ∃ y ∈ gradedSlopeValues g n ps k,
      CircleSplitting (annularCategory F) x y := by
  obtain ⟨s, b, d⟩ := positive_stack ps
  obtain ⟨t, _, e, m, j⟩ := Meridian.peel_layers d cylinderEquiv
  have a : HasSlopes t (secondSlope::ps) := by
    rw [HasSlopes, e, b, List.map_cons, primitiveOrMeridian_eq primitive_secondSlope]
  rw [a.gradedSlopeValues, b.gradedSlopeValues, g.move _ _ m]
  exact g.removeCircle j

theorem slopeValues_exists {x} :
    x ∈ slopeValues g n ps ↔ ∃ k, x ∈ gradedSlopeValues g n ps k := Iff.rfl

theorem slopeValues_peel (ps) {x} :
    x ∈ slopeValues g n (secondSlope::ps) ↔ ∃ y ∈ slopeValues g n ps,
      CircleSplitting (annularCategory F) x y := by
  simp only [slopeValues_exists, peel]
  aesop

theorem slopeValues_curl (ps z w) {x y}
    (c : (annularCategory F).ShiftedIso x y (0, -(w-z))) :
    x ∈ slopeValues g n ((1, z)::ps) ↔ y ∈ slopeValues g n ((1, w)::ps) := by
  constructor <;> rintro ⟨k, h⟩
  · exact ⟨k-(w-z), (curl g n ps z w c).mp (by rwa [sub_add_cancel])⟩
  · exact ⟨k+(w-z), (curl g n ps z w c).mpr h⟩

abbrev longitudes (m : ℕ) := List.replicate m firstSlope

theorem parallel_slopeLink (m) :
    Parallel ExoticSphere.VertexCharge.orientedOpenDisk m (slopeLink (longitudes m)) := by
  let s := chooseStack (longitudes m)
  have e : s.slopes = List.replicate m firstSlope := by
    calc
      _ = (List.replicate m firstSlope).map primitiveOrMeridian := choose_hasSlopes _
      _ = _ := by rw [List.map_replicate,primitiveOrMeridian_eq primitive_firstSlope]
  have d : s.framedSlopes.length = m := by
    simpa [OrderedSlopes.slopes] using congrArg List.length e
  have h : StraightStack s := fun p hp =>
    Or.inl (List.mem_replicate.mp (e ▸ (show p.slope ∈ s.slopes from List.mem_map_of_mem hp))).2
  exact (show Parallel ExoticSphere.VertexCharge.orientedOpenDisk m
      (layers s) by simpa only [d] using parallel_layers h)

theorem parallel_gradedSlopeValues {m a} (x : Parallel ExoticSphere.VertexCharge.orientedOpenDisk m a) :
    gradedSlopeValues g n (longitudes m) = g.normalizedValues AnnularUnit (chargeClass n)
      (a.place cylinderEquiv) :=
  g.move _ _ (((parallel_slopeLink _).move x preconnected_disc).place cylinderEquiv)

theorem parallel_slopeValues {m a} (x : Parallel ExoticSphere.VertexCharge.orientedOpenDisk m a) :
    slopeValues g n (longitudes m) = g.val AnnularUnit (chargeClass n) (a.place cylinderEquiv) :=
  g.val_move _ _ (((parallel_slopeLink _).move x preconnected_disc).place cylinderEquiv)

theorem slopeValues_nil :
    slopeValues g n [] = g.val AnnularUnit (chargeClass n) (Ribbon.empty _) := by
  have h := parallel_slopeValues g n Parallel.empty
  rw [Ribbon.place_empty] at h
  exact h

theorem flag_slopeValues (h : HasSlopes s ps) (b : Bool) :
    g.val AnnularUnit (chargeClass n) ((coreWithLayers b s).place cylinderEquiv) =
    slopeValues g n (if b then firstSlope :: ps else ps) := by
  cases b
  · exact (h.slopeValues g n).symm
  obtain ⟨a, e, k⟩ := submerge s firstSlope primitive_firstSlope
  exact (((h.cons e).slopeValues g n).trans (g.val_move _ _
        ((coreWithLayers_longitude e k).place cylinderEquiv))).symm

theorem shear_primitiveOrMeridian (z p) :
    shear z (primitiveOrMeridian p) = primitiveOrMeridian (shear z p) := by
  by_cases h : Primitive p
  · rw [primitiveOrMeridian_eq h, primitiveOrMeridian_eq (shear_primitive _ h)]
  have j : ¬ Primitive (shear z p) := by rw [shear_move,primitive_move]; exact h
  rw [primitiveOrMeridian, ite_eq_right h, primitiveOrMeridian, ite_eq_right j]
  simp [secondSlope, shear]

theorem diskTwist_slopeLink (z ps) :
    Ribbon.Isotopic ((slopeLink ps).place (diskTwist z)) (slopeLink (ps.map (shear z))) := by
  obtain ⟨t, e, h⟩ := diskTwist_layers (chooseStack ps) z
  have p : HasSlopes t (ps.map (shear z)) := by
    rw [HasSlopes, e, choose_hasSlopes, List.map_map, List.map_map]
    exact List.map_congr_left (fun x _ => shear_primitiveOrMeridian z x)
  rw [slopeLink, h]
  exact layers_move (p.eq (choose_hasSlopes _))

variable {g n}

lemma gradedSlopeValues_shift {k x y d l} (h : x ∈ gradedSlopeValues g n ps k)
    (c : (annularCategory F).ShiftedIso x y (writheShift d)) (e : k + 2*d = l := by omega) :
    y ∈ gradedSlopeValues g n ps l :=
  g.normalizedValues_shift h c e

lemma gradedSlopeValues_like {k x y} (h : x ∈ gradedSlopeValues g 0 ps k)
    (j : y ∈ gradedSlopeValues g 0 ps k) : (annularCategory F).Isomorphic x y := by
  rw [gradedSlopeValues, chargeClass_zero] at h j
  exact g.normalizedValues_bare_like free h j

lemma slopeValues_like {x y} (h : x ∈ slopeValues g n ps)
    (c : (annularCategory F).Isomorphic x y) : y ∈ slopeValues g n ps :=
  g.val_like h c

lemma slopeValues_shift {x y d} (h : x ∈ slopeValues g n ps)
    (c : (annularCategory F).ShiftedIso x y (writheShift d)) :
    y ∈ slopeValues g n ps :=
  g.val_shift h c

lemma slopeValues_unique {x y} (h : x ∈ slopeValues g n ps)
    (j : y ∈ slopeValues g n ps) :
    ∃ d, Nonempty ((annularCategory F).ShiftedIso x y (writheShift d)) :=
  g.val_bare free h j

lemma coil_gradedSlopeValues (g : MixedEvaluation F) {c : WordRealization .bare models.annulus}
    (hc : HasStraightRows models c) (x) :
    F.objectOfBasedTangle (c.obj x) ∈ gradedSlopeValues g x.weight (longitudes x.n) 0 :=
  coil_eval g hc x (parallel_slopeLink _)

end ParallelReduction

end

end OAI.Geometry.Skein.SolidTorus

import OAI.Geometry.Manifold.TransverseHeight
import OAI.Geometry.Skein.TangentDirections
import OAI.Topology.IntervalSubdivision

/-!
Regular defining functions for graphs over a surface control critical points of the height
coordinate.
-/

namespace OAI.Geometry.Skein.FramedInsertion

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing _root_.Topology Filter Set Function
open scoped _root_.Manifold ContDiff
open Skein TangleCategory FramedFamily

variable {k n : ℕ} {P : OpenManifold k} {Y : OpenManifold 2}

abbrev SurfaceBand (Y : OpenManifold 2) := Y.prod openBand

abbrev Spacetime (Y : OpenManifold 2) := (SurfaceBand Y).prod openUnitInterval

structure Graph (Y : OpenManifold 2) where
  height : Y.X → OpenUnit
  reg : ∀ y, SmoothAt Y openUnitInterval height y
  depth : Band
  timeWeight : ℝ
  depthWeight : ℝ
  timeWeight_ne_zero : timeWeight ≠ 0
  depthWeight_ne_zero : depthWeight ≠ 0

namespace Graph

variable (g : Graph Y)

def slope (y : Y.X) : ModelSpace Y →L[ℝ] ℝ :=
  derivAt Y openUnitInterval g.height y

def point (y : Y.X) : (Spacetime Y).X :=
  ((y, g.depth), g.height y)

def Hit (z : (Spacetime Y).X) : Prop :=
  z.2 = g.height z.1.1 ∧ z.1.2 = g.depth

lemma hit_iff (z) : g.Hit z ↔ z = g.point z.1.1 :=
  ⟨fun h => Prod.ext (Prod.ext rfl h.2) h.1,
   fun e => ⟨congrArg Prod.snd e, congrArg (fun z => z.1.2) e⟩⟩

lemma hit_point (y) : g.Hit (g.point y) := ⟨rfl, rfl⟩

def definingMap (z : (Spacetime Y).X) : Skein.Euclidean 2 :=
  pair (g.timeWeight * (z.2.val - (g.height z.1.1).val),
        g.depthWeight * (z.1.2.val - g.depth.val))

lemma definingMap_zero (z) : g.definingMap z = 0 ↔ g.Hit z := by
  unfold definingMap Hit
  rw [pair.map_eq_zero_iff, Prod.ext_iff]
  dsimp
  simp only [mul_eq_zero, g.timeWeight_ne_zero, g.depthWeight_ne_zero, false_or, sub_eq_zero,
    Subtype.val_inj]

lemma definingMap_mapsTangent (z : (Spacetime Y).X) (v : (ModelSpace Y × ℝ) × ℝ) :
    MapsTangent (Spacetime Y) z v (TangleCategory.Euclidean 2) g.definingMap
      (pair (g.timeWeight * (v.2 - g.slope z.1.1 v.1.1), g.depthWeight * v.1.2)) := by
  have i := mapsTangent_id (Spacetime Y) z v
  exact ((i.snd.pos.sub (i.fst.fst.test (g.reg _)).pos).scale g.timeWeight).pack
    ((i.fst.snd.band.less _).scale g.depthWeight)

open Classical in
def frame : Frame (Spacetime Y) :=
  fun z => if g.Hit z then derivAt (Spacetime Y) (TangleCategory.Euclidean 2) g.definingMap z else 0

lemma off {z} (h : ¬g.Hit z) :
    g.frame z = 0 := ite_eq_right h

lemma jet {z} (h : g.Hit z) :
    g.frame z = derivAt (Spacetime Y) (TangleCategory.Euclidean 2) g.definingMap z := ite_eq_left h

lemma eval {z} (h : g.Hit z) (v : (ModelSpace Y × ℝ) × ℝ) :
    g.frame z v =
      pair (g.timeWeight * (v.2 - g.slope z.1.1 v.1.1), g.depthWeight * v.1.2) := by
  rw [g.jet h]
  exact (g.definingMap_mapsTangent z v).deriv_eq

lemma surj {z} (h : g.Hit z) : Surjective (g.frame z) := by
  rintro v
  obtain ⟨⟨a, b⟩, rfl⟩ := pair.surjective v
  refine ⟨((0, b/g.depthWeight), a/g.timeWeight), ?_⟩
  rw [g.eval h]
  change pair (g.timeWeight * (a/g.timeWeight - g.slope _ 0), g.depthWeight * (b/g.depthWeight)) = _
  rw [map_zero, sub_zero, mul_div_cancel₀ _ g.timeWeight_ne_zero,
      mul_div_cancel₀ _ g.depthWeight_ne_zero]

lemma mem_supp (z) : z ∈ TangleCategory.support g.frame ↔ g.Hit z :=
  ⟨fun h => by_contra fun k => h (g.off k), fun h => surjective_nonzero (g.surj h)⟩

lemma supp_eq :
    TangleCategory.support g.frame = range g.point := by
  ext z
  rw [g.mem_supp]
  exact ⟨fun h => ⟨_, ((g.hit_iff z).mp h).symm⟩,
    by rintro ⟨y,rfl⟩; exact g.hit_point y⟩

lemma compact [CompactSpace Y.X] : IsCompact (TangleCategory.support g.frame) := by
  rw [g.supp_eq]
  exact isCompact_range ((continuous_id.prodMk continuous_const).prodMk
    (continuous_iff_continuousAt.mpr fun y => (g.reg y).continuous))

lemma regularAt (z) : RegularFrameAt (Spacetime Y) g.frame z :=
  ⟨g.definingMap, (g.definingMap_mapsTangent z 0).smoothAt, Eventually.of_forall fun x => ⟨
    (g.definingMap_zero x).trans (g.mem_supp x).symm,
    fun h => ⟨g.surj ((g.mem_supp x).mp h), (g.jet ((g.mem_supp x).mp h)).symm⟩⟩⟩

structure Smoothly (P : OpenManifold k) (G : P.X → Graph Y) : Prop where
  height : ∀ z, SmoothAt (P.prod Y) openUnitInterval (fun z => (G z.1).height z.2) z
  depth : ∀ p, SmoothAt P openBand (fun p => (G p).depth) p
  timeWeight : ∀ p, SmoothAt P R (fun p => (G p).timeWeight) p
  depthWeight : ∀ p, SmoothAt P R (fun p => (G p).depthWeight) p

lemma smoothly_const :
    Smoothly P (fun _ => g) :=
  ⟨fun _ => (g.reg _).comp smoothAt_snd, fun _ => smoothAt_const _, fun _ => smoothAt_const _,
   fun _ => smoothAt_const _⟩

namespace Smoothly
variable {G : P.X → Graph Y}

lemma comp (h : Smoothly P G) {Q : OpenManifold n} {f : Q.X → P.X}
    (k : ∀ q, SmoothAt Q P f q) : Smoothly Q (fun q => G (f q)) :=
  ⟨fun _ => (h.height _).comp (((k _).comp smoothAt_fst).pair smoothAt_snd),
   fun _ => (h.depth _).comp (k _), fun _ => (h.timeWeight _).comp (k _),
   fun _ => (h.depthWeight _).comp (k _)⟩

lemma point (h : Smoothly P G) (z) :
    SmoothAt (P.prod Y) (Spacetime Y) (fun z => (G z.1).point z.2) z :=
  (smoothAt_snd.pair ((h.depth _).comp smoothAt_fst)).pair (h.height z)

lemma definingMap (h : Smoothly P G) (z) :
    SmoothAt (P.prod (Spacetime Y)) (TangleCategory.Euclidean 2) (fun z => (G z.1).definingMap z.2)
      z := by
  have i := smoothAt_id (A := P.prod (Spacetime Y)) (x := z)
  exact smoothAt_pack (((h.timeWeight _).comp i.fst).mul
    ((smoothAt_pos.mp i.snd.snd).sub
      (smoothAt_pos.mp ((h.height _).comp (i.fst.pair i.snd.fst.fst)))))
    (((h.depthWeight _).comp i.fst).mul
      ((smoothAt_band.mp i.snd.fst.snd).sub (smoothAt_band.mp ((h.depth _).comp i.fst))))

lemma family (h : Smoothly P G) {s} :
    RegularFamily P (Spacetime Y) s (fun p => (G p).frame) := by
  refine fun z _ => ⟨_, h.definingMap z, Eventually.of_forall ?_⟩
  rintro ⟨p, x⟩ _
  dsimp only
  rw [(G p).definingMap_zero x, (G p).mem_supp]
  exact ⟨.rfl, fun j => ⟨(G p).surj j, ((G p).jet j).symm⟩⟩

lemma compact [CompactSpace Y.X] (h : Smoothly P G) {s} (hs : IsCompact s) :
    CompactFamily P (Spacetime Y) s (fun p => (G p).frame) := by
  refine ⟨h.family, _, (hs.prod isCompact_univ).image
    (continuous_iff_continuousAt.mpr fun z => (h.point z).continuous), ?_⟩
  intro p hp
  rw [(G p).supp_eq]
  rintro _ ⟨y, rfl⟩
  exact ⟨(p, y), ⟨hp, trivial⟩, rfl⟩

end Smoothly

def slice (t : OpenUnit) : Frame (SurfaceBand Y) :=
  pullFrame (SurfaceBand Y) (fun x => (x, t)) g.frame

variable {x : (SurfaceBand Y).X} {t : OpenUnit}

lemma slice_eval (h : g.Hit (x, t)) (v : ModelSpace Y × ℝ) :
    g.slice t x v = pair (g.timeWeight * (-g.slope x.1 v.1), g.depthWeight * v.2) := by
  change g.frame _ (derivAt (SurfaceBand Y) (Spacetime Y) (fun x => (x, t)) x v) = _
  rw [((mapsTangent_id (SurfaceBand Y) x v).pair (mapsTangent_const openUnitInterval t)).deriv_eq]
  rw [g.eval h]
  change pair (g.timeWeight * (0 - g.slope x.1 v.1), g.depthWeight * v.2) = _
  rw [zero_sub]

lemma slice_supp (x : (SurfaceBand Y).X) (t : OpenUnit) :
    x ∈ TangleCategory.support (g.slice t) ↔ g.Hit (x, t) := by
  constructor
  · intro k
    by_contra h
    apply k
    change (g.frame (x, t)).comp _ = 0
    rw [g.off h]
    rfl
  · intro h e
    have i := g.slice_eval h (0, 1)
    rw [e] at i
    have j := (pair.map_eq_zero_iff).mp i.symm
    exact g.depthWeight_ne_zero ((mul_one g.depthWeight).symm.trans (congrArg Prod.snd j))

lemma slope_surj {y} (e : g.slope y ≠ 0) : Surjective (g.slope y) := by
  refine LinearMap.surjective_of_ne_zero (f := (g.slope y).toLinearMap) ?_
  intro h
  exact e (ContinuousLinearMap.ext fun v => DFunLike.congr_fun h v)

lemma slice_regular (h : g.Hit (x, t)) :
    Surjective (g.slice t x) ↔ g.slope x.1 ≠ 0 := by
  constructor
  · intro j e
    obtain ⟨v, hv⟩ := j (pair (1, 0))
    rw [g.slice_eval h, e, zero_apply, neg_zero, mul_zero] at hv
    exact (show (0 : ℝ) ≠ 1 from zero_ne_one) (congrArg Prod.fst (pair.injective hv))
  · rintro e z
    obtain ⟨⟨a, b⟩, rfl⟩ := pair.surjective z
    obtain ⟨v, hv⟩ := g.slope_surj e (-(a/g.timeWeight))
    refine ⟨(v, b/g.depthWeight), ?_⟩
    rw [g.slice_eval h]
    dsimp only
    rw [hv, neg_neg, mul_div_cancel₀ _ g.timeWeight_ne_zero,
        mul_div_cancel₀ _ g.depthWeight_ne_zero]

section Chart

variable {Z : OpenManifold 2} (f : Diffeo Y Z) (b : Diffeo openBand openBand)

def chart : Graph Z where
  height y := g.height (f.symm y)
  reg y := (g.reg _).comp (localDiffeoAt_diffeo f.symm y).smoothAt
  depth := b g.depth
  timeWeight := g.timeWeight
  depthWeight := g.depthWeight / bandDerivative b g.depth
  timeWeight_ne_zero := g.timeWeight_ne_zero
  depthWeight_ne_zero := div_ne_zero g.depthWeight_ne_zero (bandDerivative_ne (localDiffeoAt_diffeo b _))

lemma chart_height (y) : (g.chart f b).height (f y) = g.height y :=
  congrArg g.height (f.symm_apply_apply y)

lemma chart_hit {y s} :
    (g.chart f b).Hit ((f y, b s), t) ↔ g.Hit ((y, s), t) := by
  change (_ = _ ∧ b s = b g.depth) ↔ _
  dsimp only
  rw [g.chart_height, (show Injective (fun s => b s) from b.injective).eq_iff]
  rfl

lemma chart_slope (y) (v : ModelSpace Y) :
    (g.chart f b).slope (f y) (derivAt Y Z f y v) = g.slope y v :=
  ((((mapsTangent_self (v := v) (localDiffeoAt_diffeo f y).smoothAt).test
    ((g.chart f b).reg _)).congr (Eventually.of_forall (g.chart_height f b))).deriv_eq).symm

lemma chart_slope_zero (y) :
    (g.chart f b).slope (f y) = 0 ↔ g.slope y = 0 := by
  constructor
  · intro e
    refine ContinuousLinearMap.ext fun v => ?_
    rw [← g.chart_slope f b, e]
    rfl
  · intro e
    refine ContinuousLinearMap.ext fun v => ?_
    obtain ⟨u, rfl⟩ := (localDiffeoAt_diffeo f y).bij.2 v
    rw [g.chart_slope, e]
    rfl

lemma chart_frame :
    pullFrame (Spacetime Y) (B := Spacetime Z) (Prod.map (Prod.map f b) id) (g.chart f b).frame =
      g.frame := by
  funext z
  rcases z with ⟨⟨y, s⟩, t⟩
  change ((g.chart f b).frame ((f y, b s), t)).comp
    (derivAt (Spacetime Y) (Spacetime Z) (Prod.map (Prod.map f b) id) _) = _
  by_cases h : g.Hit ((y, s), t)
  · have e : s = g.depth := h.2
    subst s
    refine ContinuousLinearMap.ext fun v => ?_
    rw [ContinuousLinearMap.comp_apply, (g.chart f b).eval ((g.chart_hit f b).mpr h), g.eval h]
    have i := mapsTangent_id (Spacetime Y) ((y, g.depth), t) v
    erw [(((i.fst.fst.test (localDiffeoAt_diffeo f _).smoothAt).pair
      (i.fst.snd.test (localDiffeoAt_diffeo b _).smoothAt)).pair i.snd).deriv_eq]
    dsimp only
    rw [g.chart_slope, d_bandDerivative]
    have em : (g.chart f b).depthWeight = g.depthWeight / bandDerivative b g.depth := rfl
    rw [em, ← mul_assoc, div_mul_cancel₀ _ (bandDerivative_ne (localDiffeoAt_diffeo b _))]
    rfl
  · rw [g.off h, (g.chart f b).off (mt (g.chart_hit f b).mp h)]
    rfl

end Chart

lemma ext {g g' : Graph Y} (e : g.height = g'.height) (ed : g.depth = g'.depth)
    (et : g.timeWeight = g'.timeWeight) (em : g.depthWeight = g'.depthWeight) :
    g = g' := by
  cases g; cases g'
  simp_all

end Graph

end

end OAI.Geometry.Skein.FramedInsertion

/-! `GenericCriticalPoints` graph heights. -/

namespace OAI.Geometry.Skein.FramedInsertion

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing _root_.Topology Filter Set Function
open scoped _root_.Manifold ContDiff
open Skein TangleCategory FramedFamily

namespace Graph

variable {Y Z : OpenManifold 2} {S : Set Y.X}

def levelCriticalPoints (g : Graph Y) (t : OpenUnit) : Set Y.X :=
  {x | g.height x = t ∧ g.slope x = 0}

def GenericCriticalPoints (g : Graph Y) (S : Set Y.X) :=
  ∀ t, (g.levelCriticalPoints t).Finite ∧ Disjoint (g.levelCriticalPoints t) S

open Manifold.TransverseHeight OAI.Analysis.Transversality.JetInterpolation

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private lemma boundary (g : Graph Y) (q : QuinticCoeffs E)
    {a : Y.X → ℝ} {p : Y.X → E} {x}
    (sa : SmoothAt Y R a x) (sp : SmoothAt Y (.self E rfl) p x)
    (z : a x = 0) :
    let u := fun y => perturb q ((g.height y).val, a y * a y, p y)
    u x = (g.height x).val ∧ derivAt Y R u x = g.slope x := by
  let u := fun y => perturb q ((g.height y).val, a y * a y, p y)
  let l := fun y => perturb q (0, a y, p y)
  have sl : SmoothAt Y R l x :=
    smooth_perturb (smoothAt_const (B := .self (QuinticCoeffs E) rfl) q) ((smoothAt_const (B := R) 0).pair (sa.pair sp))
  have zl : l x = 0 := by simp [l,perturb,weightedEval,z]
  have e : u = fun y => (g.height y).val + a y * l y := by
    funext y; simp [u, perturb, l, weightedEval, mul_assoc]
  change u x = _ ∧ derivAt Y R u x = _
  rw [e]
  refine ⟨by simp only [z, zero_mul, add_zero], ContinuousLinearMap.ext (fun v => ?_)⟩
  rw [((mapsTangent_self (g.reg x)).pos.add
    ((mapsTangent_self sa).mul (mapsTangent_self sl))).deriv_eq]
  change g.slope x v + (_ : ℝ) = _
  rw [z, zl, zero_mul, mul_zero, zero_add, add_zero]
  rfl

variable [T2Space Y.X] [SecondCountableTopology Y.X] [CompactSpace Y.X]

lemma exists_generic_perturbation {G : ℝ → Graph Y} (sm : Smoothly R G)
    (c : S.Countable) {a : ℝ × Y.X → ℝ}
    (sa : ∀ z, SmoothAt (R.prod Y) R a z)
    (small : ∀ z, a z ≠ 0 → z.1 ∈ Icc (-2) 2)
    {L : Set ℝ}
    (good : ∀ p ∈ L, ∀ t, let C := (G p).levelCriticalPoints t ∩ {x | a (p,x) = 0};
      C.Finite ∧ Disjoint C S)
    {U : Set ((ℝ × Y.X) × ℝ)} (u : IsOpen U)
    (inU : ∀ z, (z, ((G z.1).height z.2).val) ∈ U) :
    ∃ H, Smoothly R H ∧ (∀ p ∈ L, (H p).GenericCriticalPoints S) ∧
      (∀ p, (H p).depth = (G p).depth ∧
        (H p).timeWeight = (G p).timeWeight ∧ (H p).depthWeight = (G p).depthWeight) ∧
      (∀ p x, a (p, x) = 0 → (H p).height x = (G p).height x ∧
        (H p).slope x = (G p).slope x) ∧
      (∀ z, (z, ((H z.1).height z.2).val) ∈ U) := by
  obtain ⟨N, f, sf, imm, inj⟩ := exists_injective_immersion_on_compact Y isCompact_univ
  let D (z : ℝ × Y.X) := (((G z.1).height z.2).val, a z * a z, f z.2)
  have sd (z) : SmoothAt (R.prod Y) (perturbationSpace (Skein.Euclidean N)) D z :=
    (smoothAt_pos.mp (sm.height z)).pair
      (((sa z).mul (sa z)).pair ((sf _).comp smoothAt_snd))
  have dense := dense_perturbations_critical_count_le_two Y D sd
    (fun _ x => imm x trivial) (fun _ => injOn_univ.mp inj) c le_rfl

  let W := U ∩ (Prod.snd ⁻¹' OpenUnit)
  have inW (z) : (z, (D z).1) ∈ W := ⟨inU z, ((G z.1).height z.2).prop⟩
  let V :=
    (fun z : QuinticCoeffs (Skein.Euclidean N) × (ℝ × Y.X) => (z.2, perturb z.1 (D z.2))) ⁻¹' W
  have op : IsOpen V := by
    have cd : Continuous D := continuous_iff_continuousAt.mpr (fun z => (sd z).continuous)
    exact (u.inter (isOpen_Ioo.preimage continuous_snd)).preimage
      (continuous_snd.prodMk (contDiff_perturb.continuous.comp
        (continuous_fst.prodMk (cd.comp continuous_snd))))
  let K := Icc (-2 : ℝ) 2 ×ˢ (univ : Set Y.X)
  have base : {0} ×ˢ K ⊆ V := by
    rintro ⟨q, z⟩ ⟨e, -⟩
    change (z, perturb q (D z)) ∈ W
    rw [show q = 0 from e, perturb_zero]
    exact inW z
  obtain ⟨P, _, p, -, z, b, sub⟩ := generalized_tube_lemma isCompact_singleton
    (isCompact_Icc.prod isCompact_univ) op base
  obtain ⟨q, hq, mq⟩ := dense.inter_nhds_nonempty (p.mem_nhds (z rfl))

  have bound (z) : (z, perturb q (D z)) ∈ W := by
    by_cases e : a z = 0
    · rw [show perturb q (D z) = (D z).1 by simp [D, perturb, weightedEval, e]]
      exact inW z
    exact @sub (q, z) ⟨mq, b ⟨small z e, trivial⟩⟩
  let h : ℝ × Y.X → OpenUnit := fun z => ⟨_, (bound z).2⟩
  have sh (z) : SmoothAt (R.prod Y) openUnitInterval h z :=
    smoothAt_pos.mpr (smooth_perturb
      (smoothAt_const (B := .self (QuinticCoeffs (Skein.Euclidean N)) rfl) q) (sd z))
  let H (p) : Graph Y :=
    { G p with height := fun y => h (p, y)
               reg := fun y => (sh (p, y)).slice }
  have slopeH (p x) : (H p).slope x = perturbedDerivative Y D q p x :=
    ContinuousLinearMap.ext fun _ => (mapsTangent_self ((H p).reg x)).pos.deriv_eq.symm
  have rel (p x) (w : a (p, x) = 0) :
      (H p).height x = (G p).height x ∧ (H p).slope x = (G p).slope x := by
    obtain ⟨e, d⟩ := boundary (G p) q (sa (p, x)).slice (sf x) w
    exact ⟨Subtype.ext e, (slopeH _ _).trans d⟩
  refine ⟨H, ⟨sh, sm.depth, sm.timeWeight, sm.depthWeight⟩, ?_, fun _ => ⟨rfl, rfl, rfl⟩, rel,
    fun z => (bound z).1⟩
  intro p mp t
  have subC : (H p).levelCriticalPoints t ⊆
      ((G p).levelCriticalPoints t ∩ {x | a (p,x) = 0}) ∪
      {x | (D (p,x)).2.1 ≠ 0 ∧ perturb q (D (p,x)) = t.val ∧ perturbedDerivative Y D q p x = 0} := by
    rintro x ⟨e, d⟩
    by_cases w : a (p, x) = 0
    · obtain ⟨u, v⟩ := rel p x w
      exact .inl ⟨⟨u.symm.trans e, v.symm.trans d⟩, w⟩
    exact .inr ⟨mul_ne_zero w w, congrArg Subtype.val e, (slopeH _ _).symm.trans d⟩
  obtain ⟨l, r⟩ := good p mp t
  obtain ⟨u, v⟩ := hq p t.val
  exact ⟨(l.union (finite_of_encard_le_coe u)).subset subC, (r.union_left v).mono_left subC⟩

private abbrev smoothStep := Real.smoothTransition

private lemma smoothAt_smoothStep (p) : SmoothAt R R smoothStep p :=
  smoothAt_of_global Real.smoothTransition.contDiff.contMDiff _

private def mix (p x y : ℝ) := (1 - smoothStep p) * x + smoothStep p * y

private lemma mix_in {I : Set ℝ} (c : Convex ℝ I) (p) {x y}
    (a : x ∈ I) (b : y ∈ I) :
    mix p x y ∈ I :=
  c a b (sub_nonneg.mpr (Real.smoothTransition.le_one p))
    (Real.smoothTransition.nonneg p) (by ring)

private lemma mix_ne (p) {x y : ℝ} (e : 0 < x * y) : mix p x y ≠ 0 := by
  rcases mul_pos_iff.mp e with ⟨a,b⟩ | ⟨a,b⟩
  · exact ne_of_gt (mix_in (convex_Ioi 0) p a b)
  · exact ne_of_lt (mix_in (convex_Iio 0) p a b)

private lemma smoothAt_mix {k} {A : OpenManifold k} {z} {f g h}
    (s : SmoothAt A R f z) (t : SmoothAt A R g z) (u : SmoothAt A R h z) :
    SmoothAt A R (fun w => mix (f w) (g w) (h w)) z :=
  let a := (smoothAt_smoothStep _).comp s
  (((smoothAt_const (B := R) (1 : ℝ)).sub a).mul t).add (a.mul u)

lemma GenericCriticalPoints.path {g h : Graph Y} (a : g.GenericCriticalPoints S)
    (b : h.GenericCriticalPoints S)
    (c : S.Countable)
    (t : 0 < g.timeWeight * h.timeWeight) (m : 0 < g.depthWeight * h.depthWeight) :
    ∃ G : ℝ → Graph Y, Smoothly R G ∧ (∀ p, (G p).GenericCriticalPoints S) ∧ G 0 = g ∧ G 1 = h := by
  let ht := fun p x => (⟨_, mix_in (convex_Ioo ..) p
    (g.height x).prop (h.height x).prop⟩ : OpenUnit)
  have sht (z) : SmoothAt (R.prod Y) openUnitInterval (fun z => ht z.1 z.2) z :=
    smoothAt_pos.mpr (smoothAt_mix smoothAt_fst
      (smoothAt_pos.mp ((g.reg _).comp smoothAt_snd))
      (smoothAt_pos.mp ((h.reg _).comp smoothAt_snd)))
  let G (p) : Graph Y := {
    height := ht p
    reg x := (sht (p, x)).slice
    depth := ⟨_, mix_in (convex_Ioo ..) p g.depth.prop h.depth.prop⟩
    timeWeight := mix p g.timeWeight h.timeWeight
    depthWeight := mix p g.depthWeight h.depthWeight
    timeWeight_ne_zero := mix_ne p t
    depthWeight_ne_zero := mix_ne p m
  }
  have sm : Smoothly R G :=
    ⟨sht, fun _ => smoothAt_band.mpr (smoothAt_mix smoothAt_id (smoothAt_const ..) (smoothAt_const ..)),
      fun _ => smoothAt_mix smoothAt_id (smoothAt_const ..) (smoothAt_const ..),
      fun _ => smoothAt_mix smoothAt_id (smoothAt_const ..) (smoothAt_const ..)⟩
  have start (p) (e : smoothStep p = 0) : G p = g := by
    apply Graph.ext <;> simp [G, ht, mix, e]
  have finish (p) (e : smoothStep p = 1) : G p = h := by
    apply Graph.ext <;> simp [G, ht, mix, e]
  let B (p) := smoothStep p * (1 - smoothStep p)
  have s (z) : SmoothAt (R.prod Y) R (fun z => B z.1) z :=
    let k := (smoothAt_smoothStep _).comp smoothAt_fst
    k.mul ((smoothAt_const (B := R) (1 : ℝ)).sub k)
  obtain ⟨H, sH, fH, num, rel, -⟩ := exists_generic_perturbation sm c s
    (by
      rintro ⟨p, x⟩
      change B p ≠ 0 → p ∈ _
      contrapose!
      intro w
      rcases le_total p 0 with u|u
      · simp [B, smoothStep, Real.smoothTransition.zero_of_nonpos u]
      · have v : 1 ≤ p := le_of_not_gt fun j => w ⟨by linarith, by linarith⟩
        simp [B, smoothStep, Real.smoothTransition.one_of_one_le v])
    (L := univ)
    (by
      intro p _ r
      by_cases e : B p = 0
      · have fr : (G p).GenericCriticalPoints S := by
          rcases mul_eq_zero.mp e with u|u
          · exact (start p u).symm ▸ a
          · exact (finish p (sub_eq_zero.mp u).symm).symm ▸ b
        exact ⟨(fr r).1.subset inter_subset_left, (fr r).2.mono_left inter_subset_left⟩
      simp [e])
    isOpen_univ (fun _ => trivial)
  have eq (p) (e : B p = 0) : H p = G p :=
    Graph.ext (funext fun x => (rel p x e).1)
      (num p).1 (num p).2.1 (num p).2.2
  exact ⟨_, sH, fun _ => fH _ trivial,
    (eq _ (by simp [B, smoothStep])).trans (start _ (by simp [smoothStep])),
    (eq _ (by simp [B,smoothStep])).trans (finish _ (by simp [smoothStep]))⟩

lemma genericCriticalPoints_make (g : Graph Y) (c : S.Countable) {a : Y.X → ℝ}
    (sa : ∀ x, SmoothAt Y R a x) (reg : ∀ x, a x = 0 → g.slope x ≠ 0)
    {U : Set (Y.X × ℝ)} (u : IsOpen U)
    (inU : ∀ x, (x, (g.height x).val) ∈ U) :
    ∃ h : Graph Y, h.GenericCriticalPoints S ∧ h.depth = g.depth ∧ h.timeWeight = g.timeWeight ∧
      h.depthWeight = g.depthWeight ∧
      (∀ x, a x = 0 → h.height x = g.height x ∧ h.slope x = g.slope x) ∧
      (∀ x, (x, (h.height x).val) ∈ U) := by
  let b := fun z : ℝ × Y.X => smoothStep (1 - z.1 * z.1) * a z.2
  have s (z) : SmoothAt (R.prod Y) R b z :=
    ((smoothAt_smoothStep _).comp ((smoothAt_const (B := R) (1 : ℝ)).sub
      (smoothAt_fst.mul smoothAt_fst))).mul ((sa _).comp smoothAt_snd)
  obtain ⟨H, _, f, num, rel, v⟩ := exists_generic_perturbation g.smoothly_const c s
    (by
      intro z
      contrapose!
      intro w
      have e : 1 - z.1 * z.1 ≤ 0 := by
        rcases le_total z.1 (-2) with l|l
        · nlinarith
        · have k : 2 < z.1 := lt_of_not_ge fun k => w ⟨l, k⟩
          nlinarith
      simp [b, smoothStep, Real.smoothTransition.zero_of_nonpos e])
    (L := {0})
    (by
      rintro p (rfl : p = 0) t
      have e : g.levelCriticalPoints t ∩ {x | b (0,x) = 0} = ∅ :=
        eq_empty_iff_forall_notMem.mpr fun x ⟨m, k⟩ =>
          reg _ (by simpa [b, smoothStep] using k) m.2
      simp only [e, finite_empty, empty_disjoint, true_and])
    (u.preimage ((continuous_snd.comp continuous_fst).prodMk continuous_snd))
    (fun _ => inU _)
  exact ⟨_, f (0 : ℝ) rfl, (num _).1, (num _).2.1, (num _).2.2,
    fun x m => rel _ _ (by simp [b,m]),fun x => v (0,x)⟩

end Graph

end

end OAI.Geometry.Skein.FramedInsertion

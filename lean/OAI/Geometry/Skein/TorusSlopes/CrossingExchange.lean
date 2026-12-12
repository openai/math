import OAI.Geometry.ExoticSphere.Diagram.RegionEmbedding
import OAI.Geometry.Skein.TorusSlopes.LayerIsotopies
import OAI.Geometry.Skein.TorusSlopes.LocalCrossing

/-!
Straightening the height profiles identifies a crossing and its two smoothings with framed slope
links.
-/

/-! Interpolate the height bump of the upper loop with a constant. -/

namespace OAI.Geometry.Skein.TorusSlopes.CrossingResolution

noncomputable section

set_option backward.isDefEq.respectTransparency false

open ExoticSphere.Charge.Collar Manifold.TorusGluing Manifold.Gluing Manifold.Cutting
open Manifold.Surface hiding logPolar
open ExoticSphere.Decomposition FramedFamily FramedCurve Set Function Filter _root_.Topology

private def spanLoop (f : ℝ × Circle → thickenedTorus.X) (t : ℝ) : Set thickenedTorus.X :=
  range fun z => f (t, z)

local instance : T2Space R.X := inferInstanceAs (T2Space ℝ)
local instance : T2Space smoothCircle.X := inferInstanceAs (T2Space Circle)

private def VerticalFraming (U : ℝ → Set thickenedTorus.X) :=
  RibbonFamily R thickenedTorus.toOpenManifold seg U (fun _ => verticalVector 1)

private lemma loop_flow (f : ℝ × Circle → thickenedTorus.X)
    (s : ∀ t ∈ seg, ∀ z, SmoothAt (R.prod smoothCircle) thickenedTorus.toOpenManifold f (t, z))
    (i : ∀ t ∈ seg, ∀ z, ImmersionAt smoothCircle smoothTorus (fun z => (f (t, z)).1) z)
    (j : ∀ t ∈ seg, Injective (fun z => (f (t, z)).1)) :
    VerticalFraming (spanLoop f) := by
  have mid (z : Circle) : InteriorPoint smoothCircle univ z := by
    have c : EmbeddedArc smoothCircle .loop id :=
      ⟨fun _ _ => localDiffeoAt_id.immersionAt, injOn_id _⟩
    have h := c.interiorPoint (x := z) (mem_univ _) (notMem_empty _)
    rwa [image_id] at h
  refine RibbonFamily.image (M := smoothCircle) (U := fun _ => univ) (f := f) ?_ ?_ ?_ ?_ ?_ ?_ ?_
    ?_
  · exact compact_seg.prod (isCompact_univ (X := Circle))
  · exact fun z _ => LocalFamilyParametrization.const (mid _)
  · exact fun z hz => s _ hz.1 _
  · rintro ⟨t, z⟩ ⟨ht, -⟩
    exact ImmersionAt.of_comp (B := thickenedTorus.toOpenManifold) (C := smoothTorus)
      (g := Prod.fst) (i t ht z) (s t ht z).slice smoothAt_fst
  · exact fun t ht _ _ _ _ e => j t ht (congrArg Prod.fst e)
  · exact fun _ _ => image_univ
  · rintro ⟨t, z⟩ hz
    exact along_vertical (s t hz.1 z).smoothGermWithin hz (smoothAt_const _).smoothGermWithin
  · rintro ⟨t, z⟩ ⟨ht, -⟩ v _ e
    have q : v = 0 := by
      apply (i t ht z).inj
      change derivAt _ smoothTorus (Prod.fst ∘ (fun z => f (t, z))) z v = _
      rw [map_zero, smoothAt_fst.d_comp (s t ht z).slice, d_fst]
      exact congrArg Prod.fst e
    rw [q, map_zero] at e
    exact zero_ne_one (α := ℝ) (congrArg Prod.snd e)

private lemma VerticalFraming.union {U V} (u : VerticalFraming U) (v : VerticalFraming V)
    (sep : ∀ t ∈ seg, Disjoint (U t) (V t)) :
    VerticalFraming (fun t => U t ∪ V t) := by
  let Z : Bool → ℝ → Set thickenedTorus.X
    | false => U
    | true => V
  rw [show (fun t => U t ∪ V t) = (fun t => ⋃ i, Z i t) by
    funext t; ext; simp [Z]]
  refine RibbonFamily.iUnion (P := R) (M := thickenedTorus.toOpenManifold) (U := Z) ?_ ?_
  · rintro (_|_)
    · exact u
    · exact v
  · rintro t ht (_|_) (_|_) e
    · exact (e rfl).elim
    · exact sep t ht
    · exact (sep t ht).symm
    · exact (e rfl).elim

private lemma VerticalFraming.fits {U} (h : VerticalFraming U) {i}
    (b : Ribbon thickenedTorus.toOpenManifold)
    (s : U 0 = curveSet i) (e : b.s = U 1)
    (v : ∀ x ∈ b.s, b.v x = verticalVector 1) :
    ∃ a, Fits i a ∧ a.Isotopic b := by
  obtain ⟨a, -, k⟩ := RibbonFamily.exists_smoothFamily h
  obtain ⟨s0, v0⟩ := k 0 seg_zero
  rw [← s0] at v0
  exact ⟨a 0, ⟨s0.trans s, v0⟩, Ribbon.isotopic h s0 v0 e v⟩

def low : FramedSlope where
  slope := firstSlope
  base := 1
  height := 0
  normalSpeed := 1
  primitive := primitive_firstSlope
  nonzero := one_ne_zero

def high : FramedSlope where
  slope := secondSlope
  base := 1
  height := ExoticSphere.AnnularWords.toBand (1/16)
  normalSpeed := 1
  primitive := primitive_secondSlope
  nonzero := one_ne_zero

lemma rises : CrossingResolution.low.height < CrossingResolution.high.height := by
  change 0 < (ExoticSphere.AnnularWords.toBand (1/16)).val
  rw [cast_safe (show (1/16 : ℝ) ∈ Band from ⟨by norm_num, by norm_num⟩)]
  norm_num

def pair :=
  CrossingResolution.low.link.union CrossingResolution.high.link
    (CrossingResolution.low.disjoint_of_height_ne rises.ne)

private def lower (w : ℝ × Circle) := CrossingResolution.low.point w.2

private lemma lower_eq (w) : lower w = ((w.2, 1), 0) := by
  simp [lower, CrossingResolution.low, FramedSlope.point, slopeMap_firstSlope]

private lemma lower_flow : VerticalFraming (spanLoop lower) := by
  have i :=
    chunk_run CrossingResolution.low.primitive CrossingResolution.low.base
      CrossingResolution.low.height
  exact loop_flow lower
    (fun _ _ _ => (i.reg _ (mem_univ _)).smoothAt.comp smoothAt_snd)
    (fun _ _ z => CrossingResolution.low.primitive.immersion_mul z CrossingResolution.low.base)
    (fun _ _ _ _ e => CrossingResolution.low.primitive.injective
      (mul_left_cancel (a := CrossingResolution.low.base) e))

private def heightInterpolation (w : ℝ × Circle) := (1-w.1)*periodicBump w.2 + w.1*(1/16)

private def upper (w : ℝ × Circle) : thickenedTorus.X :=
  ((1, w.2), ExoticSphere.AnnularWords.toBand (heightInterpolation w))

open scoped _root_.Manifold ContDiff

private lemma smooth_blend {f : Circle → ℝ} (hf : smoothCircle.atlas.SmoothMap R.atlas f) (c : ℝ) :
    (R.prod smoothCircle).atlas.SmoothMap R.atlas (fun w : ℝ × Circle => (1-w.1)*f w.2 +
        w.1*c) := by
  apply SmoothAt.global
  intro w
  have a := smoothAt_fst (A := R) (B := smoothCircle) (z := w)
  have b : SmoothAt (R.prod smoothCircle) R (f ∘ Prod.snd) w :=
    (smoothAt_of_global hf _).comp smoothAt_snd
  exact (((smoothAt_const (B := R) (1 : ℝ)).sub a).mul b).add (a.mul (smoothAt_const (B := R) c))

private lemma smooth_heightInterpolation :
    (R.prod smoothCircle).atlas.SmoothMap R.atlas heightInterpolation :=
  smooth_blend smooth_periodicBump _

private lemma heightInterpolation_band {t} (ht : t ∈ seg) (z) : heightInterpolation (t, z) ∈ Band :=
  convex_Ioo _ _ (show periodicBump z ∈ Ioo (-1) (1 : ℝ) by
    obtain ⟨l,r⟩ := periodicBump_bounds z; exact ⟨by linarith,by linarith⟩)
    (show (1 : ℝ)/16 ∈ Ioo (-1) 1 from ⟨by norm_num, by norm_num⟩)
    (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel _ _)

private lemma heightInterpolation_axis (t) : heightInterpolation (t, 1) = 1/16 := by
  simp only [heightInterpolation, periodicBump_one]; ring

private lemma upper_flow : VerticalFraming (spanLoop upper) := by
  apply loop_flow
  · intro t ht z
    exact ((smoothAt_const (B := smoothCircle) _).pair smoothAt_snd).pair
      ((safe_smoothAt (heightInterpolation_band ht z)).comp (smoothAt_of_global smooth_heightInterpolation _))
  · intro t ht z
    have i := primitive_secondSlope.immersion z
    rw [show slopeMap secondSlope = _ from funext slopeMap_secondSlope] at i
    exact i
  · exact fun _ _ _ _ e => congrArg Prod.snd e

private lemma sep (t) : Disjoint (spanLoop lower t) (spanLoop upper t) := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨x, rfl⟩ ⟨y, e⟩
  change upper (t, y) = lower (t, x) at e
  rw [lower_eq] at e
  obtain rfl : y = 1 := congrArg (Prod.snd ∘ Prod.fst) e
  have eh : ExoticSphere.AnnularWords.toBand (heightInterpolation (t, 1)) = 0 := congrArg Prod.snd e
  rw [heightInterpolation_axis] at eh
  exact rises.ne eh.symm

private lemma upper_start {u} (hu : |u| ≤ 1/2) : localChart (top u) = upper (0,spin u) := by
  simp only [localChart, top, Prod.map_apply, angleCoordinates, upper, heightInterpolation]
  rw [periodicBump_spin u hu,
    show (u + -u)/2 = 0 by ring,show (u - -u)/2 = u by ring,spin_zero]
  simp

private lemma lower_start (u) : localChart (bottom u) = lower (0, spin u) := by
  simp only [lower_eq, localChart, bottom, Prod.map_apply, angleCoordinates]
  rw [show (u+u)/2 = u by ring, show (u-u)/2 = 0 by ring, spin_zero, safe_zero]

lemma crossing : ∃ a, Fits 1 a ∧ a.Isotopic pair := by
  apply (lower_flow.union upper_flow (fun t _ => sep t)).fits
  · ext p
    constructor
    · rintro (⟨z,rfl⟩|⟨z,rfl⟩)
      · obtain ⟨u, hu, rfl⟩ := spin_cover_abs z
        exact ⟨bottom u, Or.inr ⟨u, hu, rfl⟩, lower_start u⟩
      · obtain ⟨u, hu, rfl⟩ := spin_cover_abs z
        exact ⟨top u, Or.inl ⟨u, hu, rfl⟩, upper_start hu⟩
    · rintro ⟨_, (⟨u,hu,rfl⟩|⟨u,hu,rfl⟩), rfl⟩
      · exact Or.inr ⟨_, (upper_start hu).symm⟩
      · exact Or.inl ⟨_, (lower_start u).symm⟩
  · have e : CrossingResolution.high.point = fun z => upper (1, z) := by
      funext z
      simp [FramedSlope.point, CrossingResolution.high, slopeMap_secondSlope, upper,
          heightInterpolation]
    rw [pair, Ribbon.union_s, CrossingResolution.low.link_s, CrossingResolution.high.link_s, e]; rfl
  · intro x hx
    rw [pair, Ribbon.union_s] at hx
    rw [pair]
    rcases hx with h|h
    · rw [Ribbon.union_left _ h, CrossingResolution.low.link_v h]; rfl
    · rw [Ribbon.union_right _ h, CrossingResolution.high.link_v h]; rfl

private def blend (w : ℝ × Circle) := (1-w.1)*periodicProfile w.2 + w.1*(1/2)

private lemma blend_bound {t} (ht : t ∈ seg) (z) : blend (t, z) ∈ Ioo 0 1 :=
  convex_Ioo _ _ (periodicProfile_bounds z)
    (show (1 : ℝ)/2 ∈ Ioo 0 1 from ⟨by norm_num, by norm_num⟩)
    (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel _ _)

private def mix (z : Angles) := (z.1*z.2, z.1/z.2)

private lemma localDiffeoAt_mix (z) : LocalDiffeoAt smoothTorus smoothTorus mix z := by
  have h := (Manifold.Orientation.TorusMap.signed 1 1 1 (-1) (by norm_num)).regular z
  rw [show mix = fun z => (z.1^(1 : ℤ)*z.2^(1 : ℤ), z.1^(1 : ℤ)*z.2^(-1 : ℤ)) by
    funext; simp [mix, div_eq_mul_inv]]
  exact h

private def line (w : ℝ × Circle) : Angles :=
  mix (w.2, spin (blend w / 2))

private lemma smoothAt_pair (w) :
    SmoothAt (R.prod smoothCircle) smoothTorus (fun w => (w.2, spin (blend w / 2))) w := by
  have b : SmoothAt (R.prod smoothCircle) R blend w :=
    smoothAt_of_global (smooth_blend smooth_periodicProfile _) _
  have hhalf : SmoothAt R R (fun x : ℝ => x/2) (blend w) :=
    LocalDiffeoAt.smoothAt ((Manifold.Orientation.positive_real (by fun_prop) (by intro; norm_num)).regular _)
  have q := (spin_here _).smoothAt.comp (hhalf.comp b)
  exact smoothAt_snd.pair q

private lemma immersion_line (t) (z) :
    ImmersionAt smoothCircle smoothTorus (fun z => line (t, z)) z := by
  have i : ImmersionAt smoothCircle smoothTorus (fun z => (z, spin (blend (t, z) / 2))) z :=
    ImmersionAt.of_comp (B := smoothTorus) (C := smoothCircle) (g := Prod.fst)
      (show ImmersionAt smoothCircle smoothCircle id z from localDiffeoAt_id.immersionAt)
      (smoothAt_pair (t, z)).slice smoothAt_fst
  exact (localDiffeoAt_mix _).immersionAt.comp i

private lemma ratio (w) : (line w).1 / (line w).2 = spin (blend w) := by
  let r := spin (blend w / 2)
  change w.2*r/(w.2/r) = _
  rw [div_div_eq_mul_div, mul_assoc, mul_comm w.2, mul_div_cancel_right]
  rw [show r*r = _ from (spin_add _ _).symm, add_halves]

private lemma injective_line {t} (ht : t ∈ seg) :
    Injective (fun z => line (t, z)) := by
  intro x y e
  obtain ⟨lx, rx⟩ := blend_bound ht x
  obtain ⟨ly, ry⟩ := blend_bound ht y
  change line (t, x) = line (t, y) at e
  have k : blend (t, x) = blend (t, y) :=
    spin_close (by rw [abs_lt]; constructor <;> linarith)
      (by rw [← ratio, ← ratio, e])
  rw [line, line, k] at e
  exact mul_right_cancel (congrArg Prod.fst e)

private def route (g : TorusMatrix) (w : ℝ × Circle) : thickenedTorus.X :=
  (g.act (line w), 0)

private lemma route_flow (g) : VerticalFraming (spanLoop (CrossingResolution.route g)) := by
  have h (p) : LocalDiffeoAt smoothTorus smoothTorus g.act p := g.isLocalDiffeomorph p
  apply loop_flow
  · intro t _ z
    have s : SmoothAt (R.prod smoothCircle) smoothTorus line (t, z) :=
      (localDiffeoAt_mix _).smoothAt.comp (smoothAt_pair _)
    exact ((h _).smoothAt.comp s).pair (smoothAt_const _)
  · exact fun t _ z => (h _).immersionAt.comp (immersion_line t z)
  · exact fun _ ht => g.diffeomorph.injective.comp (injective_line ht)

def resolvedSlope (g : TorusMatrix) : FramedSlope where
  slope := transform g (1, 1)
  base := g.act (spin (1/4), (spin (1/4))⁻¹)
  height := 0
  normalSpeed := 1
  primitive := (show Primitive (1, 1) from by unfold Primitive; decide).map _
  nonzero := one_ne_zero

private lemma route_end (g) :
    (resolvedSlope g).link.s = spanLoop (CrossingResolution.route g) 1 := by
  rw [FramedSlope.link_s]
  unfold spanLoop
  apply congrArg range
  funext z
  change (g.act _ * slopeMap (transform g _) z, 0) = _
  rw [slopeMap_move, ← send_mul]
  suffices (spin (1/4), (spin (1/4))⁻¹) * slopeMap (1, 1) z = line (1, z) by
    rw [this]; rfl
  norm_num [line, mix, blend, slopeMap, div_eq_mul_inv, mul_comm]

private lemma line_start {u} (h : |u| ≤ 1/2) :
    line (0, spin (u/2)) = angleCoordinates (u, smoothedAbs u) := by
  simp [line, mix, angleCoordinates, blend, periodicProfile_spin h, add_div, sub_div, spin_add,
      spin_sub]

private lemma line_start' {u} (h : |u| ≤ 1/2) :
    line (0, spin ((u+1)/2)) = angleCoordinates (u, -smoothedAbs u) := by
  rw [line, mix, angleCoordinates, show blend (0, spin ((u+1)/2)) = 1 - smoothedAbs u by
    simp [blend, periodicProfile_spin' h]]
  dsimp only
  rw [← spin_add, ← spin_sub,
    show (u+1)/2 + (1-smoothedAbs u)/2 = (u + -smoothedAbs u)/2+1 by ring,
    spin_period,show (u+1)/2 - (1-smoothedAbs u)/2 = (u - -smoothedAbs u)/2 by ring]

private lemma route_range (g) :
    spanLoop (CrossingResolution.route g) 0 =
      (fun u => ((g.act (angleCoordinates (u,smoothedAbs u)),0) : thickenedTorus.X)) '' {u | |u| ≤ 1/2} ∪
      (fun u => ((g.act (angleCoordinates (u,-smoothedAbs u)),0) : thickenedTorus.X)) '' {u | |u| ≤ 1/2} := by
  ext x
  constructor
  · rintro ⟨z, rfl⟩
    change CrossingResolution.route g (0, z) ∈ _
    obtain ⟨u,hu,rfl|rfl⟩ := spin_two z
    · rw [CrossingResolution.route, line_start hu]
      exact Or.inl ⟨u, hu, rfl⟩
    · rw [CrossingResolution.route, line_start' hu]
      exact Or.inr ⟨u, hu, rfl⟩
  · rintro (⟨u,hu,rfl⟩|⟨u,hu,rfl⟩)
    · exact ⟨spin (u/2), by dsimp only; rw [CrossingResolution.route, line_start hu]⟩
    · exact ⟨spin ((u+1)/2), by dsimp only; rw [CrossingResolution.route, line_start' hu]⟩

lemma smoothed : ∃ a, Fits 0 a ∧ a.Isotopic (resolvedSlope 1).link := by
  refine (route_flow 1).fits _ ?_ (route_end _) (fun _ h => FramedSlope.link_v _ h)
  rw [route_range, curveSet, path, image_union, ← image_comp, ← image_comp]
  have ca : localChart ∘ (curves 0).1 = fun u => (angleCoordinates (u, smoothedAbs u), 0) := by
    change localChart ∘ CrossingResolution.through 1 = _
    funext; simp [localChart, CrossingResolution.through, safe_zero]
  have cb : localChart ∘ (curves 0).2 = fun u => (angleCoordinates (u, -smoothedAbs u), 0) := by
    change localChart ∘ CrossingResolution.through (-1) = _
    funext; simp [localChart, CrossingResolution.through, safe_zero]
  rw [ca, cb]
  simp only [TorusMatrix.one_act]

private lemma swap (u v) :
    TorusMatrix.invertSecond.act (angleCoordinates (u, v)) = angleCoordinates (v, u) := by
  simp [TorusMatrix.act, TorusMatrix.invertSecond, angleCoordinates]
  rw [add_comm u, ← spin_neg, show -((u-v)/2) = (v-u)/2 by ring]
  exact ⟨rfl, rfl⟩

lemma turned : ∃ a, Fits 2 a ∧ a.Isotopic (resolvedSlope TorusMatrix.invertSecond).link := by
  refine (route_flow TorusMatrix.invertSecond).fits _ ?_ (route_end _)
    (fun _ h => FramedSlope.link_v _ h)
  rw [route_range, union_comm, curveSet, path, image_union, ← image_comp, ← image_comp]
  have ca : localChart ∘ (curves 2).1 = fun u => (angleCoordinates (-smoothedAbs u, u), 0) := by
    change localChart ∘ other (-1) = _
    funext; simp [localChart, other, safe_zero]
  have cb : localChart ∘ (curves 2).2 = fun u => (angleCoordinates (smoothedAbs u, u), 0) := by
    change localChart ∘ other 1 = _
    funext; simp [localChart, other, safe_zero]
  rw [ca, cb]
  simp only [swap]

end

end OAI.Geometry.Skein.TorusSlopes.CrossingResolution

namespace OAI.Geometry

noncomputable section

set_option backward.isDefEq.respectTransparency false

open ExoticSphere.Decomposition Skein.FramedFamily Skein.FramedCurve Set Function

namespace ExoticSphere.Diagram
open Manifold.Gluing

def Exchange (M : Manifold.Collars.OrientedManifold 3) (l c e : Ribbon M.toOpenManifold) : Prop :=
  ∃ t, Cut M.orientation t ∧ Ribbon.Isotopic (t 0) l ∧ Ribbon.Isotopic (t 1) c ∧
    Ribbon.Isotopic (t 2) e

namespace Exchange

variable {M N : Manifold.Collars.OrientedManifold 3}
variable {l c e l' c' e' : Ribbon M.toOpenManifold}

lemma move (h : Exchange M l c e)
    (hl : l.Isotopic l') (hc : c.Isotopic c') (he : e.Isotopic e') :
    Exchange M l' c' e' := by
  obtain ⟨t, k, a, b, d⟩ := h
  exact ⟨t, k, a.trans hl, b.trans hc, d.trans he⟩

private def regionEmbedding (f : Manifold.Collars.OrientedEmbedding M N) :
    RegionEmbedding M.orientation univ N.orientation where
  f := f.f
  positive _ _ := f.preservesOrientation.pointwise _
  inj := f.inj.injOn

lemma place (h : Exchange M l c e) (f : Manifold.Collars.OrientedEmbedding M N) :
    Exchange N (l.place f) (c.place f) (e.place f) := by
  obtain ⟨t, k, a, b, d⟩ := h
  exact ⟨fun i => (t i).place f, ((regionEmbedding f).cut k.any).cut,
    a.place f, b.place f, d.place f⟩

lemma place_apart (f : Manifold.Collars.OrientedEmbedding M N) {x : Ribbon M.toOpenManifold}
    {y : Ribbon N.toOpenManifold}
    (hy : Disjoint (range f.f) y.s) : Disjoint (x.place f).s y.s :=
  hy.mono_left (image_subset_range _ _)

private lemma spect_move {x y : Ribbon M.toOpenManifold} (h : x.Isotopic y)
    (f : Manifold.Collars.OrientedEmbedding M N) (s : Ribbon N.toOpenManifold)
    (hs : Disjoint (regionEmbedding f).area s.s) {dx dy} :
    Ribbon.Isotopic ((x.place f).union s dx) ((y.place f).union s dy) :=
  let h' : MotionIn univ x y := h.any.mono (fun _ _ => subset_univ _)
  (((regionEmbedding f).move h').union hs).isotopic

lemma place_union (h : Exchange M l c e) (f : Manifold.Collars.OrientedEmbedding M N)
    (s : Ribbon N.toOpenManifold)
    (hs : Disjoint (range f.f) s.s) :
    Exchange N ((l.place f).union s (place_apart f hs))
      ((c.place f).union s (place_apart f hs))
      ((e.place f).union s (place_apart f hs)) := by
  obtain ⟨t, k, a, b, d⟩ := h
  have hh : Disjoint (regionEmbedding f).area s.s :=
    hs.mono_left (image_subset_range _ _)
  exact ⟨fun i => ((t i).place f).union s (place_apart f hs),
    (((regionEmbedding f).cut k.any).union hh).cut,
    spect_move a f s hh, spect_move b f s hh, spect_move d f s hh⟩

end Exchange
end ExoticSphere.Diagram

namespace Skein.TorusSlopes
open ExoticSphere.Charge.Collar Manifold.TorusGluing ExoticSphere.Diagram

lemma FramedSlope.place_turn (t : TorusMatrix) (a : FramedSlope) :
    a.link.place (turn t) = (a.twisted t).link :=
  a.turn_link t

namespace CrossingResolution

lemma exchange :
    Exchange thickenedTorus (resolvedSlope 1).link pair
      (resolvedSlope TorusMatrix.invertSecond).link := by
  obtain ⟨x, hx, mx⟩ := smoothed
  obtain ⟨y, hy, my⟩ := crossing
  obtain ⟨z, hz, mz⟩ := turned
  refine ⟨![x, y, z], (shows ?_).stroke, mx, my, mz⟩
  intro i; fin_cases i
  · exact hx
  · exact hy
  · exact hz

private lemma before_of_height_lt {a b : FramedSlope} (h : a.height < b.height) :
    (OrderedSlopes.one a).Before (OrderedSlopes.one b) := by
  simpa [OrderedSlopes.Before, OrderedSlopes.one] using h

private lemma joined {a b : FramedSlope} (h : a.height < b.height) :
    ((OrderedSlopes.one a).join (OrderedSlopes.one b) (before_of_height_lt h)).link =
      a.link.union b.link (a.disjoint_of_height_ne h.ne) := by
  rw [OrderedSlopes.link_join]
  simp only [OrderedSlopes.link_one]

lemma slide_pair {a b c d : FramedSlope} (x : a.height < b.height) (y : c.height < d.height)
    (ac : a.slope = c.slope) (bd : b.slope = d.slope) :
    Ribbon.Isotopic (a.link.union b.link (a.disjoint_of_height_ne x.ne))
      (c.link.union d.link (c.disjoint_of_height_ne y.ne)) := by
  rw [← joined x, ← joined y]
  apply OrderedSlopes.slide_all
  change [a.slope, b.slope] = [c.slope, d.slope]
  rw [ac, bd]

lemma pair_turn {a b : FramedSlope} (h : a.height < b.height)
    (k : intersectionNumber b.slope a.slope = 1) :
    Ribbon.Isotopic (pair.place (turn (unimodularPair k))) (a.link.union b.link
        (a.disjoint_of_height_ne h.ne)) := by
  rw [pair, Ribbon.place_union]
  simp only [FramedSlope.place_turn]
  have lt :
      (CrossingResolution.low.twisted (unimodularPair k)).height <
        (CrossingResolution.high.twisted (unimodularPair k)).height := by
    change signedHeight _ _ < signedHeight _ _
    rw [signedHeight_id (det_unimodularPair k)]; exact rises
  exact slide_pair lt h (unimodularPair_firstSlope k) (unimodularPair_secondSlope k)

end CrossingResolution

open CrossingResolution in
theorem det_stroke (above below later earlier : FramedSlope)
    (h : intersectionNumber above.slope below.slope = 1) (lt : below.height < above.height)
    (hl : later.slope = below.slope + above.slope) (he : earlier.slope = below.slope -
        above.slope) :
    Exchange thickenedTorus later.link
      (below.link.union above.link (below.disjoint_of_height_ne lt.ne)) earlier.link := by
  apply (exchange.place (turn (unimodularPair h))).move
  · rw [FramedSlope.place_turn]
    apply FramedSlope.slide_all
    change transform _ (firstSlope + secondSlope) = _
    rw [hl, move_add, unimodularPair_firstSlope, unimodularPair_secondSlope]
  · exact pair_turn lt h
  · rw [FramedSlope.place_turn]
    apply FramedSlope.slide_all
    change transform _ (firstSlope - secondSlope) = _
    rw [he, move_sub, unimodularPair_firstSlope, unimodularPair_secondSlope]

theorem det_stroke_neg (above below later earlier : FramedSlope)
    (h : intersectionNumber above.slope below.slope = -1) (lt : below.height < above.height)
    (hl : later.slope = below.slope - above.slope) (he : earlier.slope = below.slope +
        above.slope) :
    Exchange thickenedTorus later.link
      (below.link.union above.link (below.disjoint_of_height_ne lt.ne)) earlier.link := by
  have k : intersectionNumber above.rev.slope below.slope = 1 := by
    change intersectionNumber (-above.slope) _ = _
    rw [meet_neg_left, h, neg_neg]
  have l : later.slope = below.slope + above.rev.slope :=
    hl.trans (sub_eq_add_neg ..)
  have e : earlier.slope = below.slope - above.rev.slope := by
    change _ = _ - -above.slope
    rw [he, sub_neg_eq_add]
  have out := det_stroke above.rev below later earlier k lt l e
  simp only [FramedSlope.link_rev] at out
  exact out

end Skein.TorusSlopes

end

end OAI.Geometry

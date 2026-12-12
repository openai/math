import OAI.Geometry.ExoticSphere.PageFibration.OrbitVelocity
import OAI.Geometry.ExoticSphere.PageFibration.PeripheralLobes

/-!
Disjoint lifted curves project to loops on the page with controlled height and framing.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace PageFibration
open Manifold.Gluing Manifold.TangentOrientation Manifold.Cutting
open Manifold.Surface hiding logPolar
open Set Function Filter _root_.Topology
open Skein.FramedFamily
open scoped ContDiff
open Manifold.PlanarMulticurve Manifold.PlanarMulticurve.PageCharts Pages.PlanarCurves
  Manifold.PlanarIsotopy Skein.FramedCurve

open PuncturedDisk

abbrev LiftedCurve := Set (Circle × ℂ)

def LiftedCurve.projection (s : LiftedCurve) : Set ℂ := Prod.snd '' s

def ProjectedLoop (s : LiftedCurve) :=
  ∃ g : Circle → Circle × ℂ, (∀ x, SmoothAt smoothCircle ambientCylinder g x) ∧
    EmbeddedArc ComplexPlane .loop (Prod.snd ∘ g) ∧ s = range g

local instance : T2Space ambientCylinder.X := inferInstanceAs (T2Space (Circle × ℂ))
local instance : T2Space ComplexPlane.X := inferInstanceAs (T2Space ℂ)

namespace ProjectedLoop
variable {s : LiftedCurve}

lemma of_smoothLoop (h : SmoothLoop ambientCylinder s) (i : InjOn Prod.snd s)
    (g : ∀ x ∈ s, ImmersedAlongCurve ambientCylinder ComplexPlane Prod.snd s x) :
      ProjectedLoop s := by
  obtain ⟨_, k, rfl⟩ := h
  exact ⟨_, fun x => (k.reg x trivial).smoothAt,
    immersedAlongCurve_chunk k (fun _ _ => smoothAt_snd) i g, rfl⟩

lemma proj_inj (h : ProjectedLoop s) : InjOn Prod.snd s := by
  obtain ⟨g, _, k, rfl⟩ := h
  rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ e
  exact congrArg _ (k.inj (x₁ := x) (x₂ := y) trivial trivial e)

lemma smoothJordanCurve (h : ProjectedLoop s) : SmoothJordanCurve s.projection := by
  obtain ⟨g, _, k, rfl⟩ := h
  rw [LiftedCurve.projection, ← range_comp]
  exact smoothJordanCurve_of_chunk k

lemma smoothAt (h : ProjectedLoop s) {n : ℕ} {A : OpenManifold n} {g : A.X → Circle × ℂ}
    (m : ∀ x, g x ∈ s) {x} (c : SmoothAt A ComplexPlane (Prod.snd ∘ g) x) :
    SmoothAt A ambientCylinder g x := by
  obtain ⟨p, v, k, rfl⟩ := h
  choose a f using m
  have e : p ∘ a = g := funext f
  subst g
  exact (v _).comp (peel_smoothAt (A := smoothCircle)
    (isCompact_univ (X := Circle))
    k.reg k.inj (fun _ => trivial) c)

end ProjectedLoop

lemma LiftedCurve.projection_mem {s : LiftedCurve} {x} (h : x ∈ s) : x.2 ∈ s.projection :=
  mem_image_of_mem _ h

/-- Height coefficient with positive orientation measured in the projected plane. Only need for
left-leg ("cone") behavior. -/
def WindingRatio (p : ℂ) (s : LiftedCurve) (k : ℝ) : Prop :=
  ∀ g : ℝ → Circle × ℂ, SimpleLoop g → g '' seg = s →
    ∀ d, Winding p (Prod.snd ∘ g) d → AngleChange (Prod.fst ∘ g) (k*d)

lemma WindingRatio.simpleLoop {p : ℂ} {g : ℝ → Circle × ℂ} {k d : ℝ}
    (h : SimpleLoop g) (w : Winding p (Prod.snd ∘ g) d)
    (a : AngleChange (Prod.fst ∘ g) (k*d)) : WindingRatio p (g '' seg) k := by
  intro f b eq c v
  obtain ⟨r, _, m⟩ := h.compare b eq.symm
  have ct : ContinuousOn (directionFrom p ∘ Prod.snd) (g '' seg) := by
    rintro _ ⟨t, ht, rfl⟩
    have n : (g t).2 - p ≠ 0 := sub_ne_zero.mpr fun e => w.avoids ⟨_, ht, e⟩
    exact ((smoothAt_unitDirection n).continuous.comp (f := fun x : Circle × ℂ => x.2 - p)
      (continuousAt_snd.sub continuousAt_const)).continuousWithinAt
  rw [v.angleChange.unique (m _ ct d w.angleChange), mul_left_comm]
  exact m _ continuous_fst.continuousOn _ a

lemma WindingRatio.zero {s : LiftedCurve} {u : Circle} (p : ℂ) (e : ∀ x ∈ s, x.1 = u) :
    WindingRatio p s 0 := by
  rintro g _ rfl _ _
  rw [zero_mul]
  exact (angleChange_const u).congr (fun x hx => (e (g x) (mem_image_of_mem _ hx)).symm)

structure BoundaryLoop (r : PuncturedDisk) where
  s : LiftedCurve
  port : BoundaryLabel
  projectedLoop : ProjectedLoop s
  enclosesBoundary : EnclosesBoundary r port s.projection

variable {r : PuncturedDisk}

abbrev BoundaryLoop.projection (v : BoundaryLoop r) := v.s.projection

structure LoopFamily (r : PuncturedDisk) where
  ι : Type
  [finite : Finite ι]
  component : ι → BoundaryLoop r
  sep : Pairwise (Disjoint on (fun i => (component i).projection))

attribute [instance] LoopFamily.finite
namespace LoopFamily
variable (F : LoopFamily r)

def supportUnion : LiftedCurve := ⋃ i, (F.component i).s

lemma mem {i x} (m : x ∈ (F.component i).s) : x ∈ F.supportUnion :=
  mem_iUnion.mpr ⟨i, m⟩

lemma disk {x} (m : x ∈ F.supportUnion) : x.2 ∈ r.disk := by
  obtain ⟨i, h⟩ := mem_iUnion.mp m
  exact (F.component i).enclosesBoundary.sub (LiftedCurve.projection_mem h)

lemma projection_sub (i : F.ι) : (F.component i).projection ⊆ F.supportUnion.projection :=
  image_mono (fun _ => F.mem)

def Within (s : ℝ) : Prop := F.supportUnion.projection ⊆ r.truncatedDisk s

abbrev leftComponents := {i : F.ι | (F.component i).port = some false}

def count := F.leftComponents.ncard

def Untwisted := ∀ i ∈ F.leftComponents, WindingRatio r.left (F.component i).s 0

def AtMostOneTwist :=
  F.Untwisted ∨ ∃ j ∈ F.leftComponents, WindingRatio r.left (F.component j).s (-1) ∧
  ∀ i ∈ F.leftComponents, i ≠ j →
    WindingRatio r.left (F.component i).s 0 ∧ (F.component i).projection ⊆
      innerRegion (F.component j).projection

def add (v : BoundaryLoop r) (d : Disjoint v.projection F.supportUnion.projection) :
    LoopFamily r where
  ι := Option F.ι
  component
    | none => v
    | some i => F.component i
  sep := by
    rintro (_|i) (_|j) h
    · exact (h rfl).elim
    · exact d.mono_right (F.projection_sub j)
    · exact d.symm.mono_left (F.projection_sub i)
    exact F.sep (fun e => h (congrArg some e))

variable {v : BoundaryLoop r} (d : Disjoint v.projection F.supportUnion.projection)

lemma supportUnion_add : (F.add v d).supportUnion = v.s ∪ F.supportUnion := by
  exact iUnion_option _

lemma count_add : (F.add v d).count = F.count + if v.port = some false then 1 else 0 := by

  let m : Set (Option F.ι) := (F.add v d).leftComponents
  have s : some '' F.leftComponents = m \ {none} := by
    ext (_|i)
    · simp
    simp; rfl
  have e : (m \ {none}).ncard = F.count := by
    rw [← s, ncard_image_of_injective _ (Option.some_injective _)]; rfl
  change m.ncard = F.count + if v.port = some false then 1 else 0
  split
  · rename_i h
    rw [← e]
    exact (ncard_sdiff_singleton_add_one (show none ∈ m from h)).symm
  · rename_i h
    rw [add_zero, ← e, sdiff_singleton_eq_self (show none ∉ m from h)]

lemma untwisted_add (f : F.Untwisted)
    (h : v.port = some false → WindingRatio r.left v.s 0) : (F.add v d).Untwisted := by
  rintro (_ | i) e
  · exact h e
  exact f i e

lemma atMostOneTwist_add (f : F.Untwisted) (h : v.port = some false)
    (k : WindingRatio r.left v.s (-1))
    (l : ∀ i ∈ F.leftComponents, (F.component i).projection ⊆ innerRegion v.projection) :
    (F.add v d).AtMostOneTwist := by
  right; refine ⟨none, h, k, ?_⟩
  rintro (_|i) e n
  · exact (n rfl).elim
  exact ⟨f i e, l i e⟩

lemma leftComponents_add_of_port (h : v.port ≠ some false) {P : BoundaryLoop r → Prop}
    (a : ∀ i ∈ F.leftComponents, P (F.component i)) :
    ∀ i ∈ (F.add v d).leftComponents, P ((F.add v d).component i) := by
  rintro (_|i) e
  · exact (h e).elim
  exact a i e

def union (G : LoopFamily r) (h : Disjoint F.supportUnion.projection G.supportUnion.projection) :
    LoopFamily r where
  ι := Sum F.ι G.ι
  component := Sum.elim F.component G.component
  sep := by
    rintro (i|i) (j|j) n
    · exact F.sep (fun e => n (congrArg Sum.inl e))
    · exact h.mono (F.projection_sub i) (G.projection_sub j)
    · exact h.symm.mono (G.projection_sub i) (F.projection_sub j)
    · exact G.sep (fun e => n (congrArg Sum.inr e))

lemma supportUnion_union (G : LoopFamily r) (h : Disjoint F.supportUnion.projection
      G.supportUnion.projection) :
    (F.union G h).supportUnion = F.supportUnion ∪ G.supportUnion :=
  iUnion_sum

end LoopFamily

variable {W : Manifold.Collars.OrientedManifold 3} {Z : SeamCoordinates W} {k : Bool}

def FrameAgrees (m : TorusChart Z r) (a : Ribbon W.toOpenManifold) (s : LiftedCurve) : Prop :=
  ∀ x ∈ s, a.v (m.raw x) = m.normalVector x

def DecomposesIntoLoops (A : PairedCharts k Z) (a : Ribbon W.toOpenManifold) : Prop :=
  ∃ σ ∈ Icc (-1 : ℝ) 1, ∃ (F : LoopFamily leftProduct) (G : LoopFamily (rightModel k)),
    F.Within σ ∧ G.Within σ ∧
    a.s = ((A.torusChart false).raw '' F.supportUnion ∪ (A.torusChart true).raw '' G.supportUnion) ∧
    ((G.AtMostOneTwist ∧ FrameAgrees (A.torusChart false) a F.supportUnion ∧
          FrameAgrees (A.torusChart true) a G.supportUnion)
      ∨ Odd G.count)

lemma TorusChart.projectedLoop (m : TorusChart Z r) (a : Ribbon W.toOpenManifold)
    {g : ℝ → Circle × ℂ} (c : ContinuousOn g seg) (e : g 0 = g 1)
    (p : SimpleLoop (Prod.snd ∘ g))
    (u : MapsTo m.raw (g '' seg) a.s)
    (d : MapsTo Prod.snd (g '' seg) r.disk)
    (h : ∀ x ∈ g '' seg, ImmersedAlongCurve ambientCylinder ComplexPlane Prod.snd (g '' seg) x) :
    ProjectedLoop (g '' seg) := by
  have f : SimpleLoop g := ⟨c, e, fun _ hx _ hy l => p.simple hx hy (congrArg Prod.snd l)⟩
  refine ProjectedLoop.of_smoothLoop (f.occurs (fun x hx =>
    LocalDiffeoAt.immersionAt (m.pos x.1 (d hx)).regular)
    (fun _ x _ y => m.inj (d x) (d y)) u) ?_ h
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ l
  rcases p.simple hx hy l with rfl|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rfl
  · exact e
  exact e.symm

end PageFibration

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace PageFibration
open Manifold.Gluing Manifold.TangentOrientation Manifold.Cutting
open Manifold.Surface hiding logPolar
open Set Function Filter _root_.Topology
open Skein.FramedFamily
open scoped ContDiff
open Manifold.PlanarMulticurve Manifold.PlanarMulticurve.PageCharts Pages.PlanarCurves
  Manifold.PlanarIsotopy Skein.FramedCurve

open Metric PuncturedDisk

structure Offsets where
  δ : ℝ
  bound : δ ∈ Ioc (0 : ℝ) 1
  D : Bool × Bool → Set ℝ
  small : ∀ i, D i ⊆ Ioo 0 (δ/4)
  finite : ∀ i, (D i).Finite
  sep : Pairwise (Disjoint on D)

namespace Offsets
variable (E : Offsets) {k b : Bool}

def page (M : PageCharts) := M.peripheralCircles E.D

abbrev CircleIndex (b : Bool) := Σ i : Bool, E.D (b, i)

def modelCircle (j : E.CircleIndex b) := sphere (pole j.1) j.2

def circleUnion (b : Bool) := ⋃ j : E.CircleIndex b, E.modelCircle j

lemma trim : ∀ i, E.D i ⊆ Ioo 0 1 := fun i =>
  (E.small i).trans (Ioo_subset_Ioo le_rfl (by linarith [E.bound.2]))

lemma exists_with_counts (h : Bool × Bool → ℕ) {δ : ℝ} (d : δ ∈ Ioc (0 : ℝ) 1) :
    ∃ E : Offsets, E.δ = δ ∧ ∀ i, (E.D i).ncard = h i := by
  obtain ⟨D, s, f, c, p⟩ := separate_points h (Ioo_infinite (show 0 < δ/4 by linarith [d.1]))
  exact ⟨⟨δ, d, D, s, f, p⟩, rfl, c⟩

lemma finite_circleIndex (b) : Finite (E.CircleIndex b) := by
  have : ∀ i, Finite (E.D (b, i)) := fun i => (E.finite _).to_subtype
  infer_instance

lemma short (j : E.CircleIndex b) : (j.2 : ℝ) ∈ Ioo (0 : ℝ) (1/2) :=
  Ioo_subset_Ioo le_rfl (by linarith [E.bound.2]) (E.small _ j.2.property)

lemma circleIndex_inj : Injective (fun j : E.CircleIndex b => (j.2 : ℝ)) := by
  rintro ⟨i, x, u⟩ ⟨l, y, v⟩ (e : x = y)
  subst y
  by_cases e : i = l
  · subst l; rfl
  exact False.elim (disjoint_left.mp (E.sep (fun g => e (congrArg Prod.snd g))) u v)

lemma modelCircle_near (j : E.CircleIndex b) : E.modelCircle j ⊆ ball (pole j.1) (E.δ/4) :=
  fun _ h => (mem_sphere.mp h).trans_lt ((E.small _ j.2.property).2)

lemma page_eq (M : PageCharts) : E.page M = ⋃ b, M.map b '' E.circleUnion b := by
  have bud (b) (j : E.CircleIndex b) :
      M.map b '' E.modelCircle j = M.endCircle (b, j.1) j.2 := by
    rw [← levelCircle_endCircle _ _ _ (E.short j).1, levelCircle, PuncturedDisk.center, pc_hole]; rfl
  simp [circleUnion, image_iUnion, bud, Offsets.page, peripheralCircles, CircleIndex, iUnion_sigma]

  ext; simp [Prod.exists]

lemma near (b : Bool) : E.circleUnion b ⊆ ⋃ i, ball (pole i) (E.δ/4) :=
  iUnion_subset fun j => (E.modelCircle_near j).trans (subset_iUnion
      (fun i => ball (pole i) (E.δ / 4)) j.1)

lemma bound_norm {x} (hx : x ∈ E.circleUnion b) : ‖x‖ ∈ Ioo (1/2 : ℝ) 2 := by
  obtain ⟨i, h⟩ := mem_iUnion.mp (E.near b hx)
  rw [mem_ball, dist_eq_norm] at h
  have l := abs_norm_sub_norm_le x (pole i)
  rw [norm_pole, abs_le] at l
  constructor <;> linarith [E.bound.2]

lemma twicePuncturedDisk (b) : E.circleUnion b ⊆ PageCharts.twicePuncturedDisk := by
  apply iUnion_subset
  intro j
  have lob :=
    levelCircle_enclosesBoundary (r := PuncturedDisk.leftProduct) (l := some j.1) (E.short j)
  exact lob.sub

lemma regular (r : PuncturedDisk) (b) : E.circleUnion b ⊆ r.regular :=
  fun _ h => ⟨E.twicePuncturedDisk _ h, fun _ =>
    norm_pos_iff.mp (lt_trans (by norm_num) (E.bound_norm h).1)⟩

lemma sign_fixed {i j : E.CircleIndex b} {x y : ℂ} (hx : x ∈ E.modelCircle i)
    (hy : y ∈ E.modelCircle j)
    (e : x = y ∨ x = -y) : i = j ∧ x = y := by
  rcases e with rfl|rfl
  · exact ⟨E.circleIndex_inj (levelCircle_eq_of (r := PuncturedDisk.leftProduct) (l := some i.1)
          (l' := some j.1)
      (E.short i) (E.short j) hx hy).2, rfl⟩
  have p : dist (-y) (pole (!j.1)) = j.2 := by
    rw [show pole (!j.1) = -pole j.1 by cases j.1 <;> simp [pole], dist_neg_neg]
    exact mem_sphere.mp hy
  obtain ⟨a, c⟩ :=
    levelCircle_eq_of (r := PuncturedDisk.leftProduct) (l := some i.1) (l' := some (!j.1))
    (E.short i) (E.short j) hx p
  obtain rfl := E.circleIndex_inj (a₁ := i) (a₂ := j) c
  cases i.1 <;> simp at a

lemma baseMap_fixed (r : PuncturedDisk) {i j : E.CircleIndex b} {x y : ℂ}
    (hx : x ∈ E.modelCircle i) (hy : y ∈ E.modelCircle j)
    (e : r.baseMap x = r.baseMap y) : i = j ∧ x = y := by
  apply E.sign_fixed hx hy
  unfold baseMap at e
  split at e
  · exact sq_eq_sq_iff_eq_or_eq_neg.mp e
  exact Or.inl e

end Offsets

lemma projectedLoop_lift {W : Manifold.Collars.OrientedManifold 3} {Z : SeamCoordinates W} {k b}
    (A : PairedCharts k Z)
    {s : Set ℂ} (h : SmoothJordanCurve s)
    (d : s ⊆ (part k b).regular) (j : InjOn (part k b).baseMap s) :
    ProjectedLoop (A.liftPoint b '' s) := by
  obtain ⟨f, g, rfl⟩ := h.exists_loop
  have t x := d (mem_range_self x)
  refine ⟨_, fun x => (A.lift_smoothAt (t x)).comp (g.reg x trivial).smoothAt, ?_,
      (range_comp ..).symm⟩
  exact ⟨fun x hx => (baseMap_localDiffeoAt (t x)).immersionAt.comp (g.reg x hx),
    j.comp g.inj (fun _ _ => mem_range_self _)⟩

lemma projection_lift {W : Manifold.Collars.OrientedManifold 3} {Z : SeamCoordinates W} {k}
    (A : PairedCharts k Z) (b) (s : Set ℂ) :
    LiftedCurve.projection (A.liftPoint b '' s) = (part k b).baseMap '' s := by
  rw [LiftedCurve.projection, ← image_comp]; rfl

namespace Offsets
variable {k b : Bool} (E : Offsets)

private lemma square_modelCircle (j : E.CircleIndex b) :
    rightCable.hole true ∈ innerRegion (rightCable.baseMap '' E.modelCircle j) ∧
      rightCable.hole false ∉ innerRegion (rightCable.baseMap '' E.modelCircle j) := by
  have n : pole j.1 ^ 2 = 1 := by cases j.1 <;> norm_num [pole]
  have nz (x : ℂ) (h : dist x (pole j.1) < 1) : x ≠ 0 := by
    rintro rfl
    simp [norm_pole] at h
  have s := E.short j

  have i : InjOn rightCable.baseMap (ball (pole j.1) 1) := by
    intro x hx y hy e
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (show x ^ 2 = y ^ 2 from e) with h|rfl
    · exact h
    rw [mem_ball, dist_eq_norm] at hx hy
    have l := norm_add_le (-y - pole j.1) (y - pole j.1)
    rw [show _ + _ = -(2 * pole j.1) by ring, norm_neg, norm_mul,
      norm_pole, Complex.norm_ofNat] at l
    linarith
  have h : (j.2 : ℝ) < 1 := s.2.trans (by norm_num)
  rw [modelCircle, ← innerRegion_image (f := rightCable.baseMap) isOpen_ball
      (fun x hx => (square_pos (nz x hx)).regular)
    i (sphere_smoothJordanCurve (pole j.1) s.1) (by rw [sphere_closedRegion _ s.1]; exact closedBall_subset_ball h),
    sphere_innerRegion _ s.1]
  refine ⟨⟨_, mem_ball_self s.1, n⟩, ?_⟩
  rintro ⟨x, hx, e⟩
  exact pow_ne_zero 2 (nz x ((mem_ball.mp hx).trans h)) e

def chartSide (r : PuncturedDisk) (j : E.CircleIndex b) : Bool :=
  if r = rightCable then true else j.1

private lemma port_test (r : PuncturedDisk) (j : E.CircleIndex b) (i : Bool) :
    r.hole i ∈ innerRegion (r.baseMap '' E.modelCircle j) ↔ E.chartSide r j = i := by
  cases r with
  | rightCable =>
    cases i
    · exact iff_of_false (E.square_modelCircle j).2 (by change true ≠ false; decide)
    · exact iff_of_true (E.square_modelCircle j).1 rfl
  | leftProduct | rightProduct =>
    change leftProduct.hole i ∈ innerRegion (id '' _) ↔ _
    rw [image_id]
    have lob :=
      levelCircle_enclosesBoundary (r := PuncturedDisk.leftProduct) (l := some j.1) (E.short j)
    exact (lob.test i).trans (by change _ ↔ j.1 = i; simp)

private lemma port_near (r : PuncturedDisk) (j : E.CircleIndex b) {x} (h : x ∈ E.modelCircle j) :
    r.baseMap x ∈ ball (r.hole (E.chartSide r j)) E.δ := by
  have n := mem_ball.mp (E.modelCircle_near j h)
  cases r with
  | leftProduct | rightProduct =>
    exact n.trans (by linarith [E.bound.1])
  | rightCable =>
    change dist (x^2) 1 < _
    rw [dist_eq_norm,← show pole j.1 ^ 2 = 1 by cases j.1 <;> norm_num [pole],
      sq_sub_sq, norm_mul]
    have v := norm_add_le x (pole j.1)
    rw [norm_pole] at v
    rw [dist_eq_norm] at n
    have t := (E.bound_norm (mem_iUnion_of_mem j h)).2
    exact (mul_lt_mul_of_nonneg_of_pos (by linarith : ‖x + pole j.1‖ < 4)
      n.le (norm_nonneg _) (by linarith [E.bound.1])).trans_eq (by ring)

variable {W : Manifold.Collars.OrientedManifold 3} {Z : SeamCoordinates W} (A : PairedCharts k Z)

private lemma projectedLoop (j : E.CircleIndex b) :
    ProjectedLoop (A.liftPoint b '' E.modelCircle j) :=
  projectedLoop_lift _ (sphere_smoothJordanCurve _ (E.short j).1)
    (fun _ h => E.regular _ _ (mem_iUnion_of_mem j h))
    (fun _ hx _ hy e => (E.baseMap_fixed _ hx hy e).2)

def liftedCircle (j : E.CircleIndex b) : BoundaryLoop (part k b) where
  s := A.liftPoint b '' E.modelCircle j
  port := some (E.chartSide (part k b) j)
  projectedLoop := E.projectedLoop A j
  enclosesBoundary := by
    refine ⟨(E.projectedLoop A j).smoothJordanCurve, ?_, ?_⟩
    · rw [projection_lift]
      rintro _ ⟨_, h, rfl⟩
      exact baseMap_disk (E.regular _ _ (mem_iUnion_of_mem j h))
    · intro i
      rw [projection_lift, port_test]
      simp

def loopFamily (b : Bool) : LoopFamily (part k b) where
  ι := E.CircleIndex b
  finite := E.finite_circleIndex b
  component := E.liftedCircle A
  sep := by
    intro i j n
    change Disjoint (LiftedCurve.projection (_ '' _)) (LiftedCurve.projection (_ '' _))
    rw [projection_lift, projection_lift]
    apply disjoint_left.mpr
    rintro _ ⟨x, h, rfl⟩ ⟨y, g, e⟩
    exact n (E.baseMap_fixed _ h g e.symm).1

lemma supportUnion (b) : (E.loopFamily A b).supportUnion = A.liftPoint b '' E.circleUnion b :=
  (image_iUnion ..).symm

lemma loopFamily_near (j : (E.loopFamily A b).ι) {i : Bool}
    (p : ((E.loopFamily A b).component j).port = some i) :
    ((E.loopFamily A b).component j).projection ⊆ ball ((part k b).hole i) E.δ := by
  change LiftedCurve.projection (A.liftPoint b '' E.modelCircle j) ⊆ _
  obtain rfl := Option.some.inj p
  rw [projection_lift]
  exact image_subset_iff.mpr (fun _ h => E.port_near _ _ h)

lemma supportUnion_near (b) :
    (E.loopFamily A b).supportUnion.projection ⊆ ⋃ i, ball ((part k b).hole i) E.δ := by
  rintro _ ⟨x, h, rfl⟩
  obtain ⟨j, u⟩ := mem_iUnion.mp h
  exact mem_iUnion.mpr ⟨_, E.loopFamily_near A j rfl (LiftedCurve.projection_mem u)⟩

lemma within (b) {s} (hs : s ∈ wide) : (E.loopFamily A b).Within s := by
  rintro _ ⟨x, h, rfl⟩
  refine ⟨(E.loopFamily A b).disk h, mem_ball_zero_iff.mpr ?_⟩
  obtain ⟨i, m⟩ := mem_iUnion.mp (E.supportUnion_near A b (LiftedCurve.projection_mem h))
  exact ((part k b).norm_lt_two_of_mem_hole (ball_subset_ball E.bound.2 m)).trans
    (lt_trans (by norm_num) ((part k b).rad_hi hs))

lemma free : (E.loopFamily A true).Untwisted := by
  intro j m
  cases k
  · cases (show some true = some false from m)
  apply WindingRatio.zero (u := 1)
  rintro _ ⟨x, _, rfl⟩; rfl

lemma count : (E.loopFamily A true).count = if k then (E.D (true, false)).ncard else 0 := by
  cases k
  · have h : (E.loopFamily A true).leftComponents = ∅ :=
      eq_empty_iff_forall_notMem.mpr (fun _ m => by
      cases (show some true = some false from m))
    rw [LoopFamily.count, h, ncard_empty]; rfl
  let f (j : (E.loopFamily A true).ι) := ((show E.CircleIndex true from j).2 : ℝ)
  have eq : f '' (E.loopFamily A true).leftComponents = E.D (true, false) := by
    apply Subset.antisymm
    · rintro _ ⟨⟨i, x⟩, h, rfl⟩
      obtain rfl : i = false := Option.some.inj h
      exact x.property
    · exact fun x hx => ⟨⟨false, x, hx⟩, rfl, rfl⟩
  rw [← eq, ncard_image_of_injective _ (show Injective f from E.circleIndex_inj)]; rfl

end Offsets

variable {k b : Bool} {W : Manifold.Collars.OrientedManifold 3} {Z : SeamCoordinates W}
  (A : PairedCharts k Z) (D : PageSection Z)

def PageSection.zero (D : PageSection Z) (p : ℂ) := D.f (0, p)

lemma lift_image {s : Set ℂ} (h : s ⊆ (part k b).regular) :
    (A.torusChart b).raw '' (A.liftPoint b '' s) =
      D.zero '' ((A.sectionCharts D).M.map b '' s) := by
  rw [← image_comp, ← image_comp]
  exact EqOn.image_eq (fun _ x => A.lift_mark D (h x))

def SectionFrameAgrees (a : Cutoff) (L : Ribbon W.toOpenManifold) (s : Set ℂ) :=
  ∀ p ∈ s, L.v (D.zero p) = (A.sectionCharts D).sectionNormal a p

lemma lift_frameAgrees {a : Cutoff} (ha : a.c = (rightModel k).coverDegree)
    {s : Set ℂ} (h : s ⊆ (part k b).regular)
    (ready : ∀ z ∈ s, a.q (heightOfRadius b ‖z‖) = (part k b).pace)
    {L} (w : SectionFrameAgrees A D a L ((A.sectionCharts D).M.map b '' s)) :
    FrameAgrees (A.torusChart b) L (A.liftPoint b '' s) := by
  rintro _ ⟨z, hz, rfl⟩
  rw [A.lift_mark D (h hz), A.lift_sectionNormal D a ha (h hz) (ready z hz)]
  exact w _ (mem_image_of_mem _ hz)

namespace Offsets

lemma image (E : Offsets) :
    (⋃ b, (A.torusChart b).raw '' (E.loopFamily A b).supportUnion) =
      D.zero '' E.page (A.sectionCharts D).M := by
  rw [page_eq, image_iUnion]
  exact iUnion_congr fun b => by rw [supportUnion,lift_image A D (E.regular _ _)]

lemma far (E : Offsets) {x} (m : x ∈ E.circleUnion b) :
    if b then 4 < heightOfRadius b ‖x‖ else heightOfRadius b ‖x‖ < -4 := by
  have h := (E.bound_norm m).2
  cases b <;> simp only [heightOfRadius, Bool.false_eq_true,↓reduceIte]
  · linarith
  rw [max_eq_right (by linarith : ‖x‖ ≤ 10)]
  norm_num

lemma page_far (E : Offsets) (M : PageCharts) {p} (h : p ∈ E.page M) :
    M.height p ∉ Icc (-4 : ℝ) 4 := by
  rw [page_eq] at h
  obtain ⟨b, x, m, rfl⟩ := mem_iUnion.mp h
  rw [M.height_map _ (E.twicePuncturedDisk _ m)]
  have := E.far m
  split at this
  · exact fun n => this.not_ge n.2
  exact fun n => this.not_ge n.1

lemma frameAgrees (E : Offsets) {a : Cutoff} (ha : a.c = (rightModel k).coverDegree)
    {L} (w : SectionFrameAgrees A D a L (E.page (A.sectionCharts D).M)) (b) :
    FrameAgrees (A.torusChart b) L (E.loopFamily A b).supportUnion := by
  rw [page_eq] at w
  rw [supportUnion]
  refine lift_frameAgrees A D ha (E.regular _ _) ?_
    (fun p hp => w p (mem_iUnion.mpr ⟨b, hp⟩))
  intro z m
  have h := E.far m
  rw [pace, part_side]
  split
  · apply a.right; rw [ite_eq_left (by assumption)] at h; linarith
  · apply a.left; rw [ite_eq_right (by assumption)] at h; linarith

end Offsets
end PageFibration

end

end OAI.Geometry.ExoticSphere

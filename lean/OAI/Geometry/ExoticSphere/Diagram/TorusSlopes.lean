import OAI.Geometry.ExoticSphere.Diagram.GenericPerturbation
import OAI.Geometry.ExoticSphere.Diagram.HoopContraction
import OAI.Geometry.ExoticSphere.Diagram.SkeinInduction
import OAI.Geometry.ExoticSphere.PageFibration.AngularCoordinates

/-!
Helical covers straighten simple torus loops. Stacks of slope curves then generate the torus skein
by local exchanges and hoop removal.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
namespace Diagram
open Manifold.Gluing Manifold.TangentOrientation Manifold.Cutting
open Set Function Filter
open Skein.FramedFamily Decomposition Skein.FramedCurve
open scoped _root_.Manifold ContDiff _root_.Topology

open Manifold.TorusGluing
open Manifold.Surface hiding logPolar
open Skein.TorusSlopes Manifold.PlanarIsotopy HoopContraction

namespace TorusCover

abbrev baseTorus := smoothCircle.prod smoothCircle

open Skein.FramedCurve (spin)
open Charge.Collar

variable (t : TorusMatrix)

def unwind (z : ℂ) : Circle × Circle := t.act (polarAngle z, spin ‖z‖)

lemma unwind_here {z} (h : z ∈ HoopContraction.puncturedPlane) :
    Skein.FramedFamily.LocalDiffeoAt ComplexPlane baseTorus (unwind t) z := by
  have h := localDiffeoAt_partialDiffeo polar.symm h
  exact (localDiffeoAt_diffeo (A := baseTorus) (B := baseTorus) t.diffeomorph _).comp
    ((localDiffeoAt_id.prod (spin_here _)).comp (f := polar.symm) h)

lemma unwind_eq {z w} (n : ‖(z : ℂ)‖ = ‖(w : ℂ)‖)
    (e : unwind t z = unwind t w) : z = w := by
  have b : polarAngle z = polarAngle w := congrArg Prod.fst (t.diffeomorph.injective e)
  exact (polarPoint_polarAngle z).symm.trans ((congr (congrArg polarPoint b) n).trans
      (polarPoint_polarAngle w))

lemma unwind_wave {r : ℝ} (hr : 0 < r) :
    ∃ p : TorusLabel, Primitive p ∧ ∃ a : Circle × Circle,
      unwind t '' circle r = range (fun z : Circle => a * slopeMap p z) := by
  let s := spin r
  let a := (s ^ t.b, s ^ t.d)
  refine ⟨transform t firstSlope, primitive_firstSlope.map _, a, ?_⟩
  have eq {z} (m : z ∈ circle r) :
      unwind t z = a * slopeMap (transform t firstSlope) (polarAngle z) := by
    rw [unwind, m, move_firstSlope, mul_comm]
    rfl
  apply subset_antisymm
  · exact image_subset_iff.mpr fun _ m => ⟨_, (eq m).symm⟩
  · rintro _ ⟨x, rfl⟩
    have m := polarPoint_norm x hr.le
    exact ⟨_, m, (eq m).trans (by rw [polarAngle_polarPoint x hr])⟩

open PageFibration

private lemma sweep {F : Circle → Circle} (c : Continuous F) :
    ∃ i : ℤ, AngleChange (F ∘ spin) i := by
  obtain ⟨_, h⟩ := has_angleChange (c.comp spin_cont).continuousOn
  obtain ⟨i, rfl⟩ := h.int (by simp [PageFibration.spin_zero, spin_one])
  exact ⟨i, h⟩

private lemma pos_lift {F : Circle → Circle} (h : AngleChange (F ∘ spin) 0) :
    ∃ f : Circle → ℝ, Continuous f ∧ (∀ x, 0 < f x) ∧ ∀ x, spin (f x) = F x := by
  obtain ⟨_, c, e, r⟩ := h
  obtain ⟨g, k, q⟩ := as_circle c (sub_eq_zero.mp r).symm
  obtain ⟨b, w⟩ := (isCompact_range k).bddBelow
  obtain ⟨i, l⟩ := exists_int_lt b
  refine ⟨_, k.sub continuous_const,
    fun x => sub_pos.mpr (l.trans_le (w (mem_range_self x))), ?_⟩
  intro x
  rw [Pi.sub_apply, PageFibration.spin_sub, spin_int, div_one]
  obtain ⟨t, m, rfl⟩ : x ∈ spin '' seg := spin_seg.symm ▸ mem_univ x
  exact (e m).trans (congrArg spin (q m)) |>.symm

private lemma unwind_lift {F : Circle → Circle × Circle} (c : Continuous F) :
    ∃ t g, Continuous g ∧ (∀ x, g x ∈ HoopContraction.puncturedPlane) ∧ unwind t ∘ g = F := by
  obtain ⟨i, h⟩ := sweep c.fst
  obtain ⟨j, k⟩ := sweep c.snd
  obtain ⟨p, hp, n, m⟩ := multiple (i, j)
  obtain ⟨t, _, e⟩ := hp.turn
  let G := t⁻¹.act ∘ F
  have v : AngleChange ((Prod.snd ∘ G) ∘ spin) 0 := by
    have z : ((transform t⁻¹ (i, j)).2 : ℝ) = 0 := by
      rw [m, move_nsmul, ← e, move_inv]
      simp [firstSlope]
    rw [←z]
    dsimp only [transform]; push_cast
    exact (h.zpow t⁻¹.c).mul (k.zpow t⁻¹.d)
  obtain ⟨f, q, r, b⟩ := pos_lift v
  have cg : Continuous G := t⁻¹.diffeomorph.continuous.comp c
  refine ⟨t, fun x => polarPoint (G x).1 (f x), ?_, fun x => ?_, funext fun x => ?_⟩
  · exact q.smul (continuous_subtype_val.comp cg.fst)
  · exact norm_pos_iff.mp ((polarPoint_norm _ (r x).le).symm ▸ r x)
  · rw [comp_apply, unwind, polarAngle_polarPoint _ (r x), polarPoint_norm _ (r x).le, b]
    exact t.act_inv _

lemma exists_hoop_lift {F : Circle → Circle × Circle} (h : EmbeddedArc baseTorus .loop F) :
    ∃ t s, SmoothJordanCurve s ∧ s ⊆ HoopContraction.puncturedPlane ∧ InjOn (unwind t) s ∧
      unwind t '' s = range F := by
  obtain ⟨t, g, c, o, rfl⟩ := unwind_lift (F := F) (continuousOn_univ.mp h.ct)
  have j := injOn_univ.mp h.inj
  have b : EmbeddedArc ComplexPlane .loop g := by
    refine ⟨fun x m => ?_, j.of_comp.injOn⟩
    have d := unwind_here t (o x)
    have r :=
      (d.localDiffeoAt_inv.immersionAt.comp (A := smoothCircle) (B := baseTorus) (C := ComplexPlane)
          (x := x) (f := unwind t ∘ g) (h.reg x m))
    exact r.congr
      (d.left.comp_tendsto c.continuousAt)
  refine ⟨t, _, smoothJordanCurve_of_chunk b, range_subset_iff.mpr o, ?_, (range_comp ..).symm⟩
  rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ e
  exact congrArg g (j e)

end TorusCover
end Diagram

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
namespace Diagram
open Manifold.Gluing Manifold.TangentOrientation Manifold.Cutting
open Set Function Filter
open Skein.FramedFamily Decomposition Skein.FramedCurve
open scoped _root_.Manifold ContDiff _root_.Topology

open Manifold.TorusGluing Manifold.Surface
open Skein.TorusSlopes Manifold.PlanarIsotopy HoopContraction

namespace TorusCover

abbrev torusInduction := baseTorus.prod R

local instance : T2Space baseTorus.X := inferInstanceAs (T2Space (Circle × Circle))
local instance : T2Space torusInduction.X := inferInstanceAs (T2Space ((Circle × Circle) × ℝ))
local instance : T2Space ComplexPlane.X := inferInstanceAs (T2Space ℂ)

def heightSlab (v : Set ℝ) : Set torusInduction.X := univ ×ˢ v

lemma chunk_loop {n : ℕ} {A : OpenManifold n} [T2Space A.X] {f : Circle → A.X}
    (h : EmbeddedArc A .loop f) : ClosedCurve A (range f) := by
  rw [← image_univ]
  refine ⟨h.compact, ?_⟩
  rintro _ ⟨_, _, rfl⟩
  exact h.interiorPoint trivial not_false

private lemma hoop_loop {s} (h : SmoothJordanCurve s) : ClosedCurve ComplexPlane s :=
  let ⟨_, c, e⟩ := h.exists_loop; e ▸ chunk_loop c

variable {v : Set ℝ} {z : ℝ} {s b : Set ℂ} {g : TorusMatrix}

private lemma exists_layer_motion (vz : v ∈ 𝓝 z) (hs : SmoothJordanCurve s)
    (m : s ⊆ HoopContraction.puncturedPlane)
    (a : IsotopicWithin ComplexPlane HoopContraction.puncturedPlane s b) (i : InjOn (unwind g) s)
      (j : InjOn (unwind g) b) :
    ∃ x y, MotionIn (heightSlab v) x y ∧
      x.s = (unwind g '' s) ×ˢ {z} ∧ y.s = (unwind g '' b) ×ˢ {z} := by
  obtain ⟨p, u, rfl⟩ := a
  obtain ⟨ε, d, k⟩ := Metric.nhds_basis_closedBall.mem_iff.mp vz
  let h (t : ℝ) (x : ℂ) := ε*(t*(1-t))*(1+‖x‖)⁻¹
  let raw := (hoop_loop hs).layer z
  let l (t : ℝ) (x : ℂ) : ℂ := p.f t x
  let F (w : ℝ × ℂ × ℝ) :=
    (unwind g (l w.1 w.2.1), h w.1 (l w.1 w.2.1) + w.2.2)

  have o {x} (t : ℝ) (n : x ∈ s) : l t x ∈ HoopContraction.puncturedPlane := u.maps t (m n)
  have sm (t : ℝ) (q : ℂ × ℝ) (n : q ∈ raw.s) :
      SmoothAt (R.prod (ComplexPlane.prod R)) torusInduction F (t, q) := by
    have r : SmoothAt (R.prod (ComplexPlane.prod R)) ComplexPlane (fun w => l w.1 w.2.1) (t, q) :=
      (smoothAt_fst.pair smoothAt_snd.fst).comp_smoothMap (p.smoothAt _)
    have nr := r.comp_smoothMap (smoothAt_norm (o t n.1))
    have add := (smoothAt_const (B := R) (1 : ℝ)).add nr
    have cut : 1 + ‖l t q.1‖ ≠ 0 := by positivity
    exact (r.comp_smoothMap (unwind_here g (o t n.1)).smoothAt).pair
      ((((smoothAt_const (B := R) ε).mul (smoothAt_fst.mul ((smoothAt_const (B := R) (1 : ℝ)).sub smoothAt_fst))).mul
        (add.inv cut)).add smoothAt_snd.snd)
  have im (t : ℝ) (q : ℂ × ℝ) (n : q ∈ raw.s) :
      ImmersionAt (ComplexPlane.prod R) torusInduction (fun r => F (t, r)) q := by
    have y :=
      (sm t q n).slice.snd.localDiffeoAt_over ((Manifold.Orientation.positive_real_add
            (h t (l t q.1))).pointwise q.2).regular
    have x := (unwind_here g (o t n.1)).comp (p.localDiffeoAt t q.1)
    exact ((x.prod localDiffeoAt_id).comp (A := ComplexPlane.prod R) (B := ComplexPlane.prod R)
        (C := torusInduction)
      (f := «over» fun x => (F (t,x)).2) (x := q) y).immersionAt
  have zero (x) : l 0 x = x := congrFun p.start x
  have inj (t : ℝ) : InjOn (fun q => F (t, q)) raw.s := by
    rintro ⟨x, r⟩ ⟨nx, rfl⟩ ⟨y, u⟩ ⟨ny, rfl⟩ eq

    refine Prod.ext ?_ rfl
    have e : unwind g (l t x) = unwind g (l t y) := congrArg Prod.fst eq
    by_cases t0 : t = 0
    · rw [t0, zero, zero] at e
      exact i nx ny e
    refine (p.f t).injective ?_
    by_cases t1 : t = 1
    · subst t
      exact j ⟨x, nx, rfl⟩ ⟨y, ny, rfl⟩ e
    have c : ε*(t*(1-t)) ≠ 0 := mul_ne_zero d.ne' (mul_ne_zero t0 (sub_ne_zero.mpr (Ne.symm t1)))
    have a : h t (l t x) + u = h t (l t y) + u := congrArg Prod.snd eq
    exact unwind_eq g (add_left_cancel (inv_injective (mul_left_cancel₀ c (add_right_cancel a)))) e
  obtain ⟨y, r, a⟩ :=
    (Ribbon.smoothFamily_const (P := R) compact_seg raw).map (N := torusInduction) (f := F)
    (fun t _ => sm t) (fun t _ => im t) (fun t _ => inj t)
  have set (t : ℝ) (n : t ∈ seg) :
      (y t).s = (fun q => F (t,q)) '' (s ×ˢ {z}) := by rw [a t n]; rfl
  refine ⟨_, _, ⟨y, rfl, rfl, r, ?_⟩, ?_, ?_⟩

  · intro t n
    change (y t).s ⊆ heightSlab v
    rw [set t n]
    rintro _ ⟨⟨x, w⟩, ⟨_, hw⟩, rfl⟩
    change w = z at hw
    subst w
    refine ⟨trivial, k ?_⟩
    change ℝ at t
    change h t (l t x) + z ∈ Metric.closedBall z ε
    rw [Metric.mem_closedBall, Real.dist_eq, add_sub_cancel_right]
    unfold h
    have a := n.1
    have b : 0 ≤ 1 - t := sub_nonneg.mpr n.2
    rw [abs_of_nonneg (by positivity)]
    refine (mul_le_of_le_one_right (by positivity)
      (inv_le_one_of_one_le₀ (by simp))).trans ?_
    exact mul_le_of_le_one_right d.le ((mul_le_of_le_one_right a (sub_le_self _ a)).trans n.2)
  · rw [set _ seg_zero]
    simp [F, h, zero]
    simpa using (prod_image_image_eq (m₁ := unwind g) (m₂ := id) (s := s) (t := {z})).symm
  · rw [set _ seg_one]
    simp [F, h, l]
    rw [← image_comp]
    simpa using! (prod_image_image_eq (m₁ := unwind g ∘ p.f 1) (m₂ := id) (s := s) (t := {z})).symm

def torusOrientation :=
  Manifold.Orientation.rightFirst Manifold.Orientation.circleOrientation
    Manifold.Orientation.circleOrientation

abbrev ambientOrientation := productOrientation torusOrientation

lemma interval {u : Set ℝ} {x} (n : u ∈ 𝓝 x) : ∃ i : Interval, x ∈ i.op ∧ i.cl ⊆ u :=
  let ⟨a, b, _, p, e⟩ := exists_Icc_mem_subset_of_mem_nhds n
  have h := Icc_mem_nhds_iff.mp p
  ⟨⟨a, b, h.1.trans h.2⟩, h, e⟩

variable {P : Ribbon torusInduction → Prop}

local instance : T2Space floorPlane.X := inferInstanceAs (T2Space Base)
lemma layer_in {c} (h : ClosedCurve baseTorus c) (vz : z ∈ v) : (h.layer z).s ⊆ heightSlab v :=
  prod_mono (subset_univ _) (singleton_subset_iff.mpr vz)

private lemma local_thread (hP : SkeinInduction ambientOrientation (heightSlab v) P)
    (empty : P (Ribbon.empty _))
    (vz : v ∈ 𝓝 z) (u : Circle × Circle) :
    ∃ U ∈ 𝓝 u, ∀ ⦃c⦄ (h : ClosedCurve baseTorus c), IsConnected c → c ⊆ U → P (h.layer z) := by
  let f : Base → Circle × Circle := (Prod.map spin spin) ∘ Prod.swap
  obtain ⟨q, rfl⟩ : ∃ q, f q = u := by
    obtain ⟨x, e⟩ := PageFibration.spin_surj u.2
    obtain ⟨y, m⟩ := PageFibration.spin_surj u.1
    exact ⟨(x, y), Prod.ext m e⟩
  have pos : Manifold.Orientation.PreservesOrientation planeOrientation torusOrientation f := by
    have p := swap_xy
    unfold planeOrientation at p
    rw [AtlasOrientation.neg_neg] at p
    exact p.comp (spin_positive.prod spin_positive)
  have here x : Skein.FramedFamily.LocalDiffeoAt floorPlane baseTorus f x := pos.regular _
  obtain ⟨S, n, i⟩ := (here q).inj
  obtain ⟨_, a, _, b, s⟩ := mem_nhds_prod_iff.mp n

  obtain ⟨x, xq, xm⟩ := interval a
  obtain ⟨y, yq, ym⟩ := interval b
  obtain ⟨r, zr, rm⟩ := interval vz
  let k : Prism := ⟨x, y, r⟩
  have j : InjOn f k.base := i.mono ((prod_mono xm ym).trans s)
  let p : RegionEmbedding spaceOrientation k.block ambientOrientation := {
    f := Prod.map f id
    positive := fun _ _ => (pos.prod (Manifold.Orientation.PreservesOrientation.identity Manifold.Orientation.realOrientation)).pointwise _
    inj := fun _ m _ n e =>
      Prod.ext (j m.1 n.1 (congrArg Prod.fst e)) (congrArg (Prod.snd (α := Circle × Circle)) e)
  }
  have area : p.area ⊆ heightSlab v :=
    image_subset_iff.mpr fun _ m => ⟨trivial, rm m.2⟩
  have op := LocalDiffeoAt.isOpen_image _ k.floor_open (fun x _ => here x)
  refine ⟨_, op.mem_nhds (mem_image_of_mem _ (show q ∈ k.floor from ⟨xq, yq⟩)), ?_⟩
  intro c h t m
  let g := invFunOn f k.floor
  have l : LeftInvOn f g c := SurjOn.rightInvOn_invFunOn m
  have im {a} (n : a ∈ c) : ImmersionAt baseTorus floorPlane g a := by
    obtain ⟨x, w, rfl⟩ := m n
    exact ((here x).of_left (g := g) (eventually_of_mem (k.floor_open.mem_nhds w)
      fun _ n => (j.mono k.floor_sub).leftInvOn_invFunOn n)).immersionAt
  let : Nonempty floorPlane.X := ⟨q⟩
  have hRemoval := hP.of_circle_removal ((p.peel_layer (h.image (fun _ n => im n) l.injOn)
    (t.image _ (fun _ n => (im n).continuous.continuousWithinAt))
    (SurjOn.mapsTo_invFunOn m).image_subset zr).subset area) empty

  refine hP.frame (layer_in h (mem_of_mem_nhds vz)) ?_ hRemoval
  rw [RegionEmbedding.link_s, ClosedCurve.layer_s, ClosedCurve.layer_s]
  apply subset_antisymm
  · rintro ⟨a, y⟩ ⟨n, u⟩
    exact ⟨(g a, y), ⟨⟨a, n, rfl⟩, u⟩, Prod.ext (l n) rfl⟩
  · rintro _ ⟨⟨b, y⟩, ⟨⟨a, n, e⟩, u⟩, rfl⟩
    change g a = b at e; subst b
    exact ⟨show f (g a) ∈ c from (l n).symm ▸ n, u⟩

open Charge.Collar

lemma loop_layer (hP : SkeinInduction ambientOrientation (heightSlab v) P)
    (empty : P (Ribbon.empty _)) (vz : v ∈ 𝓝 z)
    (single : ∀ (y : Ribbon torusInduction) (p : TorusLabel) (a : Circle × Circle), Primitive p →
      y.s = range (fun x => a * slopeMap p x) ×ˢ {z} → P y)
    {f : Circle → Circle × Circle} (c : EmbeddedArc baseTorus .loop f) :
    P ((chunk_loop c).layer z) := by
  obtain ⟨g, s, hs, m, i, e⟩ := exists_hoop_lift c
  have vz0 := mem_of_mem_nhds vz
  have here {x : Ribbon torusInduction} (ex : x.s = (unwind g '' s) ×ˢ {z}) :
      P x → P ((chunk_loop c).layer z) :=
    hP.frame (layer_in _ vz0) (by rw [ex, e]; rfl)
  rcases contraction_or_fixed_germ hs (fun n => m n rfl) with good|bad
  · obtain ⟨r, n, d⟩ := good
    have j : InjOn (unwind g) (circle r) :=
      fun _ hx _ hy => unwind_eq g (Eq.trans hx (Eq.symm hy))
    obtain ⟨x, y, mv, ex, ey⟩ := exists_layer_motion vz hs m d i j
    obtain ⟨p, n, a, eq⟩ := unwind_wave g n
    exact here ex (hP.motionIn mv (single _ p a n (by rw [ey, eq])))
  · obtain ⟨u, n, d⟩ := bad
    obtain ⟨U, ne, thread⟩ := local_thread hP empty vz (unwind g u)
    have r := unwind_here g n
    obtain ⟨V, vo, j⟩ := r.inj

    obtain ⟨t, sub, h⟩ := d _ (inter_mem vo (r.continuous ne))
    have jt := j.mono (sub.trans inter_subset_left)
    obtain ⟨x, y, mv, ex, ey⟩ := exists_layer_motion vz hs m h i jt
    have lo : ClosedCurve ComplexPlane t ∧ IsConnected t ∧ t ⊆ HoopContraction.puncturedPlane := by
      obtain ⟨p, w, rfl⟩ := h
      exact ⟨(hoop_loop hs).image (fun x _ => (p.localDiffeoAt 1 x).immersionAt)
          (p.f 1).injective.injOn,
        hs.connected.image _ (p.f 1).continuous.continuousOn,
        image_subset_iff.mpr (fun _ n => w.maps 1 (m n))⟩
    have d {x} (n : x ∈ t) := (unwind_here g (lo.2.2 n)).immersionAt
    refine here ex (hP.motionIn mv (hP.frame mv.stop ?_ (thread (lo.1.image (fun _ => d) jt)
      (lo.2.1.image _ (fun _ n => (d n).continuous.continuousWithinAt))
      (image_subset_iff.mpr (sub.trans inter_subset_right)))))
    exact ey

end TorusCover
end Diagram

end

end OAI.Geometry.ExoticSphere

/-! Generation on the torus from slope stacks. -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
namespace Diagram
open Manifold.Gluing Manifold.TangentOrientation Manifold.Cutting
open Set Function Filter
open Skein.FramedFamily Decomposition Skein.FramedCurve
open scoped _root_.Manifold ContDiff _root_.Topology

open Manifold.TorusGluing Manifold.Surface
open Skein.TorusSlopes

namespace TorusCover

local instance : T2Space baseTorus.X := inferInstanceAs (T2Space (Circle × Circle))
local instance : SecondCountableTopology baseTorus.X :=
  inferInstanceAs (SecondCountableTopology (Circle × Circle))
local instance : T2Space torusInduction.X := inferInstanceAs (T2Space ((Circle × Circle) × ℝ))

def includeSlab : thickenedTorus.X → torusInduction.X := Prod.map id Subtype.val

def StackedIn (v : Set ℝ) (x : Ribbon torusInduction) : Prop :=
    x.s ⊆ heightSlab v ∧ ∃ s : OrderedSlopes, x.s = includeSlab '' s.link.s

variable {v w : Set ℝ} {x y : Ribbon torusInduction}

lemma stackedIn_empty : StackedIn v (Ribbon.empty torusInduction) :=
  ⟨empty_subset _, OrderedSlopes.nil, by rw [OrderedSlopes.link_nil]; exact (image_empty _).symm⟩

lemma heightSlab_sub (s : v ⊆ w) : heightSlab v ⊆ heightSlab w := prod_mono Subset.rfl s

lemma stackedIn_single {z} (vz : z ∈ v) (sub : v ⊆ Band)
    (p : Charge.Collar.TorusLabel) (a : Circle × Circle) (prim : Primitive p)
    (e : x.s = range (fun y => a * slopeMap p y) ×ˢ {z}) : StackedIn v x := by
  have n : x.s ⊆ heightSlab v := e.symm ▸ prod_mono (subset_univ _) (singleton_subset_iff.mpr vz)
  let q : FramedSlope := ⟨p, a, ⟨z, sub vz⟩, 1, prim, one_ne_zero⟩
  refine ⟨n, OrderedSlopes.one q, ?_⟩
  rw [OrderedSlopes.link_one, FramedSlope.link_s, e]
  apply subset_antisymm
  · rintro ⟨_, _⟩ ⟨⟨w, rfl⟩, rfl⟩
    exact ⟨_, ⟨w, rfl⟩, rfl⟩
  · rintro _ ⟨_, ⟨w, rfl⟩, rfl⟩
    exact ⟨⟨w, rfl⟩, rfl⟩

lemma heightSlab_pens {s : OrderedSlopes} (m : includeSlab '' s.link.s ⊆ heightSlab v)
    {a} (p : a ∈ s.framedSlopes) : a.height.val ∈ v :=
  (m ⟨_, s.mem_link.mpr ⟨_, p, a.point_mem 1⟩, rfl⟩).2

lemma stackedIn_union {r : Set ℝ} (V : v ⊆ r) (W : w ⊆ r) (lt : ∀ a ∈ v, ∀ b ∈ w, a < b)
    (bx : StackedIn v x) (by' : StackedIn w y) {d} : StackedIn r (x.union y d) := by
  obtain ⟨m, s, e⟩ := bx
  obtain ⟨n,t,f⟩ := by'
  have before : s.Before t :=
    fun _ p _ q => lt _ (heightSlab_pens (e ▸ m) p) _ (heightSlab_pens (f ▸ n) q)
  refine ⟨union_subset (m.trans (heightSlab_sub V)) (n.trans (heightSlab_sub W)), s.join t before,
      ?_⟩
  rw [OrderedSlopes.link_join, Ribbon.union_s, Ribbon.union_s, image_union, e, f]

variable {s t : Set baseTorus.X}

def AdmitsProjection (s : Set baseTorus.X) : Prop :=
  ∃ h : ClosedCurve baseTorus s,
    ∀ (v : Set ℝ), IsOpen v → OrdConnected v → v ⊆ Band →
    ∀ z ∈ v, ∀ P, SkeinInduction ambientOrientation (heightSlab v) P → (∀ x, StackedIn v x → P x) →
      P (h.layer z)

lemma admitsProjection_empty : AdmitsProjection ∅ := by
  have h : ClosedCurve baseTorus ∅ := ⟨isCompact_empty, fun _ m => False.elim m⟩
  refine ⟨h, fun _ _ _ _ _ z _ k pay =>
    k.frame (layer_in _ z) ?_ (pay _ stackedIn_empty)⟩
  exact empty_prod

lemma admitsProjection_single {f : Circle → baseTorus.X} (c : EmbeddedArc baseTorus .loop f) :
    AdmitsProjection (range f) :=
  ⟨chunk_loop c, fun _ op _ sub _ vz _ k pay =>
    loop_layer k (pay _ stackedIn_empty) (op.mem_nhds vz)
      (fun _ p a h e => pay _ (stackedIn_single vz sub p a h e)) c⟩

lemma loop_union (hs : ClosedCurve baseTorus s) (ht : ClosedCurve baseTorus t) (d : Disjoint s t) :
    ClosedCurve baseTorus (s ∪ t) := by
  refine ⟨hs.compact.union ht.compact, ?_⟩
  rintro x (m|m)
  · refine (hs.interiorPoint x m).congr ?_
    filter_upwards [ht.compact.isClosed.isOpen_compl.mem_nhds
      (disjoint_left.mp d m)] with y n using propext (or_iff_left n).symm
  · refine (ht.interiorPoint x m).congr ?_
    filter_upwards [hs.compact.isClosed.isOpen_compl.mem_nhds
      (disjoint_left.mp d.symm m)] with y n using propext (or_iff_right n).symm

lemma AdmitsProjection.union (a : AdmitsProjection s) (b : AdmitsProjection t) (d : Disjoint s t) :
    AdmitsProjection (s ∪ t) := by
  obtain ⟨hs, S⟩ := a
  obtain ⟨ht, T⟩ := b
  refine ⟨loop_union hs ht d, ?_⟩
  intro v op cv sub z vz P k pay
  let l := v ∩ Iio z
  let h := v ∩ Ioi z
  have lt : ∀ a ∈ l, ∀ b ∈ h, a < b := fun _ m _ n => lt_trans m.2 n.2

  have sep : Disjoint (heightSlab l) (heightSlab h) :=
    disjoint_left.mpr fun _ m n => (lt _ m.2 _ n.2).false
  have lsub : l ⊆ v := inter_subset_left
  have hsub : h ⊆ v := inter_subset_left
  obtain ⟨i, center, m⟩ := interval (op.mem_nhds vz)
  have lo : i.lo ∈ l := ⟨m ⟨le_rfl, i.lt.le⟩, center.1⟩
  have hi : i.hi ∈ h := ⟨m ⟨i.lt.le, le_rfl⟩, center.2⟩
  have sm := layer_in hs lo
  have tm := layer_in ht hi
  let x := (hs.layer i.lo).union (ht.layer i.hi) (sep.mono sm tm)
  have xl : x.s ⊆ heightSlab v :=
    union_subset (sm.trans (heightSlab_sub lsub)) (tm.trans (heightSlab_sub hsub))
  have px : P x := by
    refine S l (op.inter isOpen_Iio) (cv.inter ordConnected_Iio) (lsub.trans sub) _ lo _
      ((k.sub (union_subset (heightSlab_sub lsub) (tm.trans (heightSlab_sub hsub)))).union
        (sep.mono_right tm)) ?_ _
    intro q b
    refine T h (op.inter isOpen_Ioi) (cv.inter ordConnected_Ioi) (hsub.trans sub) _ hi _
      ((k.sub (union_subset (heightSlab_sub hsub) (b.1.trans (heightSlab_sub lsub)))).union'
        (sep.symm.mono_right b.1)) ?_
    exact fun _ c _ => pay _ (stackedIn_union lsub hsub lt b c)
  have vert : x.Vertical := by
    rintro y (m|m)
    · exact (Ribbon.union_left _ m).trans (hs.layer_v _ m)
    · exact (Ribbon.union_right _ m).trans (ht.layer_v _ m)

  have inj : InjOn Prod.fst x.s := by
    rintro u (a|a) w (b|b) e
    · exact Prod.ext e (Eq.trans a.2 (Eq.symm b.2))
    · exact (disjoint_left.mp d (e ▸ a.1) b.1).elim
    · exact (disjoint_left.mp d.symm (e ▸ a.1) b.1).elim
    · exact Prod.ext e (Eq.trans a.2 (Eq.symm b.2))
  refine k.frame (layer_in _ vz) ?_ (k.motionIn (flat_motionIn vert xl inj cv vz).symm px)
  simp only [ClosedCurve.layer_s, x, Ribbon.union_s, image_union, fst_image_prod _
      (singleton_nonempty _)]

lemma admitsProjection (hs : ClosedCurve baseTorus s) : AdmitsProjection s := by
  obtain ⟨ι, finit, f, c, rfl⟩ := loops hs.compact hs.interiorPoint
  let u (i : ι) := f i '' CurveShape.loop.span
  suffices all : ∀ v : Finset ι, AdmitsProjection (⋃ i ∈ v, u i) by
    let := Fintype.ofFinite ι
    simpa only [Finset.mem_univ, iUnion_true] using! all Finset.univ
  classical
  intro v
  induction v using Finset.induction with
  | empty => simpa using admitsProjection_empty
  | @insert i v m ih =>
    rw [Finset.set_biUnion_insert]
    refine AdmitsProjection.union ?_ ih (disjoint_left.mpr ?_)
    · change AdmitsProjection (f i '' univ)
      rw [image_univ]
      exact admitsProjection_single (c.embeddedArc i)
    · intro x h n
      obtain ⟨j, n, e⟩ := mem_iUnion₂.mp n
      exact m ((c.unique e h) ▸ n)

lemma all {P} (k : SkeinInduction ambientOrientation (heightSlab Band) P)
    (pay : ∀ x, StackedIn Band x → P x) :
    ∀ x, x.s ⊆ heightSlab Band → P x := by
  have z : (0:ℝ) ∈ Band := by constructor <;> norm_num
  refine diagramInduction.project k.toGenerationRules isOpen_univ isOpen_Ioo ordConnected_Ioo _ z ?_
  intro s h _
  obtain ⟨_, a⟩ := admitsProjection h
  exact a _ isOpen_Ioo ordConnected_Ioo Subset.rfl _ z _ k pay

def restrictHeight : torusInduction.X → thickenedTorus.X := Prod.map id AnnularWords.toBand

lemma open_heightSlab : IsOpen (heightSlab Band) := isOpen_univ.prod isOpen_Ioo

lemma show_pos :
    Manifold.Orientation.PreservesOrientation thickenedTorus.orientation ambientOrientation
      includeSlab := by
  unfold thickenedTorus
  rw [Manifold.Collars.cylinder_orientation, AnnularWords.Models.torus_dir]
  exact (Manifold.Orientation.PreservesOrientation.identity torusOrientation).prod
    Manifold.Orientation.positive_band_val

lemma show_restrictHeight : LeftInvOn includeSlab restrictHeight (heightSlab Band) := by
  rintro ⟨x, z⟩ m
  exact Prod.ext rfl (by change (AnnularWords.toBand z).val = z; rw [AnnularWords.toBand, dite_eq_left m.2])

lemma restrictHeight_show : LeftInverse restrictHeight includeSlab :=
  fun x => Prod.ext rfl (by change AnnularWords.toBand x.2.val = x.2; rw [AnnularWords.toBand, dite_eq_left x.2.property])

def bandEmbedding :
    RegionEmbedding ambientOrientation (heightSlab Band) thickenedTorus.orientation where
  f := restrictHeight
  positive x m := by
    refine (show_pos.pointwise (restrictHeight x)).of_comp_left restrictHeight_show.injective
      (((Manifold.Orientation.PreservesOrientation.identity ambientOrientation).pointwise x).germ
        ?_)
    filter_upwards [open_heightSlab.mem_nhds m] with y n using (show_restrictHeight n).symm
  inj := show_restrictHeight.injOn

end TorusCover

open TorusCover

theorem woven_torusInduction : TorusInduction where
  toric k pile t := by
    let : T2Space torusInduction.X := inferInstanceAs (T2Space ((Circle × Circle) × ℝ))
    have sub : t.s ⊆ bandEmbedding.area :=
      fun x _ => ⟨includeSlab x, ⟨trivial, x.2.property⟩, restrictHeight_show x⟩
    obtain ⟨x, m, rfl⟩ := bandEmbedding.pull open_heightSlab sub
    refine TorusCover.all (bandEmbedding.skeinInduction (k.sub (subset_univ _))) ?_ x m m
    rintro y ⟨_, s, e⟩ n
    refine k.frame (subset_univ _) ?_ (pile s)
    rw [RegionEmbedding.link_s, e, ←image_comp, show bandEmbedding.f ∘ includeSlab =
        id from funext restrictHeight_show, image_id]

end Diagram

end

end OAI.Geometry.ExoticSphere

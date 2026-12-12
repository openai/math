import OAI.Geometry.Skein.WeightedTangle.DiskCuts

/-!
Axial coordinates contract a collar insertion to the model dot insertion through positively oriented
embeddings.
-/

namespace OAI.Geometry.Skein.WeightedTangle.PortAction.DotEvaluation

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting Set Function Filter _root_.Topology FramedFamily PhasedTangle
open TangleCategory (Frame support pullFrame)
open Crossing
open scoped ContDiff

open ArcSubdivision

def shrink (r : ℝ) (x : Plane) := (Real.sqrt (1 + r * ‖x‖^2))⁻¹ • x

variable {r : ℝ}

lemma shrink_zero (r) : shrink r 0 = 0 := by simp [shrink]

lemma shrunk (hr : 0 ≤ r) (x) :
    1 + -r * ‖shrink r x‖^2 = (1 + r * ‖x‖^2)⁻¹ := by
  rw [shrink, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inv_pow, Real.sq_sqrt (by positivity)]
  field_simp
  ring

lemma shrink_inv (hr : 0 ≤ r) : LeftInverse (shrink (-r)) (shrink r) := by
  intro x
  rw [shrink, shrunk hr, Real.sqrt_inv, inv_inv, shrink, smul_inv_smul₀]
  positivity

lemma shrink_norm (hr : 0 ≤ r) (x) : ‖shrink r x‖ ≤ ‖x‖ := by
  rw [shrink, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact mul_le_of_le_one_left (by positivity) (inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr
    (le_add_of_nonneg_right (by positivity))))

lemma shrink_ball (hr : 0 ≤ r) (x) : r * ‖shrink r x‖^2 < 1 := by
  have := (shrunk hr x).symm ▸ (show 0 < (1 + r * ‖x‖^2)⁻¹ from by positivity)
  linarith

lemma shrink_coeff {x : Plane} (hx : 0 < 1 + r * ‖x‖^2) :
    SmoothAt ArcSubdivision.disk R (fun y : Plane => ((Real.sqrt (1 + r * ‖y‖^2))⁻¹ : ℝ)) x := by
  apply (smoothAt_self_iff ..).mpr
  filter_upwards [((continuous_const.add (continuous_const.mul
    (continuous_norm (E := Plane) |>.pow 2))).continuousAt.eventually
      (lt_mem_nhds hx))] with y hy
  exact ((contDiffAt_const.add (contDiffAt_const.mul (contDiffAt_id.norm_sq ℝ))).sqrt hy.ne').inv
    (Real.sqrt_pos.mpr hy).ne'

lemma shrink_smoothGerm {x : Plane} (hx : 0 < 1 + r * ‖x‖^2) :
    SmoothAt ArcSubdivision.disk ArcSubdivision.disk (shrink r) x :=
  (shrink_coeff hx).smul smoothAt_id

lemma shrink_here (hr : 0 ≤ r) (x : Plane) :
    LocalDiffeoAt ArcSubdivision.disk ArcSubdivision.disk (shrink r) x := by
  have s : SmoothAt ArcSubdivision.disk ArcSubdivision.disk (shrink r) x :=
    shrink_smoothGerm (by positivity)
  have t : SmoothAt ArcSubdivision.disk ArcSubdivision.disk (shrink (-r)) (shrink r x) :=
    shrink_smoothGerm (by rw [shrunk hr]; positivity)
  have h := t.d_comp s
  rw [show shrink (-r) ∘ shrink r = id from funext (shrink_inv hr), d_id] at h
  refine s.localDiffeoAt_inj ?_ rfl
  have left (x') := DFunLike.congr_fun h x'
  exact LeftInverse.injective (fun x' => (left x').symm)

lemma d_shrink (r) :
    derivAt ArcSubdivision.disk ArcSubdivision.disk (shrink r) 0 = .id ℝ Plane := by
  have e :=
    (shrink_coeff (r := r) (x := 0) (by simp)).d_smul (smoothAt_id (A := ArcSubdivision.disk))
  simp at e
  exact e.trans d_id

lemma shrink_positive (hr : 0 ≤ r) :
    Manifold.Orientation.PreservesOrientation transverseOrientation transverseOrientation
      (shrink r) := by
  have p :
      Manifold.Orientation.PreservesOrientationAt transverseOrientation transverseOrientation
        (shrink r) 0 :=
    plane_positive (shrink_smoothGerm (by simp)) (by
      erw [d_shrink]
      change 0 < LinearMap.det (LinearMap.id : Plane →ₗ[ℝ] Plane)
      simp)
  exact Manifold.Orientation.positive_of fun _ =>
    p.extend (isPreconnected_univ (α := Plane)) (fun z _ => shrink_here hr z) trivial trivial

lemma ovals_ball {y : Plane} : y ∈ oval ↔ ‖y‖ < 1 := mem_ball_zero_iff

lemma shrink_sm {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (pa : ∀ z, 0 ≤ a z) :
    ContDiff ℝ ∞ (fun z : ℝ × Plane => shrink (a z.1) z.2) := by
  have p : ContDiff ℝ ∞ (fun z : ℝ × Plane => 1 + a z.1 * ‖z.2‖^2) :=
    contDiff_const.add ((ha.comp contDiff_fst).mul
      (contDiff_iff_contDiffAt.mpr fun _ => contDiffAt_snd.norm_sq ℝ))
  have h (z : ℝ × Plane) : 0 < 1 + a z.1 * ‖z.2‖^2 := by have := pa z.1; positivity
  exact ((p.sqrt (fun z => (h z).ne')).inv
    (fun z => (Real.sqrt_pos.mpr (h z)).ne')).smul contDiff_snd

variable {M N Q : Manifold.Collars.CollaredPiece 2} {a : WeightedTangle.Boundary M}
  {n : WeightedTangle.Boundary N} {c : WeightedTangle.Boundary Q}
variable {x : DecoratedTangle a} {y : DecoratedTangle n} {z : DecoratedTangle c}

structure TanglePlacement (x : DecoratedTangle a) (y : DecoratedTangle n) where
  f : M.inside.X → N.inside.X
  pos : Manifold.Orientation.PreservesOrientation M.inside.orientation N.inside.orientation f
  inj : Injective f
  exact : pullFrame (Inner M) f (frame y) = frame x

def TanglePlacement.e (p : TanglePlacement x y) :
    Manifold.Collars.OrientedEmbedding M.inside N.inside :=
  ⟨p.f, p.pos, p.inj⟩

lemma TanglePlacement.ext {p q : TanglePlacement x y} (h : ∀ z, p.f z = q.f z) : p = q := by
  cases p; cases q; cases funext h; rfl

def TanglePlacement.id (x : DecoratedTangle a) : TanglePlacement x x :=
  ⟨_root_.id, .identity _, injective_id, by exact pullFrame_id _⟩

lemma TanglePlacement.smoothGerm (p : TanglePlacement x y) (w) : SmoothAt _ _ p.f w :=
  LocalDiffeoAt.smoothAt (p.pos.regular w)

def TanglePlacement.after (q : TanglePlacement y z) (p : TanglePlacement x y) :
    TanglePlacement x z :=
  ⟨q.f ∘ p.f, p.pos.comp q.pos, q.inj.comp p.inj, by
    funext w; rw [← (p.smoothGerm _).pullFrame_comp (q.smoothGerm _), q.exact, p.exact]⟩

def TanglePlacement.Smooth (p : ℝ → TanglePlacement x y) : Prop :=
  ∀ w, SmoothAt (R.prod (Inner M)) (Inner N) (fun z => (p z.1).f z.2) w

inductive Isotopic : TanglePlacement x y → TanglePlacement x y → Prop where
  | refl (p) : Isotopic p p
  | symm {p q} : Isotopic p q → Isotopic q p
  | trans {p q r} : Isotopic p q → Isotopic q r → Isotopic p r
  | path (p : ℝ → TanglePlacement x y) : TanglePlacement.Smooth p → Isotopic (p 0) (p 1)

lemma Isotopic.left (q : TanglePlacement y z) {p p' : TanglePlacement x y} (s : Isotopic p p') :
    Isotopic (q.after p) (q.after p') := by
  induction s with
  | refl => exact .refl _
  | symm _ ih => exact ih.symm
  | trans _ _ ih ik => exact ih.trans ik
  | path p h => exact .path (q.after ∘ p) (fun w => (q.smoothGerm _).comp (h w))

structure AxisCoordinates (x : DecoratedTangle a) where
  coord : M.inside.X → PortCoordinates
  pos : Manifold.Orientation.PreservesOrientation M.inside.orientation ambientOrientation coord
  inj : Injective coord
  rad : ℝ
  subdivisionTransport : 0 < rad
  all (z : PortCoordinates) : z ∈ range coord ↔ ‖z.1‖ < rad ∧ z.2 ∈ Band
  exact : pullFrame (Inner M) (B := PortSpace) coord axis = frame x

namespace AxisCoordinates

variable (C : AxisCoordinates x) (D : AxisCoordinates y)

lemma smoothGerm (w) : SmoothAt (Inner M) PortSpace C.coord w :=
  LocalDiffeoAt.smoothAt (C.pos.regular w)

lemma zero : (0 : PortCoordinates) ∈ range C.coord := (C.all _).mpr
  ⟨by simp [C.subdivisionTransport], by constructor <;> norm_num⟩

def inv : PortCoordinates → M.inside.X :=
  letI : Nonempty M.inside.X := ⟨C.zero.choose⟩
  invFun C.coord

lemma right {w} (h : w ∈ range C.coord) : C.coord (C.inv w) = w := by
  let : Nonempty M.inside.X := ⟨C.zero.choose⟩
  exact invFun_eq h

def axisPreimage (t : Band) := C.inv (axisPoint t.val)

lemma at_toe (t) : C.coord (C.axisPreimage t) = axisPoint t.val :=
  C.right ((C.all _).mpr ⟨by simpa [axisPoint] using C.subdivisionTransport, t.prop⟩)

structure Block where
  r : ℝ
  ok : 0 ≤ r
  t : ℝ
  m : ℝ
  live : 0 < m
  right : t + m ≤ 1
  left : -1 ≤ t - m

namespace Block

variable (b : Block)

def line (s) := b.t + b.m * s

def embed : PortCoordinates → PortCoordinates := Prod.map (shrink b.r) b.line

lemma liftAction : StrictMono b.line :=
  fun _ _ h => add_lt_add_right (mul_lt_mul_of_pos_left h b.live) _

lemma mapsTo_interval : MapsTo b.line Band Band :=
  fun _ m => ⟨lt_of_le_of_lt (by simpa [Block.line, sub_eq_add_neg] using b.left)
      (b.liftAction m.1),
      lt_of_lt_of_le (b.liftAction m.2) (by simpa [Block.line] using b.right)⟩

lemma pos :
    Manifold.Orientation.PreservesOrientation ambientOrientation ambientOrientation b.embed :=
  (shrink_positive b.ok).prod (Manifold.Orientation.positive_real (f := b.line)
    (by unfold Block.line; fun_prop) (by intro; unfold Block.line; simpa using b.live))

lemma smoothGerm (w) : SmoothAt PortSpace PortSpace b.embed w :=
  LocalDiffeoAt.smoothAt (b.pos.regular w)

lemma inj : Injective b.embed :=
  (shrink_inv b.ok).injective.prodMap b.liftAction.injective

lemma frame :
    pullFrame PortSpace (B := PortSpace) b.embed axis = axis := by
  funext w
  rcases w with ⟨y, t⟩
  by_cases h : y = 0
  · subst y
    apply (preservesTransverseFrame_back (b.smoothGerm (axisPoint t))).mp
    constructor
    · exact shrink_zero _
    change derivAt PortSpace ArcSubdivision.disk (shrink b.r ∘ Prod.fst) _ = _
    have k : SmoothAt PortSpace ArcSubdivision.disk Prod.fst (axisPoint t) := smoothAt_fst
    erw [(LocalDiffeoAt.smoothAt (shrink_here b.ok _)).d_comp k]
    erw [d_shrink]
    rfl
  have h' : (b.embed (y, t)).1 ≠ 0 := fun k =>
    h ((shrink_inv b.ok).injective (k.trans (shrink_zero _).symm))
  rw [pullFrame, not_not.mp (mt axis_support.mp h'), not_not.mp (mt axis_support.mp h)]
  rfl

def Fits : Prop := MapsTo b.embed (range C.coord) (range D.coord)

lemma fitsSelf : b.Fits C C :=
  fun w h =>
    let k := (C.all w).mp h
    (C.all _).mpr ⟨(shrink_norm b.ok _).trans_lt k.1, b.mapsTo_interval k.2⟩

def movingContext (_h : b.Fits C D) (w) := D.inv (b.embed (C.coord w))

lemma open_tubeChart (h : b.Fits C D) :
    D.coord ∘ b.movingContext C D h = b.embed ∘ C.coord :=
  funext fun _ => D.right (h (mem_range_self _))

lemma orientation_preserving (h : b.Fits C D) :
    Manifold.Orientation.PreservesOrientation M.inside.orientation N.inside.orientation
      (b.movingContext C D h) := by
  apply D.pos.of_comp_left D.inj
  rw [b.open_tubeChart]
  exact C.pos.comp b.pos

def tanglePlacement (h : b.Fits C D) : TanglePlacement x y where
  f := b.movingContext C D h
  pos := b.orientation_preserving C D h
  inj := by
    have : Injective (D.coord ∘ b.movingContext C D h) := by
      rw [b.open_tubeChart]
      exact b.inj.comp C.inj
    exact fun _ _ e => this (congrArg D.coord e)
  exact := by
    funext w
    rw [← D.exact,
      (LocalDiffeoAt.smoothAt ((b.orientation_preserving C D h).regular w)).pullFrame_comp (D.smoothGerm _),
      b.open_tubeChart, ← (C.smoothGerm _).pullFrame_comp (b.smoothGerm _), b.frame, C.exact]

def selfEmbedding := b.tanglePlacement C C (b.fitsSelf C)

def interpolate (t : ℝ) : Block :=
  let d := Real.smoothTransition t
  have p : 0 ≤ d := Real.smoothTransition.nonneg _
  have l : d ≤ 1 := Real.smoothTransition.le_one _
  { r := d * b.r
    ok := mul_nonneg p b.ok
    t := d * b.t
    m := 1 + d * (b.m - 1)
    live := by
      rcases p.eq_or_lt with e|e
      · rw [← e]; norm_num
      · linarith [mul_pos e b.live]
    right := by linarith [mul_le_mul_of_nonneg_left b.right p]
    left := by linarith [mul_le_mul_of_nonneg_left b.left p] }

lemma selfEmbedding_at (w) :
    C.coord ((b.selfEmbedding C).f w) = b.embed (C.coord w) :=
  congrFun (open_tubeChart C C b (b.fitsSelf C)) w

lemma line_sm : ContDiff ℝ ∞ (fun st : ℝ × ℝ => (b.interpolate st.1).line st.2) := by
  unfold Block.line interpolate; dsimp; fun_prop

lemma leave {g : ℝ × M.inside.X → M.inside.X} {w}
    (e : SmoothAt (R.prod (Inner M)) PortSpace (C.coord ∘ g) w) :
    SmoothAt (R.prod (Inner M)) (Inner M) g w :=
  Filter.Eventually.mono e fun _ h => SmoothStructure.contMDiffAt_cancel_left
    (C.pos.regular _) C.inj h

lemma smooth_interpolation :
    TanglePlacement.Smooth (fun t => (b.interpolate t).selfEmbedding C) := by
  intro w
  have f : SmoothAt (R.prod (Inner M)) PortSpace (fun z => C.coord z.2) w :=
    (C.smoothGerm _).comp smoothAt_snd
  have a : SmoothAt (R.prod (Inner M)) R Prod.fst w := smoothAt_fst
  have h : SmoothAt (R.prod (Inner M)) PortSpace
      (fun z => (b.interpolate z.1).embed (C.coord z.2)) w :=
    ((a.prodVec f.fst).post _ (shrink_sm (a := fun t => (b.interpolate t).r)
      (by unfold interpolate; exact Real.smoothTransition.contDiff.mul contDiff_const)
      (fun t => (b.interpolate t).ok)) ArcSubdivision.disk.atlas.dim).pair
      ((a.prodVec f.snd).post (fun st => (b.interpolate st.1).line st.2)
        b.line_sm R.atlas.dim)
  exact leave C (h.congr (.of_forall fun z => ((b.interpolate z.1).selfEmbedding_at C z.2).symm))

lemma isotopic : Isotopic (.id x) (b.selfEmbedding C) := by
  have s := Isotopic.path _ (b.smooth_interpolation C)
  convert s using 1 <;>
    refine TanglePlacement.ext fun w => C.inj ?_
  · rw [selfEmbedding_at]
    simp [TanglePlacement.id, embed, Prod.map, interpolate, shrink, Block.line]
  · rw [selfEmbedding_at, selfEmbedding_at]
    simp [embed, interpolate]

end Block

lemma point (t : Band) :
    ∃ p : TanglePlacement x x, Isotopic (.id x) p ∧ p.f (C.axisPreimage 0) = C.axisPreimage t := by
  obtain ⟨t, t1, t2⟩ := t
  let b : Block := ⟨0, le_rfl, t, min (1+t) (1-t), lt_min (by linarith) (by linarith),
    by linarith [min_le_right (1+t) (1-t)],by linarith [min_le_left (1+t) (1-t)]⟩
  refine ⟨_, b.isotopic C, C.inj ?_⟩
  rw [at_toe, Block.selfEmbedding_at, at_toe]
  exact Prod.ext (shrink_zero _) (show t + _ * (0 : ℝ) = t from by simp)

lemma narrow (δ : ℝ) (h : 0 < δ) (y : Plane) :
    ‖shrink (δ^2)⁻¹ y‖ < δ := by
  rw [← sq_lt_sq₀ (norm_nonneg _) h.le]
  have p := shrink_ball (r := (δ^2)⁻¹) (by positivity) y
  rwa [inv_mul_lt_iff₀ (by positivity), mul_one] at p

lemma squeeze (u : Set PortCoordinates) (hu : u ∈ 𝓝 0) :
    ∃ p : TanglePlacement x x, Isotopic (.id x) p ∧ ∀ w, C.coord (p.f w) ∈ u := by
  obtain ⟨δ, h, k⟩ := Metric.mem_nhds_iff.mp hu
  have min1 : min δ 1 ≤ 1 := min_le_right ..
  let b : Block := ⟨(δ^2)⁻¹, by positivity, 0, min δ 1, by positivity, by linarith, by linarith⟩

  refine ⟨_, b.isotopic C, fun w => k ?_⟩
  rw [Block.selfEmbedding_at]
  apply mem_ball_zero_iff.mpr
  apply max_lt (show ‖shrink (δ^2)⁻¹ (C.coord w).1‖ < δ from narrow _ h _)
  change ‖0 + min δ 1 * (C.coord w).2‖ < δ
  rw [zero_add, Real.norm_eq_abs, abs_mul, abs_of_pos b.live]
  have s := ((C.all _).mp (mem_range_self w)).2
  exact (mul_lt_of_lt_one_right b.live (abs_lt.mpr s)).trans_le (min_le_left ..)

lemma bridge :
    ∃ p : TanglePlacement x y, ∀ t, p.f (C.axisPreimage t) = D.axisPreimage t := by
  let b : Block := ⟨(D.rad^2)⁻¹, by positivity, 0, 1, zero_lt_one, by norm_num, by norm_num⟩
  have h : b.Fits C D := fun w hw =>
    (D.all _).mpr ⟨narrow _ D.subdivisionTransport _, b.mapsTo_interval ((C.all _).mp hw).2⟩
  refine ⟨b.tanglePlacement C D h, fun t => D.inj ?_⟩
  rw [at_toe]
  refine (congrFun (b.open_tubeChart C D h) _).trans ?_
  rw [comp_apply, at_toe]
  exact Prod.ext (shrink_zero _) (show 0 + 1 * t.val = t.val from by simp)

end AxisCoordinates

end

end OAI.Geometry.Skein.WeightedTangle.PortAction.DotEvaluation

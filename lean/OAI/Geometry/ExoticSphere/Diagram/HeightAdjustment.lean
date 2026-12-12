import OAI.Geometry.ExoticSphere.Diagram.CrossingNormalization

/-!
Lifting a planar deformation flattens the strands away from the crossing and normalizes the framing.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
namespace Diagram
open Manifold.Gluing Manifold.TangentOrientation Manifold.Cutting
open Set Function Filter
open Skein.FramedFamily Skein.FramedCurve
open scoped _root_.Manifold ContDiff _root_.Topology

namespace CrossingNormalization

def middle (z : Interval) : ℝ := (z.lo+z.hi)/2

def radius (z : Interval) : ℝ := (z.hi-z.lo)/2

lemma radius_pos (z) : 0 < radius z := by unfold radius; linarith [z.lt]

lemma middle_in (z) : middle z ∈ z.op := by
  unfold middle; constructor <;> linarith [z.lt]

variable {M : OpenManifold 3}

structure HeightAdjustment (o : Orientation.Field M) (L : Fin 3 → Ribbon M) (w : CrossingArcs)
    (f : Solid → M.X)
    extends PlanarAdjustment o L w f where
  cutoff : Base → ℝ
  lift : Base → ℝ
  cutoff_s (x) : SmoothAt floorPlane R cutoff x
  cutoff_m (x) : cutoff x ∈ seg
  lift_s (x) : SmoothAt floorPlane R lift x
  lift_m (x) : lift x ∈ seg
  cutoff_one : EqOn cutoff 1 toPlanarAdjustment.core
  bare : cutoff =ᶠ[𝓝ˢ w.prism.floorᶜ] 0
  down : EqOn lift 1 toPlanarAdjustment.toCrossingWindow.holeᶜ
  high : lift =ᶠ[𝓝 (toPlanarAdjustment.toCrossingWindow.toCenteredParams.interpolatedChart 0)] 0

variable {o : Orientation.Field M} {L : Fin 3 → Ribbon M} {w : CrossingArcs} {f : Solid → M.X}

local instance : T2Space floorPlane.X := inferInstanceAs (T2Space Base)
local instance : SecondCountableTopology floorPlane.X :=
  inferInstanceAs (SecondCountableTopology Base)

lemma heightAdjustment (h : Cast o L w f) : Nonempty (HeightAdjustment o L w f) := by
  obtain ⟨a⟩ := planarAdjustment h
  obtain ⟨r, s, m, b, c⟩ := bump floorPlane w.prism.floor_open.isClosed_compl
    a.compact.isClosed (disjoint_left.mpr (fun _ x y => x (a.sub y)))
  have op : IsOpen a.hole :=
    LocalDiffeoAt.isOpen_image _ (window_open _) (fun _ k => (a.pos_sq _ (a.hole_sub k)).regular)
  have g : a.interpolatedChart 0 ∈ a.hole := ⟨_, mem_window.mpr (by simp [a.radius_pos]), rfl⟩
  obtain ⟨l, s', m', b', c'⟩ := bump floorPlane (s := {a.interpolatedChart 0})
    isClosed_singleton op.isClosed_compl
    (disjoint_singleton_left.mpr (fun k => k g))
  exact ⟨a, r, l, s, m, s', m', fun _ k => (c.filter_mono (nhds_le_nhdsSet k)).eq_of_nhds, b,
    fun _ k => (c'.filter_mono (nhds_le_nhdsSet k)).eq_of_nhds,
    b'.filter_mono (nhds_le_nhdsSet rfl)⟩

namespace HeightAdjustment
variable (a : HeightAdjustment o L w f)
include a

def liftAt (i : Fin 3) : Base → ℝ :=
  if i = 1 then a.lift else 1

def factor (i : Fin 3) (x : Base) :=
  a.cutoff x * a.liftAt i x

lemma plate_m (i x) : a.liftAt i x ∈ seg := by
  unfold liftAt; split
  · exact a.lift_m x
  exact seg_one

lemma factor_m (i x) : a.factor i x ∈ seg :=
  ⟨mul_nonneg (a.cutoff_m _).1 (a.plate_m ..).1,
    (mul_le_of_le_one_left (a.plate_m ..).1 (a.cutoff_m _).2).trans (a.plate_m ..).2⟩

lemma plate_s (i x) : SmoothAt floorPlane R (a.liftAt i) x := by
  unfold liftAt; split
  · exact a.lift_s x
  exact smoothAt_const (B := R) (1 : ℝ)

def adjustPoint (i : Fin 3) (x : Solid) : Solid :=
  ((a.q i).f 1 x.1, mix (a.factor i x.1) x.2 (middle w.prism.z))

lemma adjustPoint_height {i x} (m : x ∈ w.trace i) : (a.adjustPoint i x).2 ∈ w.prism.z.op :=
  mix_convex (convex_Ioo _ _) (a.factor_m ..) (trace_height a.proper m) (middle_in _)

lemma adjustPoint_block {i x} (m : x ∈ w.trace i) : a.adjustPoint i x ∈ w.prism.block :=
  ⟨((a.within i).mono (a.sub.trans w.prism.floor_sub)).maps 1
    (a.proper.within i m).1, w.prism.z.sub (a.adjustPoint_height m)⟩

omit a in
def verticalVector (f : Solid → M.X) (x : Solid) (r : ℝ) : ModelSpace M :=
  r • derivAt ambientSpace M f x Diagram.vertical

structure AdjustedCrossing (i : Fin 3) (y : Ribbon M) : Prop where
  move : Ribbon.Isotopic (L i) y
  support_iff (x) : x ∈ w.prism.block →
    (f x ∈ y.s ↔ x ∈ a.adjustPoint i '' w.trace i)
  verticalVector_eq (x : Solid) (m : x ∈ w.trace i) (r : ℝ)
      (h : (L i).v (f x) = verticalVector f x r) :
    y.v (f (a.adjustPoint i x)) =
      verticalVector f (a.adjustPoint i x) (mix (a.cutoff x.1) r (radius w.prism.z))
  off (x) : x ∉ f '' w.prism.block →
    (x ∈ y.s ↔ x ∈ (L i).s) ∧ (x ∈ (L i).s → y.v x = (L i).v x)

def coordinates (_a : HeightAdjustment o L w f) : M.X → Solid :=
  Function.invFunOn f w.prism.block

lemma read_coordinates {x} (m : x ∈ w.prism.block) : a.coordinates (f x) = x :=
  a.cast.inj.leftInvOn_invFunOn m

lemma central {x} (m : x ∈ w.prism.center) :
    LocalDiffeoAt ambientSpace M f x :=
  (a.cast.positive _ (w.prism.sub m)).regular

lemma near_coordinates {x} (m : x ∈ w.prism.center) :
    a.coordinates ∘ f =ᶠ[𝓝 x] id :=
  eventually_of_mem (w.prism.core_open.mem_nhds m) fun _ n => a.read_coordinates (w.prism.sub n)

lemma coordinates_here {x} (m : x ∈ w.prism.center) :
    LocalDiffeoAt M ambientSpace a.coordinates (f x) :=
  (a.central m).of_left (a.near_coordinates m)

lemma coordinates_mem {x} (m : x ∈ w.prism.center) :
    ∀ᶠ z in 𝓝 (f x), a.coordinates z ∈ w.prism.block ∧ f (a.coordinates z) = z := by
  refine (a.central m).lift ?_
  filter_upwards [w.prism.core_open.mem_nhds m] with y n
  rw [a.read_coordinates (w.prism.sub n)]
  exact ⟨w.prism.sub n, rfl⟩

lemma outside_projected_box {i x} (m : x ∈ (L i).s)
    (n : x ∉ f '' w.prism.center) {u} (b : u ∈ w.prism.block) (e : f u = x) :
    u.1 ∉ w.prism.floor := by
  subst x
  exact fun k => n ⟨u, ⟨k, trace_height a.proper ((a.cast.screen i _ b).mp m)⟩, rfl⟩

lemma cutoff_locally_zero [T2Space M.X] {i x} (m : x ∈ (L i).s) (n : x ∉ f '' w.prism.center) :
    ∀ᶠ z in 𝓝 x, ∀ u ∈ w.prism.block, f u = z → a.cutoff u.1 = 0 := by
  obtain ⟨v, op, s, k⟩ := mem_nhdsSet_iff_exists.mp a.bare
  have cp := w.prism.compact.inter_right (op.isClosed_compl.preimage
    (continuous_fst (Y := ℝ)))
  have g := cp.image_of_continuousOn (f := f)
    (fun _ h => (a.cast.smoothAt h.1).continuous.continuousWithinAt)
  refine eventually_of_mem (g.isClosed.isOpen_compl.mem_nhds ?_) ?_
  · rintro ⟨y, ⟨b, h⟩, e⟩
    exact h (s (a.outside_projected_box m n b e))
  exact fun _ h u b e => k (by_contra fun l => h ⟨u, ⟨b, l⟩, e⟩)

section HeightAdjustment

variable (i : Fin 3)

def inner (x : M.X) : ModelSpace M :=
  let z := a.coordinates x
  let p := a.cutoff z.1
  (1-p) • (L i).v x + p • verticalVector f z (radius w.prism.z)

open Classical in
def vectorField (x : M.X) : ModelSpace M :=
  if x ∈ f '' w.prism.block then a.inner i x else (L i).v x

lemma vectorField_off_block {x} (n : x ∉ f '' w.prism.block) :
    a.vectorField i x = (L i).v x :=
  ite_eq_right n

lemma vectorField_on_block {x} (m : x ∈ f '' w.prism.block) :
    a.vectorField i x = a.inner i x :=
  ite_eq_left m

lemma vectorField_velocityAlong [T2Space M.X] {x} (m : x ∈ (L i).s) :
    VelocityAlong M M id (a.vectorField i) (L i).s x := by
  have v := (L i).along x m
  by_cases c : x ∈ f '' w.prism.center
  · obtain ⟨y, h, rfl⟩ := c
    have t := (a.coordinates_here h).smoothAt
    have k :
        VelocityAlong M M id (fun z => verticalVector f (a.coordinates z) (radius w.prism.z))
          (L i).s (f y) := by
      have j : SmoothAt ambientSpace M f (a.coordinates (f y)) :=
        by rw [a.read_coordinates (w.prism.sub h)]; exact (a.central h).smoothAt
      exact (((Skein.FramedCurve.along_vertical t.smoothGermWithin).post m j).smul
        (smoothAt_const (B := R) (radius w.prism.z)).smoothGermWithin m).congr
        (((a.coordinates_mem h).filter_mono nhdsWithin_le_nhds).mono (fun _ r => r.2)) .rfl
    have r := t.fst.comp_smoothMap (a.cutoff_s _)
    have p : VelocityAlong M M id (a.inner i) (L i).s (f y) :=
      (v.smul (((smoothAt_const (B := R) (1 : ℝ)).sub r).smoothGermWithin) m).add (k.smul r.smoothGermWithin m) m
    exact p.congr .rfl (((a.coordinates_mem h).filter_mono nhdsWithin_le_nhds).mono
      (fun _ r => (a.vectorField_on_block i ⟨_, r⟩).symm))
  refine v.congr .rfl ?_
  filter_upwards [(a.cutoff_locally_zero m c).filter_mono nhdsWithin_le_nhds] with z q
  symm
  by_cases n : z ∈ f '' w.prism.block
  · rw [a.vectorField_on_block i n]
    obtain ⟨y, b, rfl⟩ := n
    simp [inner, a.read_coordinates b, q y b rfl]
  exact a.vectorField_off_block i n

lemma vectorField_of_vertical {x} (m : x ∈ w.prism.block) {r}
    (h : (L i).v (f x) = verticalVector f x r) :
    a.vectorField i (f x) = verticalVector f x (mix (a.cutoff x.1) r (radius w.prism.z)) := by
  rw [a.vectorField_on_block i ⟨x, m, rfl⟩]
  simp only [inner, h, a.read_coordinates m, verticalVector, mix, add_smul, smul_smul]

lemma vectorField_pos_smul {x} (m : x ∈ (L i).s) :
    ∃ r : ℝ, 0 < r ∧ a.vectorField i x = r • (L i).v x := by
  by_cases n : x ∈ f '' w.prism.block
  · obtain ⟨y, b, rfl⟩ := n
    obtain ⟨r, p, e⟩ := a.cast.up i y ((a.cast.screen i _ b).mp m)
    refine ⟨_, div_pos (mix_convex (convex_Ioi _) (a.cutoff_m y.1) p (radius_pos w.prism.z)) p, ?_⟩
    rw [a.vectorField_of_vertical i b e, e, smul_smul, div_mul_cancel₀ _ p.ne']
    rfl
  exact ⟨1, zero_lt_one, (a.vectorField_off_block i n).trans (one_smul ℝ _).symm⟩

variable [T2Space M.X]

lemma transverseField_vectorField : TransverseField M (L i).s (a.vectorField i) :=
  ⟨(L i).curveSet, fun _ => a.vectorField_velocityAlong i, fun x m => by
    obtain ⟨r, p, e⟩ := a.vectorField_pos_smul i m
    rw [e, Submodule.smul_mem_iff _ p.ne']
    exact (L i).out _ m⟩

def reframedRibbon : Ribbon M :=
  Ribbon.ofTransverseField _ _ (a.transverseField_vectorField i) (L i).interiorPoint

lemma reframedRibbon_v {x} (m : x ∈ (L i).s) : (a.reframedRibbon i).v x = a.vectorField i x :=
  Ribbon.ofTransverseField_v m

lemma isotopic_reframedRibbon : Ribbon.Isotopic (L i) (a.reframedRibbon i) := by
  refine Ribbon.isotopic_scale rfl (fun x m => ?_)
  rw [a.reframedRibbon_v i m]
  exact a.vectorField_pos_smul i m

end HeightAdjustment

variable (i : Fin 3)

lemma joint {x : Base}
    (p : x ∈ shadow (branch w i true) '' seg)
    (q : x ∈ shadow (branch w i false) '' seg) :
    a.liftAt i =ᶠ[𝓝 x] 0 := by
  have e : i = 1 := by
    by_contra n
    exact disjoint_left.mp (a.proper.separate i n) p q
  subst i
  obtain ⟨t, m, rfl⟩ := p
  obtain ⟨u, n, h⟩ := q
  obtain ⟨rfl, _⟩ := (a.only t m u n).mp h.symm
  have z := a.high
  rw [a.zero true] at z
  exact z

def AdmissibleShift (x : Base) : Set ℝ :=
  {r | ∀ b t, t ∈ seg → shadow (branch w i b) t = x →
    r = a.liftAt i x * (middle w.prism.z - (branch w i b t).2)}

lemma admissibleShift_coordinates {x : Base} (m : x ∈ projectedTrace w i) :
    ∃ g : Base → ℝ, SmoothAt floorPlane R g x ∧ ∀ᶠ y in 𝓝 x, g y ∈ a.AdmissibleShift i y := by
  rw [projectedTrace_eq] at m
  obtain ⟨b, t, p, rfl⟩ := mem_iUnion.mp m
  by_cases n : shadow (branch w i b) t ∈ shadow (branch w i (!b)) '' seg
  · have e : a.liftAt i =ᶠ[𝓝 (shadow (branch w i b) t)] 0 := by
      cases b
      · exact a.joint i n ⟨t, p, rfl⟩
      exact a.joint i ⟨t, p, rfl⟩ n

    refine ⟨_, smoothAt_const (B := R) (0 : ℝ), ?_⟩
    filter_upwards [e] with y q
    intro c s _ _
    rw [q, Pi.zero_apply, zero_mul]
  have h := bend a.proper i b
  obtain ⟨r, s, e⟩ := (h.flat.reg t p).ret
  refine ⟨_, (a.plate_s i _).mul ((smoothAt_const (B := R) (middle w.prism.z)).sub
    (s.comp_smoothMap (show SmoothAt R ambientSpace (branch w i b) _ from by
      rw [show r (shadow (branch w i b) t) = t from e.eq_of_nhds]
      exact h.smooth t p)).snd), ?_⟩
  have q : ∀ᶠ y in 𝓝[shadow (branch w i b) '' seg] (shadow (branch w i b) t),
      ∀ u ∈ seg, shadow (branch w i b) u = y → r y = u := by
    erw [← h.flat.map_span p, eventually_map]
    filter_upwards [e.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with v k l u z f'
    exact k.trans (h.flat.inj z l f').symm
  filter_upwards [(bend a.proper i (!b)).flat.compact.isClosed.isOpen_compl.mem_nhds n,
    eventually_nhdsWithin_iff.mp q] with y yn k
  intro c u l z
  have : c = b ∨ c = !b := by cases c <;> cases b <;> simp
  rcases this with e'|rfl
  · subst c
    simp only [comp_apply]
    rw [k ⟨u, l, z⟩ u l z]
  exact (yn ⟨u, l, z⟩).elim

structure VerticalShift where
  add : Base → ℝ
  smoothAt : ∀ x, SmoothAt floorPlane R add x
  off : ∀ x, a.cutoff x = 0 → add x = 0
  target : ∀ x ∈ w.trace i, x.2 + add x.1 = (a.adjustPoint i x).2

lemma verticalShift : Nonempty (a.VerticalShift i) := by
  have cl : IsClosed (projectedTrace w i) :=
    ((a.proper.trace_compact i).image continuous_fst).isClosed
  have cv (x) : Convex ℝ (a.AdmissibleShift i x) := by
    intro r h s k u v _ _ e b t m p
    rw [h b t m p, k b t m p, ← add_smul, e, one_smul]
  obtain ⟨g, s, r⟩ := convex_constraints floorPlane R.atlas.dim cl
    (a.AdmissibleShift i) (fun x _ => cv x) (fun _ m =>
      let ⟨_, u, v⟩ := a.admissibleShift_coordinates i m
      ⟨_, u.smoothGermWithin, v.filter_mono nhdsWithin_le_nhds⟩)
  change Base → ℝ at g
  refine ⟨fun x => a.cutoff x * g x, fun x => (a.cutoff_s x).mul (s x),
    fun x e => by simp [e],fun x m => ?_⟩
  have p := r _ ⟨x, m, rfl⟩
  rw [trace] at m
  obtain ⟨b, t, u, rfl⟩ := mem_iUnion.mp m
  rw [p b t u rfl]
  simp only [adjustPoint, mix, factor]
  ring

end HeightAdjustment

lemma vertical_affine {F : Solid → Solid} {x : Solid} (s : SmoothAt ambientSpace ambientSpace F x)
    {c : Base} {b r : ℝ} (e : ∀ z : ℝ, F (x.1, z) = (c, b + r*z)) :
    derivAt ambientSpace ambientSpace F x Diagram.vertical = r • vertical := by
  change SmoothAt ambientSpace ambientSpace F (x.1, x.2) at s
  refine (s.d_slice (1 : ℝ)).symm.trans ?_
  have h : SmoothAt R R (fun z : ℝ => b+r*z) x.2 :=
    (smoothAt_const (B := R) b).add ((smoothAt_const (B := R) r).mul smoothAt_id)
  have t : derivAt R R (fun z : ℝ => b+r*z) x.2 (1 : ℝ) = r := by
    erw [d_self]
    simpa only [mul_one] using! (((hasDerivAt_id' x.2).const_mul r).const_add b).deriv
  erw [funext e, (smoothAt_const (B := floorPlane) c).d_pair h, d_const]
  change ((0 : Base), derivAt R R _ _ (1 : ℝ)) = r • Diagram.vertical
  rw [t]
  simp [Diagram.vertical]
  rfl

namespace HeightAdjustment.VerticalShift
variable {a : HeightAdjustment o L w f} {i : Fin 3} (k : a.VerticalShift i)

def liftedMotion (t : ℝ) (x : Solid) : Solid :=
  ((a.q i).f t x.1, x.2 + t * k.add x.1)

lemma smoothAt_liftedMotion (z : ℝ × Solid) :
    SmoothAt (R.prod ambientSpace) ambientSpace (uncurry k.liftedMotion) z :=
  ((smoothAt_fst.pair smoothAt_snd.fst).comp_smoothMap ((a.q i).smoothAt _)).pair
    (smoothAt_snd.snd.add (smoothAt_fst.mul (smoothAt_snd.fst.comp_smoothMap (k.smoothAt _))))

lemma inv (t : ℝ) :
    ∃ g : Solid → Solid, LeftInverse g (k.liftedMotion t) ∧ ∀ z,
      SmoothAt ambientSpace ambientSpace g z := by
  let u := fun x : Solid => ((a.q i).f t).symm x.1
  have s : ∀ x, SmoothAt ambientSpace floorPlane u x :=
    fun _ => smoothAt_fst.comp_smoothMap ((a.q i).symm.localDiffeoAt t _).smoothAt
  exact ⟨fun y => (u y,y.2 - t*k.add (u y)), fun x => by simp [liftedMotion,u],
    fun y => (s y).pair (smoothAt_snd.sub ((smoothAt_const (B := R) t).mul ((s y).comp_smoothMap (k.smoothAt _))))⟩

lemma inj (t) : Injective (k.liftedMotion t) :=
  let ⟨_, h, _⟩ := k.inv t; h.injective

lemma imm (t x) : ImmersionAt ambientSpace ambientSpace (k.liftedMotion t) x := by
  obtain ⟨g, h, s⟩ := k.inv t
  refine ImmersionAt.of_comp ?_ ((smoothAt_const (B := R) t).pair smoothAt_id |>.comp_smoothMap
      (k.smoothAt_liftedMotion _)) (s _)
  rw [h.id]
  exact localDiffeoAt_id.immersionAt

lemma derivAt_liftedMotion_vertical (t x) :
    derivAt ambientSpace ambientSpace (k.liftedMotion t) x Diagram.vertical = vertical := by
  simpa using! vertical_affine (k.imm t x).smoothAt (c := (a.q i).f t x.1)
    (b := t*k.add x.1) (r := 1) (by simp [liftedMotion, add_comm])

lemma start (x) : k.liftedMotion 0 x = x := by
  have e : (a.q i).f 0 x.1 = x.1 := congrFun (a.q i).start _
  simp [liftedMotion, e]

lemma finish {x} (m : x ∈ w.trace i) : k.liftedMotion 1 x = a.adjustPoint i x := by
  simp only [liftedMotion, one_mul, k.target x m]
  rfl

lemma block {x t} (s : t ∈ seg) (m : x ∈ w.trace i) : k.liftedMotion t x ∈ w.prism.block := by
  have l := a.proper.within i m
  refine ⟨((a.within i).mono (a.sub.trans w.prism.floor_sub)).maps t l.1, ?_⟩
  have e : (k.liftedMotion t x).2 = mix t x.2 (a.adjustPoint i x).2 := by
    rw [← k.target x m]; simp only [liftedMotion, mix]; ring
  rw [e]
  exact mix_convex (convex_Icc _ _) s l.2 (a.adjustPoint_block m).2

lemma stationary (t : ℝ) {x : Solid} (m : a.cutoff x.1 = 0) :
    k.liftedMotion t x = x := by
  have n : x.1 ∉ a.core := fun c => zero_ne_one (m.symm.trans (a.cutoff_one c))
  simp [liftedMotion, k.off _ m, (a.within i).fixed t n]

open Classical in
def carry (t : ℝ) (y : M.X) :=
  if y ∈ f '' w.prism.block then f (k.liftedMotion t (a.coordinates y)) else y

lemma carry_on (t) {y} (m : y ∈ f '' w.prism.block) :
    k.carry t y = f (k.liftedMotion t (a.coordinates y)) := ite_eq_left m

lemma carry_in (t) {x} (m : x ∈ w.prism.block) :
    k.carry t (f x) = f (k.liftedMotion t x) := by
  rw [k.carry_on t ⟨_, m, rfl⟩, a.read_coordinates m]

lemma carry_off (t) {y} (n : y ∉ f '' w.prism.block) :
    k.carry t y = y := ite_eq_right n

lemma carry_start : k.carry 0 = id := by
  funext y
  by_cases m : y ∈ f '' w.prism.block
  · obtain ⟨x, l, rfl⟩ := m
    rw [k.carry_in _ l, k.start]
    rfl
  exact k.carry_off _ m

lemma preserves_block {t} (s : t ∈ seg) {y} (m : y ∈ (L i).s) :
    k.carry t y ∈ f '' w.prism.block ↔ y ∈ f '' w.prism.block := by
  by_cases n : y ∈ f '' w.prism.block
  · refine iff_of_true ?_ n
    obtain ⟨x, b, rfl⟩ := n
    exact ⟨_, k.block s ((a.cast.screen i _ b).mp m), (k.carry_in t b).symm⟩
  rw [k.carry_off t n]

lemma carry_inj {t} (s : t ∈ seg) : InjOn (k.carry t) (L i).s := by
  intro y m z n e
  have g := k.preserves_block s m
  rw [e, k.preserves_block s n] at g
  by_cases p : y ∈ f '' w.prism.block
  · obtain ⟨x, b, rfl⟩ := p
    obtain ⟨u, l, rfl⟩ := g.mpr ⟨_, b, rfl⟩
    rw [k.carry_in t b, k.carry_in t l] at e
    exact congrArg f (k.inj t (a.cast.inj
      (k.block s ((a.cast.screen i _ b).mp m))
      (k.block s ((a.cast.screen i _ l).mp n)) e))
  rwa [k.carry_off t p, k.carry_off t (mt g.mp p)] at e

variable [T2Space M.X]

lemma still {x} (m : x ∈ (L i).s) (n : x ∉ f '' w.prism.center) :
    ∀ᶠ y in 𝓝 x, ∀ t, k.carry t y = y := by
  filter_upwards [a.cutoff_locally_zero m n] with y h t
  by_cases b : y ∈ f '' w.prism.block
  · obtain ⟨z, p, rfl⟩ := b
    rw [k.carry_in t p, k.stationary t (h z p rfl)]
  exact k.carry_off t b

lemma still_d {x} (m : x ∈ (L i).s) (n : x ∉ f '' w.prism.center) (t v) :
    derivAt M M (k.carry t) x v = v := by
  have e : k.carry t =ᶠ[𝓝 x] id := (k.still m n).mono fun _ h => h t
  rw [d_congr e, d_id]
  rfl

lemma carry_imm {t} (s : t ∈ seg) {x} (m : x ∈ (L i).s) : ImmersionAt M M (k.carry t) x := by
  by_cases n : x ∈ f '' w.prism.center
  · obtain ⟨y, c, rfl⟩ := n
    have b := w.prism.sub c
    have l : k.liftedMotion t (a.coordinates (f y)) ∈ w.prism.block := by
      rw [a.read_coordinates b]; exact k.block s ((a.cast.screen i _ b).mp m)
    exact ((LocalDiffeoAt.immersionAt (a.cast.positive _ l).regular).comp
        ((k.imm t _).comp (a.coordinates_here c).immersionAt)).congr
      ((a.coordinates_mem c).mono fun _ h => (k.carry_on t ⟨_, h⟩).symm)
  exact localDiffeoAt_id.immersionAt.congr ((k.still m n).mono fun _ h => (h t).symm)

lemma carry_s {t} (s : t ∈ seg) {x} (m : x ∈ (L i).s) :
    SmoothAt (R.prod M) M (uncurry k.carry) (t, x) := by
  by_cases n : x ∈ f '' w.prism.center
  · obtain ⟨y, c, rfl⟩ := n
    have b := w.prism.sub c
    have l : k.liftedMotion t (a.coordinates (f y)) ∈ w.prism.block := by
      rw [a.read_coordinates b]; exact k.block s ((a.cast.screen i _ b).mp m)
    exact (((smoothAt_fst.pair ((smoothAt_snd (A := R) (B := M) (z := (t, f y))).comp_smoothMap
            (a.coordinates_here c).smoothAt)).comp_smoothMap
      (k.smoothAt_liftedMotion _)).comp_smoothMap (a.cast.smoothAt l)).congr
      ((continuous_snd.continuousAt.eventually (a.coordinates_mem c)).mono fun _ h =>
        (k.carry_on _ ⟨_, h⟩).symm)
  exact smoothAt_snd.congr ((continuous_snd.continuousAt.eventually (k.still m n)).mono
    fun _ h => (h _).symm)

lemma verticalVector_d {t} (s : t ∈ seg) {x} (m : x ∈ w.trace i) (r) :
    derivAt M M (k.carry t) (f x) (verticalVector f x r) = verticalVector f
      (k.liftedMotion t x) r := by
  have b := a.proper.within i m
  have g := a.cast.maps m
  by_cases c : f x ∈ f '' w.prism.center
  · obtain ⟨y, n, e⟩ := c
    have l : x ∈ w.prism.center := a.cast.inj (w.prism.sub n) b e ▸ n
    have p : k.carry t ∘ f =ᶠ[𝓝 x] f ∘ k.liftedMotion t :=
      eventually_of_mem (w.prism.core_open.mem_nhds l)
        (fun _ h => k.carry_in t (w.prism.sub h))

    have j := d_congr (A := ambientSpace) (B := M) p
    rw [(k.carry_imm s g).smoothAt.d_comp (a.cast.smoothAt b),
      (a.cast.smoothAt (k.block s m)).d_comp (k.imm t x).smoothAt] at j
    have v := DFunLike.congr_fun j Diagram.vertical
    change derivAt M M (k.carry t) (f x) (derivAt ambientSpace M f x Diagram.vertical) =
      derivAt ambientSpace M f (k.liftedMotion t x) (derivAt ambientSpace ambientSpace (k.liftedMotion t) x Diagram.vertical) at v
    rw [k.derivAt_liftedMotion_vertical] at v
    rw [verticalVector, map_smul, v]
    rfl
  rw [k.still_d g c, k.stationary t ((a.cutoff_locally_zero g c).self_of_nhds x b rfl)]

def result (t : ℝ) (s : t ∈ seg) : Ribbon M :=
  (a.reframedRibbon i).map (k.carry t) (fun _ => k.carry_imm s) (k.carry_inj s)

lemma result_s {t} (s : t ∈ seg) :
    (k.result t s).s = k.carry t '' (L i).s := rfl

lemma result_v {t} (s : t ∈ seg) {x} (m : x ∈ (L i).s) :
    (k.result t s).v (k.carry t x) =
      derivAt M M (k.carry t) x ((a.reframedRibbon i).v x) :=
  Ribbon.map_v m

lemma result_zero : a.reframedRibbon i = k.result 0 seg_zero := by
  apply Ribbon.ext
  · rw [result_s, k.carry_start, image_id]
    rfl
  intro x m
  have h := k.result_v seg_zero m
  rw [k.carry_start, d_id] at h
  exact h.symm

lemma adjustedCrossing : a.AdjustedCrossing i (k.result 1 seg_one) where
  move := by
    refine (a.isotopic_reframedRibbon i).trans ?_
    rw [k.result_zero]
    exact Ribbon.isotopic_map (a.reframedRibbon i)
      (fun _ s _ m => k.carry_s s m)
      (fun _ s _ m => k.carry_imm s m) (fun _ => k.carry_inj)
  support_iff x b := by
    rw [result_s]
    constructor
    · rintro ⟨y, m, e⟩
      obtain ⟨z, l, rfl⟩ := (k.preserves_block seg_one m).mp ⟨_, b, e.symm⟩
      have n := (a.cast.screen i _ l).mp m
      rw [k.carry_in _ l, k.finish n] at e
      exact ⟨_, n, a.cast.inj (a.adjustPoint_block n) b e⟩
    rintro ⟨y, m, rfl⟩
    exact ⟨_, a.cast.maps m, by rw [k.carry_in _ (a.proper.within i m), k.finish m]⟩
  verticalVector_eq x m r h := by
    have l := a.cast.maps m
    have b := a.proper.within i m
    rw [← k.finish m, ← k.carry_in _ b, k.result_v _ l,
      a.reframedRibbon_v i l, a.vectorField_of_vertical i b h, k.verticalVector_d seg_one m]
  off x n := by
    rw [result_s]
    refine ⟨⟨?_, fun m => ⟨x, m, k.carry_off _ n⟩⟩, fun m => ?_⟩

    · rintro ⟨y, m, rfl⟩
      rwa [k.carry_off _ (mt (k.preserves_block seg_one m).mpr n)]
    have v := k.result_v seg_one m
    rwa [k.carry_off _ n, k.still_d m (fun h => n (image_mono w.prism.sub h)),
      a.reframedRibbon_v i m, a.vectorField_off_block i n] at v

end HeightAdjustment.VerticalShift

structure NormalizedTriple (o : Orientation.Field M) (L : Fin 3 → Ribbon M) (w : CrossingArcs)
    (f : Solid → M.X)
    extends HeightAdjustment o L w f where
  adjustedRibbons : Fin 3 → Ribbon M
  adjustedCrossing (i) : toHeightAdjustment.AdjustedCrossing i (adjustedRibbons i)

lemma normalizedTriple [T2Space M.X] (h : Cast o L w f) : Nonempty (NormalizedTriple o L w f) :=
  let a := Classical.choice (heightAdjustment h)
  let k := fun i => Classical.choice (a.verticalShift i)
  ⟨a, _, fun i => (k i).adjustedCrossing⟩

end CrossingNormalization
end Diagram

end

end OAI.Geometry.ExoticSphere

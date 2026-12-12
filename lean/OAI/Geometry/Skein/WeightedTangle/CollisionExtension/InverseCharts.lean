import OAI.Geometry.Skein.WeightedTangle.CollisionExtension.Straightening
import OAI.Geometry.Skein.WeightedTangle.CrossingTransport

/-!
Uniform bounds on inverse charts near an ordered double point control the tangent directions and
orientations of the two strands.
-/

/-! Sections and conormals. -/

namespace OAI.Geometry.Skein.WeightedTangle

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open Manifold.Gluing Set Function Filter _root_.Topology PhasedTangle FramedFamily
open TangleCategory (Frame support pullFrame Euclidean)
open _root_.CategoryTheory
variable {M N : Manifold.Collars.CollaredPiece 2} {P Q : Topology.Prism} {I : Type}
  {L : I → Manifold.Collars.CollaredPiece 2}

namespace CollisionExtension
variable {X Y : Labels} {g : Prop}

open Manifold.TangentOrientation Manifold.Cutting Crossing

abbrev transverseInclusion := ContinuousLinearMap.inl ℝ Plane ℝ

def transverseFrame (w : Frame ChartSpace) (v : PortCoordinates) : FrameMap :=
  (w v).comp transverseInclusion

lemma det_comp {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (f g : E →L[ℝ] E) :
    (f.comp g).det = f.det * g.det :=
  LinearMap.det_comp f.toLinearMap g.toLinearMap

lemma det_block (w : PortCoordinates →L[ℝ] Plane) :
    (w.prod axialProjection).det = (w.comp transverseInclusion).det := by
  let f := (w.comp transverseInclusion).prodMap (ContinuousLinearMap.id ℝ ℝ)
  have e : w.prod axialProjection = ((ContinuousLinearMap.id ℝ PortCoordinates) +
      axialProjection.smulRight (w (0,1),0)).comp f := by
    apply ContinuousLinearMap.ext
    rintro ⟨v, t⟩
    change (w (v, t), t) = (w (v, 0) + t • w (0, 1), t + t • (0 : ℝ))
    rw [← map_smul, ← map_add]
    simp
  rw [e, det_comp, OrientedIso.det_one_rank]
  rw [show axialProjection (w (0, 1), 0) = 0 from rfl, add_zero, one_mul]
  change LinearMap.det ((w.comp transverseInclusion).toLinearMap.prodMap (LinearMap.id :
        ℝ →ₗ[ℝ] ℝ)) = _
  rw [LinearMap.det_prodMap, LinearMap.det_id, mul_one]

def positiveFrame (w : Frame ChartSpace) (v : PortCoordinates) :=
  OrientedIso coordinateOrientation coordinateOrientation ((w v).prod axialProjection)

lemma positiveInsertion_iff (w : Frame ChartSpace) (v : PortCoordinates) :
    positiveFrame w v ↔ 0 < (transverseFrame w v).det := by
  unfold positiveFrame
  rw [OrientedIso.iff_pos ChartSpace.atlas.dim, det_block]; rfl

open scoped ContDiff

lemma localFrame_smoothGerm {z : P.E × PortCoordinates} {f : P.E × PortCoordinates → Plane}
    (h : SmoothAt ((vec P.E).prod ChartSpace) (TangleCategory.Euclidean 2) f z) :
    SmoothAt ((vec P.E).prod ChartSpace) FrameSpace (fun q =>
      (derivAt ChartSpace (TangleCategory.Euclidean 2) (fun v => f (q.1,v)) q.2).comp transverseInclusion) z := by
  have a : SmoothAt (vec (P.E × PortCoordinates)) (TangleCategory.Euclidean 2) f z :=
    PlotAt.post (B := (vec P.E).prod ChartSpace)
      (((smoothAt_self_iff ..).mpr (.of_forall fun _ => contDiffAt_fst) :
        SmoothAt (vec (P.E × PortCoordinates)) (vec P.E) Prod.fst z).pair
      ((smoothAt_self_iff ..).mpr (.of_forall fun _ => contDiffAt_snd) :
        SmoothAt (vec (P.E × PortCoordinates)) ChartSpace Prod.snd z))
      h
  refine PlotAt.post (smoothAt_fst.prodVec smoothAt_snd)
    (?_ : SmoothAt (vec (P.E × PortCoordinates)) FrameSpace (fun q =>
      (derivAt ChartSpace (TangleCategory.Euclidean 2) (fun v => f (q.1, v)) q.2).comp transverseInclusion) z)
  apply (smoothAt_self_iff ..).mpr
  filter_upwards [(smoothAt_self_iff ..).mp a] with y e
  have d (q : P.E × PortCoordinates) :
      derivAt ChartSpace (TangleCategory.Euclidean 2) (fun v => f (q.1, v)) q.2 =
      fderiv ℝ (fun v => f (q.1, v)) q.2 := d_self ..
  simp only [d]
  exact (ContDiffAt.fderiv (n := ∞) (f := fun (q : P.E × PortCoordinates) v => f (q.1, v))
      (g := Prod.snd)
     (e.comp _ (contDiffAt_fst.fst.prodMk contDiffAt_snd)) contDiffAt_snd (by simp)).clm_comp contDiffAt_const

variable {A B : OpenManifold 3} {p : P} {x : A.X}

lemma Filament.localFrame {n : ℕ} {S : OpenManifold n} {y : S.X}
    {g} (a : PlotAt S ChartSpace g p y)
    {w : P → Frame ChartSpace} (h : Filament w p (g p y))
    (hit : ∀ᶠ z : P × S.X in 𝓝 (p, y), w z.1 (g z.1 z.2) ≠ 0) :
    PlotAt S FrameSpace (fun q v => transverseFrame (w q) (g q v)) p y := by
  have t := a.tendsto_graph
  filter_upwards [h, a] with s u i m
  obtain ⟨f, hf, ef⟩ := u m
  obtain ⟨k, hk, ek⟩ := i m
  have b := localFrame_smoothGerm (P := P) hf
  have e : k (p.val, y) = g p y := ek.self_of_nhds m
  rw [← e] at b
  refine ⟨_, PlotAt.post (smoothAt_fst.pair hk) b, ?_⟩
  filter_upwards [t.eventually ef, ek, hit] with z l e j m
  have r :
      derivAt ChartSpace (TangleCategory.Euclidean 2) (fun v => f (z.1.val, v)) (g z.1 z.2) =
        w z.1 (g z.1 z.2) :=
    ((l m).2 j).2
  simp only [comp_apply, e m, r]; rfl

lemma support_back {f} (h : LocalDiffeoAt A B f x) (w : Frame B) :
    pullFrame A f w x ≠ 0 ↔ w (f x) ≠ 0 :=
  not_congr (h.cancel (b' := 0))

lemma Filament.pull {u : Orientation.Field A} {v : Orientation.Field B}
    {g} (a : PlotAt A B g p x) (pos : Manifold.Orientation.PreservesOrientationAt u v (g p) x)
    {w : P → Frame B} (h : Filament w p (g p x)) :
    Filament (fun q => pullFrame A (g q) (w q)) p x := by
  have pos := plot_positive a pos
  have t := a.tendsto_graph
  filter_upwards [h, a] with s h a i
  obtain ⟨f, hf, ef⟩ := h i
  obtain ⟨k, hk, ek⟩ := a i
  have d : k (p.val, x) = g p x := ek.self_of_nhds i
  refine ⟨_, PlotAt.post (smoothAt_fst.pair hk)
    (show SmoothAt ((vec P.E).prod B) (TangleCategory.Euclidean 2) f (p.val,k (p.val,x)) from by rw [d]; exact hf),?_⟩
  filter_upwards [pos, t.eventually ef,
    slice_germ (K := B) ek, (PlotAt.pv.comp t).eventually hf.near] with z r j e hsmooth m
  have rg : LocalDiffeoAt A B (g z.1) z.2 := r.regular
  specialize e m
  rw [support_back rg]
  constructor
  · simp only [comp_apply]
    change f (z.1.val, k (z.1.val, z.2)) = _ ↔ _
    rw [show k _ = _ from e.self_of_nhds]
    exact (j m).1
  intro l
  obtain ⟨sj, eq⟩ := (j m).2 l
  refine ⟨sj.comp rg.bij.2, ?_⟩
  have sf : SmoothAt B (TangleCategory.Euclidean 2) (fun y => f (z.1.val, y)) (g z.1 z.2) :=
    (show SmoothAt ((vec P.E).prod B) (TangleCategory.Euclidean 2) f (z.1.val, g z.1 z.2) from hsmooth).slice
  rw [d_congr (show _ =ᶠ[𝓝 z.2] ((fun y => f (z.1.val, y)) ∘ g z.1) from
    e.mono fun _ h => congrArg (fun y => f (z.1.val, y)) h), sf.d_comp rg.smoothAt]
  change _ = (w z.1 (g z.1 z.2)).comp _
  exact congrArg (fun d : ModelSpace B →L[ℝ] Plane => d.comp _) eq

lemma invert {f : FrameMap} (h : 0 < f.det) : f.IsInvertible :=
  ⟨(LinearMap.equivOfDetNeZero f.toLinearMap h.ne').toContinuousLinearEquiv, rfl⟩

lemma det_near {f : FrameMap} (h : 0 < f.det) :
    ∀ᶠ g : FrameMap in 𝓝 f, 0 < g.det :=
  ContinuousLinearMap.continuous_det.continuousAt.eventually (lt_mem_nhds h)

lemma inv_smoothGerm {f : FrameMap} (h : 0 < f.det) :
    SmoothAt FrameSpace FrameSpace ContinuousLinearMap.inverse f :=
  (smoothAt_self_iff ..).mpr ((det_near h).mono fun _ k => (invert k).contDiffAt_map_inverse)

abbrev unit : FrameMap := ContinuousLinearMap.id ℝ Plane

lemma commutingSquare {f : FrameMap} (h : 0 < f.det) :
    Tendsto (fun p : FrameMap × FrameMap => p.1.inverse.comp p.2)
      (𝓝 (f, f)) (𝓝 unit) := by
  have a : ContinuousAt ContinuousLinearMap.inverse f := (inv_smoothGerm h).continuous
  rw [show unit = f.inverse.comp f from (invert h).inverse_comp_self.symm]
  exact (a.comp (continuous_fst.continuousAt (x := (f, f)))).clm_comp continuous_snd.continuousAt

/-- Curves on-wire. -/
lemma tangent {w : Frame A} {f} {t}
    (s : SmoothAt R A f t) (h : RegularFrameAt A w (f t))
    (r : ∀ᶠ u in 𝓝 t, w (f u) ≠ 0) (b : ℝ) :
    w (f t) (derivAt R A f t b) = 0 := by
  obtain ⟨g, k, e⟩ := h
  have c : g ∘ f =ᶠ[𝓝 t] fun _ => (0 : Plane) := by
    filter_upwards [s.continuous.eventually e, r] with u e h
    exact e.1.mpr h
  have l := k.d_comp s
  erw [d_congr c, d_const, (e.self_of_nhds.2 r.self_of_nhds).2] at l
  exact DFunLike.congr_fun l.symm b

lemma linePoint_smooth (i) :
    ContDiff ℝ ∞ (fun z : ℝ × ℝ => linePoint i z.1 z.2) := by
  cases i <;> simp only [linePoint, shift, Bool.cond_false, Bool.cond_true] <;> fun_prop

lemma chartSpace_run {w : Frame ChartSpace} {v : PortCoordinates} {i e}
    (s : OnLine i e v) (h : RegularFrameAt ChartSpace w v)
    (r : ∀ᶠ z in 𝓝 v, OnLine i e z → w z ≠ 0) :
    w v (lineDirection i) = 0 := by
  let f := linePoint i e
  have a : ContDiff ℝ ∞ f := (linePoint_smooth i).comp (contDiff_const.prodMk contDiff_id)
  have df (t : ℝ) : derivAt R ChartSpace f t (1 : ℝ) = lineDirection i := by
    rw [show derivAt R ChartSpace f t = fderiv ℝ f t from d_self ..]
    have l :=
      (((hasFDerivAt_id (𝕜 := ℝ) t).smul_const (lineDirection i)).add_const (shift e i • up))
    change HasFDerivAt f _ t at l
    rw [l.fderiv]; exact one_smul ℝ (lineDirection i)
  rw [show v = f (axialProjection v) from s, ← df (axialProjection v)]
  apply tangent ((smoothAt_self_iff ..).mpr (.of_forall fun _ => a.contDiffAt))
  · rw [← show v = f (axialProjection v) from s]; exact h
  rw [show v = f (axialProjection v) from s] at r
  filter_upwards [a.continuous.continuousAt.eventually r] with u r
  exact r (by unfold OnLine f; rw [axialProjection_linePoint])

/-- Inverse chart germs with centers. -/
structure InverseChart (p : P) (x : A.X) (y : B.X)
    (f : P → A.X → B.X) (g : P → B.X → A.X) : Prop where
  base : f p x = y
  src : PlotAt A B f p x
  left : ∀ᶠ z : P × A.X in 𝓝 (p, x), g z.1 (f z.1 z.2) = z.2
  tgt : PlotAt B A g p y
  right : ∀ᶠ z : P × B.X in 𝓝 (p, y), f z.1 (g z.1 z.2) = z.2

lemma inverseChart {f} (a : PlotAt A B f p x) (r : LocalDiffeoAt A B (f p) x)
    {y} (e : f p x = y) :
    InverseChart p x y f (fun q => inverseGerm x (f q)) := by
  subst y
  exact ⟨rfl, a, return_left a r, (return_solution a r).2.1, (return_solution a r).on⟩

namespace InverseChart
variable {y : B.X} {f : P → A.X → B.X} {g : P → B.X → A.X}
  {o : Orientation.Field A} {n : Orientation.Field B}

lemma symm (h : InverseChart p x y f g) : InverseChart p y x g f :=
  ⟨by rw [← h.base]; exact h.left.self_of_nhds, h.tgt, h.right, h.src, h.left⟩

lemma tendsto (h : InverseChart p x y f g) :
    Tendsto (fun z : P × A.X => (z.1, f z.1 z.2)) (𝓝 (p, x)) (𝓝 (p, y)) := by
  rw [← h.base]
  exact h.src.tendsto_graph

lemma inv (h : InverseChart p x y f g) :
    LeftInverse (derivAt B A (g p) y) (derivAt A B (f p) x) := by
  have sy : SmoothAt B A (g p) (f p x) := by rw [h.base]; exact h.tgt.smoothGerm.self_of_nhds
  have d := sy.d_comp (show SmoothAt A B (f p) x from h.src.smoothGerm.self_of_nhds)
  have c : (g p ∘ f p) =ᶠ[𝓝 x] id :=
    ((continuous_const.prodMk continuous_id).continuousAt).eventually h.left
  rw [h.base, d_congr c, d_id] at d
  exact DFunLike.congr_fun d.symm

lemma subdivisionTransport (h : InverseChart p x y f g) :
    Manifold.Orientation.PreservesOrientationAt o n (f p) x ↔ OrientedIso (o.field x) (n.field y)
      (derivAt A B (f p) x) := by
  rw [← h.base]
  exact (show SmoothAt A B (f p) x from h.src.smoothGerm.self_of_nhds).positive_iff

lemma pos (h : InverseChart p x y f g) (r : Manifold.Orientation.PreservesOrientationAt o n
      (f p) x) :
    Manifold.Orientation.PreservesOrientationAt n o (g p) y :=
  h.symm.subdivisionTransport.mpr ((h.subdivisionTransport.mp r).left h.inv)

variable {q : P → A.X → PortCoordinates} {F : P → PortCoordinates → A.X}

lemma positive_iff (h : InverseChart (A := A) (B := ChartSpace) p x (0 : PortCoordinates) q F)
    (r : Manifold.Orientation.PreservesOrientationAt o chartOrientation (q p) x)
    (w : Frame A) :
    positiveFrame (pullFrame ChartSpace (F p) w) (0 : PortCoordinates) ↔
    OrientedIso (o.field x) coordinateOrientation ((w x).prod (axialProjection.comp
          (derivAt A ChartSpace (q p) x))) := by
  unfold positiveFrame pullFrame
  rw [h.symm.base]
  constructor
  · intro j
    convert j.comp (h.subdivisionTransport.mp r) using 1
    apply ContinuousLinearMap.ext
    intro v
    exact Prod.ext (congrArg (w x) (h.inv v).symm) rfl
  · intro j
    have t :
        OrientedIso coordinateOrientation (o.field x) (derivAt ChartSpace A (F p)
            (0 : PortCoordinates)) :=
      h.symm.subdivisionTransport.mp (h.pos r)
    convert j.comp t using 1
    apply ContinuousLinearMap.ext
    intro v
    exact Prod.ext rfl (congrArg axialProjection (h.symm.inv v).symm)

lemma along (h : InverseChart (B := ChartSpace) p x (0 : PortCoordinates) q F) {w : Frame A} {i}
    (s : positiveFrame (pullFrame ChartSpace (F p) w) 0)
    (k : pullFrame ChartSpace (F p) w (0 : PortCoordinates) (lineDirection i) = 0)
    {v} (n : w x v = 0) :
    derivAt A ChartSpace (q p) x v = axialProjection (derivAt A ChartSpace (q p) x v) •
      lineDirection i := by
  apply (OrientedIso.bij s).1
  apply Prod.ext
  · change pullFrame ChartSpace (F p) w (0 : PortCoordinates) _ = pullFrame ChartSpace (F p) w
      (0 : PortCoordinates) _
    rw [map_smul, k, smul_zero]
    unfold pullFrame
    rw [h.symm.base, ContinuousLinearMap.comp_apply]
    exact (congrArg (w x) (h.inv v)).trans n
  · change axialProjection (derivAt A ChartSpace (q p) x v) = axialProjection
      (axialProjection _ • lineDirection i)
    rw [map_smul, axialProjection_lineDirection, smul_eq_mul, mul_one]

end InverseChart
end CollisionExtension

end

end OAI.Geometry.Skein.WeightedTangle

/-! Small crossing blocks and their central-frame test. -/

namespace OAI.Geometry.Skein.WeightedTangle

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open Manifold.Gluing Set Function Filter _root_.Topology PhasedTangle FramedFamily
open TangleCategory (Frame support pullFrame)
open _root_.CategoryTheory
variable {M N : Manifold.Collars.CollaredPiece 2} {P Q : Topology.Prism} {I : Type}
  {L : I → Manifold.Collars.CollaredPiece 2}

namespace CollisionExtension
variable {X Y : Labels} {g : Prop}

open Manifold.TangentOrientation Manifold.Cutting Crossing

structure ChartBounds where
  radiusFactor : ℝ
  pos : 0 < radiusFactor
  admissible : Set FrameMap
  near : admissible ∈ 𝓝 unit

structure LinearChart (M : Manifold.Collars.CollaredPiece 2) where
  weights : Bool → ℝ
  Chart : PortCoordinates → M.inside.X
  offset : ℝ
  radius : ℝ

def base (T : ChartBounds) (D : LinearChart M) : Set PortCoordinates :=
  {v | ‖v‖ < T.radiusFactor * D.radius}

def zone (T : ChartBounds) (D : LinearChart M) : Set M.inside.X :=
  D.Chart '' base T D

def center (D : LinearChart M) := D.Chart 0

def LinearChart.resize (D : LinearChart M) (r : ℝ) := { D with radius := r }

def CenteredCollision (D : LinearChart M) (z : M.inside.X) := D.offset = 0 ∧ center D = z

def pulledFrame (w : Profile M) (D : LinearChart M) (c : ℝ) :=
  TangleCategory.pullFrame ChartSpace D.Chart (w c)

def localFrame (w : Profile M) (D : LinearChart M) (i : Bool) :=
  transverseFrame (pulledFrame w D (D.weights i))

/-- Exact passage and orientation at v. -/
structure StraightensAt (w : Profile M) (D : LinearChart M) (v : PortCoordinates) : Prop where
  pos : Manifold.Orientation.PreservesOrientationAt chartOrientation M.inside.orientation D.Chart v
  lines (i) : w (D.weights i) (D.Chart v) ≠ 0 ↔ OnLine i D.offset v
  rest (c) : w c (D.Chart v) ≠ 0 → c ∈ range D.weights
  positiveFrame (i) : OnLine i D.offset v → positiveFrame (pulledFrame w D (D.weights i)) v

structure RadiusControlsOffset (D : LinearChart M) : Prop where
  radius : 0 < D.radius
  bounds : |D.offset| ≤ D.radius / 4

def Matches (T : ChartBounds) (w : Profile M) (D : LinearChart M) (v u : PortCoordinates) :=
  ∀ i, OnLine i D.offset v → OnLine i D.offset u →
    (localFrame w D i v).inverse.comp (localFrame w D i u) ∈ T.admissible

structure ValidChart (T : ChartBounds) {s : WeightedTangle.Site M}
    {t : ∀ i, WeightedTangle.Site (L i)}
    (x : Term X g t s) (D : LinearChart M) : Prop extends RadiusControlsOffset D where
  sorted : Sorted D.weights
  inj : InjOn D.Chart (base T D)
  free : zone T D ⊆ {z | outside x z}
  straightensAt {v} : v ∈ base T D → StraightensAt x.profile D v
  agrees {v u} : v ∈ base T D → u ∈ base T D → Matches T x.profile D v u

variable {s : P → WeightedTangle.Site M} {t : P → ∀ i, WeightedTangle.Site (L i)}
    {x : ∀ p, Term X g (t p) (s p)}

structure ValidChartAt (T : ChartBounds) (x : ∀ p, Term X g (t p) (s p))
    (D : P → LinearChart M) (p : P) : Prop where
  validChart : ValidChart T (x p) (D p)
  plot {v} : v ∈ base T (D p) → PlotAt ChartSpace (Inner M) (fun q => (D q).Chart) p v
  offset : PlotValAt R (fun q => (D q).offset) p
  scale : PlotValAt R (fun q => (D q).radius) p

structure UniformChart (T : ChartBounds) (x : ∀ p, Term X g (t p) (s p))
    (D : P → LinearChart M) : Prop where
  prints (p) : ValidChartAt T x D p
  key (p q) : (D p).weights = (D q).weights

variable {T : ChartBounds}

lemma key_inj {k : Bool → ℝ} (h : Sorted k) : Injective k := by
  have e : k false ≠ k true := h.2.elim (fun j => by rw [j]; exact h.1) (fun j => j.ne')
  rintro (_|_) (_|_) q
  · rfl
  · exact (e q).elim
  · exact (e q.symm).elim
  · rfl

def OrderedCollision (w : Profile M) (z : M.inside.X) (k : Bool → ℝ) :=
  Sorted k ∧ ∀ i, w (k i) z ≠ 0

lemma Collision.orderedCollision {w : Profile M} {z} (h : Collision w z) :
    ∃ k, OrderedCollision w z k := by
  obtain ⟨c, d, n, a, b⟩ := h
  have e : Before c d ∨ Before d c := by
    by_cases ac : c = 0
    · subst c; exact .inr ⟨n.symm, .inl rfl⟩
    by_cases bd : d = 0
    · exact .inl ⟨ac, .inl bd⟩
    rcases lt_or_gt_of_ne n with h|h
    · exact .inr ⟨bd, .inr h⟩
    · exact .inl ⟨ac, .inr h⟩
  rcases e with e|e
  · exact ⟨fun i => cond i d c, e, Bool.forall_bool.mpr ⟨a, b⟩⟩
  · exact ⟨fun i => cond i c d, e, Bool.forall_bool.mpr ⟨b, a⟩⟩

lemma key_ne {k : Bool → ℝ} (h : Sorted k) : k false ≠ k true :=
  (key_inj h).ne (by decide)

variable {z : M.inside.X}
section
variable {w : Profile M} {k l : Bool → ℝ}

lemma OrderedCollision.collision (h : OrderedCollision w z k) : Collision w z :=
  ⟨_, _, key_ne h.1, h.2 _, h.2 _⟩

lemma OrderedCollision.rest (h : OrderedCollision w z k) (s : TransverseDoublePoints w) {c}
    (hc : w c z ≠ 0) :
    c ∈ range k :=
  (s.uniformlyFiniteWeights (key_ne h.1) (h.2 _) (h.2 _) hc).elim (fun a => ⟨_, a.symm⟩)
    (fun b => ⟨_, b.symm⟩)

lemma unique_key (h : Sorted k) (j : Sorted l) (m : ∀ i, k i ∈ range l) : k = l := by
  obtain ⟨a, e⟩ := m false
  obtain ⟨b, f⟩ := m true
  have n : a ≠ b := fun p => key_ne h ((e.symm.trans (congrArg _ p)).trans f)
  cases a <;> cases b
  · contradiction
  · funext i; cases i; exact e.symm; exact f.symm
  · have t : Before (k true) (k false) := by rw [← f,← e]; exact j
    exact (not_lt_of_ge ((h.2.resolve_left t.1).le) (t.2.resolve_left h.1)).elim
  · contradiction

end

lemma onLine_zero (i) : OnLine i 0 0 := by
  cases i <;> simp [OnLine, linePoint, shift]

lemma crossing_zero {e v} (a : OnLine false e v) (b : OnLine true e v) :
    e = 0 ∧ v = 0 := by
  have y := congrArg altitude (a.symm.trans b)
  simp [linePoint, shift, alt_lineDirection, alt_up] at y
  have t := congrArg (run false) (a.symm.trans b)
  simp [linePoint, run_up, run_lineDirection] at t
  exact ⟨y, a.trans (by simp [linePoint, t, y, shift])⟩

section single
variable {D : LinearChart M}

lemma base_open : IsOpen (base T D) :=
  isOpen_lt continuous_norm continuous_const

lemma base_resize {r} (le : r ≤ D.radius) : base T (D.resize r) ⊆ base T D :=
  fun _ h => lt_of_lt_of_le h (mul_le_mul_of_nonneg_left le T.pos.le)

lemma zone_resize {r} (le : r ≤ D.radius) : zone T (D.resize r) ⊆ zone T D :=
  image_mono (base_resize le)

namespace ValidChart
variable {s : WeightedTangle.Site M} {t : ∀ i, WeightedTangle.Site (L i)}
    {x : Term X g t s}
variable (h : ValidChart T x D)
include h

lemma center : (0 : PortCoordinates) ∈ base T D :=
  show ‖(0 : PortCoordinates)‖ < _ from (norm_zero.trans_lt (mul_pos T.pos h.radius))

lemma localDiffeoAt {v} (m : v ∈ base T D) :
    LocalDiffeoAt ChartSpace (Inner M) D.Chart v :=
  (h.straightensAt m).pos.regular

lemma orderedCollision (e : CenteredCollision D z) : OrderedCollision x.profile z D.weights := by
  obtain ⟨d, rfl⟩ := e
  exact ⟨h.sorted, fun i => ((h.straightensAt h.center).lines i).mpr (by rw [d]; exact onLine_zero i)⟩

lemma at_zone (e : CenteredCollision D z) : z ∈ zone T D :=
  ⟨0, h.center, e.2⟩

lemma clears {k} (m : z ∈ zone T D) (b : OrderedCollision x.profile z k) :
    k = D.weights := by
  obtain ⟨_, v, rfl⟩ := m
  exact unique_key b.1 h.sorted (fun i => (h.straightensAt v).rest _ (b.2 i))

lemma collision_at_center (m : z ∈ zone T D) (hit : Collision x.profile z) :
    CenteredCollision D z := by
  obtain ⟨k, b⟩ := hit.orderedCollision
  obtain rfl := h.clears m b
  obtain ⟨v, vh, rfl⟩ := m
  have a i := ((h.straightensAt vh).lines i).mp (b.2 i)
  obtain ⟨d, rfl⟩ := crossing_zero (a false) (a true)
  exact ⟨d, rfl⟩

lemma resize {r} (room : RadiusControlsOffset (D.resize r)) (le : r ≤ D.radius) :
    ValidChart T x (D.resize r) where
  toRadiusControlsOffset := room
  sorted := h.sorted
  inj := h.inj.mono (base_resize le)
  free := (zone_resize le).trans h.free
  straightensAt m := by
    obtain ⟨p, a, b, c⟩ := h.straightensAt (base_resize le m)
    exact ⟨p, a, b, c⟩
  agrees m n := h.agrees (base_resize le m) (base_resize le n)

end ValidChart
end single

variable {D : P → LinearChart M} {p : P} {v : PortCoordinates}

lemma ValidChartAt.reindex (j : Q ⟶ P) {q} (h : ValidChartAt T x D (j q)) :
    ValidChartAt T (fun p => x (j p)) (fun p => D (j p)) q :=
  ⟨h.validChart, fun m => (h.plot m).reindex j, h.offset.reindex j, h.scale.reindex j⟩

lemma ValidChartAt.base_near (h : ValidChartAt T x D p) (m : v ∈ base T (D p)) :
    ∀ᶠ z : P × PortCoordinates in 𝓝 (p, v), z.2 ∈ base T (D z.1) := by
  have a : ContinuousAt (fun q => (D q).radius) p := h.scale.continuous
  exact (continuous_snd.norm.continuousAt.eventually_lt
    (show ContinuousAt (fun z => T.radiusFactor * (D z.1).radius) (p, v) from
      continuousAt_const.mul (a.comp (f := Prod.fst) (g := fun q => (D q).radius) (continuous_fst.continuousAt (x := (p, v)))))) m

lemma image_mem_nhds {n k : ℕ} {A : OpenManifold n} {B : OpenManifold k}
    {f} {y : A.X} (a : PlotAt A B f p y) (r : LocalDiffeoAt A B (f p) y)
    {U : P → Set A.X} (m : ∀ᶠ z : P × A.X in 𝓝 (p, y), z.2 ∈ U z.1) :
    ∀ᶠ z : P × B.X in 𝓝 (p, f p y), z.2 ∈ f z.1 '' U z.1 := by
  have g := return_solution a r
  have t := g.2.1.tendsto_graph
  rw [show inverseGerm y (f p) (f p y) = y from g.1] at t
  filter_upwards [g.on, t.eventually m] with z e i
  exact ⟨_, i, e⟩

lemma ValidChartAt.zone_near (h : ValidChartAt T x D p) (m : z ∈ zone T (D p)) :
    ∀ᶠ y : P × M.inside.X in 𝓝 (p, z), y.2 ∈ zone T (D y.1) := by
  obtain ⟨v, m, rfl⟩ := m
  exact image_mem_nhds (h.plot m) (h.validChart.localDiffeoAt m) (U := fun q => base T (D q))
    (h.base_near m)

namespace UniformChart

lemma reindex (h : UniformChart T x D) (j : Q ⟶ P) :
    UniformChart T (fun p => x (j p)) (fun p => D (j p)) :=
  ⟨fun _ => (h.prints _).reindex j, fun _ _ => h.key ..⟩

lemma validChart (h : UniformChart T x D) (p) : ValidChart T (x p) (D p) :=
  (h.prints p).validChart

lemma offset (h : UniformChart T x D) : PlotScalar (fun p => (D p).offset) :=
  fun p => (h.prints p).offset

lemma scale (h : UniformChart T x D) : PlotScalar (fun p => (D p).radius) :=
  fun p => (h.prints p).scale

lemma resize (h : UniformChart T x D) {r} (pp : PlotScalar r)
    (room : ∀ p, RadiusControlsOffset ((D p).resize (r p))) (le : ∀ p, r p ≤ (D p).radius) :
    UniformChart T x (fun p => (D p).resize (r p)) :=
  ⟨fun p => ⟨(h.validChart p).resize (room p) (le p),
    fun m => (h.prints p).plot (base_resize (le p) m), h.offset p, pp p⟩, h.key⟩

lemma field_zone (h : UniformChart T x D) (m : z ∈ zone T (D p)) :
    (p, z) ∈ field x :=
  mem_interior_iff_mem_nhds.mpr
    (((h.prints p).zone_near m).mono fun _ v => (h.validChart _).free v)

lemma pulledFrame_nice (h : UniformChart T x D) (a : Plot x) (m : v ∈ base T (D p)) (i : Bool) :
    Filament (fun q => pulledFrame (x q).profile (D q) ((D q).weights i)) p v := by
  rw [show (fun q => pulledFrame (x q).profile (D q) ((D q).weights i)) =
    fun q => pulledFrame (x q).profile (D q) ((D p).weights i) from funext fun q => by rw [h.key q p]]
  exact Filament.pull ((h.prints p).plot m) ((h.validChart p).straightensAt m).pos
    (a.filament (h.field_zone ⟨_, m, rfl⟩) _)

lemma localFrame_plot (h : UniformChart T x D) (a : Plot x)
    {g} {r} (b : PlotAt R ChartSpace g p r) (m : g p r ∈ base T (D p))
    {i : Bool} (rail : ∀ᶠ z : P × ℝ in 𝓝 (p, r), OnLine i (D z.1).offset (g z.1 z.2)) :
    PlotAt R FrameSpace (fun q t => localFrame (x q).profile (D q) i (g q t)) p r := by
  apply Filament.localFrame b (h.pulledFrame_nice a m i)
  filter_upwards [rail, b.tendsto_graph.eventually ((h.prints p).base_near m)] with z s m
  exact (support_back ((h.validChart z.1).localDiffeoAt m) _).mpr
    (((h.validChart z.1).straightensAt m).lines i |>.mpr s)

lemma tangent_direction (h : UniformChart T x D) (a : Plot x) (m : v ∈ base T (D p)) {i}
    (s : OnLine i (D p).offset v) :
    pulledFrame (x p).profile (D p) ((D p).weights i) v (lineDirection i) = 0 := by
  apply chartSpace_run s (h.pulledFrame_nice a m i).regular
  filter_upwards [base_open.mem_nhds m] with z mz s
  exact (support_back ((h.validChart p).localDiffeoAt mz) _).mpr
    (((h.validChart p).straightensAt mz).lines i |>.mpr s)

/-- At a hit the inverse coordinates are `Straightening` germs. -/
lemma straightening (h : UniformChart T x D) (a : Plot x) (e : CenteredCollision (D p) z) :
    ∃ q, InverseChart (A := ChartSpace) (B := Inner M) p (0 : PortCoordinates) z
      (fun t => (D t).Chart) q ∧
    Straightening M.inside.orientation (fun i t => (x t).profile ((D p).weights i)) p z q
      (fun t => (D t).offset) := by
  have m := (h.validChart p).center
  obtain ⟨q, b⟩ :
      ∃ q, InverseChart (A := ChartSpace) (B := Inner M) p (0 : PortCoordinates) z
        (fun t => (D t).Chart) q :=
    ⟨_, inverseChart ((h.prints p).plot m) ((h.validChart p).localDiffeoAt m) e.2⟩
  have s i : OnLine i (D p).offset 0 := by rw [e.1]; exact onLine_zero _
  have green i := ((h.validChart p).straightensAt m).positiveFrame i (s i)
  have pos := b.pos ((h.validChart p).straightensAt m).pos
  refine ⟨q, b, b.tgt, h.offset p, b.symm.base, e.1, ⟨b.symm.subdivisionTransport.mp pos,
    fun i => (b.symm.positive_iff pos _).mp (green i),
    fun i v => b.symm.along (green i) (h.tangent_direction a m (s i))⟩, fun i => ?_⟩
  filter_upwards [b.symm.tendsto.eventually ((h.prints p).base_near m), b.right]
    with y m f n
  apply (((h.validChart y.1).straightensAt m).lines i).mp
  rw [h.key y.1 p]
  exact (congrArg (fun z => (x y.1).profile ((D p).weights i) z ≠ 0) f).mpr n

end UniformChart
end CollisionExtension

end

end OAI.Geometry.Skein.WeightedTangle

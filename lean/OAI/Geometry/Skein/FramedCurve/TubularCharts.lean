import OAI.Geometry.Skein.ColoredLinks
import OAI.Geometry.Skein.FramedCurve.OrientedLoops

/-!
Defining maps for framed curves and loops of normal maps provide tubular coordinates.
-/

namespace OAI.Geometry.Skein.FramedCurve

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Set Function Filter _root_.Topology FramedFamily

open Skein TangleCategory

variable {M : OpenManifold 3} {w : Frame M} {x : M.X}
    {f g : M.X → Skein.Euclidean 2}

/-- Exact jet on support. -/
structure DefinesAt (M : OpenManifold 3) (w : Frame M) (f : M.X → Skein.Euclidean 2) (x : M.X) :
    Prop where
  smoothAt : SmoothAt M (TangleCategory.Euclidean 2) f x
  zero : f x = 0
  jet : derivAt M (TangleCategory.Euclidean 2) f x = w x

def DefiningMap (M : OpenManifold 3) (w : Frame M) (f : M.X → Skein.Euclidean 2) : Prop :=
  ∀ x ∈ TangleCategory.support w, DefinesAt M w f x

lemma DefinesAt.congr (h : DefinesAt M w f x) (e : f =ᶠ[𝓝 x] g) :
    DefinesAt M w g x :=
  ⟨h.smoothAt.congr e, e.symm.eq_of_nhds.trans h.zero, (d_congr e.symm).trans h.jet⟩

def castJet (f g : M.X → Skein.Euclidean 2) (r : M.X → ℝ) : M.X → Skein.Euclidean 2 :=
  fun x => f x + r x • (g x - f x)

lemma castJet_zero {r} (h : r x = 0) : castJet f g r x = f x := by
  rw [castJet, h, zero_smul, add_zero]

lemma castJet_one {r} (h : r x = 1) : castJet f g r x = g x := by
  rw [castJet, h, one_smul, add_sub_cancel]

lemma DefinesAt.mix (h : DefinesAt M w f x) (i : DefinesAt M w g x)
    {r} (s : SmoothAt M R r x) :
    DefinesAt M w (castJet f g r) x := by
  have a := i.smoothAt.sub h.smoothAt
  refine ⟨h.smoothAt.add (s.smul a), ?_, (h.smoothAt.d_add (s.smul a)).trans ?_⟩
  · simp [castJet, h.zero, i.zero]
  erw [s.d_smul a, i.smoothAt.d_sub h.smoothAt, h.jet, i.jet, i.zero, h.zero]
  simp

private def regularRegion (w : Frame M) (f : M.X → Skein.Euclidean 2) :=
  interior {x | x ∈ TangleCategory.support w → DefinesAt M w f x}

private lemma definingMap_local (n : RegularFrameAt M w x) : ∃ f, x ∈ regularRegion w f := by
  obtain ⟨f, s, e⟩ := n
  refine ⟨f, mem_interior_iff_mem_nhds.mpr ?_⟩
  filter_upwards [s.near, e]
    with y t h m using ⟨t, h.1.mpr m, (h.2 m).2⟩

section
variable [T2Space M.X] [SecondCountableTopology M.X]

private lemma definingMap_glue {s} (c : IsClosed s) (a : s ⊆ regularRegion w f)
    (g : M.X → Skein.Euclidean 2) :
    ∃ h, h =ᶠ[𝓝ˢ s] f ∧ s ∪ regularRegion w g ⊆ regularRegion w h := by
  obtain ⟨r, d, _, u, v⟩ := bump M c
    (show IsClosed (regularRegion w f)ᶜ from isOpen_interior.isClosed_compl)
    (Set.disjoint_left.mpr fun x m k => k (a m))
  refine ⟨_, u.mono (fun _ h => castJet_zero (g := g) h), ?_⟩
  intro x m
  apply mem_interior_iff_mem_nhds.mpr
  cases m with
  | inl m =>
    filter_upwards [eventually_eventually_nhds.mpr
      (u.filter_mono (nhds_le_nhdsSet m)),
      mem_interior_iff_mem_nhds.mp (a m)]
      with y h i my
    exact (i my).congr (h.mono fun _ e => (castJet_zero e).symm)
  | inr m =>
    filter_upwards [mem_interior_iff_mem_nhds.mp m] with y i my
    by_cases n : y ∈ regularRegion w f
    · exact (interior_subset n my).mix (i my) (d _)
    exact (i my).congr ((v.filter_mono (nhds_le_nhdsSet n)).mono
      fun _ e => (castJet_one e).symm)

lemma CompactFraming.definingMap (t : CompactFraming M w) : ∃ f, DefiningMap M w f := by
  let : LocallyCompactSpace M.X := locallyCompact M
  have e : ∃ f, closure (TangleCategory.support w) ⊆ regularRegion w f := by
    refine t.compact.induction_on (p := fun s => ∃ f, closure s ⊆ regularRegion w f) ?_ ?_ ?_ ?_
    · rw [closure_empty]; exact ⟨0, empty_subset _⟩
    · rintro _ _ i ⟨_, h⟩; exact ⟨_, (closure_mono i).trans h⟩
    · rintro _ _ ⟨f, a⟩ ⟨g, b⟩
      obtain ⟨h, _, k⟩ := definingMap_glue isClosed_closure a g
      rw [closure_union]
      exact ⟨h, (union_subset_union_right _ b).trans k⟩
    · intro x _
      obtain ⟨f, m⟩ := definingMap_local (t.frameRegularity x)
      obtain ⟨s, v, k⟩ := exists_mem_nhds_isClosed_subset
        (show regularRegion w f ∈ 𝓝 x from isOpen_interior.mem_nhds m)
      exact ⟨s, nhdsWithin_le_nhds v, f, by rw [k.1.closure_eq]; exact k.2⟩
  obtain ⟨f, a⟩ := e
  exact ⟨f, fun _ m => interior_subset (a (subset_closure m)) m⟩

lemma CompactFraming.definingMap_rel (t : CompactFraming M w) {s} (c : IsClosed s)
    (e : ∀ᶠ x in 𝓝ˢ s, x ∈ TangleCategory.support w → DefinesAt M w f x) :
    ∃ h, DefiningMap M w h ∧ h =ᶠ[𝓝ˢ s] f := by
  obtain ⟨g, q⟩ := t.definingMap
  obtain ⟨h, r, k⟩ := definingMap_glue (w := w) (f := f) c (fun _ m =>
    mem_interior_iff_mem_nhds.mpr (nhds_le_nhdsSet m e)) g
  refine ⟨h, fun x m => interior_subset (k (.inr ?_)) m, r⟩
  exact mem_interior_iff_mem_nhds.mpr (Eventually.of_forall q)

end

variable {k : ℕ} {P : OpenManifold k} {s : Set P.X}
    {F : P.X × M.X → Skein.Euclidean 2}

lemma cuts_of_definingMap (t : CompactFraming M w) (p) (m : p ∈ s) (n : x ∈ TangleCategory.support w)
    (sf : SmoothAt (P.prod M) (TangleCategory.Euclidean 2) F (p, x))
    (q : ∀ r ∈ s, DefiningMap M w (fun y => F (r, y))) :
    DefinesFamilyAt P M s (fun _ => w) F (p, x) := by
  have dr : LocalFamilyParametrization P M s (fun _ => TangleCategory.support w) (p, x) :=
    LocalFamilyParametrization.const (t.closedCurve.interiorPoint x n)
  have e := dr.seed m sf (mem_of_superset self_mem_nhdsWithin
    (fun _ i => (q _ i.1 _ i.2).zero)) (by
      erw [normalDeriv, (q _ m _ n).jet]; exact (t.frameRegularity _).surjective n)
  refine ⟨sf, ?_⟩

  filter_upwards [eventually_nhdsWithin_iff.mp e]
    with y h i using ⟨h i, fun j => ⟨(t.frameRegularity _).surjective j, (q _ i _ j).jet⟩⟩

end

end OAI.Geometry.Skein.FramedCurve

namespace OAI.Geometry.Skein.FramedCurve

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Set Function Filter _root_.Topology FramedFamily

open Manifold.TangentOrientation Manifold.Cutting Manifold.Surface Skein TangleCategory
open SeparatingCut.Phases OAI.Topology.HermitianLine OAI.Topology.HermitianLine.Hc

open Classical in
def windingNumber (f : Circle → Circle) : ℤ :=
  if h : Continuous f then degreeMap f h else 0

lemma windingNumber_eq {f : Circle → Circle} (c : Continuous f) :
    windingNumber f = degreeMap f c := dite_eq_left c

lemma windingNumber_const (z) : windingNumber (fun _ => z) = 0 :=
  (windingNumber_eq continuous_const).trans (degreeMap_const z)

structure FrameLoop (N : Circle → PlaneEnd) : Prop where
  smoothAt (t) : SmoothAt smoothCircle planeEndSpace N t
  up (t) : PositiveDet (N t)

/-- Signed count of turns of frame change, with sign in angle action convention. For positive
geometric twist of a strand by one, its frame changes by −1. -/
def rotation (N : Circle → PlaneEnd) : ℤ := windingNumber (pointDir ∘ N)

lemma rotation_rotationMatrix (u : Circle → Circle) :
    FramedCurve.rotation (rotationMatrix ∘ u) = windingNumber u :=
  congrArg _ (funext fun _ => pointDir_rotationMatrix _)

lemma rotation_const (N) : FramedCurve.rotation (fun _ => N) = 0 := windingNumber_const _

variable {N Q : Circle → PlaneEnd}

lemma smoothAt_after {m : ℕ} {P : OpenManifold m} {N Q : P.X → PlaneEnd} {p}
    (h : SmoothAt P planeEndSpace N p) (g : SmoothAt P planeEndSpace Q p) :
    SmoothAt P planeEndSpace (fun t => (N t).comp (Q t)) p :=
  (h.prodVec g).post _ (contDiff_fst.clm_comp contDiff_snd) _

namespace FrameLoop

lemma ct (h : FrameLoop N) : Continuous N :=
  continuous_iff_continuousAt.mpr fun _ => (h.smoothAt _).continuous

lemma dir (h : FrameLoop N) (t) : SmoothAt smoothCircle smoothCircle (pointDir ∘ N) t :=
  (smoothAt_pointDir (h.up t)).comp (h.smoothAt t)

lemma dir_ct (h : FrameLoop N) : Continuous (pointDir ∘ N) :=
  continuous_iff_continuousAt.mpr fun _ => (h.dir _).continuous

lemma after (h : FrameLoop N) (g : FrameLoop Q) : FrameLoop (fun t => (N t).comp (Q t)) :=
  ⟨fun t => smoothAt_after (h.smoothAt t) (g.smoothAt t), fun _ => (h.up _).after (g.up _)⟩

lemma inv (h : FrameLoop N) : FrameLoop (fun t => (N t).inverse) :=
  ⟨fun t => (h.smoothAt t).comp_smoothMap (smoothAt_inverse (h.up t).bij), fun _ => (h.up _).inv⟩

lemma spins {u : Circle → Circle} (s : ∀ t, SmoothAt smoothCircle smoothCircle u t) :
    FrameLoop (rotationMatrix ∘ u) :=
  ⟨fun _ => (s _).comp_smoothMap (smoothAt_rotationMatrix _), fun _ => .spinny _⟩

end FrameLoop

lemma windingNumber_homotopy {H : unitInterval × Circle → Circle} (c : Continuous H)
    {f g} (e : H ∘ Prod.mk 0 = f) (k : H ∘ Prod.mk 1 = g) : windingNumber f = windingNumber g := by
  subst f g
  have h (r) := c.comp (continuous_const (y := r) |>.prodMk continuous_id)
  erw [windingNumber_eq (h 0), windingNumber_eq (h 1)]
  exact degreeMap_homotopy c rfl rfl

lemma ct_direction {X : Type} [TopologicalSpace X] {v : X → Skein.Euclidean 2}
    (c : Continuous v) (n : ∀ t, v t ≠ 0) :
    Continuous (unitDirection ∘ v) :=
  continuous_iff_continuousAt.mpr fun _ => (contAt_unitDirection (n _)).comp c.continuousAt

lemma windingNumber_right {v : Circle → Skein.Euclidean 2}
    (c : Continuous (unitDirection ∘ v)) (p : ∀ t, 0 < v t 0) :
    windingNumber (unitDirection ∘ v) = 0 := by
  rw [windingNumber_eq c, degreeMap_zero]
  refine ⟨fun t => Complex.arg (unitDirection (v t)), ?_, funext fun _ => Circle.exp_arg _⟩
  have h (t) : (unitDirection (v t) : ℂ) ∈ Complex.slitPlane := by
    have n : v t ≠ 0 := fun e => (p t).ne (by rw [e]; rfl)
    left
    rw [coe_unitDirection n, Complex.real_smul, Complex.re_ofReal_mul]
    exact mul_pos (inv_pos.mpr (norm_pos_iff.mpr n)) (by simpa [inPlane] using p t)
  simpa [Function.comp_def, Complex.log_im] using Complex.continuous_im.comp
    ((continuous_subtype_val.comp c).clog h)

lemma ct_direction_action {X : Type} [TopologicalSpace X] {v : X → Skein.Euclidean 2}
    {A : X → PlaneEnd}
    (ca : Continuous A) (p : ∀ t, PositiveDet (A t)) (c : Continuous (unitDirection ∘ v))
    (n : ∀ t, v t ≠ 0) : Continuous (fun t => unitDirection (A t (v t))) := by
  let u t := rotationMatrix (unitDirection (v t)) firstUnit
  have cu : Continuous u := (cont_rotationMatrix.comp c).clm_apply continuous_const
  refine (ct_direction (ca.clm_apply cu) (fun t =>
    (p t).maps ((PositiveDet.spinny _).maps firstAxis_ne))).congr fun t => ?_
  change unitDirection (A t (rotationMatrix _ firstUnit)) = _
  rw [← direction_posSMul (norm_pos_iff.mpr (n t)), ← map_smul, rotationMatrix_pull]

lemma FrameLoop.rotation_action (h : FrameLoop N) {v : Circle → Skein.Euclidean 2}
    (c : Continuous (unitDirection ∘ v)) (n : ∀ t, v t ≠ 0) :
    windingNumber (fun t => unitDirection (N t (v t))) = FramedCurve.rotation N +
      windingNumber (unitDirection ∘ v) := by
  let B (p : unitInterval × Circle) := interpolate p.1.val (N p.2)
  have b : Continuous B :=
    continuous_iff_continuousAt.mpr fun p =>
      (smoothAt_interpolate (h.up p.2) p.1.val).continuous.comp (f := fun q : unitInterval × Circle => (q.1.val, N q.2))
        ((continuous_subtype_val.comp continuous_fst).prodMk
          (h.ct.comp continuous_snd)).continuousAt
  have d := ct_direction_action b (fun p => (h.up _).interpolatePos p.1.2)
    (v := v ∘ Prod.snd) (c.comp continuous_snd) (fun _ => n _)
  rw [FramedCurve.rotation, windingNumber_eq h.dir_ct, windingNumber_eq c, ← degreeMap_mul,
      ← windingNumber_eq]
  apply windingNumber_homotopy d <;> funext t

  · change unitDirection (interpolate 0 (N t) (v t)) = _
    rw [interpolate_zero]
  · change unitDirection (interpolate 1 (N t) (v t)) = _
    rw [interpolate_one, rotationMatrix_direction _ (n t)]
    rfl

lemma FrameLoop.rotation_fit (h : FrameLoop N) {v : Circle → Skein.Euclidean 2}
    (c : Continuous (unitDirection ∘ v)) (p : ∀ t, 0 < N t (v t) 0) :
    FramedCurve.rotation N = -windingNumber (unitDirection ∘ v) := by
  have n (t) : v t ≠ 0 := fun e => (p t).ne (by rw [e, map_zero]; rfl)
  have e := h.rotation_action c n
  rw [show windingNumber (fun t => unitDirection (N t (v t))) = _ from windingNumber_right
      (ct_direction_action h.ct h.up c n) p] at e
  omega

lemma FrameLoop.rotation_after (h : FrameLoop N) (i : FrameLoop Q) :
    FramedCurve.rotation (fun t => (N t).comp (Q t)) = FramedCurve.rotation N +
      FramedCurve.rotation Q :=
  h.rotation_action (v := fun t => Q t firstUnit) i.dir_ct (fun _ => (i.up _).maps firstAxis_ne)

lemma FrameLoop.rotation_inv (h : FrameLoop N) :
    FramedCurve.rotation (fun t => (N t).inverse) = -FramedCurve.rotation N := by
  have e := h.inv.rotation_after h
  have d (t) : (N t).inverse.comp (N t) = (1 : PlaneEnd) :=
    DFunLike.ext _ _ (inverse_planeEnd (h.up _).bij).1
  rw [funext d, rotation_const] at e
  omega

lemma FrameLoop.contract (h : FrameLoop N) (w : FramedCurve.rotation N = 0) :
    ∃ g : ℝ × Circle → PlaneEnd,
      (∀ t, g (0, t) = N t) ∧ (∀ t, g (1, t) = 1) ∧
      (∀ p, SmoothAt (R.prod smoothCircle) planeEndSpace g p) ∧
      ∀ r ∈ seg, ∀ t, PositiveDet (g (r, t)) := by
  rw [FramedCurve.rotation, windingNumber_eq h.dir_ct, degreeMap_zero] at w
  obtain ⟨a, c, e⟩ := w
  have sa (t) : SmoothAt smoothCircle R a t := by
    have s : SmoothAt smoothCircle smoothCircle (Circle.exp ∘ a) t := e.symm ▸ h.dir t
    let k : LocalDiffeoAt R smoothCircle Circle.exp (a t) :=
      Manifold.Orientation.positive_circ.regular (a t)
    apply (s.comp_smoothMap k.localDiffeoAt_inv.smoothAt).congr
    exact (c.continuousAt (x := t)).eventually k.left
  let g (p : ℝ × Circle) : PlaneEnd :=
    (rotationMatrix (Circle.exp (-p.1 * a p.2))).comp (interpolate p.1 (N p.2))
  refine ⟨g, fun t => ?_, fun t => ?_, ?_, fun r m t =>
    (PositiveDet.spinny _).after ((h.up t).interpolatePos m)⟩
  · dsimp [g]; rw [interpolate_zero, neg_zero, zero_mul, Circle.exp_zero, rotationMatrix_one]; rfl
  · dsimp [g]
    rw [interpolate_one, ← rotationMatrix_mul, neg_one_mul, Circle.exp_neg,
      show Circle.exp (a t) = pointDir (N t) from congrFun e t,
      inv_mul_cancel, rotationMatrix_one]

  intro p
  have sf := smoothAt_fst (A := R) (B := smoothCircle) (z := p)
  have ss := smoothAt_snd (A := R) (B := smoothCircle) (z := p)
  have sm := sf.neg.mul (ss.comp_smoothMap (sa _))
  have sexp (z) : SmoothAt R smoothCircle Circle.exp z :=
    LocalDiffeoAt.smoothAt (Manifold.Orientation.positive_circ.regular z)
  exact smoothAt_after ((sm.comp_smoothMap (sexp _)).comp_smoothMap (smoothAt_rotationMatrix _))
    ((sf.pair (ss.comp_smoothMap (h.smoothAt _))).comp_smoothMap (smoothAt_interpolate (h.up _) _))

end

end OAI.Geometry.Skein.FramedCurve

namespace OAI.Geometry.Skein.FramedCurve

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Set Function Filter _root_.Topology FramedFamily

open Manifold.TangentOrientation Manifold.Cutting Manifold.Surface Skein TangleCategory
open SeparatingCut.Phases OAI.Topology.HermitianLine OAI.Topology.HermitianLine.Hc

variable {M : OpenManifold 3} {w : Frame M} {o : Orientation.Field M} {f : Circle → M.X}

structure TubularChart (o : Orientation.Field M) (f : Circle → M.X) (D : SolidTorusChart.X → M.X) :
    Prop where
  center (t) : D (t, 0) = f t
  pos (t) : Manifold.Orientation.PreservesOrientationAt solidTorusWindingNumber o D (t, 0)

def accent (D : SolidTorusChart.X → M.X) (w : Frame M) (t : Circle) : PlaneEnd :=
  (pullFrame SolidTorusChart D w (t, 0)).comp (.inr ℝ _ _)

variable {D : SolidTorusChart.X → M.X}

namespace TubularChart

lemma smoothAt_core (d : TubularChart o f D) (t) : LocalDiffeoAt SolidTorusChart M D (t, 0) :=
  (d.pos _).regular

lemma equiv (d : TubularChart o f D) : D ∘ (fun t => (t, 0)) = f := funext d.center

private lemma stem (t) : SmoothAt smoothCircle SolidTorusChart (fun x => (x, 0)) t :=
  smoothAt_id.pair (smoothAt_const _)

lemma smoothAt_center (d : TubularChart o f D) (t) : SmoothAt smoothCircle M f t :=
  d.equiv ▸ (stem t).comp_smoothMap (d.smoothAt_core t).smoothAt

private def rootFrame : Frame SolidTorusChart := fun _ => .snd ℝ _ _

lemma head (d : TubularChart o f D) {t} :
    CompatibleOrientation Manifold.Orientation.circleOrientation o w f t ↔
    PositiveDet (accent D w t) ∧
      pullFrame SolidTorusChart D w (t, 0) = (accent D w t).comp (.snd ℝ _ _) := by
  have a :=
    (CompatibleOrientation.standard Manifold.Orientation.circleOrientation t 0 rootFrame
        rfl).ribbonFamily
  rw [← d.equiv, CompatibleOrientation.post_iff _ _ (stem t) (d.pos t), CompatibleOrientation]
  constructor
  · intro h
    obtain ⟨N, e⟩ := a.factor h.kill
    have l : SameNormalOrientation _ _ := a.sameNormalOrientation SolidTorusChart.atlas.dim h
    have c : accent D w t = N := by rw [accent,e]; rfl
    rw [e] at l
    rw [c]
    exact ⟨(sameNormalOrientation_adjust a.surj).mp l, e⟩
  · rintro ⟨p, e⟩
    rw [e]; exact a.adjust p

lemma back_orientedLoop (d : TubularChart o f D) (c : OrientedLoop o w f) (t) (u) :
    w (f t) (derivAt SolidTorusChart M D (t, 0) u) = accent D w t u.2 := by
  rw [← d.center]
  exact DFunLike.congr_fun (d.head.mp (c.head t)).2 u

private lemma columns {F : SolidTorusChart.X → Skein.Euclidean 2}
    (s : ∀ t, SmoothAt SolidTorusChart (TangleCategory.Euclidean 2) F (t, 0))
      (v : Skein.Euclidean 2) (t) :
    SmoothAt smoothCircle (TangleCategory.Euclidean 2) (fun x => derivAt SolidTorusChart
        (TangleCategory.Euclidean 2) F (x, 0) (0, v)) t := by
  let L (y : Circle × ℝ) := (0 : Skein.Euclidean 2) + y.2 • v
  have l (x) : SmoothAt (smoothCircle.prod R) (TangleCategory.Euclidean 2) L (x, 0) :=
    (smoothAt_const (0 : Skein.Euclidean 2)).add (smoothAt_snd.smul (smoothAt_const v))
  let K (y : Circle × ℝ) := (y.1, L y)
  have k (x) : SmoothAt (smoothCircle.prod R) SolidTorusChart K (x, 0) :=
    smoothAt_fst.pair (l x)
  have b (x) : K (x,0) = (x,0) := by simp [K,L]
  have sf x : SmoothAt SolidTorusChart (TangleCategory.Euclidean 2) F (K (x, 0)) := b x ▸ s x
  refine ((k t).comp_smoothMap (sf t)).speed_vec.congr (Eventually.of_forall fun x => ?_)
  have e : speed SolidTorusChart K x = (0, v) :=
    (smoothAt_fst.speed_pair (l x)).trans
      (Prod.ext (speed_zero (A := smoothCircle) (B := smoothCircle) (x := x) id)
        (speed_line (A := smoothCircle) (x := x) (fun _ => 0) (fun _ => v) _))
  erw [(k x).speed_comp (sf x), b, e]

lemma frameLoop [T2Space M.X] [SecondCountableTopology M.X]
    (d : TubularChart o f D) (c : OrientedLoop o w f) (t : CompactFraming M w) :
      FrameLoop (accent D w) := by
  obtain ⟨g, q⟩ := t.definingMap
  have j (x) := q (D (x, 0)) ((d.center x).symm ▸ c.mem x)
  have col (v) (x) :
      SmoothAt smoothCircle (TangleCategory.Euclidean 2) (fun y => accent D w y v) x := by
    refine (columns (fun _ => (d.smoothAt_core _).smoothAt.comp_smoothMap (j _).smoothAt) v x).congr
      (Eventually.of_forall fun y => ?_)
    dsimp only; erw [(j y).smoothAt.d_comp (d.smoothAt_core y).smoothAt, (j y).jet]; rfl
  exact ⟨fun x => (smoothAt_planeEnd (col firstUnit x) (col secondAxis x)).congr
    (Eventually.of_forall fun _ => planeEnd_eq _),
    fun _ => (d.head.mp (c.head _)).1⟩

lemma imm (d : TubularChart o f D) (t) : ImmersionAt smoothCircle M f t := by
  have h :=
    (CompatibleOrientation.standard Manifold.Orientation.circleOrientation t 0 rootFrame rfl).imm
      (stem t)
  rw [← d.equiv]
  exact (d.smoothAt_core t).immersionAt.comp (A := smoothCircle) (B := SolidTorusChart)
    (f := fun x => (x, 0)) h

end TubularChart

namespace OrientedLoop

lemma exists_smooth_leftInverse [T2Space M.X] [SecondCountableTopology M.X]
    (c : OrientedLoop o w f) (tw : CompactFraming M w) :
    ∃ a : M.X → Circle, LeftInverse a f ∧ ∀ t, SmoothAt M smoothCircle a (f t) := by
  have ret := leftInverse_invFun c.inj
  have h : ∀ y ∈ range f, SmoothGermWithin M smoothCircle (invFun f) (range f) y := by
    rintro _ ⟨x, rfl⟩
    obtain ⟨b, s, e⟩ := (c.imm x).ret
    refine ⟨b, s, Eventually.filter_mono
      (nhdsWithin_mono _ (range_subset_iff.mpr c.mem)) ?_⟩
    rw [← c.trace tw, eventually_map]
    exact e.mono fun _ k => k.trans (ret _).symm
  obtain ⟨a, m, s⟩ := extend_compact (isCompact_range c.ct) h
  exact ⟨a, fun t => (m (mem_range_self _)).trans (ret t),
    fun _ => s _ (mem_range_self _)⟩

local instance : T2Space SolidTorusChart.X :=
  inferInstanceAs (T2Space (Circle × Skein.Euclidean 2))

lemma tubularChart_leftInverse (c : OrientedLoop o w f)
    {a : M.X → Circle} (ret : LeftInverse a f)
    (s : ∀ t, SmoothAt M smoothCircle a (f t))
    {g} (q : DefiningMap M w g) :
    ∃ D, TubularChart o f D ∧
      ∀ t, (fun y => (a (D y), g (D y))) =ᶠ[𝓝 (t, 0)] id := by
  let F (x) : SolidTorusChart.X := (a x, g x)
  have jet t := q _ (c.mem t)
  have p (t) : Manifold.Orientation.PreservesOrientationAt o solidTorusWindingNumber F (f t) :=
    (CompatibleOrientation.leftInverse_iff (s t) (c.smoothAt _) (Eventually.of_forall ret)
      (jet _).smoothAt (jet _).jet (c.head t).ribbonFamily.kill).mp (c.head t)
  have e t : F (f t) = (t, 0) := Prod.ext (ret t) (jet t).zero
  have i : InjOn F (range f) := by
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ h
    rw [e, e] at h; exact congrArg f (congrArg Prod.fst h)
  let : Nonempty M.X := ⟨f 1⟩
  obtain ⟨d, u, v, _⟩ := compact_partialDiffeo (B := SolidTorusChart) (isCompact_range c.ct)
    (by rintro _ ⟨x, rfl⟩; exact (p x).regular) i univ_mem
  let D : SolidTorusChart.X → M.X := d.symm
  have l (t) : D ∘ F =ᶠ[𝓝 (f t)] id := by
    rw [← u]
    filter_upwards [d.open_source.mem_nhds (v (mem_range_self _))]
      with x m using d.left_inv m

  refine ⟨D, ⟨fun t => ?_, fun t => ?_⟩, fun t => ?_⟩
  · rw [← e]; exact (l t).eq_of_nhds
  · rw [← e]
    exact (p t).of_comp_right (((Manifold.Orientation.PreservesOrientation.identity _).pointwise
          _).germ (l t).symm)
  change F ∘ D =ᶠ[_] _
  rw [← e, ← u]
  filter_upwards [d.open_target.mem_nhds (d.map_source (v (mem_range_self _)))]
    with y m using d.right_inv m

lemma tubularChart_definingMap [T2Space M.X] [SecondCountableTopology M.X]
    (c : OrientedLoop o w f) (tw : CompactFraming M w) {g} (q : DefiningMap M w g) :
    ∃ D, TubularChart o f D ∧
      (∀ t, g ∘ D =ᶠ[𝓝 (t, 0)] Prod.snd) ∧
      ∀ t, pullFrame SolidTorusChart D w (t, 0) = .snd ℝ _ _ := by
  obtain ⟨_, a, s⟩ := c.exists_smooth_leftInverse tw
  obtain ⟨D, d, l⟩ := c.tubularChart_leftInverse a s q
  have r (t) : g ∘ D =ᶠ[𝓝 (t, 0)] Prod.snd := (l t).fun_comp Prod.snd
  refine ⟨D, d, r, fun t => ?_⟩
  have j := q (D (t, 0)) ((d.center t).symm ▸ c.mem t)
  have e := d_congr (A := SolidTorusChart) (B := TangleCategory.Euclidean 2) (r t)
  erw [j.smoothAt.d_comp (d.smoothAt_core t).smoothAt, j.jet, d_snd] at e
  exact e

lemma tubularChart [T2Space M.X] [SecondCountableTopology M.X]
    (c : OrientedLoop o w f) (tw : CompactFraming M w) :
    ∃ D, TubularChart o f D ∧ ∀ t, pullFrame SolidTorusChart D w (t, 0) = .snd ℝ _ _ :=
  let ⟨_, q⟩ := tw.definingMap
  let ⟨_, h, _, e⟩ := c.tubularChart_definingMap tw q
  ⟨_, h, e⟩

end OrientedLoop

end

end OAI.Geometry.Skein.FramedCurve

namespace OAI.Geometry.Skein.FramedCurve

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Set Function Filter _root_.Topology FramedFamily

open Manifold.TangentOrientation Manifold.Cutting Manifold.Surface Skein TangleCategory
open SeparatingCut.Phases OAI.Topology.HermitianLine OAI.Topology.HermitianLine.Hc

variable {M : OpenManifold 3} [T2Space M.X] [SecondCountableTopology M.X] {w : Frame M}

lemma CompactFraming.draw (o : Orientation.Field M) (tw : CompactFraming M w) :
    ∃ a : Ribbon M, a.CompatibleFrame w := by
  let C (x) := (w x) ⁻¹' {firstUnit}
  obtain ⟨g, h⟩ := velocityAlong_convex (A := M) (B := M) (f := id)
    tw.compact (fun _ _ => smoothAt_id.smoothGermWithin) C
    (fun _ _ => (convex_singleton _).linear_preimage _) (by
      intro x m
      obtain ⟨f, c, t, rfl⟩ := tw.orientedLoop o m
      obtain ⟨D, d, k⟩ := c.tubularChart tw
      let u := normalVelocity M D ∘ invFun f
      have e (t) : u (f t) = normalVelocity M D t :=
        congrArg (normalVelocity M D) (leftInverse_invFun c.inj t)
      refine ⟨u, along_desc (s := univ) (c.imm _) (by rw [nhdsWithin_univ, c.trace tw]) m ?_, ?_⟩
      · rw [show u ∘ f = _ from funext e]
        exact Tube.velocityAlong (o := solidTorusWindingNumber) (v := o)
          ⟨d.pos _, Eventually.of_forall d.center⟩
      rw [← c.trace tw, eventually_map]
      refine Eventually.of_forall fun t => ?_
      change w (f t) (u (f t)) = firstUnit
      rw [e, (d.smoothAt_core t).smoothAt.normalVelocity_eq, ← d.center]
      exact DFunLike.congr_fun (k t) (0, firstUnit))
  have b : TransverseField M (TangleCategory.support w) g :=
    ⟨tw.closedCurve.curveSet, fun x m => (h x m).1, fun x m e => firstAxis_ne
      ((show w x (g x) = firstUnit from (h x m).2).symm.trans
        (kill_tangent (tw.frameRegularity x) m e))⟩

  refine ⟨.ofTransverseField _ _ b tw.closedCurve.interiorPoint, rfl, fun x m => ?_⟩
  rw [Ribbon.ofTransverseField_v (s := TangleCategory.support w) m, show w x (g x) = firstUnit from (h x m).2]
  exact zero_lt_one

end

end OAI.Geometry.Skein.FramedCurve

import OAI.Geometry.FramedLink.LoopConjugacy
import OAI.Topology.HermitianLine.Degree

/-!
Injectively immersed circles admit tubular framings. The charge of a framed link is the sum of the
classes assigned to its component loops.
-/

namespace OAI.Geometry.FramedLink

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Set Function Filter _root_.Topology Skein.FramedFamily Skein.FramedCurve
  Skein.TangleCategory
open scoped ContDiff
open Manifold.Surface (smoothCircle)

/-! Framed knots on an oriented compact curve A, and their smooth motion. -/

abbrev normalBundle (A : Manifold.Collars.OrientedManifold 1) :=
  A.toOpenManifold.prod (Skein.TangleCategory.Euclidean 2)

abbrev productOrientation (A : Manifold.Collars.OrientedManifold 1) :=
  Manifold.Orientation.leftFirst A.orientation (Manifold.Collars.euclidean 2).orientation

abbrev TubeMap (A : Manifold.Collars.OrientedManifold 1)
    (M : Manifold.Collars.OrientedManifold 3) :=
  A.X × DiskVec → M.X

structure InjectiveImmersion (A : Manifold.Collars.OrientedManifold 1)
    (M : Manifold.Collars.OrientedManifold 3) (f : A.X → M.X) :
    Prop where
  imm (x) : ImmersionAt A.toOpenManifold M.toOpenManifold f x
  inj : Injective f

def IsTubular (A : Manifold.Collars.OrientedManifold 1) (M : Manifold.Collars.OrientedManifold 3)
    (f : A.X → M.X) (g : TubeMap A M) :
    Prop :=
  ∀ x, Tube (productOrientation A) M.orientation f g x

structure TubularFraming (A : Manifold.Collars.OrientedManifold 1)
    (M : Manifold.Collars.OrientedManifold 3) (f : A.X → M.X)
    (g : TubeMap A M) (w : Frame M.toOpenManifold) : Prop where
  inj : Injective f
  band : IsTubular A M f g
  supp : Skein.TangleCategory.support w = range f
  chart (x) : pullFrame (normalBundle A) g w (x, 0) = .snd ℝ _ _

variable {A : Manifold.Collars.OrientedManifold 1} {M : Manifold.Collars.OrientedManifold 3}
  {f : A.X → M.X} {g : TubeMap A M} {w : Frame M.toOpenManifold}

lemma TubularFraming.injectiveImmersion (h : TubularFraming A M f g w) : InjectiveImmersion A M f :=
  ⟨fun x => (h.band x).immersionAt, h.inj⟩

def inducedFrame (A : Manifold.Collars.OrientedManifold 1) (M : Manifold.Collars.OrientedManifold 3)
    (g : TubeMap A M) :
    Frame M.toOpenManifold :=
  extendFrame (normalBundle A) M.toOpenManifold g (univ ×ˢ {0}) (fun _ => .snd ℝ _ _) 0

lemma IsTubular.tubularFraming (b : IsTubular A M f g) (i : Injective f) :
    TubularFraming A M f g (inducedFrame A M g) := by
  let c : Frame (normalBundle A) := fun _ => .snd ℝ _ _
  have inj : InjOn g (univ ×ˢ {0}) := by
    rintro ⟨x, _⟩ ⟨_, rfl⟩ ⟨y, _⟩ ⟨_, rfl⟩ h
    exact Prod.ext (i ((b x).val.symm.trans (h.trans (b y).val))) rfl
  have eq (x) : pullFrame (normalBundle A) g (inducedFrame A M g) (x, 0) = c (x, 0) :=
    (b x).localDiffeoAt.extendFrame_eq inj ⟨trivial, rfl⟩ c 0
  refine ⟨i, b, ?_, eq⟩
  ext y
  constructor
  · intro hy
    have : y ∈ g '' (univ ×ˢ {0}) := not_not.mp fun e => hy (extendFrame_off e)
    rcases this with ⟨⟨x, _⟩, ⟨_, rfl⟩, rfl⟩
    exact ⟨x, (b x).val.symm⟩
  · rintro ⟨x, rfl⟩
    rw [← (b x).val]
    exact ((b x).localDiffeoAt.same (eq x)).mp (surjective_nonzero fun u => ⟨(0, u), rfl⟩)

lemma InjectiveImmersion.exists_tube [CompactSpace A.X] (h : InjectiveImmersion A M f) :
    ∃ g, IsTubular A M f g := by
  simpa [IsTubular] using tube_exists (productOrientation A) M.orientation isCompact_univ
    (fun x _ => h.imm x)

lemma TubularFraming.off (h : TubularFraming A M f g w) {y} (k : y ∉ range f) : w y = 0 :=
  zero_of_off (h.supp.symm ▸ k)

lemma TubularFraming.eq_of_tube_germs (h : TubularFraming A M f g w) (x) :
    LocalDiffeoAt (normalBundle A) M.toOpenManifold g (x, 0) :=
  (h.band x).localDiffeoAt

lemma TubularFraming.match {f' g' v} (h : TubularFraming A M f g w) (k : TubularFraming A M f' g' v)
    {x} (e : g =ᶠ[𝓝 (x, 0)] g') : w (f x) = v (f x) := by
  rw [← (h.band x).val]
  apply (h.eq_of_tube_germs x).cancel.mp
  rw [pullFrame_germ (A := normalBundle A) v e, k.chart, h.chart]

section Motion
variable [CompactSpace A.X]

theorem framingFamily {n : ℕ} (P : OpenManifold n) [T2Space P.X]
    {s : Set P.X} (ks : IsCompact s)
    {j : P.X → A.X → M.X} {u : P.X → TubeMap A M} {v : P.X → Frame M.toOpenManifold}
    (h : ∀ p ∈ s, TubularFraming A M (j p) (u p) (v p))
    (b : ∀ p ∈ s, ∀ x, SmoothAt (P.prod (normalBundle A)) M.toOpenManifold (uncurry u) (p, x, 0)) :
    CompactFamily P M.toOpenManifold s v := by
  let c : Set (P.X × A.X × DiskVec) := s ×ˢ (univ ×ˢ {0})
  have kc : IsCompact c := ks.prod (isCompact_univ.prod isCompact_singleton)
  have mem (p) (k : p ∈ s) (x) : (p, x, 0) ∈ c := ⟨k, trivial, rfl⟩
  let t := «over» (uncurry u)
  have val (p) (k : p ∈ s) (x) : t (p, x, 0) = (p, j p x) :=
    Prod.ext rfl ((h p k).band x).val
  have th : ∀ z ∈ c, LocalDiffeoAt (P.prod (normalBundle A)) (P.prod M.toOpenManifold) t z := by
    rintro ⟨p, x, _⟩ ⟨k, _, rfl⟩
    exact (b p k x).localDiffeoAt_over ((h p k).eq_of_tube_germs x)
  have cp := kc.image_of_continuousOn
    (show ContinuousOn t c from fun _ k => (th _ k).smoothAt.continuous.continuousWithinAt)

  have inC (p) (k : p ∈ s) (y) (hy : y ∈ Skein.TangleCategory.support (v p)) : (p, y) ∈ t '' c := by
    rw [(h p k).supp] at hy
    obtain ⟨x, rfl⟩ := hy
    exact ⟨_, mem p k x, val p k x⟩
  refine ⟨?_, _, cp.image continuous_snd, fun p k y hy => ⟨_, inC _ k y hy, rfl⟩⟩
  intro z _
  by_cases hz : z ∈ t '' c
  swap
  · apply regularFamilyAt_zero.congr
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (cp.isClosed.isOpen_compl.mem_nhds hz)] with y k hy
    exact (zero_of_off (fun e => hy (inC _ k _ e))).symm
  rcases hz with ⟨⟨p, x, _⟩, ⟨k, _, rfl⟩, rfl⟩
  have : T2Space (P.prod M.toOpenManifold).X := inferInstanceAs (T2Space (P.X × M.X))
  have ti : InjOn t c := by
    rintro ⟨q, y, _⟩ ⟨k, _, rfl⟩ ⟨_, y', _⟩ ⟨k', _, rfl⟩ e
    rw [val q k, val _ k'] at e
    obtain rfl := (Prod.mk.inj e).1
    obtain rfl := (h _ k).inj (Prod.mk.inj e).2
    rfl
  obtain ⟨d, nd, di⟩ := immersion_inj_near (A := P.prod (normalBundle A))
    (B := P.prod M.toOpenManifold) (f := t) kc (fun y l => (th y l).immersionAt) ti
  apply ((b p k x).fiber ((h p k).eq_of_tube_germs x) k).regularFamily_of_pullback
  refine ⟨fun y => y.2.2, smoothAt_snd.snd, ?_⟩
  filter_upwards [mem_nhdsSet_iff_forall.mp nd _ (mem p k x)]
  rintro ⟨q, y, r⟩ yd l
  by_cases e : r = 0
  · subst r
    constructor
    · constructor
      · intro _
        apply ((h q l).eq_of_tube_germs y).supp_iff.mpr
        rw [((h q l).band y).val, (h q l).supp]; exact mem_range_self _
      · exact fun _ => rfl
    · intro _
      have e : pullFamily (normalBundle A) M.toOpenManifold (uncurry u) v q (y, 0) = .snd ℝ _ _ :=
        (h q l).chart y
      dsimp only
      rw [e]
      exact ⟨fun a => ⟨(0, a), rfl⟩, d_snd⟩
  · have notin : t (q, y, r) ∉ t '' c := by
      rintro ⟨z, hz, eq⟩
      have e' := di (subset_of_mem_nhdsSet nd hz) yd eq
      exact e (show (q, y, r).2.2 = 0 from e' ▸ hz.2.2)
    have off : (y, r) ∉ Skein.TangleCategory.support (pullFamily (normalBundle A) M.toOpenManifold (uncurry u) v q) := by
      have k : v q (u q (y, r)) = 0 := zero_of_off (fun j => notin (inC _ l _ j))
      intro hh
      exact hh (show pullFrame (normalBundle A) (u q) (v q) (y, r) = 0 from by rw [pullFrame_eq, k]; rfl)
    exact ⟨iff_of_false e off, fun hy => (off hy).elim⟩

lemma TubularFraming.tidy (h : TubularFraming A M f g w) : CompactFraming M.toOpenManifold w := by
  have : T2Space R.X := inferInstanceAs (T2Space ℝ)
  have k :=
    framingFamily R (s := ({0} : Set ℝ)) isCompact_singleton (v := fun _ => w) (fun _ _ => h)
    (fun p _ x => (smoothAt_snd (A := R) (B := normalBundle A)).comp_smoothMap (x := (p, x, 0)) (h.band x).smoothAt)
  constructor
  · exact fun y => (k.1 (0, y) rfl).slice rfl
  · rw [h.supp]
    exact isCompact_range (continuous_iff_continuousAt.mpr fun x => (h.injectiveImmersion.imm
          x).continuous)

end Motion

section Tune

variable {B : Manifold.Collars.OrientedManifold 1} {h : B.X → A.X} {y : B.X}

abbrev pullTubeMap {B : Type} {A : Manifold.Collars.OrientedManifold 1}
    {M : Manifold.Collars.OrientedManifold 3}
    (h : B → A.X) (g : TubeMap A M) :=
  g ∘ Prod.map h id

lemma lefthand (s : Manifold.Orientation.PreservesOrientationAt B.orientation A.orientation h y) :
    Manifold.Orientation.PreservesOrientationAt (productOrientation B) (productOrientation A)
      (Prod.map h id) (y, 0) :=
  s.leftProd ((Manifold.Orientation.PreservesOrientation.identity
        (Manifold.Collars.euclidean 2).orientation).pointwise 0)

lemma pull_tube (s : Manifold.Orientation.PreservesOrientationAt B.orientation A.orientation h y) :
    Tube (productOrientation A) M.orientation f g (h y) ↔
      Tube (productOrientation B) M.orientation (f ∘ h) (pullTubeMap h g) y := by
  have hp : LocalDiffeoAt B.toOpenManifold A.toOpenManifold h y := s.regular
  constructor
  · intro a
    exact ⟨(lefthand s).comp a.positive, hp.smoothAt.continuous.tendsto.eventually a.center⟩
  · intro b
    refine ⟨(lefthand s).of_comp_right (g := g) b.positive, ?_⟩
    rw [← hp.map]
    exact eventually_map.mpr b.center

lemma pull_chart (s : Manifold.Orientation.PreservesOrientationAt B.orientation A.orientation h y)
    (q : SmoothAt (normalBundle A) M.toOpenManifold g (h y, 0)) :
    pullFrame (normalBundle A) g w (h y, 0) = .snd ℝ _ _ ↔
      pullFrame (normalBundle B) (pullTubeMap h g) w (y, 0) = .snd ℝ _ _ := by
  let j : (normalBundle B).X → (normalBundle A).X := Prod.map h (@id DiskVec)
  have jh : LocalDiffeoAt (normalBundle B) (normalBundle A) j (y, 0) := (lefthand s).regular
  let a : Frame (normalBundle A) := fun _ => .snd ℝ _ _
  have eq : pullFrame (normalBundle B) j a (y, 0) = .snd ℝ _ _ := by
    have t :
        SmoothAt (normalBundle A) (Skein.TangleCategory.Euclidean 2) Prod.snd (j (y, 0)) :=
          smoothAt_snd
    have d := t.d_comp jh.smoothAt
    rw [d_snd, show Prod.snd ∘ j = Prod.snd from rfl, d_snd] at d
    exact d.symm
  change pullFrame (normalBundle A) g w (j (y, 0)) = a (j (y, 0)) ↔ _
  rw [← jh.cancel, jh.smoothAt.pullFrame_comp q, eq]

end Tune

abbrev orientedCircle : Manifold.Collars.OrientedManifold 1 where
  toOpenManifold := smoothCircle
  orientation := Manifold.Orientation.circleOrientation
  hausdorff := inferInstanceAs (T2Space Circle)
  secondCountable := inferInstanceAs (SecondCountableTopology Circle)

abbrev line : Manifold.Collars.OrientedManifold 1 where
  toOpenManifold := R
  orientation := Manifold.Orientation.realOrientation
  hausdorff := inferInstanceAs (T2Space ℝ)
  secondCountable := inferInstanceAs (SecondCountableTopology ℝ)

lemma TubularFraming.framedComponent (h : TubularFraming A M f g w)
    {i : Circle → A.X} (p : Manifold.Orientation.PreservesOrientation
        Manifold.Orientation.circleOrientation A.orientation i) :
    FramedComponent M w (f ∘ i) :=
  ⟨pullTubeMap i g, fun y => (pull_tube (B := orientedCircle) (p.pointwise y)).mp (h.band _),
    fun y => (pull_chart (B := orientedCircle) (p.pointwise y) (h.band _).smoothAt).mp (h.chart _)⟩

end

end OAI.Geometry.FramedLink

namespace OAI.Geometry.FramedLink

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Set Function Filter _root_.Topology Skein.FramedFamily Skein.FramedCurve
  Skein.TangleCategory
open scoped ContDiff
open Manifold.Surface (smoothCircle)

/-! Use one oriented manifold for all components at once. -/

section Festival
variable (ι : Type) [TopologicalSpace ι] [DiscreteTopology ι] [Finite ι]
  (A : Manifold.Collars.OrientedManifold 1)

def copies : Manifold.Collars.OrientedManifold 1 where
  toOpenManifold := DiscreteProduct.manifold ι A.toOpenManifold
  orientation := Manifold.Orientation.pullOrientation (A := DiscreteProduct.manifold ι A.toOpenManifold)
    (DiscreteProduct.snd_local ι A.atlas) A.orientation
  hausdorff := inferInstanceAs (T2Space (ι × A.X))
  secondCountable := inferInstanceAs (SecondCountableTopology (ι × A.X))

lemma copies_compact [CompactSpace A.X] : CompactSpace (copies ι A).X :=
  inferInstanceAs (CompactSpace (ι × A.X))

lemma copies_project :
    Manifold.Orientation.PreservesOrientation (copies ι A).orientation A.orientation Prod.snd :=
  Manifold.Orientation.positive_pullOrientation _ _

variable {ι}

lemma copies_enter (i : ι) :
    Manifold.Orientation.PreservesOrientation A.orientation (copies ι A).orientation (Prod.mk i) :=
  Manifold.Orientation.positive_of fun x => ((copies_project ι A).pointwise _).of_comp_left_regular
    (DiscreteProduct.includeFiber_local A.atlas i x)
      ((Manifold.Orientation.PreservesOrientation.identity A.orientation).pointwise x)

end Festival

variable {M : Manifold.Collars.OrientedManifold 3} {w : Frame M.toOpenManifold}
  {l : List (BasedLoopClass M.X)}

abbrev circles (ι : Type) [TopologicalSpace ι] [DiscreteTopology ι] [Finite ι] :=
  copies ι orientedCircle

def RepresentsLoops {ι : Type} (f : ι × Circle → M.X) (d : ι → BasedLoopClass M.X) : Prop :=
  ∀ i, ∃ c, Conjugate (circleLoopBasedLoopClass (f ∘ Prod.mk i) c) (d i)

lemma RepresentsLink.exists_tubularFraming (t : RepresentsLink M w l) :
    ∃ f g, TubularFraming (circles (Fin l.length)) M f g w ∧ RepresentsLoops (M := M) f l.get := by
  let A := circles (Fin l.length)
  obtain ⟨h, i, s, b, c⟩ := t
  let f : A.X → M.X := uncurry h
  unfold FramedComponent at b
  choose G T k using b
  let g : TubeMap A M := fun z => G z.1.1 (z.1.2, z.2)
  have m : IsTubular A M f g := by
    rintro ⟨j, x⟩
    apply (pull_tube (A := A) (B := orientedCircle) ((copies_enter orientedCircle j).pointwise
          x)).mpr
    exact T j x
  refine ⟨f, g, ⟨i, m, s, ?_⟩, c⟩
  rintro ⟨j, x⟩
  apply (pull_chart (A := A) (B := orientedCircle) ((copies_enter orientedCircle j).pointwise x)
    (m _).smoothAt).mpr
  exact k j x

lemma RepresentsLink.tidy (t : RepresentsLink M w l) : CompactFraming M.toOpenManifold w := by
  obtain ⟨_, _, h, _⟩ := t.exists_tubularFraming
  have : CompactSpace orientedCircle.X := inferInstanceAs (CompactSpace Circle)
  have := copies_compact (Fin l.length) orientedCircle
  exact h.tidy

lemma TubularFraming.representsLink {ι : Type} [TopologicalSpace ι] [DiscreteTopology ι] [Finite ι]
    (e : ι ≃ Fin l.length) {f g}
    (h : TubularFraming (circles ι) M f g w) (q : RepresentsLoops (M := M) f (l.get ∘ e)) :
    RepresentsLink M w l :=
  RepresentsLink.build e (g := curry f) h.inj h.supp
    (fun i => h.framedComponent (copies_enter orientedCircle i)) q

lemma orientedCircle_compact : CompactSpace orientedCircle.X :=
  inferInstanceAs (CompactSpace Circle)

lemma circles_compact (ι : Type) [TopologicalSpace ι] [DiscreteTopology ι] [Finite ι] :
    CompactSpace (circles ι).X :=
  letI := orientedCircle_compact
  copies_compact ι orientedCircle

end

end OAI.Geometry.FramedLink

namespace OAI.Geometry.FramedLink

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Set Function Filter _root_.Topology Skein.FramedFamily Skein.FramedCurve
  Skein.TangleCategory
open scoped ContDiff
open Manifold.Surface (smoothCircle)

/-! A little planar circle in the standard box. -/

def boxOrigin : Manifold.Collars.planeCylinder.inside.X :=
  (⟨0, Metric.mem_ball_self (x := (0 : DiskVec)) (by norm_num)⟩, ⟨0, by constructor <;> norm_num⟩)

lemma box_simple : SimplyConnectedSpace Manifold.Collars.planeCylinder.inside.X := by
  have : ContractibleSpace Manifold.Collars.planeDisk.X :=
    (convex_ball (0 : DiskVec) 1).contractibleSpace (by exact ⟨_, boxOrigin.1.property⟩)
  have : ContractibleSpace Band :=
    (convex_Ioo ..).contractibleSpace ⟨_, boxOrigin.2.property⟩
  exact inferInstanceAs (SimplyConnectedSpace (Manifold.Collars.planeDisk.X × Band))

lemma first_here (p : Manifold.Collars.planeDisk.X) :
    LocalDiffeoAt Manifold.Collars.planeDisk.toOpenManifold (Skein.TangleCategory.Euclidean 2)
      Subtype.val p :=
  localDiffeoAt_val (A := (Manifold.Collars.euclidean 2).toOpenManifold) _ p

lemma first_d (p : Manifold.Collars.planeDisk.X) :
    derivAt Manifold.Collars.planeDisk.toOpenManifold (Skein.TangleCategory.Euclidean 2) Subtype.val
      p = ContinuousLinearMap.id ℝ DiskVec :=
  mfderiv_extChartAt_self (I := Manifold.Collars.planeDisk.atlas.I) (x := p)

def unbox : Manifold.Collars.planeCylinder.inside.X → BoxCoord :=
  Prod.map Subtype.val Subtype.val

lemma unbox_here (p : Manifold.Collars.planeCylinder.inside.X) :
    LocalDiffeoAt Manifold.Collars.planeCylinder.inside.toOpenManifold smoothBox unbox p :=
  (first_here p.1).prod (Manifold.Orientation.positive_band_val.regular p.2)

namespace Unknot

open Manifold.Surface (smoothPlane)

lemma imm_radius (t : Circle) {r : ℝ} (hr : 0 < r) :
    ImmersionAt smoothCircle smoothPlane (fun t : Circle => r • (t : ℂ)) t := by
  have e : ImmersionAt smoothCircle (smoothCircle.prod R) (fun z => (z, r)) t :=
    ImmersionAt.of_comp (g := Prod.fst) localDiffeoAt_id.immersionAt (smoothAt_id.pair (smoothAt_const _)) smoothAt_fst
  have p : LocalDiffeoAt (smoothCircle.prod R) smoothPlane _ (t, r) :=
    (Manifold.Orientation.positiveAt_polar t hr).regular
  exact p.immersionAt.comp e

def frameLine (z : ℂ) : BoxCoord := (zip2 (z.re, 0), z.im)

def frameRead (p : BoxCoord) : ℂ := Complex.equivRealProdCLM.symm (p.1 0, p.2)

lemma frameRead_line : LeftInverse frameRead frameLine :=
  fun z => Complex.equivRealProdCLM.symm_apply_apply z

lemma frameLine_zero : frameLine 0 = 0 := Prod.ext zip2_zero rfl

lemma frameLine_imm (z : ℂ) : ImmersionAt smoothPlane smoothBox frameLine z := by
  apply ImmersionAt.of_comp (C := smoothPlane) (g := frameRead)
  · rw [show frameRead ∘ frameLine = id from funext frameRead_line]
    exact localDiffeoAt_id.immersionAt
  · exact (((smoothAt_id.post _ Complex.reCLM.contDiff _).pair (smoothAt_const 0)).comp_smoothMap
      (smoothAt_zip _)).pair (smoothAt_id.post _ Complex.imCLM.contDiff _)
  · exact ((((smoothAt_fst.comp_smoothMap (smoothAt_unzip _)).fst).pair smoothAt_snd).comp_smoothMap
      (LocalDiffeoAt.smoothAt (Manifold.Orientation.positive_complex.regular _)))

abbrev Interior := Manifold.Collars.planeCylinder.inside.toOpenManifold

def high (y : DiskVec) : ℝ := y 1

def normalCoordinate (y : Manifold.Collars.planeCylinder.inside.X) : ℝ := high y.1.val

def normalVector : ModelSpace Interior := (zip2 (0, 1), 0)

lemma little : ∃ f : Circle → Manifold.Collars.planeCylinder.inside.X,
    Injective f ∧ (∀ t, ImmersionAt smoothCircle Interior f t) ∧ normalCoordinate ∘ f =
      fun _ => 0 := by
  let p := unbox_here boxOrigin
  have ev : ∀ᶠ z : ℂ in 𝓝 0, unbox (p.inv (frameLine z)) = frameLine z ∧
      LocalDiffeoAt smoothBox Interior p.inv (frameLine z) := by
    have d := (frameLine_imm 0).continuous.tendsto
    rw [frameLine_zero] at d
    exact d.eventually (p.right.and p.localDiffeoAt_inv.near)
  obtain ⟨r, hr, b⟩ := Metric.eventually_nhds_iff.mp ev
  obtain ⟨s, hs, hs'⟩ := exists_between hr
  have bd (t : Circle) : dist (s • (t : ℂ)) 0 < r := by
    rw [dist_zero_right, norm_smul, Real.norm_of_nonneg hs.le]
    simpa using hs'
  refine ⟨p.inv ∘ frameLine ∘ (fun t : Circle => s • (t : ℂ)), ?_, ?_, ?_⟩
  · intro x y e
    have k := (b (bd x)).1.symm.trans ((congrArg unbox e).trans (b (bd y)).1)
    exact Subtype.ext (smul_right_injective ℂ hs.ne' (frameRead_line.injective k))
  · intro t
    exact (b (bd t)).2.immersionAt.comp ((frameLine_imm _).comp (imm_radius t hs))
  · funext t
    exact congrArg (high ∘ Prod.fst) (b (bd t)).1

lemma along_normalVector {f : Circle → Manifold.Collars.planeCylinder.inside.X} {t}
    (h : SmoothAt smoothCircle Interior f t) :
    VelocityAlong smoothCircle Interior f (fun _ => normalVector) univ t := by
  have h₂ : VelocityAlong smoothCircle openBand (fun y => (f y).2) 0 univ t :=
    VelocityAlong.zero h.snd.smoothGermWithin
  have h₁ := first_here (f t).1
  have m : VelocityAlong smoothCircle Manifold.Collars.planeDisk.toOpenManifold (fun y => (f y).1)
      (fun _ => zip2 (0, 1)) univ t := by
    apply VelocityAlong.peel h.fst.smoothGermWithin (mem_univ _) h₁.immersionAt
    simp_rw [first_d]
    exact velocityAlong_vec (h.fst.comp_smoothMap h₁.smoothAt).smoothGermWithin
      (smoothAt_const _).smoothGermWithin
  exact m.pair h₂

lemma normalCoordinate_smooth (y) :
    SmoothAt Interior R normalCoordinate y ∧ derivAt Interior R normalCoordinate y normalVector =
      (1 : ℝ) := by
  have p : SmoothAt Interior Manifold.Collars.planeDisk.toOpenManifold Prod.fst y := smoothAt_fst
  have q := (first_here y.1).smoothAt
  let L := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp zip2.symm.toContinuousLinearMap
  have l : SmoothAt (Skein.TangleCategory.Euclidean 2) R L ((Subtype.val ∘ Prod.fst) y) :=
    smoothAt_id.post _ L.contDiff _
  refine ⟨(p.comp_smoothMap q).comp_smoothMap l, ?_⟩
  change derivAt Interior R (L ∘ Subtype.val ∘ Prod.fst) _ _ = _
  erw [l.d_comp (p.comp_smoothMap q)]
  have h := q.d_comp p
  erw [h, d_fst, first_d, d_self, L.hasFDerivAt.fderiv]
  rfl

lemma across {f : Circle → Manifold.Collars.planeCylinder.inside.X} {t}
    (h : SmoothAt smoothCircle Interior f t)
    (e : normalCoordinate ∘ f = fun _ => 0) : normalVector ∉
      range (derivAt smoothCircle Interior f t) := by
  rintro ⟨v, hv⟩
  have p := normalCoordinate_smooth (f t)
  have d := DFunLike.congr_fun (p.1.d_comp h) v
  erw [e, d_const, zero_apply, ContinuousLinearMap.comp_apply, hv, p.2] at d
  exact (zero_ne_one : (0 : ℝ) ≠ 1) d

end Unknot

open Unknot in
/-- A small planar circle in the model box for evaluating the trace at unit. -/
lemma exists_framed_unknot (x : Manifold.Collars.planeCylinder.inside.X) :
    ∃ w, RepresentsLink Manifold.Collars.planeCylinder.inside w [⟨x, .refl x⟩] ∧
      IsConnected (Skein.TangleCategory.support w) ∧
      ∀ y ∈ Skein.TangleCategory.support w, (show DiskVec from y.1.val) 1 = 0 ∧ w y (zip2 (0, 1), 0) = firstUnit := by
  obtain ⟨f, i, m, h⟩ := little
  have := orientedCircle_compact
  obtain ⟨g, b⟩ :=
    tube (A := orientedCircle.toOpenManifold) (productOrientation orientedCircle)
      Manifold.Collars.planeCylinder.inside.orientation
    isCompact_univ (fun t _ => m t)
    (fun t _ => along_normalVector (m t).smoothAt)
    (fun t _ => across (m t).smoothAt h)
  have p : IsTubular orientedCircle Manifold.Collars.planeCylinder.inside f g :=
    fun t => (b t trivial).1
  have s := p.tubularFraming i
  have c : Continuous f := continuous_iff_continuousAt.mpr (fun t => (m t).continuous)
  refine ⟨_, RepresentsLink.single i s.supp (s.framedComponent
        (Manifold.Orientation.PreservesOrientation.identity Manifold.Orientation.circleOrientation))
      c ?_, ?_, ?_⟩
  · have := box_simple
    exact ⟨.mk (PathConnectedSpace.somePath _ _), Subsingleton.elim ..⟩
  · rw [s.supp]; exact isConnected_range c
  rw [s.supp]
  rintro _ ⟨t, rfl⟩
  refine ⟨congrFun h _, ?_⟩
  have q := (p t).smoothAt.normalVelocity_eq
  rw [(b t trivial).2] at q
  have e := DFunLike.congr_fun (s.chart t) (0, firstUnit)
  erw [pullFrame_eq, ContinuousLinearMap.comp_apply, ← q, (p t).val] at e
  exact e

end

end OAI.Geometry.FramedLink

/-! ## The charge character -/

namespace OAI.Geometry.FramedLink

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Set Function Filter _root_.Topology Skein.FramedFamily Skein.FramedCurve
  Skein.TangleCategory
open scoped ContDiff
open Manifold.Surface (smoothCircle)

open OAI.Topology.HermitianLine OAI.Topology.HermitianLine.Hc

variable {M : Manifold.Collars.OrientedManifold 3} {w v : Frame M.toOpenManifold}

lemma charge_local {A : Type} [TopologicalSpace A] [T2Space A] {j : A → M.X}
    (o : IsOpenEmbedding j) (z : Subsingleton (Hc A 2))
    (hw : CompactFraming M.toOpenManifold w) (hv : CompactFraming M.toOpenManifold v)
    (e : ∀ x ∉ range j, w =ᶠ[𝓝 x] v) :
    cohomologyClass M.toOpenManifold w = cohomologyClass M.toOpenManifold v := by
  have := locallyCompact M.toOpenManifold
  have p : OpenClosedPair j (Subtype.val : ↥((range j)ᶜ) → M.X) :=
    ⟨o, o.isOpen_range.isClosed_compl.isClosedEmbedding_subtypeVal, by rw [Subtype.range_val, compl_compl]⟩
  have t := hw.pic.pull p.proper
  rw [(Line.pull_eq_iff p.closedEmbedding.isEmbedding _ (phaseLine M.toOpenManifold v)).mpr
    (fun x hx => (hw.frameRegularity x).view_congr (e x (by simpa using hx)))] at t
  obtain ⟨a, s⟩ :=
    (p.exact_pull 2 (cohomologyClass M.toOpenManifold w - cohomologyClass M.toOpenManifold v)).mp
    (by rw [map_sub, t.uniq (hv.pic.pull p.proper), sub_self])
  rw [sub_eq_zero.mp ((s.symm.trans (by rw [z.allEq a 0, map_zero])))]

namespace OrientedBoxIn
variable {U : Set M.X} {r : ℝ} {f : BoxCoord → M.X} (s : OrientedBoxIn M U r f)

include s

lemma localDiffeoAt (x : BoxCoord) (hx : x ∈ cube r) :
    LocalDiffeoAt smoothBox M.toOpenManifold f x :=
  (s.pos x hx).regular

lemma open_emb : IsOpenEmbedding (f ∘ Subtype.val : cube r → M.X) := by
  apply IsOpenEmbedding.of_continuous_injective_isOpenMap
  · exact continuous_iff_continuousAt.mpr
      (fun x => (s.localDiffeoAt x x.2).continuous.comp continuous_subtype_val.continuousAt)
  · exact fun x y h => Subtype.ext (s.inj x.2 y.2 h)
  · intro u h
    rw [Set.image_comp]
    exact LocalDiffeoAt.isOpen_image (A := smoothBox) (B := M.toOpenManifold) (Subtype.val '' u)
      ((cube_open r).isOpenMap_subtype_val _ h)
      (by rintro _ ⟨x, _, rfl⟩; exact s.localDiffeoAt x.val x.2)

lemma charge_congr (hw : CompactFraming M.toOpenManifold w) (hv : CompactFraming M.toOpenManifold v)
    (e : EqOn w v (f '' cube 1)ᶜ) :
    cohomologyClass M.toOpenManifold w = cohomologyClass M.toOpenManifold v := by
  apply charge_local s.open_emb _ hw hv
  · intro x hx
    let b := Metric.closedBall (0 : BoxCoord) 1
    have i : b ⊆ cube r := by rw [cube_ball]; exact Metric.closedBall_subset_ball s.one_lt_radius
    have c : IsClosed (f '' b) := ((isCompact_closedBall ..).image_of_continuousOn
      (fun _ hk => (s.localDiffeoAt _ (i hk)).continuous.continuousWithinAt)).isClosed
    filter_upwards [c.isOpen_compl.mem_nhds (show x ∉ f '' b from
        fun ⟨p, h, e⟩ => hx ⟨⟨p, i h⟩, e⟩)] with y hy
    exact e (fun ⟨z, h, e⟩ => hy ⟨z,
      Metric.ball_subset_closedBall (by rwa [cube_ball] at h),e⟩)
  · rw [cube_ball]
    exact vanish_homeo (Hc.ball _ _ (zero_lt_one.trans s.one_lt_radius)).symm
      (vanish_vector (by simp [BoxCoord, DiskVec, Module.finrank_prod]))

end OrientedBoxIn

lemma charge_invarianceLaws (U : Set M.X) (p : CrossingModel) :
    InvarianceLaws M U p (cohomologyClass M.toOpenManifold) where
  motion a h := by
    have := locallyCompact M.toOpenManifold
    exact cohomologyClass_path h continuous_subtype_val (fun t => t.2) 0 1
  framingTwist s h k e _ _ _ := s.charge_congr h k e
  cross s h k e _ _ _ _ := s.charge_congr h k e

variable {d : BasedLoopClass M.X} {l : List (BasedLoopClass M.X)}

lemma RepresentsLink.no_knots (t : RepresentsLink M w []) : w = 0 := by
  obtain ⟨_, _, s, _⟩ := t
  funext x
  exact zero_of_off (by rw [s]; rintro ⟨⟨i, _⟩, _⟩; exact Fin.elim0 i)

lemma RepresentsLink.split_head (t : RepresentsLink M w (d :: l)) :
    ∃ u v, RepresentsLink M u [d] ∧ RepresentsLink M v l ∧ Disjoint (Skein.TangleCategory.support u) (Skein.TangleCategory.support v) ∧ w =
      u+v := by
  classical
  obtain ⟨f, I, S, T, C⟩ := t
  simp only [List.length_cons] at f
  let a := range (f 0)
  let g : Fin l.length → Circle → M.X := fun i => f i.succ
  let b := range (uncurry g)
  have dis : Disjoint a b := disjoint_left.mpr (by
    rintro _ ⟨x, rfl⟩ ⟨⟨i, y⟩, e⟩
    exact Fin.succ_ne_zero i (congrArg Prod.fst (@I (i.succ, y) (0, x) e)))
  have tot : Skein.TangleCategory.support w = a ∪ b := by
    rw [S]
    ext
    constructor
    · rintro ⟨⟨i, x⟩, rfl⟩
      induction i using Fin.cases with
      | zero => exact Or.inl ⟨x,rfl⟩
      | succ i => exact Or.inr ⟨(i,x),rfl⟩
    · rintro (⟨x,rfl⟩|⟨⟨i,x⟩,rfl⟩)
      · exact ⟨(0, x), rfl⟩
      · exact ⟨(i.succ, x), rfl⟩
  have sp (s : Set M.X) (le : s ⊆ Skein.TangleCategory.support w) : Skein.TangleCategory.support (s.indicator w) = s := by
    ext x
    constructor
    · exact fun h => not_not.mp (fun hx => h (indicator_of_notMem hx _))
    · exact fun hx eq => le hx ((indicator_of_mem hx _).symm.trans eq)
  have sa := sp a (tot.symm ▸ subset_union_left)
  have sb := sp b (tot.symm ▸ subset_union_right)
  refine ⟨a.indicator w, b.indicator w, ?_, ?_, by rwa [sa, sb], ?_⟩
  · obtain ⟨c, k⟩ := C 0
    exact .single (fun x y e => congrArg Prod.snd (@I (0, x) (0, y) e)) sa
      ((T 0).congr (fun x => (indicator_of_mem (show _ ∈ a from ⟨x, rfl⟩) w).symm)) c k
  · exact ⟨g, I.comp ((Fin.succ_injective _).prodMap injective_id), sb,
      fun i => (T i.succ).congr (fun x =>
        (indicator_of_mem (show _ ∈ b from ⟨(i, x), rfl⟩) w).symm),
      fun i => C i.succ⟩
  · funext x
    rw [Pi.add_apply, ← congrFun (indicator_union_of_disjoint dis w) x, ← tot]
    by_cases h : x ∈ Skein.TangleCategory.support w
    · rw [indicator_of_mem h]
    · rw [indicator_of_notMem h, zero_of_off h]

namespace LinkClassification
variable (t : LinkClassification)

def loopClass (d : BasedLoopClass M.X) : Hc M.X 2 :=
  cohomologyClass M.toOpenManifold (t.realize d).choose

lemma loopClass_eq (a : RepresentsLink M w [d]) :
    t.loopClass d = cohomologyClass M.toOpenManifold w :=
  t.constant isOpen_univ dense_univ (charge_invarianceLaws univ standardCrossing)
    (t.realize d).choose_spec a

lemma charge_eq_sum (a : RepresentsLink M w l) :
    cohomologyClass M.toOpenManifold w = (l.map t.loopClass).sum := by
  induction l generalizing w with
  | nil => simp [a.no_knots, cohomologyClass_zero]
  | cons d l ih =>
    obtain ⟨u, v, hu, hv, dis, rfl⟩ := a.split_head
    rw [hu.tidy.cohomologyClass_add hv.tidy dis, ih hv, List.map_cons, List.sum_cons,
        t.loopClass_eq hu]

private lemma cyclesStatic : Cycles id [[false],[true]] := by
  simp [Cycles]

private lemma cyclesSwitch : Cycles Bool.not [[false, true]] := by
  simp [Cycles]

lemma loopClass_add {x : M.X} (g h : PathClass x x) :
    t.loopClass ⟨x, g.trans h⟩ = t.loopClass ⟨x, g⟩ + t.loopClass ⟨x, h⟩ := by
  let σ : Bool → Bool → Bool := fun c => if c then Bool.not else id
  let l : Bool → List (List Bool) := fun c => if c then [[false, true]] else [[false],[true]]
  let k :=
    fun c : Bool => if c then standardCrossing.strands (1/4) else fun i _ => StandardBraid.feet i
  have wp := StandardBraid.braid (by norm_num : (1/4 : ℝ) ≠ 0) (by norm_num)
  obtain ⟨_, _, w, s, _, e, d⟩ := t.close (fun i => if i then h else g)
    (σ := σ) (k := k) (feet := StandardBraid.feet) (l := l)
    isOpen_univ dense_univ
    (by rintro (_|_); exact wp.static; exact wp)
    (by rintro (_|_); exact cyclesStatic; exact cyclesSwitch)
  have c := s.charge_congr (d true).tidy (d false).tidy (e ..)
  rw [t.charge_eq_sum (d true), t.charge_eq_sum (d false)] at c
  simpa [l, productLoop, Path.Homotopic.Quotient.trans_refl] using c

end LinkClassification

end

end OAI.Geometry.FramedLink

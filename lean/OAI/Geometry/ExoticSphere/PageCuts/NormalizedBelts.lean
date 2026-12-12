import OAI.Geometry.ExoticSphere.PageCuts.ReturnArcs
import OAI.Geometry.Manifold.PlanarMulticurve.AnnularIsotopies
import OAI.Geometry.Skein.FramedFamily.TubularCoordinates

/-!
A transverse curve admits a straight ribbon with controlled width near the cutting axis.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace PageCuts
open Manifold.Gluing Set Function Filter
open Skein.FramedFamily Manifold.PlanarIsotopy Pages.PlanarCurves Skein.FramedCurve
  Manifold.PlanarMulticurve
open scoped _root_.Topology

section
open Manifold.Cutting Manifold.TangentOrientation

variable {n : ℕ} {M N : OpenManifold n} {u : Orientation.Field M} {v : Orientation.Field N}
  {f : M.X → N.X} {x : M.X}

lemma pose_or (u : Orientation.Field M) (v : Orientation.Field N)
    (h : Skein.FramedFamily.LocalDiffeoAt M N f x) :
    Manifold.Orientation.PreservesOrientationAt u v f x ∨
      Manifold.Orientation.PreservesOrientationAt u.neg v f x := by
  rcases Orientation.eq_or_eq_neg ((map (AtlasOrientation.derivativeEquiv (show M.atlas.LocalDiffeoAt N.atlas f x from h))
    n) (u.field x)) (v.field (f x)) (by rw [Fintype.card_fin, v.finrank_eq]) with p|p
  · exact .inl ⟨h, p⟩
  · exact .inr (Manifold.Orientation.PreservesOrientationAt.negL ⟨h, p⟩)

lemma pose_conflict (p : Manifold.Orientation.PreservesOrientationAt u v f x)
    (q : Manifold.Orientation.PreservesOrientationAt u.neg v f x) :
    False :=
  Module.Ray.ne_neg_self (u.field x) (p.uniq q)

end

def orientHeight (b : Bool) (t : ℝ) := if b then t else -t

lemma orientHeight_zero (b) : orientHeight b 0 = 0 := by simp [orientHeight]

lemma orientHeight_abs (b t) : |orientHeight b t| = |t| := by cases b <;> simp [orientHeight]

lemma orientHeight_orientHeight (b t) : orientHeight b (orientHeight b t) = t := by
  cases b <;> simp [orientHeight]

lemma pointAtHeight_orientHeight (d : Bool) (x t) : pointAtHeight d x t = ⟨x, -orientHeight d t⟩ := by cases d <;> simp [orientHeight, pointAtHeight]

/-- Data near the axis. -/
structure AxialCollar (n : ℕ) where
  belt : AnnularChart n
  height : ℝ
  width : ℝ
  height_pos : 0 < height
  width_pos : 0 < width
  right : ℝ → Bool
  upright : Uniform (belt.levelCircle 0) height

  slide (θ r) : |r| ≤ 1 →
    let z := belt (θ, 0)
    |z.im| < height ∨ |(belt (θ,r)).im| < height →
    belt (θ, r) = ⟨z.re+width*orientHeight (right z.re) r, z.im⟩

/-- A single normalized straight belt. -/
structure NormalizedBelt (n : ℕ) extends AxialCollar n where
  cut : ReducedCut n (belt.levelCircle 0)
  pref : belt.Preferred

variable {n : ℕ}

private def reverse (A : AxialCollar n) : AxialCollar n where
  belt := A.belt.flip
  height := A.height
  width := A.width
  height_pos := A.height_pos
  width_pos := A.width_pos
  right x := !(A.right x)
  upright := by rw [AnnularChart.flip_levelCircle, neg_zero]; exact A.upright
  slide := by
    intro θ r h
    dsimp only [AnnularChart.flip_apply]
    rw [neg_zero]
    simpa only [show ∀ b, orientHeight (!b) r = orientHeight b (-r) from fun b => by cases b <;> simp [orientHeight]]
      using A.slide θ⁻¹ (-r) (by rwa [abs_neg])

open Manifold.Surface (smoothCircle)

private abbrev AnnularOrientation :=
  Manifold.Orientation.rightFirst Manifold.Orientation.circleOrientation
    Manifold.Orientation.realOrientation

local instance : T2Space smoothCircle.X := inferInstanceAs (T2Space Circle)
local instance : SecondCountableTopology smoothCircle.X :=
  inferInstanceAs (SecondCountableTopology Circle)

private def sweep (q : Circle → ℂ) (s : ℝ → Bool) (p : Circle × ℝ) : ℂ :=
  let z := q p.1
  ⟨z.re+orientHeight (s z.re) p.2, z.im⟩

/-- Thicken the loop, prescribing horizontal motion at the tracks. -/
private lemma exists_ribbon_family {q : Circle → ℂ} (reg : ∀ θ,
      ImmersionAt smoothCircle ComplexPlane q θ) (inj : Injective q)
    (h : TransverseCut n (range q)) :
    ∃ (f : Circle × ℝ → ℂ) (s : ℝ → Bool),
      (∀ θ, OrientedRibbon AnnularOrientation Manifold.Orientation.complexOrientation q f θ) ∧
      ∀ θ, (q θ).im = 0 → sweep q s =ᶠ[𝓝 (θ, 0)] f := by
  classical
  have stitch (x : ℝ) : ∃ b, ∀ θ, q θ = x → ∀ s, s x = b →
      Manifold.Orientation.PreservesOrientationAt AnnularOrientation Manifold.Orientation.complexOrientation (sweep q s) (θ, 0) := by
    by_cases tr : x ∈ tracks (range q)
    swap
    · exact ⟨false, fun θ e => False.elim (tr ⟨θ, e⟩)⟩
    obtain ⟨θ, e⟩ := show (x : ℂ) ∈ range q from tr
    have vert : ∀ᶠ y in 𝓝 θ, (q y).re = x := by
      have t : Tendsto q (𝓝 θ) (𝓝[range q] x) :=
        tendsto_nhdsWithin_iff.mpr ⟨e ▸ (reg θ).continuous, Eventually.of_forall (fun _ => mem_range_self _)⟩
      apply t.eventually (p := fun z => z.re = x)
      rw [← h.pointAtHeight_map tr false]
      exact eventually_map.mpr (Eventually.of_forall fun _ => rfl)

    have angle : Skein.FramedFamily.LocalDiffeoAt smoothCircle R (fun y => (q y).im) θ :=
      (ImmersionAt.of_comp (B := R) (C := ComplexPlane) (g := pointAtHeight false x) (by exact (reg θ).congr (vert.mono fun _ a => Complex.ext a rfl))
        (smooth_imag (reg θ).smoothAt) (pointAtHeight_imm ..).smoothAt).localDiffeoAt rfl
    let G := fun p : Circle × ℝ => (⟨x+p.2, (q p.1).im⟩ : ℂ)
    have dif : Skein.FramedFamily.LocalDiffeoAt InfiniteAnnulus ComplexPlane G (θ, 0) :=
      LocalDiffeoAt.comp (Manifold.Orientation.positive_complex.regular _) (LocalDiffeoAt.comp (here_swap _)
        (angle.prod (Manifold.Orientation.positive_real_add x |>.regular _)))
    have v : ∀ᶠ p in 𝓝 (θ, (0 : ℝ)), (q p.1).re = x :=
      (continuous_fst.continuousAt (x := (θ, (0 : ℝ)))).eventually vert
    rcases pose_or AnnularOrientation Manifold.Orientation.complexOrientation dif with yes|no
    · refine ⟨true, ?_⟩
      intro φ E s hs
      rw [inj (E.trans e.symm)]
      exact yes.germ (v.mono fun p h => by simp [sweep, G, h, hs, orientHeight])
    · refine ⟨false, ?_⟩
      intro φ E s hs
      rw [inj (E.trans e.symm)]
      have m :=
        ((Manifold.Orientation.PreservesOrientation.identity
              Manifold.Orientation.circleOrientation).prod IncreasingEmbedding.neg_negmap).pointwise
          (θ, 0)
      rw [Manifold.Orientation.rightFirst_neg_right] at m
      apply (m.comp (by simpa using no :
        OAI.Geometry.Manifold.Orientation.PreservesOrientationAt AnnularOrientation.neg OAI.Geometry.Manifold.Orientation.complexOrientation G _)).germ
      exact v.mono fun p h => by simp [G,sweep,h,hs,orientHeight]

  choose s S using stitch
  have cl := isClosed_eq (Complex.continuous_im.comp
    (continuous_iff_continuousAt.mpr fun θ => (reg θ).continuous)) (continuous_const (y := 0))

  obtain ⟨f, r, e⟩ :=
    orientedRibbon_rel AnnularOrientation Manifold.Orientation.complexOrientation (g := sweep q s)
    (isCompact_univ (X := Circle)) (fun θ _ => reg θ) cl (subset_univ _)
    (fun θ h => ⟨S (q θ).re θ (Complex.ext rfl h) s rfl,
      Eventually.of_forall fun _ => by simp [sweep,orientHeight_zero]⟩)
  exact ⟨f, s, fun θ => r θ trivial, e⟩

private lemma axialCollar {c : Set ℂ} (h : TransverseCut n c) {U : Set ℂ} (sub : U ∈ 𝓝ˢ c) :
    ∃ A : AxialCollar n, A.belt.levelCircle 0 = c ∧ range A.belt ⊆ U := by
  obtain ⟨q, g, rfl⟩ := h.pearl.smoothJordanCurve.exists_loop
  change Circle → ℂ at q
  have reg : ∀ θ, ImmersionAt smoothCircle ComplexPlane q θ := fun θ => g.reg θ trivial
  have inj : Injective q := injOn_univ.mp g.inj
  obtain ⟨f, s, b, sq⟩ := exists_ribbon_family reg inj h
  have mid (θ) : f (θ, 0) = q θ := (b θ).center.eq_of_nhds
  obtain ⟨D, dom, i⟩ := immersion_inj_near (A := InfiniteAnnulus) (B := ComplexPlane) (f := f)
    ((isCompact_univ (X := Circle)).prod (isCompact_singleton (x := (0 : ℝ)))) (by
      rintro ⟨θ, r⟩ ⟨_, hr⟩
      rw [show r = (0 : ℝ) from hr]
      exact LocalDiffeoAt.immersionAt (b θ).positive.regular) (by
      rintro ⟨θ, r⟩ ⟨_, hr⟩ ⟨φ, u⟩ ⟨_, hu⟩
      rw [show r = (0 : ℝ) from hr, show u = (0 : ℝ) from hu, mid, mid]
      exact fun e => Prod.ext (inj e) rfl)

  let good (w r : ℝ) (θ : Circle) :=
    Manifold.Orientation.PreservesOrientationAt AnnularOrientation Manifold.Orientation.complexOrientation f (θ, r) ∧
      (θ, r) ∈ D ∧
      f (θ, r) ∈ U ∩ Pages.PlanarCurves.puncturedPlane n ∧
      (|(q θ).im| < w ∨ |(f (θ,r)).im| < w →
        sweep q s (θ, r) = f (θ, r))
  -- Uniform near the circle.
  have unif : ∀ᶠ k : ℝ × ℝ in 𝓝 (0, 0), ∀ θ ∈ univ, good k.1 k.2 θ := by
    apply isCompact_univ.eventually_forall_of_forall_eventually
    intro θ _
    let l := 𝓝 (((0 : ℝ), (0 : ℝ)), θ)
    have var : Tendsto (fun z => (z.2, z.1.2)) l (𝓝 (θ, 0)) :=
      (continuous_snd.prodMk (continuous_fst.snd)).continuousAt
    have ang : Tendsto (fun z => q z.2) l (𝓝 (q θ)) :=
      (reg θ).continuous.tendsto.comp continuous_snd.continuousAt
    have pos := (b θ).positive
    have loc : Tendsto (fun z => f (z.2, z.1.2)) l (𝓝 (q θ)) :=
      (mid θ ▸ LocalDiffeoAt.continuous pos.regular : Tendsto f (𝓝 (θ, 0)) (𝓝 (q θ))).comp var
    refine (var.eventually pos.eventually).and ?_
    refine (show ∀ᶠ z in l, (z.2, z.1.2) ∈ D from var (nhds_le_nhdsSet (s := univ ×ˢ {(0 : ℝ)})
          ⟨trivial, rfl⟩ dom)).and ?_

    have inU : U ∩ Pages.PlanarCurves.puncturedPlane n ∈ 𝓝 (q θ) :=
      inter_mem (nhds_le_nhdsSet (mem_range_self _) sub)
      ((open_puncturedPlane n).mem_nhds (h.pearl.sub (mem_range_self _)))
    refine (show ∀ᶠ z in l, f (z.2, z.1.2) ∈ U ∩ Pages.PlanarCurves.puncturedPlane n from loc
        inU).and ?_
    by_cases real : (q θ).im = 0
    · exact (var.eventually (sq θ real)).mono fun _ e _ => e
    · have gap := Complex.continuous_im.abs.continuousAt (x := q θ)
      have tw : Tendsto (fun z => z.1.1) l (𝓝 0) := continuous_fst.fst.continuousAt
      have gt := abs_pos.mpr real
      filter_upwards [tw.eventually_lt (gap.tendsto.comp ang) gt,
        tw.eventually_lt (gap.tendsto.comp loc) gt] with z a b k
      exact False.elim (k.elim a.not_gt b.not_gt)
  rw [nhds_prod_eq] at unif

  obtain ⟨δ, δp, up⟩ := h.uniform
  obtain ⟨height, hp, ht⟩ : ∃ height ∈ Ioo 0 δ, ∀ᶠ r in 𝓝 0, ∀ θ ∈ univ, good height r θ :=
    ((show ∀ᶠ w in 𝓝[>] (0 : ℝ), w ∈ Ioo 0 δ from Ioo_mem_nhdsGT δp).and
      (unif.curry.filter_mono nhdsWithin_le_nhds)).exists
  obtain ⟨a, b, ⟨al, bl⟩, ball⟩ := mem_nhds_iff_exists_Ioo_subset.mp ht

  have G {r} (hr : r ∈ Ioo a b) (θ) : good height r θ := ball hr θ trivial
  obtain ⟨w, wp, h⟩ := exists_between (lt_min (neg_pos.mpr al) bl)
  obtain ⟨e, k⟩ := lt_min_iff.mp h
  obtain ⟨m, same, small⟩ := IncreasingEmbedding.squeeze (show a < -w by linarith) (by linarith) k
  let j := (IncreasingEmbedding.ofProfile (Manifold.Collars.IncreasingDiffeo.affine w 0 wp)).trans m
  have tiny r : j r ∈ Ioo a b := small _
  have scale {r} (hr : |r| ≤ 1) : j r = w*r := by
    change m (w*r+0) = _
    rw [add_zero]
    exact same (abs_le.mp (by rw [abs_mul, abs_of_pos wp]; nlinarith))
  let B : AnnularChart n := AnnularChart.build f (Ioo a b) (fun p m => (G m p.1).1)
    (i.mono fun p m => (G m.2 p.1).2.1)
    (fun p m => (G m.2 p.1).2.2.1.2) j tiny
  have head θ : B (θ, 0) = q θ := by
    change f (θ, j 0) = _
    rw [scale (by norm_num), mul_zero, mid]
  have core : B.levelCircle 0 = range q := congrArg range (funext head)
  exact ⟨{
      belt := B
      height := height
      width := w
      height_pos := hp.1
      width_pos := wp
      right := s
      upright := by rw [core]; exact fun z h => up z (h.trans hp.2)

      slide := by
        intro θ r hr
        rw [head]
        dsimp only
        intro h
        refine ((G (tiny r) θ).2.2.2 h).symm.trans ?_
        rw [scale hr]
        simp only [sweep, orientHeight]
        split <;> simp
    }, core, range_subset_iff.mpr fun p => (G (tiny p.2) p.1).2.2.1.1⟩

theorem ReducedCut.normalizedBelt {c : Set ℂ} (h : ReducedCut n c) {U : Set ℂ} (sub : U ∈ 𝓝ˢ c) :
    ∃ A : NormalizedBelt n, A.belt.levelCircle 0 = c ∧ range A.belt ⊆ U := by
  obtain ⟨B, rfl, g⟩ := axialCollar h.toTransverseCut sub
  rcases B.belt.preferred_or with p|p
  · exact ⟨⟨B, h, p⟩, rfl, g⟩
  · have e : (reverse B).belt.levelCircle 0 = B.belt.levelCircle 0 :=
      (AnnularChart.flip_levelCircle ..).trans (by rw [neg_zero])
    exact ⟨⟨reverse B, e.symm ▸ h, p⟩, e, B.belt.flip_range.subset.trans g⟩

namespace NormalizedBelt

variable (A : NormalizedBelt n)

def spine := A.belt.levelCircle 0

def head (θ) := A.belt (θ, 0)

lemma along (θ) : A.head θ ∈ A.spine := ⟨θ, rfl⟩

lemma head_inj : Injective A.head :=
  fun _ _ h => (Prod.mk.inj (A.belt.inj h)).1

def T : Type := tracks A.spine

instance : Finite A.T := A.cut.finite

def mark (d : Bool) : A.T → A.T := A.cut.mate d

lemma twice (d) : Involutive (A.mark d) := A.cut.twice d

def sign (x : A.T) := A.right x.val

def tap (x : A.T) (t : ℝ) : Circle := invFun A.head ⟨x.val, t⟩

lemma head_at_parameter (x : A.T) {t} (h : |t| < A.height) : A.head (A.tap x t) = ⟨x.val,t⟩ :=
  invFun_eq ((A.upright ⟨x.val, t⟩ h).mpr x.property)

lemma tap_unique {x y : A.T} {t s} (h : |t| < A.height) (k : |s| < A.height)
    (e : A.tap x t = A.tap y s) : x = y ∧ t = s := by
  have m := congrArg A.head e
  rw [A.head_at_parameter _ h, A.head_at_parameter _ k] at m
  exact ⟨Subtype.ext (congrArg Complex.re m), congrArg Complex.im m⟩

def reach (x : A.T) (u : ℝ) := x.val + A.width*u

def window (x : A.T) := Icc (x.val - A.width) (x.val + A.width)

lemma hit (x : A.T) {t r} (h : |t| < A.height) (k : |r| ≤ 1) :
    A.belt (A.tap x t, r) = ⟨A.reach x (orientHeight (A.sign x) r), t⟩ := by
  have g := A.slide (A.tap x t) r k
  dsimp only at g
  rw [show A.belt (A.tap x t, 0) = _ from A.head_at_parameter _ h] at g
  exact g (.inl h)

lemma taps {θ : Circle} (h : |(A.head θ).im| < A.height) :
    ∃ x, θ = A.tap x (A.head θ).im := by
  refine ⟨⟨_, (A.upright _ h).mp (A.along θ)⟩, A.head_inj ?_⟩
  rw [A.head_at_parameter _ h]

lemma taps_of {θ : Circle} {r} (k : |r| ≤ 1) (h : |(A.belt (θ,r)).im| < A.height) :
    ∃ x, θ = A.tap x (A.belt (θ, r)).im := by
  have e : (A.belt (θ, r)).im = (A.head θ).im :=
    by rw [A.slide θ r k (.inr h)]; rfl
  rw [e] at h ⊢
  exact A.taps h

lemma reach_window (x : A.T) {u} (h : |u| ≤ 1) : A.reach x u ∈ A.window x := by
  unfold reach
  constructor <;> nlinarith [(abs_le.mp h).1, (abs_le.mp h).2, A.width_pos]

lemma height_at_zero : |(0:ℝ)| < A.height := (abs_zero.trans_lt A.height_pos)

lemma exists_ribbonCoordinate {x : A.T} {a} (h : a ∈ A.window x) :
    ∃ r : ℝ, |r| ≤ 1 ∧ A.belt (A.tap x 0,r) = ↑a := by
  have p := A.width_pos
  let u := (a-x.val)/A.width
  have k : |orientHeight (A.sign x) u| ≤ 1 := by
    rw [orientHeight_abs]
    exact abs_le.mpr ⟨(le_div_iff₀ p).mpr (by linarith [h.1]),
      (div_le_iff₀ p).mpr (by linarith [h.2])⟩
  refine ⟨_, k, ?_⟩
  rw [A.hit x A.height_at_zero k, orientHeight_orientHeight]
  have e : A.reach x u = a := by unfold reach u; field_simp; ring
  rw [e]
  rfl

lemma windows_unique {x y : A.T} {a} (h : a ∈ A.window x) (k : a ∈ A.window y) :
    x = y := by
  obtain ⟨_, _, e⟩ := A.exists_ribbonCoordinate h
  obtain ⟨_, _, f⟩ := A.exists_ribbonCoordinate k
  exact (A.tap_unique A.height_at_zero A.height_at_zero
    (Prod.mk.inj (A.belt.inj (e.trans f.symm))).1).1

lemma window_sub (x : A.T) : A.window x ⊆ portInterval n (portIndex n x.val) := by
  have dry {a} (h : a ∈ A.window x) : a ∉ PageCuts.punctures n := by
    obtain ⟨_, _, e⟩ := A.exists_ribbonCoordinate h
    exact show (a : ℂ) ∈ Pages.PlanarCurves.puncturedPlane n from e ▸ A.belt.sub _

  have ct : ContinuousOn (portIndex n) (A.window x) := by
    intro a h
    refine (continuousAt_const (y := portIndex n a)).congr ?_ |>.continuousWithinAt
    filter_upwards [(portInterval_open n (portIndex n a)).mem_nhds ⟨dry h, rfl⟩] with b
      hb using hb.2.symm
  have m : x.val ∈ A.window x := by constructor <;> linarith [A.width_pos]
  exact fun _ h => ⟨dry h, isPreconnected_Icc.constant ct h m⟩

def mat (d) := A.head ⁻¹' halfSpace d

lemma mem_halfSpace (d) (θ) {r} (k : |r| ≤ 1) :
    A.belt (θ, r) ∈ halfSpace d ↔ θ ∈ A.mat d := by
  by_cases z : |(A.head θ).im| < A.height
  · rw [A.slide θ r k (.inl z)]
    cases d <;> rfl
  let f (s) := signedHeight d (A.belt (θ, s))
  have ct : Continuous f :=
    (signedHeight d).continuous.comp (A.belt.continuous.comp (continuous_const.prodMk continuous_id))
  have ng : (0 : ℝ) ∉ f '' Icc (-1) 1 := by
    rintro ⟨s, hs, e⟩
    have h : |(A.belt (θ,s)).im| < A.height := by
      rw [← abs_signedHeight d, show signedHeight d (A.belt (θ, s)) = 0 from e]; exact A.height_at_zero
    rw [A.slide θ s (abs_le.mpr hs) (.inr h)] at h
    exact z h

  change 0 < f r ↔ 0 < f 0
  have m : (0:ℝ) ∈ Icc (-1) 1 := by constructor <;> norm_num
  constructor <;> intro p <;> by_contra! h
  · exact ng (isPreconnected_Icc.intermediate_value m (abs_le.mp k) ct.continuousOn ⟨h, p.le⟩)
  · exact ng (isPreconnected_Icc.intermediate_value (abs_le.mp k) m ct.continuousOn ⟨h, p.le⟩)

end NormalizedBelt

def extendedInterval := Ioo (-2 : ℝ) 2

private lemma jets {c} (h : TransverseCut n c) (d) (x : tracks c) :
    ∀ᶠ κ : ℝ in 𝓝[>] 0, ∃ f,
      BijOn f extendedInterval (halfComponent c d x ∩ halfSpace d) ∧
      (∀ t ∈ extendedInterval, ImmersionAt R ComplexPlane f t) ∧
      ∀ s ∈ Ioc (0 : ℝ) 1, f (-(2-s)) = pointAtHeight d x.val (κ*s) ∧
        f (2-s) = pointAtHeight d (h.mate d x).val (κ*s) := by
  let y := h.mate d x
  obtain ⟨f, r, z, o, e⟩ := (h.surf d).pairedEnds_properArc (h.mate_connected d x)
  change f 1 = (y.val : ℂ) at o
  change f '' seg = halfComponent c d x at e

  obtain ⟨δ, p, u⟩ := h.uniform
  have vert {w : tracks c} {t} (m : t ∈ Ico 0 δ) : pointAtHeight d w.val t ∈ halfComponent c d w :=
    vertical u rfl (by rwa [signedHeight_pointAtHeight])
  have v : halfComponent c d y = halfComponent c d x :=
    halfComponent_eq (base d y) (h.ends.mpr (.inr rfl))
  have mp (t : ℝ) (m : t ∈ seg) : map f (𝓝[seg] t) = 𝓝[halfComponent c d x] (f t) := by
    rw [← e]; exact r.embeddedArc.map_span m

  have left := pointAtHeight_imm d x.val 0
  have ez := (pointAtHeight_zero d _).trans z.symm
  obtain ⟨_, L, l, g⟩ := reparam_GE left (r.embeddedArc.reg _ seg_zero) ez (by
    rw [← seg_nhds_zero, mp _ seg_zero, ← ez, seg_nhds_zero]
    exact tendsto_nhdsWithin_iff.mpr
      ⟨left.continuous.continuousWithinAt, by filter_upwards [Ico_mem_nhdsGE p] with _ m using vert m⟩)
  have right : ImmersionAt R ComplexPlane (fun t : ℝ => pointAtHeight d y.val (-t)) 0 :=
    ImmersionAt.comp (pointAtHeight_imm ..) (LocalDiffeoAt.immersionAt (IncreasingEmbedding.neg_negmap.regular 0))
  have eo : pointAtHeight d y.val (-0) = f 1 := by rw [o,neg_zero,pointAtHeight_zero]
  obtain ⟨_, U, rU, g'⟩ := reparam_LE right (r.embeddedArc.reg _ seg_one) eo (by
    rw [← seg_nhds_one, mp _ seg_one, ← eo]
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨right.continuous.continuousWithinAt, ?_⟩
    rw [← v]
    filter_upwards [Ioc_mem_nhdsLE (neg_lt_zero.mpr p)] with t m using
      vert ⟨neg_nonneg.mpr m.2, neg_lt.mp m.1⟩)
  obtain ⟨a, pa, A⟩ := (nhdsGE_basis _).mem_iff.mp g
  obtain ⟨b, pb, B⟩ := (nhdsLE_basis _).mem_iff.mp g'
  have lt : ∀ᶠ t in 𝓝 0, L t < U (-t) :=
    L.continuous.continuousAt.eventually_lt (U.continuous.comp continuous_neg).continuousAt
      (by simp [l, rU])

  filter_upwards [Ioo_mem_nhdsGT pa, Ioo_mem_nhdsGT (neg_pos.mpr pb),
    lt.filter_mono nhdsWithin_le_nhds] with κ h k m
  obtain ⟨pos, small⟩ := h
  let P := (Manifold.Collars.IncreasingDiffeo.affine κ (2*κ) pos).trans L
  let Q := (Manifold.Collars.IncreasingDiffeo.affine κ (-(2*κ)) pos).trans U
  obtain ⟨j, J, K⟩ := P.splice' Q (show (-1 : ℝ) < 1 by norm_num) (by
    change L (κ*_ + _) < U (κ*_ + _)
    ring_nf; exact m)
  have lft {s} (e : s ≤ 1) : j (-(2-s)) = L (κ*s) := by
    rw [J _ (by linarith)]
    exact congrArg L (show κ * _ + _ = κ*s by ring)
  have rgt {s} (e : s ≤ 1) : j (2-s) = U (-(κ*s)) := by
    rw [K _ (by linarith)]
    exact congrArg U (show κ * _ + _ = -(κ*s) by ring)
  have jl : j (-2) = 0 := by simpa [l] using lft zero_le_one
  have jr : j 2 = 1 := by simpa [rU] using rgt zero_le_one
  have ji : j '' extendedInterval = Ioo 0 1 :=
    (j.iso.image_Ioo _ _).trans (congrArg₂ Ioo jl jr)
  have sub : MapsTo j extendedInterval seg := mapsTo_iff_image_subset.mpr (by
    rw [ji]; exact Ioo_subset_Icc_self)

  have im : (f ∘ j) '' extendedInterval = halfComponent c d x ∩ halfSpace d := by
    rw [image_comp, ji, ← r.interior_eq, e]
  refine ⟨f ∘ j, ⟨mapsTo_iff_image_subset.mpr im.subset,
    r.embeddedArc.inj.comp j.inj.injOn sub, im.symm.subset⟩,
    fun t h => (r.embeddedArc.reg _ (sub h)).comp (j.localDiffeoAt t).immersionAt, ?_⟩
  rintro s ⟨p, q⟩
  have h := (mul_pos pos p).le
  have g := mul_le_of_le_one_right pos.le q
  rw [comp_apply, comp_apply, lft q, rgt q]
  have r : pointAtHeight d y.val (- -(κ*s)) = f (U (-(κ*s))) :=
    B ⟨lt_neg.mp (g.trans_lt k.2), neg_nonpos.mpr h⟩
  rw [neg_neg] at r
  exact ⟨Eq.symm (A ⟨h, g.trans_lt small⟩), r.symm⟩

namespace NormalizedBelt

variable (A : NormalizedBelt n)

private def group (d) (x : A.T) :=
  A.head ⁻¹' (halfComponent A.spine d x ∩ halfSpace d)

private lemma run (d) (x : A.T) :
    ∀ᶠ κ : ℝ in 𝓝[>] 0, ∃ g,
      BijOn g extendedInterval (group A d x) ∧
      (∀ t ∈ extendedInterval, Skein.FramedFamily.LocalDiffeoAt R smoothCircle g t) ∧
      ∀ s ∈ Ioc (0 : ℝ) 1, g (-(2-s)) = A.tap x (-orientHeight d (κ*s)) ∧
        g (2-s) = A.tap (A.mark d x) (-orientHeight d (κ*s)) := by
  filter_upwards [jets A.cut.toTransverseCut d x] with κ e
  obtain ⟨f, b, i, p⟩ := e
  let g := invFun A.head ∘ f
  have e {t} (h : t ∈ extendedInterval) : A.head (g t) = f t :=
    invFun_eq (halfComponent_sub (b.mapsTo h).1).1
  refine ⟨g, ⟨(fun _ h => ?_), ?_, ?_⟩, ?_, ?_⟩
  · exact mem_preimage.mpr ((e h).symm ▸ b.mapsTo h)
  · exact fun _ h _ k l => b.injOn h k (by rw [← e h, ← e k, l])
  · intro θ h
    obtain ⟨t, m, eq⟩ := b.surjOn h
    exact ⟨t, m, A.head_inj ((e m).trans eq)⟩

  · intro t m
    let B := A.belt
    have : Nonempty InfiniteAnnulus.X := ⟨(1, 0)⟩
    have hb : Skein.FramedFamily.LocalDiffeoAt ComplexPlane InfiniteAnnulus (invFun B) (f t) :=
      e m ▸ (B.localDiffeoAt (g t, 0)).of_left (Eventually.of_forall (leftInverse_invFun B.inj))
    have w : ∀ᶠ u in 𝓝 t, A.head (g u) = f u := (eventually_mem_set.mpr
      (isOpen_Ioo.mem_nhds m)).mono fun _ => e
    have plot := (hb.smoothAt.comp (i t m).smoothAt).fst
    have sg : SmoothAt R smoothCircle g t := by
      apply plot.congr
      filter_upwards [w] with u e
      change (invFun B (f u)).1 = _
      rw [← e]
      exact congrArg Prod.fst (leftInverse_invFun B.inj (g u, 0))
    exact (ImmersionAt.of_comp (C := ComplexPlane) (A := R) (B := smoothCircle) (f := g)
        (g := A.head) ((i t m).congr (w.mono fun _ e => e.symm))
      sg (((infiniteAnnulus_fst 0 (g t)).smoothAt.comp_smoothMap (B.localDiffeoAt _).smoothAt))).localDiffeoAt rfl
  · intro s h
    dsimp only [g, comp_apply]
    rw [(p s h).1, (p s h).2, pointAtHeight_orientHeight, pointAtHeight_orientHeight]
    exact ⟨rfl, rfl⟩

lemma tip_height {κ : ℝ} (h : κ ∈ Ioo 0 A.height) {s} (hs : s ∈ Ioc (0 : ℝ) 1) (d) :
    |-orientHeight d (κ*s)| < A.height := by
  rw [abs_neg, orientHeight_abs, abs_of_pos (mul_pos h.1 hs.1)]
  exact (mul_le_of_le_one_right h.1.le hs.2).trans_lt h.2

/-- The two tip signs are opposite. -/
lemma opposite (d) (x : A.T) : A.sign (A.mark d x) ≠ A.sign x := by
  intro agree
  obtain ⟨κ, h, g, b, i, j⟩ := ((show ∀ᶠ k in 𝓝[>] 0, k ∈ Ioo 0 A.height from
    Ioo_mem_nhdsGT A.height_pos).and (run A d x)).exists
  let f (p : ℝ × ℝ) := A.belt (g p.1, p.2)
  let U :=
    Manifold.Orientation.rightFirst Manifold.Orientation.realOrientation
      Manifold.Orientation.realOrientation
  have here :
      ∀ p ∈ extendedInterval ×ˢ univ, Skein.FramedFamily.LocalDiffeoAt
        (R.prod R) ComplexPlane f p := by
    rintro ⟨t, r⟩ h
    exact LocalDiffeoAt.comp (A.belt.localDiffeoAt _) ((i _ h.1).prod localDiffeoAt_id)
  let a : ℝ := 3/2
  have pl : (a, (0 : ℝ)) ∈ extendedInterval ×ˢ univ := ⟨by constructor <;> norm_num [a], trivial⟩
  have ml : (-a, (0 : ℝ)) ∈ extendedInterval ×ˢ univ := ⟨by constructor <;> norm_num [a], trivial⟩
  let c : ℂ := ((A.mark d x).val-x.val : ℝ)
  let reflect (p : ℝ × ℝ) := (-p.1, p.2)

  have germ : (c + ·) ∘ f ∘ reflect =ᶠ[𝓝 (a, 0)] f := by
    have band : Ioo (1 : ℝ) 2 ×ˢ Icc (-1 : ℝ) 1 ∈ 𝓝 (a, 0) :=
      prod_mem_nhds (Ioo_mem_nhds (by norm_num [a]) (by norm_num [a]))
        (Icc_mem_nhds (by norm_num) (by norm_num))
    filter_upwards [band]
    rintro ⟨t, r⟩ ⟨m, k⟩
    obtain ⟨s, w, rfl⟩ : ∃ s ∈ Ioc (0 : ℝ) 1, t = 2-s := by
      change 1 < t ∧ t < 2 at m
      exact ⟨2-t, ⟨by linarith, by linarith⟩, by ring⟩
    dsimp [reflect, f]
    have hh := A.tip_height h w d
    rw [(j s w).1, (j s w).2, A.hit x hh (abs_le.mpr k), A.hit _ hh (abs_le.mpr k), agree]
    apply Complex.ext
    · simp only [reach, c, Complex.add_re, Complex.ofReal_re]
      ring
    · simp [c]

  have neg : Manifold.Orientation.PreservesOrientation U.neg U reflect := by
    have t :=
      IncreasingEmbedding.neg_negmap.negL.prod (Manifold.Orientation.PreservesOrientation.identity
          Manifold.Orientation.realOrientation)
    rwa [Manifold.Orientation.rightFirst_neg_left] at t
  have clash {v : Manifold.Cutting.Orientation.Field ComplexPlane}
      (p : Manifold.Orientation.PreservesOrientationAt U v f (a, 0))
      (q : Manifold.Orientation.PreservesOrientation v v (fun z : ℂ => c+z)) : False := by
    have m := p.extend (isPreconnected_Ioo.prod isPreconnected_univ) here pl ml
    exact pose_conflict p ((((neg.pointwise _).comp m).comp (q.pointwise _)).germ germ)
  rcases pose_or U Manifold.Orientation.complexOrientation (here _ pl) with p|p
  · exact clash p (Manifold.Orientation.positive_complex_add c)
  · exact clash p.negR (Manifold.Orientation.positive_complex_add c).neg

abbrev Cell := {x : A.T // A.sign x = false}

def incidentArc (d : Bool) (x : A.T) : A.Cell :=
  if h : A.sign x = false then ⟨x, h⟩
  else ⟨A.mark d x, by have := A.opposite d x; grind⟩

def endpoint (d : Bool) (c : A.Cell) (b : Bool) :=
  if b then A.mark d c.val else c.val

lemma endpoint_sign (d c b) : A.sign (A.endpoint d c b) = b := by
  have := A.opposite d c.val
  have := c.property
  unfold endpoint
  grind

lemma incidentArc_mark (d x) : A.incidentArc d (A.mark d x) = A.incidentArc d x := by
  have := A.opposite d x
  have := A.twice d x
  unfold incidentArc
  grind

lemma endpoint_incidentArc (d x) : A.endpoint d (A.incidentArc d x) (A.sign x) = x := by
  unfold endpoint incidentArc
  have := A.twice d x
  grind

lemma incidentArc_self (d) (c : A.Cell) : A.incidentArc d c.val = c := dite_eq_left c.property

lemma incidentArc_endpoint (d c b) : A.incidentArc d (A.endpoint d c b) = c := by
  cases b
  · exact A.incidentArc_self d c
  · exact (A.incidentArc_mark ..).trans (A.incidentArc_self d c)

private lemma halfComponent_endpoint (d c b) :
    halfComponent A.spine d (A.endpoint d c b) = halfComponent A.spine d c.val := by
  cases b
  · rfl
  · exact halfComponent_eq (base ..) (A.cut.ends.mpr (.inr rfl))

/-- Partition each side into the open (-2,2) arcs, straight to length one from either end in the
through collar of scale κ. -/
structure ArcParametrization (d : Bool) (κ : ℝ) where
  path : A.Cell → ℝ → Circle
  localDiffeomorph (c) (t) : t ∈ extendedInterval → Skein.FramedFamily.LocalDiffeoAt R smoothCircle (path c) t
  halfSpace (c) : MapsTo (path c) extendedInterval (A.mat d)
  reach (θ) : θ ∈ A.mat d → ∃ c, ∃ t ∈ extendedInterval, path c t = θ
  sep {c c' t t'} : t ∈ extendedInterval → t' ∈ extendedInterval → path c t = path c' t' → c = c' ∧ t = t'
  tip (x : A.T) {s} : s ∈ Ioc (0 : ℝ) 1 →
    path (A.incidentArc d x) (orientHeight (A.sign x) (2-s)) = A.tap x (-κ*orientHeight d s)

lemma arcParametrization (d) : ∀ᶠ κ : ℝ in 𝓝[>] 0, Nonempty (A.ArcParametrization d κ) := by
  filter_upwards [eventually_all.mpr (A.run d)] with κ h
  choose f b i t using h
  refine ⟨⟨fun c => f c.val, fun c => i c.val,
    fun _ _ m => ((b _).mapsTo m).2, ?_, ?_, ?_⟩⟩
  · intro θ m
    obtain ⟨x, n⟩ :=
      A.cut.arches (d := d) ⟨A.along θ, show 0 ≤ signedHeight d (A.head θ) from le_of_lt m⟩
    refine ⟨A.incidentArc d x, (b _).surjOn ?_⟩
    exact mem_preimage.mpr ⟨(A.halfComponent_endpoint d (A.incidentArc d x) (A.sign x)) ▸
      ((A.endpoint_incidentArc d x).symm ▸ n), m⟩

  · intro c e s v m n eq
    have hc : c = e := by
      by_contra ne
      have k : e.val ≠ A.mark d c.val := fun j =>
        A.opposite d _ ((j ▸ e.property).trans c.property.symm)
      have disj := A.cut.disjoint_arcs (fun h => ne (Subtype.ext h.symm)) k
      exact disjoint_left.mp disj ((b c.val).mapsTo m).1 (eq.symm ▸ ((b e.val).mapsTo n).1)
    subst e
    exact ⟨rfl, (b _).injOn m n eq⟩
  · intro x s m
    have tip (c : A.Cell) (b : Bool) : f c.val (orientHeight b (2-s)) =
        A.tap (A.endpoint d c b) (-orientHeight d (κ*s)) := by
      cases b
      · exact (t c.val s m).1
      · exact (t c.val s m).2
    rw [tip, A.endpoint_incidentArc, show -orientHeight d (κ*s) = -κ*orientHeight d s by unfold orientHeight; split <;> ring]

end NormalizedBelt
end PageCuts

end

end OAI.Geometry.ExoticSphere

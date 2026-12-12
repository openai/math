import OAI.Geometry.Manifold.Collars.EndArcs
import OAI.Geometry.Manifold.Collars.IncreasingDiffeomorphisms

/-!
Monotone profiles pinch the corner of a product along its two faces.
-/

/-! ## Arclength profiles -/

namespace OAI.Geometry.Manifold.Collars

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Gluing TangentOrientation Cutting
open Set Function Filter
open scoped _root_.Manifold ContDiff _root_.Topology

/-- Reverse source and target signs. -/
def IncreasingDiffeo.mirror (p : IncreasingDiffeo) : IncreasingDiffeo where
  fn x := -p (-x)
  smooth := (p.smooth.comp contDiff_id.neg).neg
  speed x := by
    change 0 < deriv (-(p.fn ∘ (-id))) x
    rw [((p.diff _).hasDerivAt.comp x (hasDerivAt_id x).neg).neg.deriv]
    simpa using p.speed (-x)
  onto y := ⟨-(p.symm (-y)), by simp [p.right]⟩

namespace Prism

structure BoundaryStretch where
  profile : IncreasingDiffeo
  left (x) : x ≤ -(1/2) → profile x = x - 1
  right (x) : 1/2 ≤ x → profile x = x + 1

namespace BoundaryStretch
variable (f : BoundaryStretch)

def wide : bandAtlas.Diffeo wideAtlas :=
  f.profile.restr ((f.left _ (by norm_num)).trans (by norm_num))
    ((f.right _ (by norm_num)).trans (by norm_num))

lemma wide_outer (e : End) (u : Half) (hu : 1/2 ≤ u.val) :
    f.wide (e.rad u) = e.along (Band.pos u) := by
  cases e
  · exact Subtype.ext ((f.right u.val hu).trans (add_comm _ _))
  exact Subtype.ext ((f.left (-u.val) (by linarith)).trans
    (by change _ = -(1+u.val); ring))

def mirror : BoundaryStretch where
  profile := f.profile.mirror
  left x hx := by change -f.profile (-x) = _; rw [f.right _ (by linarith)]; ring
  right x hx := by change -f.profile (-x) = _; rw [f.left _ (by linarith)]; ring

def mean (g : BoundaryStretch) : BoundaryStretch where
  profile := f.profile.blend g.profile (1/2) (by norm_num)
  left x hx := by
    change _ * f.profile x + _ * g.profile x = _
    rw [f.left x hx, g.left x hx]
    ring
  right x hx := by
    change _ * f.profile x + _ * g.profile x = _
    rw [f.right x hx, g.right x hx]
    ring

end BoundaryStretch

/-- Size parameter for extra control (east and west). -/
structure Width where
  r : ℝ
  pos : 0 < r
  small : r ≤ 1/2

namespace Width

def basic : Width := ⟨1/16, by norm_num, by norm_num⟩

variable (w : Width)

private lemma exists_B :
    ∃ f : BoundaryStretch,
      (∀ x, x ≤ -w.r*3/4 → f.profile x = x - 1) ∧
      (∀ x, -w.r/4 ≤ x → f.profile x = x + 1) := by
  obtain ⟨p, pl, pr⟩ := (IncreasingDiffeo.translate (-1)).splice' (IncreasingDiffeo.translate 1)
    (show -w.r*3/4 < -w.r/4 by linarith [w.pos])
    (by change _ + (-1) < _ + 1; linarith [w.pos])
  have pl' : ∀ x, x ≤ -w.r*3/4 → p x = x - 1 :=
    fun x hx => (pl x hx).trans (sub_eq_add_neg _ _).symm
  exact ⟨⟨p, fun x hx => pl' x (by linarith [w.small]),
      fun x hx => pr x (by linarith [w.pos])⟩, pl', pr⟩

def B : BoundaryStretch := w.exists_B.choose

lemma B_left (x) : x ≤ -w.r*3/4 → w.B.profile x = x - 1 :=
  w.exists_B.choose_spec.1 x

lemma B_right (x) : -w.r/4 ≤ x → w.B.profile x = x + 1 :=
  w.exists_B.choose_spec.2 x

def C : BoundaryStretch := w.B.mirror

lemma CB (x) : w.C.profile x = -w.B.profile (-x) := rfl

lemma C_left (x) (hx : x ≤ w.r/4) : w.C.profile x = x - 1 := by
  rw [w.CB, w.B_right _ (by linarith)]
  ring

lemma C_right (x) (hx : w.r*3/4 ≤ x) : w.C.profile x = x + 1 := by
  rw [w.CB, w.B_left _ (by linarith)]
  ring

/-- Common cuff depth as function of length from equator toward inner face. -/
def rho : IncreasingDiffeo := (IncreasingDiffeo.translate (-1)).trans w.C.profile.symm

lemma C_rho (x) : w.C.profile (w.rho x) = x - 1 :=
  w.C.profile.right (x+ -1) |>.trans (sub_eq_add_neg _ _).symm

lemma B_rho (x) : w.B.profile (-w.rho x) = 1 - x := by
  have h := w.C_rho x
  rw [w.CB] at h
  linarith

lemma rho_near (x) (hx : x ≤ w.r/4) : w.rho x = x :=
  w.C.profile.inj ((w.C_rho x).trans (w.C_left x hx).symm)

lemma rho_far (x) (hx : 2+w.r*3/4 ≤ x) : w.rho x = x - 2 := by
  apply w.C.profile.inj
  rw [w.C_rho, w.C_right _ (by linarith)]
  ring

/-- East cut at center. -/
def east : BoundaryStretch := w.B.mean w.C

lemma east_p (x) : w.east.profile x = (w.B.profile x + w.C.profile x)/2 := by
  change (1 - 1/2)*w.B.profile x + (1/2)*w.C.profile x = _
  ring

lemma east_neg (x) : w.east.profile (-x) = - w.east.profile x := by
  rw [w.east_p, w.east_p, w.CB, w.CB, neg_neg]
  ring

lemma east_zero : w.east.profile 0 = 0 := by
  have h := w.east_neg 0
  rw [neg_zero] at h
  linarith

lemma east_near (x) (hx : |x| ≤ w.r/4) : w.east.profile x = x := by
  obtain ⟨l, r⟩ := abs_le.mp hx
  rw [w.east_p, w.B_right _ (by linarith), w.C_left _ r]
  ring

lemma east_left (x) (hx : x ≤ -w.r*3/4) : w.east.profile x = x - 1 := by
  rw [w.east_p, w.B_left _ hx, w.C_left _ (by linarith [w.pos])]
  ring

lemma east_right (x) (hx : w.r*3/4 ≤ x) : w.east.profile x = x + 1 := by
  rw [w.east_p, w.B_right _ (by linarith [w.pos]), w.C_right _ hx]
  ring

lemma east_outer (e : End) (u : Half) (hu : w.r*3/4 ≤ u.val) :
    w.east.wide (e.rad u) = e.along (Band.pos u) := by
  cases e
  · exact Subtype.ext ((w.east_right u.val hu).trans (add_comm _ _))
  exact Subtype.ext ((w.east_left (-u.val) (by linarith)).trans
    (by change _ = -(1+u.val); ring))

end Width
end Prism

end

end OAI.Geometry.Manifold.Collars

/-! ## The pinching formula on an arclength interval -/

namespace OAI.Geometry.Manifold.Collars.Prism

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Gluing TangentOrientation Cutting
open Set Function Filter
open scoped _root_.Manifold ContDiff _root_.Topology

namespace Pinch

open Real (smoothTransition)

def bend (e z : ℝ) : ℝ :=
  if 0 < e then z * smoothTransition (z/e) else max z 0

lemma bend_left (e : ℝ) {z} (hz : z ≤ 0) : bend e z = 0 := by
  unfold bend
  split
  · rw [Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg hz (by positivity)), mul_zero]
  exact max_eq_right hz

lemma bend_right (e : ℝ) {z} (hz : max e 0 ≤ z) : bend e z = z := by
  obtain ⟨h, hn⟩ := max_le_iff.mp hz
  unfold bend
  split
  · rw [Real.smoothTransition.one_of_one_le (by rwa [le_div_iff₀ (by assumption), one_mul]),
      mul_one]
  exact max_eq_left hn

lemma bend_mono (e : ℝ) : Monotone (bend e) := by
  intro x y h
  by_cases he : 0 < e
  · rcases le_total y 0 with hy|hy
    · rw [bend_left e (le_trans h hy), bend_left e hy]
    dsimp [bend]
    rw [ite_eq_left he, ite_eq_left he]
    exact mul_le_mul h (Real.smoothTransition.monotone
      (div_le_div_of_nonneg_right h he.le)) (Real.smoothTransition.nonneg _) hy
  rw [bend, bend, ite_eq_right he, ite_eq_right he]
  exact max_le_max_right 0 h

lemma bend_bound (e z : ℝ) :
    bend e z ∈ Icc (max z 0 - max e 0) (max z 0) := by
  by_cases he : 0 < e
  · rw [max_eq_left he.le]
    rcases le_total z 0 with hz|hz
    · rw [max_eq_right hz, bend_left _ hz]
      exact ⟨by linarith, le_rfl⟩
    rw [max_eq_left hz]
    rcases le_total e z with h|h
    · rw [bend_right e (max_le h hz)]
      exact ⟨by linarith, le_rfl⟩
    rw [bend, ite_eq_left he]
    exact ⟨le_trans (sub_nonpos.mpr h) (mul_nonneg hz (Real.smoothTransition.nonneg _)),
      mul_le_of_le_one_right hz (Real.smoothTransition.le_one _)⟩
  rw [bend, ite_eq_right he, max_eq_right (not_lt.mp he), sub_zero]
  exact ⟨le_rfl, le_rfl⟩

lemma bend_smooth (x : ℝ × ℝ) (hx : 0 < x.1) :
    ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => bend p.1 p.2) x := by
  have s := Real.smoothTransition.contDiff (n := ⊤)
  have h : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => p.2 * smoothTransition (p.2/p.1)) x :=
    contDiffAt_snd.mul (s.contDiffAt.comp x (contDiffAt_snd.div contDiffAt_fst hx.ne'))
  exact h.congr_of_eventuallyEq ((continuousAt_fst.eventually (eventually_gt_nhds hx)).mono
    fun p hp => ite_eq_left hp)

lemma bend_continuous : Continuous (fun p : ℝ × ℝ => bend p.1 p.2) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases h : 0 < x.1
  · exact (bend_smooth x h).continuousAt
  unfold ContinuousAt
  dsimp
  rw [show bend x.1 x.2 = max x.2 0 from ite_eq_right h]
  have lo : Continuous (fun p : ℝ × ℝ => max p.2 0 - max p.1 0) := by fun_prop
  have hi : Continuous (fun p : ℝ × ℝ => max p.2 0) := by fun_prop
  have l := lo.continuousAt (x := x)
  unfold ContinuousAt at l
  dsimp at l
  rw [max_eq_right (not_lt.mp h), sub_zero] at l
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le l hi.continuousAt
    (fun p => (bend_bound p.1 p.2).1) (fun p => (bend_bound p.1 p.2).2)

def bias (d a : ℝ) : ℝ :=
  bend (d/16) ((1-d/16)*a-1) - bend (d/16) (-((1-d/16)*a)-1)

lemma bias_mono {d : ℝ} (hd : d ≤ 1) : Monotone (bias d) := by
  intro a b h
  have k := mul_le_mul_of_nonneg_left h (show 0 ≤ 1-d/16 by linarith)
  exact sub_le_sub (bend_mono _ (by linarith)) (bend_mono _ (by linarith))

lemma bias_smooth (x : ℝ × ℝ) (hx : 0 < x.1) :
    ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => bias p.1 p.2) x := by
  let e (p : ℝ × ℝ) := p.1/16
  let z (p : ℝ × ℝ) := (1-e p)*p.2
  have ex : 0 < e x := by unfold e; positivity
  exact ((bend_smooth (e x, z x-1) ex).comp _ (f := fun p => (e p, z p-1))
    (by unfold z e; fun_prop)).sub
    ((bend_smooth (e x, -z x-1) ex).comp _ (f := fun p => (e p, -z p-1))
      (by unfold z e; fun_prop))

lemma bias_continuous : Continuous (fun p : ℝ × ℝ => bias p.1 p.2) :=
  (bend_continuous.comp (f := fun p : ℝ × ℝ => (p.1/16, (1-p.1/16)*p.2-1)) (by fun_prop)).sub
    (bend_continuous.comp (f := fun p : ℝ × ℝ => (p.1/16, -((1-p.1/16)*p.2)-1)) (by fun_prop))

def squeezeArc (d a : ℝ) : ℝ := d/16 * a + bias d a

lemma squeezeArc_mono {d : ℝ} (hd : d ∈ Icc (0 : ℝ) 1) : Monotone (squeezeArc d) :=
  fun _ _ h => add_le_add (mul_le_mul_of_nonneg_left h (by linarith [hd.1])) (bias_mono hd.2 h)

lemma squeezeArc_smooth (x : ℝ × ℝ) (hx : 0 < x.1) :
    ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => squeezeArc p.1 p.2) x :=
  ((contDiffAt_fst.div_const _).mul contDiffAt_snd).add (bias_smooth x hx)

lemma squeezeArc_continuous : Continuous (fun p : ℝ × ℝ => squeezeArc p.1 p.2) :=
  ((continuous_fst.div_const _).mul continuous_snd).add bias_continuous

lemma squeezeArc_speed {d : ℝ} (hd : d ∈ Ioc (0 : ℝ) 1) (a) :
    0 < deriv (squeezeArc d) a := by
  have sm : ContDiffAt ℝ ∞ (bias d) a :=
    (bias_smooth (d, a) hd.1).comp a (contDiffAt_const.prodMk contDiffAt_id)
  have h : HasDerivAt (squeezeArc d) (d/16*1 + deriv (bias d) a) a :=
    ((hasDerivAt_id a).const_mul _).add (sm.differentiableAt (by decide)).hasDerivAt
  rw [h.deriv]
  exact add_pos_of_pos_of_nonneg (by linarith [hd.1]) (bias_mono hd.2).deriv_nonneg

lemma squeezeArc_neg (d a) : squeezeArc d (-a) = - squeezeArc d a := by
  rw [squeezeArc, squeezeArc, bias, bias, mul_neg (1-_), neg_neg]
  ring

lemma squeezeArc_side {a : ℝ} (ha : a ∈ Icc (-1 : ℝ) 1) : squeezeArc 0 a = 0 := by
  rw [squeezeArc, bias, bend_left _ (by linarith [ha.2]),
      bend_left _ (by linarith [ha.1])]
  ring

lemma squeezeArc_right {d a : ℝ} (hd : d ∈ Icc (0 : ℝ) 1) (ha : 1 + d/4 ≤ a) :
    squeezeArc d a = a - 1 := by
  have k : d/16 ≤ (1-d/16)*a - 1 := by
    linarith [mul_le_mul_of_nonneg_left ha (show 0 ≤ 1-d/16 by linarith [hd.2]),
      mul_le_mul_of_nonneg_left hd.2 hd.1, hd.1]
  rw [squeezeArc, bias, bend_right _ (max_le k (by linarith [hd.1])),
    bend_left _ (by linarith [hd.1])]
  ring

lemma squeezeArc_left {d a : ℝ} (hd : d ∈ Icc (0 : ℝ) 1) (ha : a ≤ -(1 + d/4)) :
    squeezeArc d a = a + 1 := by
  linarith [squeezeArc_right hd (a := -a) (by linarith), squeezeArc_neg d a]

def squeeze (d : OpenUnit) : IncreasingDiffeo where
  fn := squeezeArc d.val
  smooth := contDiff_iff_contDiffAt.mpr fun a =>
    (squeezeArc_smooth (d.val, a) d.2.1).comp a (contDiffAt_const.prodMk contDiffAt_id)
  speed := squeezeArc_speed ⟨d.2.1, d.2.2.le⟩
  onto := by
    have c : Continuous (squeezeArc d.val) :=
      squeezeArc_continuous.comp (continuous_const.prodMk continuous_id)
    have hd : d.val ∈ Icc (0 : ℝ) 1 := ⟨d.2.1.le, d.2.2.le⟩
    apply c.surjective
    · refine tendsto_atTop.mpr fun y => ?_
      filter_upwards [eventually_ge_atTop (1+d.val/4),
        eventually_ge_atTop (y+1)] with a ha h
      rw [squeezeArc_right hd ha]
      linarith
    · refine tendsto_atBot.mpr fun y => ?_
      filter_upwards [eventually_le_atBot (-(1+d.val/4)),
        eventually_le_atBot (y-1)] with a ha h
      rw [squeezeArc_left hd ha]
      linarith

def mix (d : ℝ) := smoothTransition (4*d-1)

lemma mix_bounds (d) : mix d ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

lemma mix_smooth : ContDiff ℝ ∞ mix :=
  Real.smoothTransition.contDiff.comp (by fun_prop)

variable (f : BoundaryStretch)

def act (d a : ℝ) : ℝ :=
  (1-mix d)*f.profile (squeezeArc d a) + mix d*a

def slice (d : OpenUnit) : IncreasingDiffeo :=
  ((squeeze d).trans f.profile).blend IncreasingDiffeo.refl (mix d) (mix_bounds _)

lemma act_smooth (x : ℝ × ℝ) (hx : 0 < x.1) :
    ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => act f p.1 p.2) x := by
  have m := mix_smooth.contDiffAt.comp x contDiffAt_fst
  exact ((contDiffAt_const.sub m).mul
    (f.profile.smooth.contDiffAt.comp x (squeezeArc_smooth x hx))).add (m.mul contDiffAt_snd)

lemma act_continuous : Continuous (fun p : ℝ × ℝ => act f p.1 p.2) :=
  ((continuous_const.sub (mix_smooth.continuous.comp continuous_fst)).mul
    (f.profile.continuous.comp squeezeArc_continuous)).add
      ((mix_smooth.continuous.comp continuous_fst).mul continuous_snd)

lemma act_mono {d : ℝ} (hd : d ∈ Icc (0 : ℝ) 1) : Monotone (act f d) :=
  fun _ _ h => add_le_add
    (mul_le_mul_of_nonneg_left (f.profile.mono (squeezeArc_mono hd h))
        (sub_nonneg.mpr (mix_bounds d).2))
    (mul_le_mul_of_nonneg_left h (mix_bounds d).1)

lemma act_fixed {d a : ℝ} (hd : d ∈ Icc (0:ℝ) 1) (ha : 3/2 ≤ |a|) :
    act f d a = a := by
  unfold act
  rcases le_abs.mp ha with h|h
  · rw [squeezeArc_right hd (by linarith [hd.2]), f.right _ (by linarith)]
    ring
  · rw [squeezeArc_left hd (by linarith [hd.2]), f.left _ (by linarith)]
    ring

lemma act_deep {d : ℝ} (hd : 1/2 ≤ d) (a) : act f d a = a := by
  rw [act, mix, Real.smoothTransition.one_of_one_le (by linarith)]
  ring

lemma act_first {d : ℝ} (hd : d ≤ 1/4) (a) :
    act f d a = f.profile (squeezeArc d a) := by
  rw [act, mix, Real.smoothTransition.zero_of_nonpos (by linarith)]
  ring

lemma act_wide {d : ℝ} (hd : d ∈ Icc (0 : ℝ) 1) (a : Wide) :
    act f d a ∈ Wide := by
  by_cases h : 3/2 ≤ |a.val|
  · rw [act_fixed f hd h]; exact a.prop
  obtain ⟨l, r⟩ := abs_lt.mp (not_le.mp h)
  have hl := act_mono f hd l.le
  have hr := act_mono f hd r.le
  rw [act_fixed f hd (by norm_num)] at hl
  rw [act_fixed f hd (a := 3/2) (by norm_num)] at hr
  exact ⟨by linarith, by linarith⟩

end Pinch

namespace BoundaryStretch
variable (f : BoundaryStretch)

def pinch (d : Half) (a : Wide) : Wide :=
  ⟨Pinch.act f d a, Pinch.act_wide f ⟨d.2.1, d.2.2.le⟩ a⟩

lemma pinch_continuous : Continuous (fun p : Half × Wide => f.pinch p.1 p.2) :=
  ((Pinch.act_continuous f).comp (continuous_subtype_val.prodMap continuous_subtype_val)).subtype_mk
    _

lemma pinch_fixed (d : Half) (a : Wide) (ha : 3/2 ≤ |a.val|) : f.pinch d a = a :=
  Subtype.ext (Pinch.act_fixed f ⟨d.2.1, d.2.2.le⟩ ha)

lemma pinch_deep (d : Half) (hd : 1/2 ≤ d.val) (a : Wide) : f.pinch d a = a :=
  Subtype.ext (Pinch.act_deep f hd _)

lemma pinch_side (h : ClosedBand) : f.pinch 0 (center h) = f.wide 0 := by
  apply Subtype.ext
  change Pinch.act f 0 (-h.val) = f.profile 0
  rw [Pinch.act_first f (by norm_num),
    Pinch.squeezeArc_side ⟨by linarith [h.2.2],by linarith [h.2.1]⟩]

lemma pinch_outer (e : End) (u d : Half) (hd : d.val ≤ 1/4)
    (hu : d.val/4 ≤ u.val) :
    f.pinch d (e.along (Band.pos u)) = f.wide (e.rad u) := by
  have kd : d.val ∈ Icc (0 : ℝ) 1 := ⟨d.2.1, d.2.2.le⟩
  apply Subtype.ext
  cases e
  · change Pinch.act f d (1+u.val) = f.profile u.val
    rw [Pinch.act_first f hd, Pinch.squeezeArc_right kd (by linarith)]
    congr 1; ring
  change Pinch.act f d (-(1+u.val)) = f.profile (-u.val)
  rw [Pinch.act_first f hd, Pinch.squeezeArc_left kd (by linarith)]
  congr 1; ring

def pinchSlice (d : OpenUnit) : wideAtlas.Diffeo wideAtlas :=
  (Pinch.slice f d).restr (Pinch.act_fixed f ⟨d.2.1.le, d.2.2.le⟩ (by norm_num))
    (Pinch.act_fixed f ⟨d.2.1.le, d.2.2.le⟩ (by norm_num))

end BoundaryStretch

end

end OAI.Geometry.Manifold.Collars.Prism

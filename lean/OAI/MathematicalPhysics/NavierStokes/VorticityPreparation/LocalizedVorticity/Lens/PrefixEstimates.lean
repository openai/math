module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Lens.Haul
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Lens.LinearAlgebraOfOpticalDepths
public import OAI.Analysis.VectorCalculus.Adjugate
public import OAI.Analysis.AsymptoticField.Growth
public import OAI.Analysis.IncompressibleFlow.VolumePreserving.CompositionDistortion
public import OAI.Analysis.Calculus.JetBounds.Taylor
public import OAI.Analysis.Calculus.JetBounds.Inverse
public import OAI.Analysis.Calculus.JetBounds.Basic
public import OAI.Analysis.Calculus.JetBounds.VectorCalculus
public import OAI.Analysis.Calculus.JetBounds.Derivative

/-! # Prefix estimates for winding excursions

The winding prefix, including the motion in progress, satisfies:

* global warp and cone estimates (physical coordinates);
* on the working ball, good geometry even in the *stretched*
  coordinates, which needn't come from an actual larger domain.

We show these in a common set of estimates (`Strong`), and then
deduce the basic lens inequalities. The applicability of the cone
estimate deserves mention: when testing a matrix row in the normalized
inverse frame transverse to the longitudinal direction, pulled back
through the forward differential it becomes a small covector, **even
when the forward differential is large**.
-/

open OAI.Analysis.Calculus.JetBounds OAI.Analysis.IncompressibleFlow.VolumePreserving
open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
open Set Metric
open scoped FastVector ContDiff

namespace VorticityPreparation.LocalizedVorticity.Lens

namespace Depth

variable {q : Depth}

lemma Ordered.det_stretch (h : q.Ordered) (hO : Proper q.axes) : q.stretch.det = 1 :=
  h.det_stretch_axes.trans hO

lemma Ordered.det_njac (h : q.Ordered) (hO : Proper q.axes) (F : Motion) (t x) :
    (q.njac F t x).det = 1 := by
  rw [njac_eq, mat_det_mul, Motion.det_D, h.det_stretch hO, one_mul]

lemma Ordered.ninv_eq_adjug (h : q.Ordered) (hO : Proper q.axes) (F : Motion) (t x) :
    q.ninv F t x = adjug (q.njac F t x) :=
  left_inv_eq_right_inv (h.ninv_mul_njac ..)
    (by rw [mul_adjug, h.det_njac hO, one_smul])

end Depth

namespace Depth

variable (q : Depth)

/-- The forward/backward rates `l n` factor the target condition
number `m/d` differently at different labels. On the active set,
with the positivity hypotheses in our applications,
they are `m, 1/d`. -/
structure Rates (A : Set R3) (l n : R3 → ℝ) : Prop where
  forward (x : R3) : l x ≤ q.m
  back (x : R3) : n x ≤ q.m
  pair (x : R3) : l x * n x = q.m / q.d
  active : ∀ x ∈ A, n x = q.d⁻¹

/-- Warp and cone bounds relative to a set of active labels. -/
structure Angle (P : ℝ) (A : Set R3) (F : Motion) (t : ℝ) (l n : R3 → ℝ) : Prop
    extends q.Ordered, q.Rates A l n where
  proper : Proper q.axes
  large : 100 ≤ P
  warp (x : R3) : F.Warp t x P (l x) (n x)
  cone : ∀ x, ∀ y ∈ A, F.Cone t x y P (l x)

/-- Adds estimates in the stretched coordinates of the active rectangle. -/
structure Strong (P : ℝ) (A : Set R3) (F : Motion) (t : ℝ) (l n : R3 → ℝ) : Prop
    extends q.Angle P A F t l n where
  jet : ∀ x ∈ A, ∀ k, JetBoundAt k 2 P⁻¹ (fun v => F t (x + q.stretch v)) 0 P

variable {q} {P K : ℝ} {A : Set R3} {F : Motion} {t : ℝ} {l n : R3 → ℝ}

namespace Strong

variable (h : q.Strong P A F t l n) {x : R3}
include h

lemma njac (hx : x ∈ A) (k) :
    JetBoundAt k 2 ((P ^ 2)⁻¹) (fun v => q.njac F t (x + q.stretch v)) 0 (P ^ 3) := by
  have g := (h.jet x hx (k + 1)).fderiv_quarter (by pay [h.large])
  refine (((g.shrink ?_).weaken ?_).congr (Filter.Eventually.of_forall fun v =>
    ((F.diff t _).hasFDerivAt.comp v (q.stretch.hasFDerivAt.const_add x)).fderiv.symm))
  all_goals pay [h.large]

lemma ninv (hx : x ∈ A) (k) :
    JetBoundAt k 2 ((P ^ 2)⁻¹) (fun v => q.ninv F t (x + q.stretch v)) 0 (P ^ 7) :=
  ((h.njac hx k).adjug3.weaken (by pay [h.large])).congr
    (Filter.Eventually.of_forall fun _ => h.ninv_eq_adjug h.proper ..)

private lemma unstretch {k} {f : R3 → Mat 3 3} (hle : P ^ 2 ≤ K)
    (hf : JetBoundAt k 2 ((P ^ 2)⁻¹) (fun v => f (x + q.stretch v)) 0 K) :
    JetBoundAt k 2 ((K * q.m)⁻¹) f x K := by
  let g v := f (x + q.stretch v)
  have z (y : R3) : x + q.stretch (-q.normalize x + q.normalize y) = y := by
    rw [map_add, map_neg, h.stretch_normalize_apply, h.stretch_normalize_apply, add_neg_cancel_left]
  have a : JetBoundAt k 2 ((P ^ 2)⁻¹) g (-q.normalize x + q.normalize x) K :=
    (neg_add_cancel (q.normalize x)).symm ▸ hf
  refine (a.pull q.normalize (by pay [h.large, hle, h.norm_normalize, h.pos_m])).congr
    (Filter.Eventually.of_forall fun y => (congrArg _ (z y)).symm)

lemma mark (hle : P ^ 7 ≤ K) (hx : x ∈ A) (k) :
    JetBoundAt k 2 ((K * q.m)⁻¹) (q.ninv F t) x K :=
  h.unstretch (by pay [h.large, hle]) ((h.ninv hx k).weaken hle)

lemma norm_ninv (hx : x ∈ A) : ‖q.ninv F t x‖ ≤ P ^ 7 := by
  simpa only [map_zero, add_zero] using (h.ninv hx 0).norm_le

omit h in
private lemma dx {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : R3 → E}
    (dg : ContDiff ℝ ∞ g) {r S : ℝ} (hr : 0 < r)
    (hg : JetBoundAt 1 2 r (fun v => g (x + q.stretch v)) 0 S) :
    ‖(fderiv ℝ g x).comp q.stretch‖ ≤ S / r := by
  have a : ‖fderiv ℝ (g ∘ (fun v => x + q.stretch v)) 0‖ ≤ _ := hg.fderiv_le hr le_rfl
  rwa [((dg.differentiable (by simp) _).hasFDerivAt.comp 0
    (q.stretch.hasFDerivAt.const_add x)).fderiv, map_zero, add_zero] at a

lemma basic {U : Set R3} (sub : U ⊆ A) (hle : P ^ 9 ≤ K) : q.Basic K U F t where
  fwd x := by
    pay [h.large, hle, (h.warp x).norm_D, (h.warp x).pos_l, h.forward x]
  bwd x := by
    pay [h.large, hle, (h.warp x).norm_B, (h.warp x).pos_n, h.back x]
  cond x := by
    have w := h.warp x
    pay [h.large, hle, w.norm_D, w.norm_B, w.pos_l, w.pos_n, h.pair x, h.pos]
  dbwd x := by
    have w := h.warp x
    pay [h.large, hle, w.fderiv_B, w.pos_l, w.pos_n, h.pair x, h.pos]
  dni _ hx := (dx (q.smooth_ninv ..) (by pay [h.large])
    (h.ninv (sub hx) 1)).trans (by pay [h.large, hle])
  cone x y hy i := by
    let proj : R3 →L[ℝ] ℝ := EuclideanSpace.proj i
    let v := proj.comp (q.ninv F t y)
    have hv : ‖v‖ ≤ P ^ 7 := v.opNorm_le_bound (by pay [h.large]) fun z =>
      (PiLp.norm_apply_le _ _).trans
        ((q.ninv F t y).le_of_opNorm_le (h.norm_ninv (sub hy)) z)
    have hsmall : ‖v.comp (F.D t y)‖ ≤ q.scale i := by
      apply ContinuousLinearMap.opNorm_le_bound _ (h.pos_scale i).le
      intro z
      change |q.normalize (F.B t y (F.D t y z)) i| ≤ _
      rw [F.B_D_apply]
      exact h.coord_scale i z
    have w := h.warp x
    pay [h.large, hle, w.norm_B, h.cone x y (sub hy) v, w.pos_l, w.pos_n,
      h.pair x, h.pos, hv, hsmall, le_max_left (1 : ℝ) (q.scale i), le_max_right (1 : ℝ) (q.scale i)]
  jac_jet _ hx k := h.unstretch (by pay [h.large, hle])
    ((h.njac (sub hx) k).weaken (by pay [h.large, hle]))
  inv_jet _ hx := h.mark (by pay [h.large, hle]) (sub hx)

end Strong

/-! Estimates are stable through an arbitrary bounded motion on the output side. -/

lemma Angle.post (h : q.Angle P A F t l n) {post G : Motion} {Q u v : ℝ} (large : 100 ≤ Q)
    (b : post.Bound Q) (he : G v = post u ∘ F t) (hle : P * Q ^ 14 ≤ K) :
    q.Angle K A G v l n := by
  let R := post.freeze u
  have a : R.Tame t (32 * Q ^ 3) := (b.tame u).congr rfl
  have eq : (F.trans R) t = G v := he.symm
  refine ⟨h.toOrdered, h.toRates, h.proper, by pay [h.large, large, hle], ?_, ?_⟩
  · intro x
    have g := ((h.warp x).trans (a _)).congr eq
    rw [mul_one, mul_one] at g
    exact g.mono (by pay [h.large, large, hle])
  · intro x y hy
    exact (((h.cone x y hy).post (h.warp x) a).congr eq).mono
      (h.warp x).pos_l.le (by pay [h.large, large, hle])

lemma jet_post {post : Motion} {Q : ℝ} (large : 100 ≤ Q) (b : post.Bound Q) (u : ℝ)
    {f : R3 → R3} {k} (hf : JetBoundAt k 2 P⁻¹ f 0 P) (p : 100 ≤ P) (hle : P ^ 2 * Q ^ 16 ≤ K) :
    JetBoundAt k 2 K⁻¹ (post u ∘ f) 0 K := by
  have small : jetSeminorm k 2 K⁻¹ f 0 ≤ Q⁻¹ := by
    refine (jetSeminorm_shrink' (r := P⁻¹) ?_ ?_).trans ?_
    all_goals pay [p, large, hle, hf.hle]
  have g := ((b.spatial u k (f 0)).comp' hf.smooth small).add
    (hf.shrink (by pay [p, large, hle]))
  simp only [sub_add_cancel] at g
  exact g.weaken (by pay [p, large, hle])

end Depth

section DepthChoice

open VortexWinding

/-- The working depth after `j` completed turns. -/
def wDepth (w : Single) (j : ℕ) (O : Axes) : Depth where
  d := ((w.d : ℝ) ^ j)⁻¹
  e := ((w.e : ℝ) ^ j)⁻¹
  m := w.m ^ j
  axes := O

lemma ordered_wDepth {w : Single} (h : w.Base) (j : ℕ) (O : Axes) :
    (wDepth w j O).Ordered where
  pos := inv_pos.mpr (pow_pos (one_pos.trans_le h.d_one) _)
  le_e := inv_anti₀ (pow_pos (one_pos.trans_le h.e_one) j)
    (pow_le_pow_left₀ (by positivity) h.e_le_d j)
  le_one := inv_le_one_of_one_le₀ (one_le_pow₀ h.e_one)
  one_le := one_le_pow₀ h.m_one
  det := by
    change ((w.d : ℝ) ^ j)⁻¹ * ((w.e : ℝ) ^ j)⁻¹ * _ = 1
    rw [← mul_inv, ← mul_pow]
    exact inv_mul_cancel₀ (pow_pos h.m_pos _).ne'

def wDiag (w : Single) (j : ℕ) : Mat 3 3 :=
  matDiag ![(w.d : ℝ) ^ j, (w.e : ℝ) ^ j, (w.Z j)⁻¹]

lemma stretch_wDepth (w : Single) (j : ℕ) (O : Axes) :
    (wDepth w j O).stretch = (O : Mat 3 3) * wDiag w j := by
  have e : (fun i => ((wDepth w j O).scale i)⁻¹) =
      ![(w.d : ℝ) ^ j, (w.e : ℝ) ^ j, (w.Z j)⁻¹] := by
    funext i; fin_cases i <;> simp [wDepth, Depth.scale, Single.Z]
  rw [Depth.stretch, e]
  rfl

lemma wDiag_apply (w : Single) (j : ℕ) (v : R3) :
    wDiag w j v = w.axes j v := by
  ext i; fin_cases i <;> simp [wDiag]

end DepthChoice

namespace Spool

open VortexWinding Motion

section raw
variable {W : Type} [Drum W] (d : Spool W)

def place (E : Motion) (x : R3) := d.δ⁻¹ • E 1 x

variable {d}
namespace Bare

variable (h : d.Bare)
include h

lemma place_eq (E : Motion) (x) : E 1 x = d.δ • d.place E x := (smul_inv_smul₀ h.dil.ne' _).symm

/-- Warp and cone control through any snapshot. Here `l n` are
flux rates pulled back by `d.place E`. For donation use empty `A`. -/
lemma angle {q : Depth} {A : Set R3} {l n : R3 → ℝ}
    {E F : Motion} {j : ℕ} {t : ℝ} (ord : q.Ordered) (prop : Proper q.axes)
    (e : E.Bound d.Q) (rate : q.Rates A l n)
    (raw : ∀ x, (d.wheel j).Warp 0 (d.place E x) d.P (l x) (n x))
    (ray : ∀ x, ∀ y ∈ A, (d.wheel j).Cone 0 (d.place E x) (d.place E y) d.P (l x))
    (snap : d.Snapshot E j (F t)) :
    q.Angle (d.Q ^ 100) A F t l n := by
  obtain ⟨G, u, g, eq⟩ := snap
  suffices p : q.Angle (d.Q ^ 24) A ((E.freeze 1).trans (d.roll j)) 0 l n from
    p.post (u := u) (by pay [h.large]) g eq (by pay [h.large])
  have tame : (E.freeze 1).Tame 0 (d.Q ^ 4) :=
    ((e.tame 1).mono (by pay [h.large])).congr rfl
  have hd : |d.δ⁻¹| ≤ d.Q := by rw [abs_inv, abs_of_pos h.dil]; exact h.lo
  have warp (x) : (d.roll j).Warp 0 ((E.freeze 1) 0 x) (d.P * d.Q) (l x) (n x) := by
    rw [freeze_apply, h.place_eq E x]
    exact (raw x).dilate h.q1 h.dil.ne' hd
  refine ⟨ord, rate, prop, by pay [h.large], ?_, ?_⟩
  · intro x
    have f := (tame x).trans (warp x)
    rw [one_mul, one_mul] at f
    exact f.mono (by pay [h.large, h.overhead, h.one_le])
  · intro x y hy
    have cone : (d.roll j).Cone 0 ((E.freeze 1) 0 x) ((E.freeze 1) 0 y)
        (d.P * d.Q) (l x) := by
      rw [freeze_apply, h.place_eq E x, h.place_eq E y]
      exact (ray x y hy).dilate (raw x).pos_mul.le h.dil.ne' hd
    have low : n y ≤ l x := by
      rw [rate.active y hy]
      pay [ord.pos, ord.pos_m, (raw x).pos_l, (raw x).pos_n, rate.back x, rate.pair x]
    exact (cone.pre tame (warp y) low).mono (warp x).pos_l.le
      (by pay [h.large, h.overhead, h.one_le])

end Bare
end raw

variable (d : Spool Single)

def aperture := ball (0 : R3) (d.δ / 4)
def depth := wDepth d.w

def fwd (E : Motion) (j : ℕ) (x : R3) := d.w.flux j (d.place E x)
def back (E : Motion) (j : ℕ) (x : R3) := d.w.backFlux j (d.place E x)

lemma inv_d (j O) : (d.depth j O).d⁻¹ = (d.w.d : ℝ) ^ j := inv_inv _
lemma inv_e (j O) : (d.depth j O).e⁻¹ = (d.w.e : ℝ) ^ j := inv_inv _
lemma depth_m (j O) : (d.depth j O).m = d.w.m ^ j := rfl

lemma port_stretch (O σ j x v) :
    port d.δ O σ (x + (d.depth j O).stretch v) =
      port d.δ O σ x + d.w.axes j (d.δ⁻¹ • v) := by
  rw [port, map_add, smul_add, add_right_comm, port, depth, stretch_wDepth,
    mul_apply_eq_comp, ← wDiag_apply]
  congr 1
  rw [map_smul]
  exact congrArg (d.δ⁻¹ • ·) (O.symm_apply_apply _)

namespace Ready

variable {d} (h : d.Ready)
include h

lemma ordered (j O) : (d.depth j O).Ordered := ordered_wDepth h.toBase _ _

lemma port_in {x : R3} (hx : x ∈ d.aperture) (O σ) :
    port d.δ O σ x ∈ ctube 1 1 :=
  port_mem h.dil _ _ ((mem_ball_zero_iff.mp hx).le.trans (div_le_self h.dil.le (by norm_num)))

lemma fwd_low (E j x) : (d.w.d : ℝ) ^ j ≤ d.fwd E j x := h.d_pow_le_flux ..

lemma fwd_rel (E x) {j k} (hj : j ≤ k) :
    d.fwd E k x / d.w.m ^ k ≤ d.fwd E j x / d.w.m ^ j := by
  refine antitone_nat_of_succ_le (f := fun j => d.fwd E j x / d.w.m ^ j) ?_ hj
  intro i
  unfold fwd
  rw [pow_succ]
  pay [h.m_pos, pow_pos h.m_pos i, h.flux_hi i (d.place E x), h.flux_one i (d.place E x)]

variable {E F : Motion} {A : Set R3} {O : Axes} {j : ℕ} {t : ℝ}

lemma seated_rates (seat : MapsTo (d.place E) A (volumeCoordinates '' ctube 1 1)) (j O) :
    (d.depth j O).Rates A (d.fwd E j) (d.back E j) where
  forward x := h.flux_le ..
  back x := h.backFlux_le ..
  pair x := by rw [div_eq_mul_inv, inv_d]; exact h.paired ..
  active x hx := by
    obtain ⟨y, hy, eq⟩ := seat hx
    rw [back, ← eq, h.back_active j hy, inv_d]

lemma seated (prop : Proper O) (b : E.Bound d.Q)
    (seat : MapsTo (d.place E) A (volumeCoordinates '' ctube 1 1))
    (hj : j ≤ d.J) (s : d.Snapshot E j (F t)) :
    (d.depth j O).Angle (d.Q ^ 100) A F t (d.fwd E j) (d.back E j) := by
  refine h.angle (h.ordered ..) prop b
    (h.seated_rates seat j O) (fun _ => h.warp j hj ..) ?_ s
  intro x y hy
  obtain ⟨p, hp, eq⟩ := seat hy
  rw [← eq]
  exact h.cone j hj _ _ _ hp

open Filter
open scoped Topology

/-- Jet in stretched coordinates, for a general entrance coordinate system.
`y` is the input coordinate in physical length; `f` supplies interior labels
from coordinate variations in stretched units. -/
lemma stretch (hj : j ≤ d.J) (s : d.Snapshot E j (F t)) {f : R3 → R3} {O σ y} {k}
    (hit : ∀ᶠ v in 𝓝 0,
      port d.δ O σ (y + (d.depth j O).stretch v) ∈ ctube 1 1 ∧
      E 1 (f v) = d.δ • volumeCoordinates (port d.δ O σ (y + (d.depth j O).stretch v))) :
    JetBoundAt k 2 ((d.Q ^ 100)⁻¹) (F t ∘ f) 0 (d.Q ^ 100) := by
  suffices g : JetBoundAt k 2 ((d.Q ^ 3)⁻¹) (d.wound E j ∘ f) 0 (d.Q ^ 3) by
    obtain ⟨G, u, b, eq⟩ := s
    rw [eq, Function.comp_assoc]
    exact Depth.jet_post (by pay [h.large]) b u g (by pay [h.large]) (by pay [h.large])
  let L := d.δ⁻¹ • ContinuousLinearMap.id ℝ R3
  have n : ‖L‖ ≤ d.Q := by
    unfold L
    rw [norm_smul, ContinuousLinearMap.norm_id, Real.norm_eq_abs,
      abs_inv, abs_of_pos h.dil, mul_one]
    exact h.lo
  have hp := hit.self_of_nhds.1
  rw [map_zero, add_zero] at hp
  have curve := (h.chart_jet k j hj _ hp).const_smul d.δ
  rw [← map_zero L] at curve
  refine JetBoundAt.congr ((curve.precomp L
    (by pay [n, h.large, h.overhead, h.one_le])).weaken ?_) ?_
  · rw [Real.norm_eq_abs, abs_of_pos h.dil]
    pay [h.hi, h.dil, h.large, h.overhead]
  · filter_upwards [hit] with v hv
    rw [Function.comp_apply, h.wound_chart hv.1 hv.2, port_stretch]
    rfl

/-! Cartesian placement. -/

variable {σ : ℝ} (e : d.Placed O σ E)
include e

lemma placed {x} (hx : x ∈ d.aperture) : d.place E x = volumeCoordinates (port d.δ O σ x) := by
  rw [place, e.hit x (mem_ball_zero_iff.mp hx).le, inv_smul_smul₀ h.dil.ne']

lemma seated_cart : MapsTo (d.place E) d.aperture (volumeCoordinates '' ctube 1 1) :=
  fun _ hx => ⟨_, h.port_in hx .., (h.placed e hx).symm⟩

lemma rates (j) : (d.depth j O).Rates d.aperture (d.fwd E j) (d.back E j) :=
  h.seated_rates (h.seated_cart e) ..

lemma strong (hj : j ≤ d.J) (s : d.Snapshot E j (F t)) :
    (d.depth j O).Strong (d.Q ^ 100) d.aperture F t (d.fwd E j) (d.back E j) := by
  refine ⟨h.seated e.proper e.bound (h.seated_cart e) hj s, ?_⟩
  intro x hx k
  refine h.stretch hj s (O := O) (σ := σ) (y := x) ?_
  have c : ContinuousAt (fun v => x + (d.depth j O).stretch v) 0 :=
    continuousAt_const.add (d.depth j O).stretch.continuous.continuousAt
  have a : d.aperture ∈ 𝓝 (x + (d.depth j O).stretch 0) := by
    rw [map_zero, add_zero]; exact isOpen_ball.mem_nhds hx
  filter_upwards [c.eventually (p := (· ∈ d.aperture)) a] with v hv
  exact ⟨h.port_in hv .., e.hit _ (mem_ball_zero_iff.mp hv).le⟩

end Ready
end Spool

/-! ## Recovered frames after changes of labels

We derive the remaining frame estimates at once, allowing an extra initial
change of labels before a winding prefix when treating small shears.
The key is to have a bound on that change at a reciprocal scale `s`
that can be paired with the *local* backward rate of the winding. It
suffices to have this bound on the inverse side of the change of labels.
-/

open Motion

/-- Control variations through order three on scale `s⁻¹`. -/
structure Calm (K s : ℝ) (f : R3 → R3) (x : R3) : Prop where
  one_le : 1 ≤ K
  pos : 0 < s
  bound : jetSeminorm 3 2 (K * s)⁻¹ f x ≤ s⁻¹

open Filter
namespace Calm

variable {K s K' s' : ℝ} {f : R3 → R3} {x : R3}

lemma id (hK : 1 ≤ K) (hs : 0 < s) (x) : Calm K s id x :=
  ⟨hK, hs, jetSeminorm_id.trans (by pay [hK, hs])⟩

lemma congr (h : Calm K s f x) {g : R3 → R3} (he : g =ᶠ[nhds x] f) : Calm K s g x :=
  ⟨h.one_le, h.pos, (jetSeminorm_congr he).trans_le h.bound⟩

lemma small (h : Calm K s f x) {r : ℝ} (hr : 0 < r) (hle : r ≤ (K * s)⁻¹) :
    jetSeminorm 3 2 r f x ≤ r * K :=
  (jetSeminorm_shrink' hr hle).trans (by pay [h.one_le, h.pos, hr, h.bound])

lemma weaken (h : Calm K s f x) (hk : K ≤ K') (hs : 0 < s') (hle : K * s ≤ K' * s') :
    Calm K' s' f x :=
  ⟨h.one_le.trans hk, hs,
    (h.small (by pay [hs, h.one_le, hk]) (inv_anti₀ (by pay [h.one_le, h.pos]) hle)).trans
      (by pay [h.one_le, hk, hs])⟩

variable {F G : Motion} {t u : ℝ}

lemma trans (h : Calm K s (F t) x) (g : Calm K' s (G u) (F t x)) :
    Calm (K * K') s (G u ∘ F t) x := by
  have a : jetSeminorm 3 2 (K * K' * s)⁻¹ (F t) x ≤ (K' * s)⁻¹ := by
    refine (h.small ?_ ?_).trans ?_
    all_goals pay [h.one_le, h.pos, g.one_le]
  exact ⟨one_le_mul_of_one_le_of_one_le h.one_le g.one_le, h.pos,
    (jetSeminorm_comp (G.finiteAt u 3 _) (F.finiteAt t 3 x)).trans
      ((jetSeminorm_mono le_rfl le_rfl a).trans g.bound)⟩

lemma jac (h : Calm K s (F t) x) :
    JetBoundAt 2 2 (K * s)⁻¹ (F.D t) x (9 * K) := by
  refine ⟨(F.finiteAt t 3 x).fderiv_right (by norm_num),
    (jetNorm_fderiv_h (k := 2) (F.finiteAt t 3 x) (by pay [h.one_le, h.pos])).trans ?_⟩
  norm_num
  rw [← mul_inv_rev]
  pay [h.one_le, h.pos, h.bound]

lemma back (h : Calm K s (F t) x) :
    JetBoundAt 2 2 (K * s)⁻¹ (F.B t) x (1024 * K ^ 2) := by
  exact (h.jac.adjug3.weaken (by pay [h.one_le])).congr
    (Eventually.of_forall fun _ => (F.inverse_D ..).symm.trans
      (inverse_eq_adjug_of_det (F.det_D ..)))

lemma forward (h : Calm K s (F.symm t) (F t x)) (hk : 100 ≤ K) :
    Calm (K ^ 12) s (F t) x := by
  have hd : ‖F.D t x‖ ≤ K ^ 4 :=
    (F.B_symm_apply t x) ▸ h.back.norm_le.trans (by pay [hk])
  refine ⟨by pay [hk], h.pos, ?_⟩
  refine (jetSeminorm_rightInverse (F.symm.finiteAt t 3 _) (F.finiteAt t 3 x)
    (Eventually.of_forall (F.symm_apply_apply t)) h.bound
    (F.D_B_apply t x) hd (s := (K ^ 7 * s)⁻¹) ?_ ?_ ?_ ?_).trans ?_
  all_goals pay [hk, h.pos]

end Calm

namespace Depth

lemma change_jet {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : R3 → E} {x r A} (h : JetBoundAt 2 2 r f x A) :
    JetBoundAt 2 1 r f x (9 * A) := by
  have g := (h.lower 1).scale (show (1 : ℝ) ≤ 3 by norm_num)
  norm_num at g
  rwa [mul_div_cancel₀ _ (by norm_num : (3 : ℝ) ≠ 0)] at g

/-- Physical-label jets including the change of coordinates on input.
`s` is allowed to exceed the forward rate; we drive the test radius down
accordingly, but still don't pay extra on either magnitude estimate. -/
private lemma precompose {C F G : Motion} {t u P K l n s : ℝ} {x : R3}
    (w : F.Warp t (C 0 x) P l n) (c : Calm K s (C.symm 0) (C 0 x))
    (he : G u = F t ∘ C 0)
    (hk : 100 ≤ K) (hP : P ≤ K) (hs : l ≤ s) :
    JetBoundAt 2 1 (K ^ 13 * s)⁻¹ (G.D u) x (K ^ 30 * l) ∧
    JetBoundAt 2 1 (K ^ 13 * s)⁻¹ (G.B u) x (K ^ 30 * n) := by
  have b := c.forward hk
  have hr : (K ^ 13 * s)⁻¹ ≤ (K ^ 12 * s)⁻¹ := by pay [hk, c.pos]
  have a : jetSeminorm 2 2 (K ^ 13 * s)⁻¹ (C 0) x ≤ (P * l)⁻¹ :=
    (jetSeminorm_mono
      (by decide : 2 ≤ 3) le_rfl le_rfl).trans ((b.small (by pay [hk, c.pos]) hr).trans
      (by pay [hk, w.pos, w.pos_l, hP, hs]))
  have eq : G u = (C.trans (F.freeze t)) 0 := he
  rw [D_congr eq, B_congr eq]
  constructor
  · have g := ((w.jetNorm_D 2).comp' (C.finiteAt 0 2 x) a).mul (b.jac.shrink hr)
    refine ((change_jet g).weaken ?_).congr (Eventually.of_forall fun _ => D_trans ..)
    pay [hk, hP, w.pos, w.pos_l]
  · have g := (b.back.shrink hr).mul ((w.jetNorm_B 2).comp' (C.finiteAt 0 2 x) a)
    refine ((change_jet g).weaken ?_).congr (Eventually.of_forall fun _ => B_trans ..)
    pay [hk, hP, w.pos, w.pos_n]

variable {p : Cell} {k : Kind} {K P S : ℝ}
variable {q : Depth} {F G C : Motion} {t u : ℝ}
variable {l n s : R3 → ℝ} {A U : Set R3}

/-- Upgrade for such a change of labels. In a shear stroke we need
to multiply the local backward rate by the local `s` and still pay
roughly `1 / (pitch * d)` for the result. -/
structure Change (q : Depth) (p : Cell) (k : Kind) (K : ℝ)
    (C : Motion) (l n s : R3 → ℝ) : Prop where
  low (y : R3) : l y ≤ s y
  high (y : R3) : s y ≤ K * (q.m + p.h⁻¹)
  fee : k = .shear → ∀ y, s y * n y ≤ K / (p.h * q.d)
  calm (y : R3) : Calm K (s y) (C.symm 0) y
  trivial : k ≠ .shear → C 0 = id

private lemma Change.relabel (c : q.Change p k K C l n s) (hk : 100 ≤ K)
    (hb : K ^ 100 ≤ S) : Relabel k S C where
  fwd x := ((c.calm (C 0 x)).forward hk).jac.norm_le.trans (by pay [hk, hb])
  bwd x := (c.calm (C 0 x)).jac.norm_le.trans (by pay [hk, hb])
  trivial := c.trivial

namespace Strong

variable (h : q.Strong P A F t l n)
include h

/-- Frame with the estimated change of labels included at the input.
`localJet` recovers the low-order estimates; the more precise and
higher-order ones are on the factor without the change of labels. -/
lemma recover {r : Rig} (c : q.Change p k K C l n s)
    (f : r.side (F t)) (g : r.side (C 0)) (map : MapsTo (C 0) U A) (he : G u = F t ∘ C 0)
    (safe : q.Safe p k S) (hp : 0 < p.h) (hm : q.m ≤ p.V) (hi : p.h⁻¹ ≤ p.V)
    (hP : P ≤ K) (hb : K ^ 100 ≤ S) :
    q.View p k S U G u r.side := by
  have hk := h.large.trans hP
  have v := h.one_le.trans hm
  have localJet (x : R3) := precompose (h.warp (C 0 x)) (c.calm (C 0 x))
    he hk hP (c.low _)
  have rough {y x b} {H : R3 → Mat 3 3}
      (j : JetBoundAt 2 1 (K ^ 13 * s y)⁻¹ H x (K ^ 30 * b))
      (b0 : 0 < b) (b1 : b ≤ q.m) : JetBoundAt 2 1 1 H x (S * p.V ^ 7) := by
    have a := (h.warp y).one_le_l.trans (c.low y)
    have g' := j.scale (show 1 ≤ K ^ 13 * s y by pay [hk, a])
    rw [mul_inv_cancel₀ (ne_of_gt (by pay [hk, a] : 0 < K ^ 13 * s y))] at g'
    exact g'.weaken (by pay [hk, a, c.high y, hm, hi, hp, hb, v, b0, b1])
  refine
    { safe := safe
      factor := ⟨F.freeze t, C, f, g,
        (h.basic (K := S) map.image_subset (by pay [h.large, hP, hb])).weakenFrame
          safe.toOrdered le_rfl Subset.rfl rfl,
        c.relabel hk hb, he⟩
      dbwd_shear := ?_
      rough := fun x => rough (localJet x).1 (h.warp _).pos_l (h.forward _)
      rough_inv := fun x => rough (localJet x).2 (h.warp _).pos_n (h.back _)
      active := ?_ }
  · intro e x
    have a := (c.calm (C 0 x)).pos
    refine ((localJet x).2.fderiv_le (by pay [hk, a]) (by decide)).trans ?_
    pay [hk, a, hb, hp, h.pos, (h.warp (C 0 x)).pos_n, c.fee e (C 0 x)]
  · intro x hx
    refine (((localJet x).2.scale (show 1 ≤ K ^ 14 by pay [hk])).shrink ?_).weaken ?_
    · pay [hk, c.high (C 0 x), (c.calm (C 0 x)).pos, h.pos_m, hp]
    · pay [hk, hb, h.pos, h.active _ (map hx)]

lemma view {r : Rig} (f : r.side (F t)) (sub : U ⊆ A)
    (safe : q.Safe p k S) (hp : 0 < p.h) (hm : q.m ≤ p.V) (hi : p.h⁻¹ ≤ p.V)
    (hP : P ≤ K) (hb : K ^ 100 ≤ S) (max : k = .shear → p.h * q.m ≤ K) :
    q.View p k S U F t r.side := by
  suffices c : q.Change p k K refl l n l from
    h.recover c f (fun _ _ => rfl) sub rfl safe hp hm hi hP hb
  exact
    { low := fun _ => le_rfl
      high := fun y => (h.forward y).trans (by pay [h.large, hp, h.pos_m, hP])
      fee := fun e y => (h.pair y).trans_le (by pay [hp, h.pos_m, h.pos, max e])
      calm := fun y => Calm.id ((h.warp y).one_le.trans hP) (h.warp y).pos_l _
      trivial := fun _ => rfl }

end Strong
end Depth
end VorticityPreparation.LocalizedVorticity.Lens

end

end OAI.MathematicalPhysics.NavierStokes

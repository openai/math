module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Graph.Scene.Scene
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTends
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSliced
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManODESphereSmooth
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsCompact
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsOps
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances.FastInstances
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Comparing horizons near a pin by a modulated distance

See `Plan`. In comparing a ruling of one horizon with a timelike
anchor for a second metric we need to modulate the relative vertical
distances by angular distance. Here we build such a modulation for
a block at the model station, and prove a stable two-point radial
speed estimate.

On the time block [−B, 0] we use a distance obtained by interpolating
the norms of the differences in two label coordinates. Near the pin
this has strictly positive transport derivative away from the diagonal.
We also use that it is supported from below by differences of a finite
family of smooth functions (facets).

Radial coordinates are quadratic, centered on a horizon, based
on the gauge of Aj. The controlling coefficient in the speed
estimate is the negative of the adjusted rate, plus a small multiple
of the transport derivative of a facet. This gives a two-point
comparison even in perturbations where neither a stationary pin
nor a sign on the adjusted rate is available.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Graph.Match

open SmoothBranching.Extensions
open scoped RealArith

set_option autoImplicit false

@[expose] public section
noncomputable section

open _root_.Filter Set SphereField
open scoped Matrix.Norms.Elementwise ContDiff Topology
open scoped FastInstances FastInstances.Elementwise

abbrev Q := ℝ × V 3
abbrev Met := V 4 → Mat 4 4

/-- One block's fixed data. -/
structure Block where
  B : ℝ
  L : Q → ℝ
  D : Q → ℝ
  s : Scene

abbrev Side := Fin 3 × Bool
abbrev Face := Side × Side

def sign (f : Side) : V 3 →L[ℝ] ℝ :=
  if f.2 then .proj f.1 else -ContinuousLinearMap.proj f.1

namespace Block

variable (m : Block)

/-- Right and left labels. -/
def r : Q → V 3 := label m.s.B

def back (x : V 3) := φ m.s.B (-m.B, x)
def l (q : Q) := m.back (m.r q)

def d (t : ℝ) (x y : V 3) :=
  (-t) * dist (m.l (t, x)) (m.l (t, y)) + (m.B+t) * dist (m.r (t, x)) (m.r (t, y))

def facet (f : Face) (q : Q) : ℝ :=
  (-q.1) * sign f.1 (m.l q) + (m.B+q.1) * sign f.2 (m.r q)

/-- Facet derivative along the generator. -/
def df (f : Face) (q : Q) : ℝ :=
  sign f.2 (m.r q) - sign f.1 (m.l q)

/-- A supporting facet has both identities. -/
def Active (f : Face) (t : ℝ) (x y : V 3) : Prop :=
  m.facet f (t, x) - m.facet f (t, y) = m.d t x y ∧
  m.df f (t, x) - m.df f (t, y) =
    dist (m.r (t, x)) (m.r (t, y)) - dist (m.l (t, x)) (m.l (t, y))

variable {t : ℝ}

private lemma side_le (f : Side) (x y : V 3) :
    sign f x - sign f y ≤ dist x y := by
  rw [← map_sub, dist_eq_norm]
  have h := norm_le_pi_norm (x-y) f.1
  rw [Real.norm_eq_abs] at h
  unfold sign
  split
  · exact (le_abs_self _).trans h
  · exact (neg_le_abs _).trans h

private lemma side_eq (x y : V 3) :
    ∃ f, sign f x - sign f y = dist x y := by
  let z := x-y
  obtain ⟨i, hi⟩ := Finite.exists_max (fun i => ‖z i‖)
  have e : |z i| = ‖z‖ := (norm_le_pi_norm z i).antisymm
    ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr hi)
  simp only [← map_sub, dist_eq_norm]
  rcases le_total 0 (z i) with h|h
  · exact ⟨(i, true), (abs_of_nonneg h).symm.trans e⟩
  · exact ⟨(i, false), (abs_of_nonpos h).symm.trans e⟩

lemma supports (f : Face) (ht : t ∈ Icc (-m.B) 0) (x y) :
    m.facet f (t, x) - m.facet f (t, y) ≤ m.d t x y := by
  unfold facet d
  have hn := neg_nonneg.mpr ht.2
  have hb : 0 ≤ m.B+t := by rarith [ht.1]
  rarith [hn * side_le f.1 (m.l (t, x)) (m.l (t, y)), hb * side_le f.2 (m.r (t, x)) (m.r (t, y))]

lemma active (t x y) : ∃ f, m.Active f t x y := by
  obtain ⟨i, hi⟩ := side_eq (m.l (t, x)) (m.l (t, y))
  obtain ⟨j, hj⟩ := side_eq (m.r (t, x)) (m.r (t, y))
  refine ⟨(i, j), ?_, ?_⟩
  · unfold facet d
    rw [← hi, ← hj]; rarith
  · unfold df
    rarith [hi, hj]

lemma d_zero (x y) : m.d 0 x y = m.B * dist x y := by simp [d, r, label_zero]

/-- Parameters needed independent of the modulation strength `δ`. -/
structure Base : Prop where
  scene : ∃ k, m.s.Local k
  gauge : Aj.Gauge 3 m.s.P (speed m.s.g) m.s.Γ.r m.s.B m.s.a m.s.pin m.L m.D
  pos : 0 < m.B
  contract : ∀ᶠ p in 𝓝 (m.s.src, m.s.src), rad p.1 = 1 → rad p.2 = 1 →
    dist (m.back p.1) (m.back p.2) ≤ dist p.1 p.2 / 2

variable {m} {q : Q} {x y : V 3} [SpeedAPI]

namespace Base

variable (h : m.Base)
include h

lemma src : rad m.s.src = 1 := by obtain ⟨_, hs⟩ := h.scene; exact hs.dynamics.rad_src

lemma field : Good m.s.B 3 univ := by
  obtain ⟨k, hk⟩ := h.scene
  exact { hk.field with
    one_le := by norm_num
    le_infty := WithTop.coe_le_coe.mpr le_top
    cd := fun ht hx => (hk.field.cd ht hx).of_le (by exact_mod_cast show 3 ≤ k+9 by omega) }

lemma pin (t) : rad (m.s.pin t) = 1 := h.field.rad_φ trivial h.src

lemma rr (hx : rad q.2 = 1) : rad (m.r q) = 1 := h.field.rad_label trivial hx
lemma rp (t) : m.r (t, m.s.pin t) = m.s.src := h.field.label_φ trivial h.src

lemma cd_r (hx : rad q.2 = 1) : ContDiffAt ℝ 3 m.r q := h.field.cd_label trivial hx

lemma cd_back (hx : rad x = 1) : ContDiffAt ℝ 3 m.back x :=
  (h.field.cd_φ trivial hx).comp x (contDiffAt_const.prodMk contDiffAt_id)

lemma cd_l (hx : rad q.2 = 1) : ContDiffAt ℝ 3 m.l q :=
  (h.cd_back (h.rr hx)).comp q (h.cd_r hx)

lemma d_left (hx : rad x = 1) (hy : rad y = 1) :
    m.d (-m.B) x y = m.B * dist x y := by
  have e (x) (hx : rad x = 1) : m.l (-m.B, x) = x := h.field.φ_label trivial hx
  rw [d, e _ hx, e _ hy, neg_neg, add_neg_cancel, zero_mul, add_zero]

lemma cd_facet (hx : rad q.2 = 1) (f) : ContDiffAt ℝ 3 (m.facet f) q :=
  (contDiffAt_fst.neg.mul ((sign f.1).contDiff.contDiffAt.comp q (h.cd_l hx))).add
    ((contDiffAt_const.add contDiffAt_fst).mul
      ((sign f.2).contDiff.contDiffAt.comp q (h.cd_r hx)))

lemma cont_df (hx : rad q.2 = 1) (f) : ContinuousAt (m.df f) q :=
  ((sign f.2).continuous.continuousAt.comp (h.cd_r hx).continuousAt).sub
    ((sign f.1).continuous.continuousAt.comp (h.cd_l hx).continuousAt)

lemma deriv_facet (hx : rad q.2 = 1) (f) :
    fderiv ℝ (m.facet f) q (1, m.s.B q) = m.df f q := by
  let p (t) := (t, φ m.s.B (t, m.r q))
  have e : p q.1 = q := Prod.ext rfl (h.field.φ_label trivial hx)
  have er (t) : m.r (p t) = m.r q := h.field.label_φ trivial (h.rr hx)
  have hp : HasDerivAt p (1, m.s.B q) q.1 := by
    have hs : HasDerivAt p (1, m.s.B (p q.1)) q.1 :=
      (hasDerivAt_id' _).prodMk (h.field.hasDerivAt_φ trivial (h.rr hx))
    rwa [e] at hs
  have hg := ((h.cd_facet hx f).differentiableAt (by decide)).hasFDerivAt
  have hg' : HasFDerivAt (m.facet f) (fderiv ℝ (m.facet f) q) (p q.1) := by rwa [e]
  apply (hg'.comp_hasDerivAt q.1 hp).unique
  have eg : m.facet f ∘ p =
      fun t => -t * sign f.1 (m.l q) + (m.B+t) * sign f.2 (m.r q) := by
    funext t
    simp only [Function.comp_apply, facet, l, er]
    rfl
  rw [eg]
  unfold df
  convert ((hasDerivAt_id' q.1).neg.mul_const (sign f.1 (m.l q))).add
    (((hasDerivAt_id' _).const_add m.B).mul_const (sign f.2 (m.r q))) using 1
   ; first | rfl | rarith

end Base

variable {ι : Type} {F : Filter ι}

omit [SpeedAPI] in
private lemma quad {u : ι → ℝ → ℝ} {v : ℝ → ℝ} (h : TendsCAt 2 F u v 0)
    {z : ι → ℝ} (hz : Tendsto z F (𝓝 0)) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ i in F, |u i (z i) - u i 0 - deriv (u i) 0 * z i -
      deriv (deriv v) 0 / 2 * z i^2| ≤ ε * z i^2 := by
  let a := deriv (deriv v) 0
  have h1 := h.deriv_right (m := 1) le_rfl
  obtain ⟨R, hR, L⟩ := h1.approximatesLinear he
  obtain ⟨s, hs, t, ht, p⟩ := Filter.eventually_prod_iff.mp
    (h.eventually_contDiffAt (k := 1) (by decide) (by decide))
  obtain ⟨r, hr, q⟩ := Metric.mem_nhds_iff.mp
    (ht.and (Metric.closedBall_mem_nhds (0:ℝ) hR))
  filter_upwards [L, hs, hz.eventually (Metric.ball_mem_nhds _ hr)] with i hi hi' hit
  have hm {x} (hx : x ∈ uIcc 0 (z i)) : t x ∧ x ∈ Metric.closedBall 0 R :=
    q (lt_of_le_of_lt (abs_sub_left_of_mem_uIcc hx) hit)
  let f (x) := u i x - u i 0 - deriv (u i) 0 * x - a/2 * x^2
  let g (x) := deriv (u i) x - deriv (u i) 0 - a*x
  have hd (x) (hx : x ∈ uIcc 0 (z i)) : HasDerivAt f (g x) x := by
    have k := ((p hi' (hm hx).1).differentiableAt one_ne_zero).hasDerivAt
    convert ((k.sub_const (u i 0)).sub ((hasDerivAt_id' x).const_mul (deriv (u i) 0))).sub
      (((hasDerivAt_id' x).pow 2).const_mul (a/2)) using 1
    all_goals first | rfl | (simp [g]; rarith)
  have hg (x) (hx : x ∈ uIcc 0 (z i)) : ‖g x‖ ≤ ε*‖z i‖ := by
    have w := hi 0 (hm left_mem_uIcc).2 x (hm hx).2
    have e : fderiv ℝ (deriv v) 0 x = a*x := by
      rw [mul_comm]
      simpa only [smul_eq_mul, mul_one] using! (fderiv ℝ (deriv v) 0).map_smul x (1:ℝ)
    rw [sub_zero, e] at w
    exact w.trans (mul_le_mul_of_nonneg_left (by
      simpa only [sub_zero] using! abs_sub_left_of_mem_uIcc hx) he.le)
  have k := (convex_uIcc 0 (z i)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x hx => (hd x hx).hasDerivWithinAt) hg left_mem_uIcc right_mem_uIcc
  rw [show f 0 = 0 by simp [f], sub_zero, sub_zero, Real.norm_eq_abs, mul_assoc,
    Real.norm_eq_abs, ← sq, sq_abs] at k
  exact k

variable (m)

/-- Radius and slope of a test jet. -/
def R (h : RadGraph) (q : Q) (z : ℝ) := Aj.sheet h.r m.L m.D (-z) q

def vertical (q : Q) (z : ℝ) := m.L q - 2*z*m.D q

def slope₀ (h : RadGraph) (q : Q) (z : ℝ) : Slope :=
  fderiv ℝ h.r q - (-z) • fderiv ℝ m.L q - (-z)^2 • fderiv ℝ m.D q

def slope (h : RadGraph) (f : Face) (c : ℝ) (q : Q) (z : ℝ) : Slope :=
  m.slope₀ h q z + ((m.vertical q z)*z*c) • fderiv ℝ (m.facet f) q

/-- Normalized residual on this jet, and its linear term. -/
def P (h : RadGraph) (g : Met) (f : Face) (c : ℝ) (q : Q) (z : ℝ) : ℝ :=
  speed g (q, m.R h q z, m.slope h f c q z) / m.vertical q z

def σ (h : RadGraph) (g : Met) (f : Face) (c : ℝ) (q : Q) : ℝ :=
  deriv (m.P h g f c q) 0

abbrev P₀ := m.P m.s.Γ m.s.g
abbrev σ₀ := m.σ m.s.Γ m.s.g

omit [SpeedAPI] in
lemma R_zero (h q) : m.R h q 0 = h.r q := by simp [R, Aj.sheet]

omit [SpeedAPI] in
lemma slope_zero (h f c q) : m.slope h f c q 0 = fderiv ℝ h.r q := by
  simp [slope, slope₀]

omit [SpeedAPI] in
lemma vertical_zero (q) : m.vertical q 0 = m.L q := by simp [vertical]

omit [SpeedAPI] in
lemma P_zero (h g f c q) (hz : speed g (h.jet q) = 0) : m.P h g f c q 0 = 0 := by
  unfold RadGraph.jet at hz
  rw [P, slope_zero, R_zero, hz, zero_div]

variable {m}

namespace Base
variable (b : m.Base) {h : ι → RadGraph} {g : ι → Met} {c : ℝ}
omit [SpeedAPI] in
private lemma deriv_R (h q) : HasDerivAt (m.R h q) (m.L q) 0 := by
  have x := (hasDerivAt_id' (0:ℝ)).neg
  have u := ((hasDerivAt_const _ (h.r q)).sub (x.mul_const (m.L q))).sub
    ((x.pow 2).mul_const (m.D q))
  convert u using 1 <;> first | rfl | simp

omit [SpeedAPI] in
private lemma deriv_slope (h f c q) :
    HasDerivAt (m.slope h f c q)
      (fderiv ℝ m.L q + (m.L q*c) • fderiv ℝ (m.facet f) q) 0 := by
  have x := hasDerivAt_id' (0:ℝ)
  have v := (((x.const_mul 2).mul_const (m.D q)).const_sub (m.L q))
  have u := ((hasDerivAt_const _ (fderiv ℝ h.r q)).sub
    (x.neg.smul_const (fderiv ℝ m.L q))).sub ((x.neg.pow 2).smul_const (fderiv ℝ m.D q))
  convert u.add (((v.mul x).mul_const c).smul_const (fderiv ℝ (m.facet f) q)) using 1
    <;> first | rfl | simp

include b

lemma σ_eq (hx : rad q.2 = 1) (f c) :
    m.σ₀ f c q = -Aj.rate m.s.B m.s.a m.L q + c * m.df f q := by
  obtain ⟨_, k⟩ := b.scene
  have a := k.linearization
  have cd := (a.cd q hx).differentiableAt (by decide)
  let j (z) := (q, m.R m.s.Γ q z, m.slope m.s.Γ f c q z)
  have e : j 0 = _ := congrArg (Prod.mk q) (congrArg₂ Prod.mk (m.R_zero m.s.Γ q)
    (m.slope_zero m.s.Γ f c q))
  have cd' : DifferentiableAt ℝ (speed m.s.g) (j 0) := by rw [e]; exact cd
  have hd := cd'.hasFDerivAt.comp_hasDerivAt 0 (f := j)
    ((hasDerivAt_const _ _).prodMk ((deriv_R _ _).prodMk (deriv_slope _ _ _ _)))
  have hv : DifferentiableAt ℝ (m.vertical q) 0 := by unfold vertical; fun_prop
  have hL := (b.gauge.pos q).ne'
  have hz : speed m.s.g (j 0) = 0 := by rw [e]; exact a.zero q hx
  have ht := (hd.div hv.hasDerivAt (by rwa [vertical_zero])).deriv
  rw [Function.comp_apply, hz, e, vertical_zero] at ht
  rw [a.lin q hx, add_apply, smul_apply,
    smul_eq_mul, b.deriv_facet hx] at ht
  refine ht.trans ?_
  unfold Aj.rate
  field_simp
  rarith

/-- Hypotheses for convergence of speed tests at one point. -/
structure Converges (m : Block) (F : Filter ι) (h : ι → RadGraph) (g : ι → Met) (q : Q) : Prop where
  rad : rad q.2 = 1
  r : TendsCAt 3 F (fun i => (h i).r) m.s.Γ.r q
  g : TendsCAt 2 F g m.s.g (place q (m.s.Γ.r q))

omit [SpeedAPI] in
lemma conv₀ (F : Filter ι) (hx : rad q.2 = 1) :
    Converges m F (fun _ => m.s.Γ) (fun _ => m.s.g) q := by
  obtain ⟨k, hk⟩ := b.scene
  exact ⟨hx,
    (hk.Γ_cd.of_le (by exact_mod_cast show 3 ≤ k+10 by omega)).contDiffAt.tendsCAt,
    (hk.g_cd.of_le (by exact_mod_cast show 2 ≤ k+10 by omega)).contDiffAt.tendsCAt⟩

omit [SpeedAPI] in
lemma tends_vertical (F : Filter ι) (q) :
    TendsCAt 2 F (fun _ p => m.vertical p.1 p.2) (fun p => m.vertical p.1 p.2) (q, 0) :=
  (((b.gauge.L_cd.of_le (by decide)).comp contDiff_fst).sub
    ((contDiff_const.mul contDiff_snd).mul
      ((b.gauge.D_cd.of_le (by decide)).comp contDiff_fst))).contDiffAt.tendsCAt

omit [SpeedAPI] in
lemma tends_R (a : Converges m F h g q) :
    TendsCAt 2 F (fun i p => m.R (h i) p.1 p.2) (fun p => m.R m.s.Γ p.1 p.2) (q, 0) := by
  have X := (contDiffAt_fst (n := 2) (p := (q, (0:ℝ)))).tendsCAt (l := F)
  have Z := (contDiffAt_snd (n := 2) (p := (q, (0:ℝ)))).tendsCAt (l := F)
  exact ((X.andThen (a.r.of_le (by decide))).sub
    (Z.neg.mul (X.andThen (b.gauge.L_cd.of_le (by decide)).contDiffAt.tendsCAt))).sub
      ((Z.neg.pow 2).mul (X.andThen (b.gauge.D_cd.of_le (by decide)).contDiffAt.tendsCAt))

variable {d : ι → ℝ}

lemma tends_slope (a : Converges m F h g q) (hc : Tendsto d F (𝓝 c)) (f) :
    TendsCAt 2 F (fun i p => m.slope (h i) f (d i) p.1 p.2)
      (fun p => m.slope m.s.Γ f c p.1 p.2) (q, 0) := by
  have X := (contDiffAt_fst (n := 2) (p := (q, (0:ℝ)))).tendsCAt (l := F)
  have Z := (contDiffAt_snd (n := 2) (p := (q, (0:ℝ)))).tendsCAt (l := F)
  have H := X.andThen (a.r.fderiv_right le_rfl)
  have L := X.andThen ((b.gauge.L_cd.contDiffAt.fderiv_right le_rfl).tendsCAt)
  have D := X.andThen ((b.gauge.D_cd.contDiffAt.fderiv_right le_rfl).tendsCAt)
  have J := X.andThen (((b.cd_facet a.rad f).fderiv_right le_rfl).tendsCAt)
  exact ((H.sub (Z.neg.smul L)).sub ((Z.neg.pow 2).smul D)).add
    ((((b.tends_vertical F q).mul Z).mul (tendsCAt_const hc)).smul J)

lemma tends_P (a : Converges m F h g q) (hc : Tendsto d F (𝓝 c)) (f) :
    TendsCAt 2 F (fun i p => m.P (h i) (g i) f (d i) p.1 p.2)
      (fun p => m.P₀ f c p.1 p.2) (q, 0) := by
  have X := (contDiffAt_fst (n := 2) (p := (q, (0:ℝ)))).tendsCAt (l := F)
  have R := b.tends_R a
  have J := b.tends_slope a hc f
  obtain ⟨_, k⟩ := b.scene
  have nx := rad_pos_iff.mp (a.rad.symm ▸ zero_lt_one)
  have hr : 0 < m.R m.s.Γ q 0 := by rw [R_zero]; exact k.pos q a.rad
  have E := (X.prodMk R).andThen (place_cd nx _).tendsCAt
  have G : TendsCAt 2 F g m.s.g (place q (m.R m.s.Γ q 0)) := by rw [R_zero]; exact a.g
  have A := (E.andThen G).prodMk (X.snd.prodMk (R.prodMk J))
  have k2 : (2 : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
  have S := A.andThen (speedAt_cd k2 (k.sliced _) nx hr _).tendsCAt
  exact S.div (b.tends_vertical F q) (by dsimp; rw [vertical_zero]; exact (b.gauge.pos q).ne')

lemma tends_P_slice (a : Converges m F h g q) (hc : Tendsto d F (𝓝 c)) (f)
    {p : ι → Q} (hp : Tendsto p F (𝓝 q)) :
    TendsCAt 2 F (fun i => m.P (h i) (g i) f (d i) (p i)) (m.P₀ f c q) 0 :=
  ((tendsCAt_const hp).prodMk contDiffAt_id.tendsCAt).andThen (b.tends_P a hc f)

lemma tends_σ (a : Converges m F h g q) (hc : Tendsto d F (𝓝 c)) (f) :
    TendsCAt 1 F (fun i => m.σ (h i) (g i) f (d i)) (m.σ₀ f c) q :=
  (contDiffAt_id.tendsCAt.prodMk contDiffAt_const.tendsCAt).andThen
    (((b.tends_P a hc f).fderiv2 le_rfl).clm_apply contDiffAt_const.tendsCAt)

omit [SpeedAPI] in
/-- Match the quadratic sheet residual. -/
lemma P_zero_param (f q z) :
    m.P₀ f 0 q z =
      Aj.res (speed m.s.g) (Aj.sheet m.s.Γ.r m.L m.D (-z)) q / m.vertical q z := by
  obtain ⟨k, s⟩ := b.scene
  have h := (s.Γ_cd.differentiable (by simp) q).hasFDerivAt
  have l := (b.gauge.L_cd.differentiable (by decide) q).hasFDerivAt
  have d := (b.gauge.D_cd.differentiable (by decide) q).hasFDerivAt
  have e : fderiv ℝ (Aj.sheet m.s.Γ.r m.L m.D (-z)) q = m.slope₀ m.s.Γ q z :=
    ((h.sub (l.const_mul _)).sub (d.const_mul _)).fderiv
  rw [P₀, P, Aj.res, e, slope, mul_zero, zero_smul, add_zero, R]

lemma concave_zero (t f) :
    deriv (deriv (m.P₀ f 0 (t, m.s.pin t))) 0 < 0 := by
  let q := (t, m.s.pin t)
  let v := m.P₀ f 0 q
  obtain ⟨k, s⟩ := b.scene
  have hx : rad q.2 = 1 := b.pin t
  have v0 : v 0 = 0 := m.P_zero _ _ _ _ _ (s.null q hx)
  have v1 : deriv v 0 = 0 := by
    change m.σ₀ f 0 q = 0
    rw [b.σ_eq hx]
    dsimp [q]; rw [b.gauge.zero]; rarith
  obtain ⟨a, ha, h⟩ := b.gauge.upper
  let ε := -a / m.L q / 2
  have hL := b.gauge.pos q
  have he : 0 < ε := half_pos (div_pos (neg_pos.mpr ha) hL)
  have hz : Tendsto (fun z : ℝ => -z) (𝓝[>] 0) (𝓝 0) := by
    simpa only [neg_zero, id_eq] using (tendsto_id.mono_left nhdsWithin_le_nhds :
      Tendsto (fun z : ℝ => z) (𝓝[>] 0) (𝓝 0)).neg
  have hv : Tendsto (fun z => m.vertical q (-z)) (𝓝[>] (0:ℝ)) (𝓝 (m.L q)) := by
    rw [← vertical_zero]
    exact (by unfold vertical; fun_prop : ContinuousAt (m.vertical q) 0).tendsto.comp hz
  have ht : Tendsto (fun z => a / m.vertical q (-z)) (𝓝[>] (0:ℝ)) (𝓝 (a/m.L q)) :=
    tendsto_const_nhds.div hv hL.ne'
  have ha' : a/m.L q < -ε := by dsimp [ε] at *; rw [neg_div] at *; rarith [he]
  have bound := quad (b.tends_P_slice (b.conv₀ _ hx) (c := 0) tendsto_const_nhds f
    tendsto_const_nhds) hz he
  obtain ⟨z, hz, hup, hp, hn, hlo⟩ :=
    ((show ∀ᶠ z : ℝ in 𝓝[>] 0, 0 < z from self_mem_nhdsWithin).and <| h.and <|
    (hv.eventually (lt_mem_nhds hL)).and <| (ht.eventually (gt_mem_nhds ha')).and bound).exists
  have hs : 0 < z^2 := pow_pos (show 0 < z from hz) _
  have hn' : v (-z) < -ε * z^2 := by
    dsimp [v]; rw [b.P_zero_param, neg_neg]
    refine (div_le_div_of_nonneg_right (hup q hx) hp.le).trans_lt ?_
    rw [mul_div_right_comm]
    exact mul_lt_mul_of_pos_right hn hs
  apply neg_of_mul_neg_left _ hs.le
  rarith [(abs_le.mp hlo).1, v0, v1 * (-z), hn']

end Base

/-- A modulation strength with strict model margins. -/
structure Good (m : Block) (c : ℝ) : Prop extends Base m where
  amp : 0 < c
  concave {t : ℝ} : t ∈ Icc (-m.B) 0 → ∀ f, deriv (deriv (m.P₀ f c (t, m.s.pin t))) 0 < 0
  sep {t : ℝ} : t ∈ Icc (-m.B) 0 → ∀ f {x}, rad x = 1 → x ≠ m.s.pin t →
    m.Active f t x (m.s.pin t) → m.σ₀ f c (t, m.s.pin t) < m.σ₀ f c (t, x)

namespace Base
variable (b : m.Base)
include b

lemma send_pin {a : ι → ℝ} (ha : Tendsto a F (𝓝 t)) :
    Tendsto (fun i => (a i, m.s.pin (a i))) F (𝓝 (t, m.s.pin t)) :=
  ha.prodMk_nhds ((b.field.cd_φ trivial b.src).continuousAt.tendsto.comp
    (ha.prodMk_nhds tendsto_const_nhds))

private lemma concave_ev (t f) :
    ∀ᶠ p : ℝ × ℝ in (𝓝[>] 0) ×ˢ 𝓝 t, deriv (deriv (m.P₀ f p.1 (p.2, m.s.pin p.2))) 0 < 0 := by
  have h := b.tends_P_slice (b.conv₀ ((𝓝[>] (0:ℝ)) ×ˢ 𝓝 t) (q := _) (b.pin t))
    (tendsto_fst.mono_right nhdsWithin_le_nhds) f (b.send_pin tendsto_snd)
  exact (((h.deriv_right (m := 1) le_rfl).deriv_right (m := 0) (by decide)).tendsto_apply
    tendsto_const_nhds).eventually (gt_mem_nhds (b.concave_zero t f))

/-- Supported facets have expanding transport derivative near the pin. -/
lemma expand {a : ι → ℝ} {x y : ι → V 3}
    (hx : Tendsto (fun i => (a i, x i)) F (𝓝 (t, m.s.pin t)))
    (hy : Tendsto (fun i => (a i, y i)) F (𝓝 (t, m.s.pin t))) :
    ∀ᶠ i in F, rad (x i) = 1 → rad (y i) = 1 →
      ∀ f, m.Active f (a i) (x i) (y i) →
        dist (m.r (a i, x i)) (m.r (a i, y i)) / 2 ≤
          m.df f (a i, x i) - m.df f (a i, y i) := by
  have h := (b.cd_r (q := (t, m.s.pin t)) (b.pin t)).continuousAt.tendsto
  rw [b.rp] at h
  filter_upwards [((h.comp hx).prodMk_nhds (h.comp hy)).eventually b.contract] with
    i hi u v f hf
  rw [hf.2]
  unfold l
  simp only [Function.comp_apply] at hi
  rarith [hi (b.rr u) (b.rr v)]

private lemma sep_ev (q : Q) (hq : rad q.2 = 1) (f) :
    ∀ᶠ p : ℝ × Q in (𝓝[>] 0) ×ˢ 𝓝 q,
      rad p.2.2 = 1 → p.2.2 ≠ m.s.pin p.2.1 → m.Active f p.2.1 p.2.2 (m.s.pin p.2.1) →
        m.σ₀ f p.1 (p.2.1, m.s.pin p.2.1) < m.σ₀ f p.1 p.2 := by
  rcases q with ⟨t, x⟩
  let F := (𝓝[>] (0:ℝ)) ×ˢ 𝓝 (t, x)
  have X : Tendsto Prod.snd F (𝓝 (t, x)) := tendsto_snd
  have C : Tendsto Prod.fst F (𝓝[>] 0) := tendsto_fst
  have Y := b.send_pin X.fst_nhds
  by_cases he : x = m.s.pin t
  · subst x
    filter_upwards [b.expand (a := fun p => p.2.1) (x := fun p => p.2.2) X Y,
      C.eventually (show ∀ᶠ c : ℝ in 𝓝[>] 0, 0 < c from self_mem_nhdsWithin)] with
      p hp hc hx hn hf
    have g := le_trans (by positivity) (hp hx (b.pin _) f hf)
    rw [b.σ_eq (b.pin _), b.gauge.zero, b.σ_eq hx]
    rarith [hc * g, b.gauge.neg p.2 hx hn]
  · have send (q : Q) (hq : rad q.2 = 1) :=
      b.tends_σ (b.conv₀ F hq) (C.mono_right nhdsWithin_le_nhds) f
    have ht := ((send (t, m.s.pin t) (b.pin t)).tendsto_apply Y).eventually_lt
      ((send (t, x) hq).tendsto_apply X) (by
        rw [b.σ_eq (b.pin _), b.gauge.zero, b.σ_eq hq]
        rarith [b.gauge.neg _ hq he])
    exact ht.mono fun _ hp _ _ _ => hp

lemma exists_good : ∃ c, m.Good c := by
  have h : ∀ᶠ c : ℝ in 𝓝[>] 0, ∀ t ∈ Icc (-m.B) 0, ∀ f,
      deriv (deriv (m.P₀ f c (t, m.s.pin t))) 0 < 0 :=
    isCompact_Icc.eventually_all fun t _ => eventually_all.mpr (b.concave_ev t)
  have g : ∀ᶠ c : ℝ in 𝓝[>] 0, ∀ q ∈ Icc (-m.B) 0 ×ˢ {x | rad x = 1}, ∀ f,
      rad q.2 = 1 → q.2 ≠ m.s.pin q.1 → m.Active f q.1 q.2 (m.s.pin q.1) →
        m.σ₀ f c (q.1, m.s.pin q.1) < m.σ₀ f c q :=
    (isCompact_Icc.prod (isCompact_rad_eq 1)).eventually_all fun q hq =>
      eventually_all.mpr (b.sep_ev q hq.2)
  obtain ⟨c, hc, gc, cp⟩ := (h.and (g.and
    (show ∀ᶠ c : ℝ in 𝓝[>] 0, 0 < c from self_mem_nhdsWithin))).exists
  exact ⟨c, b, cp, fun ht => hc _ ht, fun {t} ht f {x} hx => gc (t, x) ⟨ht, hx⟩ f hx⟩

end Base

namespace Good

variable {c : ℝ} (b : m.Good c) {h : ι → RadGraph} {g : ι → Met}
include b

private lemma order_pin (a : Base.Converges m F h g (t, m.s.pin t)) (f)
    {u : ι → ℝ} {x y : ι → V 3}
    (hx : Tendsto (fun i => (u i, x i)) F (𝓝 (t, m.s.pin t)))
    (hy : Tendsto (fun i => (u i, y i)) F (𝓝 (t, m.s.pin t))) :
    ∀ᶠ i in F, rad (x i) = 1 → rad (y i) = 1 →
      m.Active f (u i) (x i) (y i) →
        m.σ (h i) (g i) f c (u i, y i) ≤ m.σ (h i) (g i) f c (u i, x i) := by
  -- In right-label variables, after subtracting c times df the
  -- limiting coefficient has a local minimum.
  let lift (p : Q) := (p.1, φ m.s.B (p.1, angle p.2))
  have hr p : rad (lift p).2 = 1 := b.field.rad_φ trivial (rad_angle _)
  have el : lift (t, m.s.src) = (t, m.s.pin t) := by
    simp only [lift, angle_eq b.src]
    rfl
  have cd : ContDiffAt ℝ 1 lift (t, m.s.src) :=
    contDiffAt_fst.prodMk
      (((b.field.cd_φ trivial (rad_angle _)).of_le (show (1 : ℕ∞ω) ≤ 3 by decide)).comp (t, m.s.src)
      (contDiffAt_fst.prodMk ((contDiffAt_angle
        (rad_pos_iff.mp (b.src.symm ▸ zero_lt_one))).comp (t, m.s.src) contDiffAt_snd)))
  have hd : ContDiffAt ℝ 3 (m.df f) (t, m.s.pin t) :=
    ((sign f.2).contDiff.contDiffAt.comp _ (b.cd_r a.rad)).sub
      ((sign f.1).contDiff.contDiffAt.comp _ (b.cd_l a.rad))
  let U (r : RadGraph) (g : Met) p := m.σ r g f c p - c * m.df f p
  have k : TendsCAt 1 F (fun i => U (h i) (g i)) (U m.s.Γ m.s.g) (lift (t, m.s.src)) := by
    rw [el]
    exact (b.tends_σ a tendsto_const_nhds f).sub
      ((contDiffAt_const.mul (hd.of_le (by decide))).tendsCAt)
  have H := cd.tendsCAt.andThen k
  have gmin : IsLocalMin (fun p => U m.s.Γ m.s.g (lift p)) (t, m.s.src) :=
    .of_forall fun p => by
      change m.σ₀ f c _ - _ ≤ m.σ₀ f c _ - _
      rw [el, b.σ_eq a.rad, b.gauge.zero, b.σ_eq (hr p)]
      rarith [b.gauge.nonpos _ (hr p)]
  have e := gmin.fderiv_eq_zero
  obtain ⟨R, hR, w⟩ := H.approximatesLinear (half_pos b.amp)
  let r (p : Q) := (p.1, m.r p)
  have hrr : Tendsto r (𝓝 (t, m.s.pin t)) (𝓝 (t, m.s.src)) := by
    rw [← b.rp t]
    exact continuous_fst.continuousAt.tendsto.prodMk_nhds (b.cd_r a.rad).continuousAt.tendsto
  have er (p) (hp : rad p.2 = 1) : lift (r p) = p := by
    dsimp [lift, r]; rw [angle_eq (b.rr hp)]
    exact Prod.ext rfl (b.field.φ_label trivial hp)
  have nb := Metric.closedBall_mem_nhds (t, m.s.src) hR
  filter_upwards [b.expand hx hy, w, (hrr.comp hx).eventually nb,
    (hrr.comp hy).eventually nb] with i he wi xi yi xr yr hf
  have ai := wi (r (u i, x i)) xi (r (u i, y i)) yi
  rw [e, zero_apply, sub_zero, er _ yr, er _ xr, Real.norm_eq_abs, ← dist_eq_norm,
    Prod.dist_eq] at ai
  dsimp only [U, r] at ai
  rw [dist_self, max_eq_right dist_nonneg, dist_comm] at ai
  rarith [(abs_le.mp ai).2, b.amp * he xr yr f hf]

lemma estimate_pin (ht : t ∈ Icc (-m.B) 0)
    (a : Base.Converges m F h g (t, m.s.pin t)) (f)
    {q : ι → Q} (hq : Tendsto q F (𝓝 (t, m.s.pin t)))
    (hn : ∀ᶠ i in F, speed (g i) ((h i).jet (q i)) = 0)
    {z : ι → ℝ} (hz : Tendsto z F (𝓝 0)) :
    ∀ᶠ i in F, m.P (h i) (g i) f c (q i) (z i) ≤ m.σ (h i) (g i) f c (q i) * z i := by
  filter_upwards [hn, quad (b.tends_P_slice a (c := c) tendsto_const_nhds f hq) hz
    (half_pos (neg_pos.mpr (b.concave ht f)))] with i hi hp
  rw [m.P_zero _ _ _ _ _ hi] at hp
  unfold σ
  rarith [(abs_le.mp hp).2]

variable [NeBot F]

private lemma active_limit (hx0 : rad x = 1) (hy0 : rad y = 1) (f)
    {u : ι → ℝ} {X Y : ι → V 3}
    (hx : Tendsto (fun i => (u i, X i)) F (𝓝 (t, x)))
    (hy : Tendsto (fun i => (u i, Y i)) F (𝓝 (t, y)))
    (ha : ∀ᶠ i in F, m.Active f (u i) (X i) (Y i)) :
    m.Active f t x y := by
  have l := ((b.cd_l (q := (t, x)) hx0).continuousAt.tendsto.comp hx).dist
    ((b.cd_l (q := (t, y)) hy0).continuousAt.tendsto.comp hy)
  have r := ((b.cd_r (q := (t, x)) hx0).continuousAt.tendsto.comp hx).dist
    ((b.cd_r (q := (t, y)) hy0).continuousAt.tendsto.comp hy)
  have u' : Tendsto u F (𝓝 t) := hx.fst_nhds
  constructor
  · exact tendsto_nhds_unique_of_eventuallyEq
      (((b.cd_facet (q := (t, x)) hx0 f).continuousAt.tendsto.comp hx).sub
        ((b.cd_facet (q := (t, y)) hy0 f).continuousAt.tendsto.comp hy))
      ((u'.neg.mul l).add ((tendsto_const_nhds.add u').mul r)) (ha.mono fun _ h => h.1)
  · exact tendsto_nhds_unique_of_eventuallyEq
      (((b.cont_df (q := (t, x)) hx0 f).tendsto.comp hx).sub
        ((b.cont_df (q := (t, y)) hy0 f).tendsto.comp hy))
      (r.sub l) (ha.mono fun _ h => h.2)

/-- A common linear upper bound for negative height here and
for heights near the pin (combined with `estimate_pin`). -/
lemma estimate (ht : t ∈ Icc (-m.B) 0)
    (ax : Base.Converges m F h g (t, x))
    (ay : Base.Converges m F h g (t, m.s.pin t)) (f)
    {u : ι → ℝ} {X Y : ι → V 3}
    (hx : Tendsto (fun i => (u i, X i)) F (𝓝 (t, x)))
    (hy : Tendsto (fun i => (u i, Y i)) F (𝓝 (t, m.s.pin t)))
    (hn : ∀ᶠ i in F, speed (g i) ((h i).jet (u i, X i)) = 0)
    (ha : ∀ᶠ i in F, m.Active f (u i) (X i) (Y i))
    {z : ι → ℝ} (hz : Tendsto z F (𝓝 0)) :
    ∀ᶠ i in F, rad (X i) = 1 → rad (Y i) = 1 → z i ≤ 0 →
      m.P (h i) (g i) f c (u i, X i) (z i) ≤ m.σ (h i) (g i) f c (u i, Y i) * z i := by
  by_cases e : x = m.s.pin t
  · subst x
    filter_upwards [b.order_pin ax f hx hy, ha, b.estimate_pin ht ax f hx hn hz]
      with i ho a p rx ry hz
    exact p.trans (mul_le_mul_of_nonpos_right (ho rx ry a) hz)
  have hs := b.sep ht f ax.rad e (b.active_limit ax.rad ay.rad f hx hy ha)
  let K := deriv (deriv (m.P₀ f c (t, x))) 0 / 2 + 1
  have cmp := ((b.tends_σ ay tendsto_const_nhds f).tendsto_apply hy).eventually_lt
    (((b.tends_σ ax tendsto_const_nhds f).tendsto_apply hx).add (hz.const_mul K))
    (by simpa only [mul_zero, add_zero] using hs)
  filter_upwards [cmp, hn, quad (b.tends_P_slice ax (c := c) tendsto_const_nhds f hx) hz
    zero_lt_one] with i cmpi hi hp _ _ hz
  rw [m.P_zero _ _ _ _ _ hi] at hp
  dsimp [K, σ] at cmpi ⊢
  rarith [(abs_le.mp hp).2, cmpi * hz]

end Good

/-! ## The varying height coordinate

We also use a reweighted height function for a fixed facet. We record
the geometric differential identity expressing its derivative via
the radial conormal.
-/

open RadGraph

variable (m) (h : RadGraph)

def disc (p : V 4) := m.L (base p)^2 - 4 * m.D (base p) * h.gap p

def height (p : V 4) : ℝ := 2 * h.gap p / (m.L (base p) + Real.sqrt (m.disc h p))

def wt (c : ℝ) (f : Face) (p : V 4) : ℝ := Real.exp (-c * m.facet f (base p))

def w (c : ℝ) (f : Face) (p : V 4) := m.height h p * m.wt c f p

variable {m h}

namespace Base

variable (b : m.Base) {p : V 4}
include b

section
omit [SpeedAPI]

lemma L_pos : 0 < m.L q := b.gauge.pos q

lemma denom_pos : 0 < m.L (base p) + Real.sqrt (m.disc h p) :=
  add_pos_of_pos_of_nonneg b.L_pos (Real.sqrt_nonneg _)

lemma height_nonneg (hg : 0 ≤ h.gap p) : 0 ≤ m.height h p :=
  div_nonneg (by positivity) b.denom_pos.le

lemma R_height (hd : 0 ≤ m.disc h p) :
    m.R h (base p) (m.height h p) = rad (sp p) := by
  have e := Real.sq_sqrt hd
  have hx := (b.denom_pos (p := p) (h := h)).ne'
  unfold R height Aj.sheet
  field_simp
  unfold disc gap at e ⊢
  rarith [e * (rad (sp p) - h.r (base p))]

lemma vertical_height (hd : 0 < m.disc h p) :
    0 < m.vertical (base p) (m.height h p) := by
  refine (Real.sqrt_pos.mpr hd).trans_eq ?_
  have e := Real.sq_sqrt hd.le
  have hx := (b.denom_pos (p := p) (h := h)).ne'
  unfold vertical height
  field_simp
  unfold disc at e ⊢
  rarith [e]

lemma L_diff (q) : DifferentiableAt ℝ m.L q := b.gauge.L_cd.differentiable (by decide) _
lemma D_diff (q) : DifferentiableAt ℝ m.D q := b.gauge.D_cd.differentiable (by decide) _

omit b in
lemma diff_gap (hp : sp p ≠ 0) (hc : DifferentiableAt ℝ h.r (base p)) :
    DifferentiableAt ℝ h.gap p :=
  ((differentiableAt_rad hp).comp _ (txCLE 3).symm.differentiableAt.snd).sub
    (hc.comp _ ((cd_base hp).differentiableAt one_ne_zero))

lemma diff_disc (hp : sp p ≠ 0) (hc : DifferentiableAt ℝ h.r (base p)) :
    DifferentiableAt ℝ (m.disc h) p :=
  let u := (cd_base hp).differentiableAt one_ne_zero
  (((b.L_diff _).comp p u).pow 2).sub
    ((((b.D_diff _).comp p u).const_mul _).mul (diff_gap hp hc))

lemma height_cont (hp : sp p ≠ 0) (hc : DifferentiableAt ℝ h.r (base p)) :
    ContinuousAt (m.height h) p :=
  (continuousAt_const.mul (diff_gap hp hc).continuousAt).div
    ((((b.L_diff _).comp p ((cd_base hp).differentiableAt one_ne_zero)).continuousAt).add
      (b.diff_disc hp hc).continuousAt.sqrt) b.denom_pos.ne'

lemma height_diff (hp : sp p ≠ 0) (hc : DifferentiableAt ℝ h.r (base p))
    (hd : 0 < m.disc h p) : DifferentiableAt ℝ (m.height h) p := by
  have G := ((b.L_diff _).comp p ((cd_base hp).differentiableAt one_ne_zero)).add
    ((b.diff_disc hp hc).sqrt hd.ne')
  have A := ((diff_gap hp hc).const_mul 2)
  unfold height
  simp only [div_eq_mul_inv]
  exact A.mul (G.inv (by exact b.denom_pos.ne'))

lemma height_formula (hp : sp p ≠ 0) (hc : DifferentiableAt ℝ h.r (base p))
    (hd : 0 < m.disc h p) (v : V 4) :
    m.vertical (base p) (m.height h p) * fderiv ℝ (m.height h) p v =
      fderiv ℝ (fun p => rad (sp p)) p v -
        m.slope₀ h (base p) (m.height h p) (fderiv ℝ base p v) := by
  have B := ((cd_base hp).differentiableAt one_ne_zero).hasFDerivAt
  have L := (b.L_diff _).hasFDerivAt.comp p B
  have D := (b.D_diff _).hasFDerivAt.comp p B
  have Z := (b.height_diff hp hc hd).hasFDerivAt.neg
  have e : (fun p => rad (sp p)) =ᶠ[𝓝 p] fun p => m.R h (base p) (m.height h p) :=
    ((b.diff_disc hp hc).continuousAt.eventually (lt_mem_nhds hd)).mono
      fun _ h => (b.R_height h.le).symm
  rw [(((hc.hasFDerivAt.comp p B).sub (Z.mul L)).sub
    ((Z.pow 2).mul D) |>.congr_of_eventuallyEq e).fderiv]
  simp [slope₀, vertical]
  rarith

end

lemma w_diff (hp : sp p ≠ 0) (hc : DifferentiableAt ℝ h.r (base p))
    (hd : 0 < m.disc h p) (c f) : DifferentiableAt ℝ (m.w h c f) p :=
  have hr : rad (base p).2 = 1 := rad_angle _
  (b.height_diff hp hc hd).mul
    ((((b.cd_facet hr f).differentiableAt (by decide)).comp p
      ((cd_base hp).differentiableAt one_ne_zero)).const_mul (-c)).exp

lemma w_formula (hp : sp p ≠ 0) (hc : DifferentiableAt ℝ h.r (base p))
    (hd : 0 < m.disc h p) (c f) (v : V 4) :
    m.vertical (base p) (m.height h p) * fderiv ℝ (m.w h c f) p v =
      m.wt c f p * (normal (base p).2 (rad (sp p))
        (m.slope h f c (base p) (m.height h p)) ⬝ᵥ v) := by
  have hr : rad (base p).2 = 1 := rad_angle _
  have B := ((cd_base hp).differentiableAt one_ne_zero).hasFDerivAt
  have M := (((b.cd_facet hr f).differentiableAt (by decide)).hasFDerivAt.comp p B).const_mul (-c)
  have Z := (b.height_diff hp hc hd).hasFDerivAt
  have ew := (Z.mul M.exp).fderiv
  change fderiv ℝ (m.w h c f) p = _ at ew
  rw [normal_eq _ (rad_pos_iff.mpr hp), place_base, ew]
  simp [slope, wt]
  rarith [b.height_formula hp hc hd v * Real.exp (-(c * m.facet f (base p)))]

end Base
end Block

end
end

/-!
## The comparison test on a block

Using the modulated speed comparison, we give
a single-block path inequality, stable when the metrics, horizon,
etc. are in suitable neighborhoods of the station data.

We use this in comparing two horizons, allowing different metrics.
The paths are:

* a generator of the first horizon;
* the timelike anchor for the second metric.

Our signed height coordinate z vanishes on the second horizon and is
negative on the pre side. We compare the two z's in a separation test:
`z(Y) exp(c d) + r z(X) ≥ 0`, with X the generator, Y the
anchor, d the modulation distance between their angles. Here r
is an increasing nonnegative function of time. The weight
exp(c d) applied to the anchor term is crucial in the neutral
situation (the rates in the two differential inequalities may
otherwise fail to have any ordering).

Using the quadratic margin of the gauged residual, the transport
expansion near the pin, and the strict transverse rate away from
the pin, we can propagate this test. We can take r' of the order
of the margin of timelikeness of the anchor. With nonintegrable
margin this will give windows over which r can become arbitrarily
large, allowing us to establish continuity.
-/

set_option autoImplicit false
noncomputable section

open _root_.Filter Set
open scoped Matrix.Norms.Elementwise ContDiff Topology
open scoped FastInstances FastInstances.Elementwise

@[expose] public section

section
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Differentiability and approximation on K. -/
def Near (ε : ℝ) (k : ℕ) (f g : E → F) (K : Set E) : Prop :=
  ∀ x ∈ K, ContDiffAt ℝ k f x ∧ ∀ j : ℕ, j ≤ k →
    dist (iteratedFDeriv ℝ j f x) (iteratedFDeriv ℝ j g x) ≤ ε

variable {ι : Type} {l : Filter ι} {k : ℕ} {f : ι → E → F} {g : E → F}

lemma near_tends {ε : ι → ℝ} {K : ι → Set E}
    (he : Tendsto ε l (𝓝 0)) (h : ∀ᶠ i in l, Near (ε i) k (f i) g (K i))
    {x : E} (hx : ∀ᶠ p in l ×ˢ 𝓝 x, p.2 ∈ K p.1) (hg : ContDiffAt ℝ k g x) :
    TendsCAt k l f g x := by
  refine ⟨hg, ?_, ?_⟩
  · intro j hj _
    filter_upwards [tendsto_fst.eventually h, hx] with p hp px using (hp _ px).1.of_le hj
  intro j hj
  apply ((hg.continuousAt_iteratedFDeriv hj).tendsto.comp tendsto_snd).congr_dist
  refine squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ (he.comp tendsto_fst)
  filter_upwards [tendsto_fst.eventually h, hx] with p hp px
  simpa only [dist_comm, Function.comp_apply] using (hp _ px).2 j (Nat.cast_le.mp hj)

lemma ev_near {K : Set E} (h : ∀ x ∈ K, TendsCAt k l f g x)
    (hc : IsCompact K) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ i in l, Near ε k (f i) g K := by
  unfold Near
  refine hc.eventually_all fun x hx => ?_
  have t := h x hx
  refine (t.eventually_contDiffAt le_rfl (by simp)).and ?_
  apply (eventually_all_finite (finite_le_nat k)).mpr
  intro j hj
  have k' : (j : ℕ∞ω) ≤ k := Nat.cast_le.mpr hj
  have a := t.tendsto_jet j k'
  have b := (t.contDiffAt.continuousAt_iteratedFDeriv k').tendsto.comp
    (tendsto_snd (f := l))
  exact ((a.dist b).eventually (gt_mem_nhds (by simpa using he))).mono fun _ h => h.le

end

namespace Block

open World RadGraph
variable (m : Block) (c : ℝ)

def window := Icc (-m.B) 0

def hBox (o : ℝ) :=
  Icc (-m.B-1) (o/2) ×ˢ (Metric.closedBall (0 : V 3) 2)

def gBox :=
  Set.image (txCLE 3) (m.hBox 2)

def th (p : V 4) := (base p).2

/-- The test. -/
def test (h : RadGraph) (r : ℝ) (x y : V 4) : Prop :=
  0 ≤ m.height h y * Real.exp (c * m.d (x 0) (th x) (th y)) + r * m.height h x

/-- Single-block metric and profile. -/
structure Valid (o δ : ℝ) (h : RadGraph) (g : Met) : Prop where
  near_h : Near δ 3 h.r m.s.Γ.r (m.hBox o)
  near_g : Near δ 2 g m.s.g m.gBox
  reg {t x} : t ∈ m.window → rad x = 1 → DifferentiableAt ℝ h.r (t, x)
  null {t x} : t ∈ m.window → rad x = 1 → speed g (h.jet (t, x)) = 0
  sliced : ∀ p, Sliced (g p)

structure Pair (δ : ℝ) (x y : V 4) : Prop where
  x_mem : x ∈ chamber m.window
  y_mem : y ∈ chamber m.window
  time : y 0 = x 0
  gap : |m.s.Γ.gap x| ≤ δ
  anchor : dist (sp y) (sp (m.s.pinPt (y 0))) ≤ δ

structure Motion (δ : ℝ) (g : Met) (x y vx vy : V 4) (r μ : ℝ) : Prop where
  vx_time : vx 0 = 1
  vy_time : vy 0 = 1
  r_nn : 0 ≤ r
  μ_pos : 0 < μ
  x : r * bil (g x) vx vx ≤ δ * μ
  y : bil (g y) vy vy ≤ -μ

/-- Stability inequalities at contact and rough bound. -/
structure TestAt (δ : ℝ) (h : RadGraph) (g : Met) (x y : V 4) (f : Face) : Prop where
  dx : DifferentiableAt ℝ (m.w h c f) x
  dy : DifferentiableAt ℝ (m.w h c f) y
  bound {r : ℝ} : 0 ≤ m.w h c f y + r * m.w h c f x → -1 ≤ r * h.gap x
  pos {vx vy : V 4} {r μ : ℝ} :
    Motion δ g x y vx vy r μ → m.height h x ≤ 0 →
    m.w h c f y + r * m.w h c f x = 0 →
    0 < fderiv ℝ (m.w h c f) y vy +
      (μ * m.w h c f x + r * fderiv ℝ (m.w h c f) x vx)

structure Stable (o δ : ℝ) : Prop extends Good m c where
  threshold : 0 < δ
  cert {h : RadGraph} {g : Met} {x y : V 4} {f : Face} :
    m.Valid o δ h g → m.Pair δ x y → m.Active f (x 0) (th x) (th y) →
    m.TestAt c δ h g x y f

end Block
end

namespace Block
open World RadGraph

open _root_.Matrix

/-- Compressed support inequality allowing slightly acausal vectors. -/
def factor (m : Mat 4 4) (x : V 3) (r : ℝ) (j : Slope) :=
  (m⁻¹ *ᵥ cov x r j (speedAt m x r j)) 0

lemma normal_le [SpeedAPI] {m : Mat 4 4} (hs : Sliced m)
    (x) {r} (hr : 0 < r) (j) {v} (hv : v 0 = 1) :
    -speedAt m x r j - factor m x r j * bil m v v / 2 ≤ normal x r j ⬝ᵥ v := by
  have o := optimalAt hs x hr j
  have hnn : let s := v - velocityAt m x r j; 0 ≤ bil m s s := by
    dsimp
    by_cases e : v - velocityAt m x r j = 0
    · rw [e, bil_zero_left]
    · exact (hs.bil_pos (by rw [Pi.sub_apply, hv, o.time, sub_self]) e).le
  dsimp at hnn
  rw [bil_sub_self hs.isSymm, o.null] at hnn
  have e := bil_raise_right hs.det_ne v (cov x r j (speedAt m x r j))
  rw [o.raise, bil_smul_right] at e
  change factor m x r j * _ = _ at e
  rw [cov, sub_dotProduct, neg_dotProduct, smul_dotProduct, single_dotProduct,
    smul_eq_mul, hv] at e
  have hp : 0 < factor m x r j := o.pos
  rarith [hp * hnn, e]

variable {m : Block} {c o : ℝ} {h : RadGraph} {g : Met}

def jAt (m : Block) (h : RadGraph) (c : ℝ) (f : Face) (p) :=
  m.slope h f c (base p) (m.height h p)

def vAt (m : Block) (h : RadGraph) (p) :=
  m.vertical (base p) (m.height h p)

def fee (m : Block) (h : RadGraph) (g : Met) (c : ℝ) (f : Face) (p) :=
  m.wt c f p * factor (g p) (th p) (rad (sp p)) (m.jAt h c f p) / (2*m.vAt h p)

lemma deriv_bound [SpeedAPI] (b : m.Good c) {f p}
    (hp : sp p ≠ 0) (hc : DifferentiableAt ℝ h.r (base p))
    (hd : 0 < m.disc h p) (hs : Sliced (g p))
    {σ : ℝ} (hP : m.P h g f c (base p) (m.height h p) ≤ σ * m.height h p)
    {v : V 4} (hv : v 0 = 1) :
    -σ * m.w h c f p - m.fee h g c f p * bil (g p) v v ≤ fderiv ℝ (m.w h c f) p v := by
  have hn := normal_le hs (th p) (rad_pos_iff.mpr hp) (m.jAt h c f p) hv
  have hv : 0 < m.vAt h p := b.vertical_height hd
  have hw : 0 < m.wt c f p := Real.exp_pos _
  have he : (m.vAt h p) * fderiv ℝ (m.w h c f) p v =
      m.wt c f p * (normal (th p) (rad (sp p)) (m.jAt h c f p) ⬝ᵥ v) :=
    b.w_formula hp hc hd c f v
  rw [P, b.R_height hd.le, speed, place_base] at hP
  have H : speedAt (g p) (th p) (rad (sp p)) (m.jAt h c f p) ≤
      σ * m.height h p * m.vAt h p := (div_le_iff₀ hv).mp hP
  have e : m.fee h g c f p * (2*m.vAt h p) =
      m.wt c f p * factor (g p) (th p) (rad (sp p)) (m.jAt h c f p) :=
    div_mul_cancel₀ _ (by positivity)
  apply le_of_mul_le_mul_left _ hv
  rw [he, w]
  rarith [hw * hn, hw * H, e * bil (g p) v v]

lemma near_box (ho : 0 < o) {t x} (ht : t ∈ m.window) (hx : rad x < 2) :
    m.hBox o ∈ 𝓝 (t, x) :=
  prod_mem_nhds (Icc_mem_nhds (by rarith [ht.1]) (by rarith [ht.2, ho]))
    (Metric.closedBall_mem_nhds_of_mem (by
      rw [Metric.mem_ball, dist_zero_right]; exact (norm_le_rad _).trans_lt hx))

lemma near_box' {p} (hp : p ∈ chamber m.window) : m.gBox ∈ 𝓝 p :=
  ((txCLE 3).symm.continuous.continuousAt.eventually
    (near_box zero_lt_two hp.1 (hp.2.2.trans_lt (by norm_num [stop])))).mono fun z hz =>
      ⟨_, hz, (txCLE 3).apply_symm_apply z⟩

public lemma chamber_sp {I} {p} (hp : p ∈ chamber I) : sp p ≠ 0 :=
  rad_pos_iff.mp (rim_pos.trans_le hp.2.1)

public lemma compact_chamber {I : Set ℝ} (h : IsCompact I) : IsCompact (chamber I) := by
  change IsCompact ((txCLE 3).symm ⁻¹' (I ×ˢ annulus))
  exact ((txCLE 3).symm.toHomeomorph.isCompact_preimage).mpr (h.prod isCompact_annulus)

/-- Weight relating w to radial gap. -/
def κ (m : Block) (h : RadGraph) (c : ℝ) (f : Face) (p : V 4) :=
  2 * m.wt c f p / (m.L (base p) + Real.sqrt (m.disc h p))

lemma wt_pos (m : Block) (c f p) : 0 < m.wt c f p := Real.exp_pos _
lemma w_gap (m : Block) (h c f p) : m.w h c f p = m.κ h c f p * h.gap p := by
  unfold w height κ; ring

open _root_.Filter
variable {ι : Type} {F : Filter ι}

structure Moment (m : Block) (c : ℝ) (f : Face) (F : Filter ι)
    (H : ι → RadGraph) (G : ι → Met) (P : ι → V 4) (p : V 4) : Prop where
  base_t : Tendsto (fun i => base (P i)) F (𝓝 (base p))
  conv : Base.Converges m F H G (base p)
  pos : ∀ᶠ i in F, 0 < m.disc (H i) (P i)
  ht : Tendsto (fun i => m.height (H i) (P i)) F (𝓝 0)
  w : Tendsto (fun i => m.w (H i) c f (P i)) F (𝓝 0)
  fee : ∃ a > 0, Tendsto (fun i => m.fee (H i) (G i) c f (P i)) F (𝓝 a)
  κ : ∃ a > 0, Tendsto (fun i => m.κ (H i) c f (P i)) F (𝓝 a)

lemma factor_cd [SpeedAPI] {m : Mat 4 4} (hs : Sliced m)
    {x : V 3} (hx : x ≠ 0) {r} (hr : 0 < r) (j) :
    ContinuousAt (fun p => factor p.1 p.2.1 p.2.2.1 p.2.2.2) (m, x, r, j) := by
  have a := (normal_cd (k := 0) hx hr j).continuousAt.comp (f := Prod.snd) (x := (m, x, r, j))
    (continuousAt_snd (p := (m, x, r, j)))
  have b := (speedAt_cd (k := 0) bot_le hs hx hr j).continuousAt
  have h := a.neg.sub (b.smul (continuousAt_const (y := (Pi.single 0 1 : V 4))))
  exact (tendsto_pi_nhds.mp
    (((continuousAt_fst (p := (m, x, r, j))).tendsto.matrix_inv hs.det_ne).matrix_mulVec h)) 0

variable [SpeedAPI] (b : m.Good c) {H : ι → RadGraph} {G : ι → Met} {δ : ι → ℝ}

include b

lemma moment (ho : 0 < o) (he : Tendsto δ F (𝓝 0))
    (hv : ∀ᶠ i in F, m.Valid o (δ i) (H i) (G i))
    {P : ι → V 4} {p} (tp : Tendsto P F (𝓝 p))
    (hp : p ∈ chamber m.window) (hz : m.s.Γ.gap p = 0) (f) :
    Moment m c f F H G P p := by
  obtain ⟨k, hk⟩ := b.scene
  have hr : rad (base p).2 = 1 := rad_angle _
  have ep : place (base p) (m.s.Γ.r (base p)) = p := by
    rw [← sub_eq_zero.mp hz, place_base]
  have tp' := ((cd_base (k := 0) (chamber_sp hp)).continuousAt.tendsto.comp tp)
  have cg := near_tends he (hv.mono fun _ h => h.near_g)
    (tendsto_snd.eventually (near_box' hp))
    (hk.g_cd.contDiffAt.of_le (by exact_mod_cast show 2 ≤ k+10 by omega))
  have cv : Base.Converges m F H G (base p) :=
    ⟨hr, near_tends he (hv.mono fun _ h => h.near_h)
      (tendsto_snd.eventually (near_box ho hp.1 (hr.trans_lt (by norm_num))))
      (hk.Γ_cd.contDiffAt.of_le (by exact_mod_cast show 3 ≤ k+10 by omega)),
      by rw [ep]; exact cg⟩
  have d := (b.D_diff _).continuousAt.tendsto.comp tp'
  have l := (b.L_diff _).continuousAt.tendsto.comp tp'
  have trad : Tendsto (fun i => rad (sp (P i))) F (𝓝 (rad (sp p))) :=
    continuous_rad.continuousAt.tendsto.comp
      ((txCLE 3).symm.continuous.snd.continuousAt.tendsto.comp tp)
  have gap : Tendsto (fun i => (H i).gap (P i)) F (𝓝 0) := by
    rw [← hz]; exact trad.sub (cv.r.tendsto_apply tp')
  have disc : Tendsto (fun i => m.disc (H i) (P i)) F (𝓝 (m.L (base p)^2)) := by
    simpa only [mul_zero, sub_zero] using! (l.pow 2).sub ((d.const_mul 4).mul gap)
  have den := l.add disc.sqrt
  have hl := b.gauge.pos (base p)
  have pos := add_pos_of_pos_of_nonneg hl (Real.sqrt_nonneg (m.L (base p)^2))
  have ht : Tendsto (fun i => m.height (H i) (P i)) F (𝓝 0) := by
    simpa only [mul_zero, zero_div] using! (gap.const_mul 2).div den pos.ne'
  have wt : Tendsto (fun i => m.wt c f (P i)) F (𝓝 (m.wt c f p)) :=
    Real.continuous_exp.continuousAt.tendsto.comp
      (((b.cd_facet hr f).continuousAt.tendsto.comp tp').const_mul _)
  have w := ht.mul wt
  rw [zero_mul] at w
  refine ⟨tp', cv, disc.eventually (lt_mem_nhds (pow_pos hl 2)), ht, w,?_,
    _, div_pos (mul_pos zero_lt_two (m.wt_pos c f p)) pos, (wt.const_mul 2).div den pos.ne'⟩
  have vert := (b.tends_vertical F (base p)).tendsto_apply (tp'.prodMk_nhds ht)
  have hv : 0 < m.vertical (base p) 0 := by rwa [vertical_zero]
  have j := (b.tends_slope cv (c := c) tendsto_const_nhds f).tendsto_apply
    (tp'.prodMk_nhds ht)
  have nx := rad_pos_iff.mp (hr.symm ▸ zero_lt_one)
  have rp := rad_pos_iff.mpr (chamber_sp hp)
  have k := (factor_cd (hk.sliced p) nx rp _).tendsto.comp <|
    (cg.tendsto_apply tp).prodMk_nhds (tp'.snd_nhds.prodMk_nhds (trad.prodMk_nhds j))
  have h := (wt.mul k).div (vert.const_mul 2) (mul_pos zero_lt_two hv).ne'
  refine ⟨_, div_pos (mul_pos (m.wt_pos c f p) ?_) (mul_pos zero_lt_two hv), h⟩
  exact (optimalAt (hk.sliced p) _ rp _).pos

variable [NeBot F]

lemma test_limit (ho : 0 < o) (he : Tendsto δ F (𝓝 0))
    (hv : ∀ᶠ i in F, m.Valid o (δ i) (H i) (G i))
    {X Y : ι → V 4} {p q : V 4} (tp : Tendsto X F (𝓝 p)) (tq : Tendsto Y F (𝓝 q))
    (h : ∀ᶠ i in F, m.Pair (δ i) (X i) (Y i)) {f : Face}
    (ha : ∀ᶠ i in F, m.Active f (X i 0) (th (X i)) (th (Y i))) :
    ∀ᶠ i in F, m.TestAt c (δ i) (H i) (G i) (X i) (Y i) f := by
  obtain ⟨_, hk⟩ := b.scene
  have closed : IsClosed (chamber m.window) := (compact_chamber isCompact_Icc).isClosed
  have hp := closed.mem_of_tendsto tp (h.mono fun _ h => h.x_mem)
  have hq := closed.mem_of_tendsto tq (h.mono fun _ h => h.y_mem)
  have p0 : m.s.Γ.gap p = 0 := by
    have cp := (hk.reg.cd_gap (show p 0 ∈ (univ : Set ℝ) from trivial)
      (chamber_sp hp)).continuousAt
    exact abs_nonpos_iff.mp (le_of_tendsto_of_tendsto
      (cp.tendsto.comp tp).abs he (h.mono fun _ h => h.gap))
  have e : q 0 = p 0 := tendsto_nhds_unique_of_eventuallyEq
    (tendsto_pi_nhds.mp tq 0) (tendsto_pi_nhds.mp tp 0) (h.mono fun _ h => h.time)
  have ypin : q = m.s.pinPt (p 0) := by
    have ct := (hk.reg.cd_pt (t := q 0) trivial (b.pin (q 0))).continuousAt.tendsto.comp
      (b.send_pin (tendsto_pi_nhds.mp tq 0))
    have spc : Continuous sp := (txCLE 3).symm.continuous.snd
    have heq : sp q = sp (m.s.pinPt (q 0)) :=
      dist_le_zero.mp (le_of_tendsto_of_tendsto
        ((spc.continuousAt.tendsto.comp tq).dist (spc.continuousAt.tendsto.comp ct)) he
        (h.mono fun _ h => h.anchor))
    rw [← e]
    exact (txCLE 3).symm.injective (Prod.ext rfl heq)
  have q0 : m.s.Γ.gap q = 0 := by rw [ypin]; exact hk.gap_pinPt _
  have qb : base q = (p 0, m.s.pin (p 0)) := by
    rw [ypin]; exact hk.reg.base_pt trivial (b.pin _)
  have x := moment b ho he hv tp hp p0 f
  have y := moment b ho he hv tq hq q0 f
  have vy := y.conv
  rw [qb] at vy
  have ty := y.base_t
  rw [qb] at ty
  have ty' : Tendsto (fun i => (X i 0, th (Y i))) F _ :=
    (tendsto_pi_nhds.mp tp 0).prodMk_nhds ty.snd_nhds
  have yp := b.estimate_pin hp.1 vy f ty
    ((hv.and h).mono fun _ h => h.1.null h.2.y_mem.1 (rad_angle _)) y.ht
  have xp := b.estimate (u := fun i => X i 0) (X := fun i => th (X i)) (Y := fun i => th (Y i))
    hp.1 x.conv vy f x.base_t ty'
    ((hv.and h).mono fun _ h => h.1.null h.2.x_mem.1 (rad_angle _)) ha x.ht
  obtain ⟨a, ap, fa⟩ := x.fee
  obtain ⟨d, dp, fd⟩ := y.fee
  obtain ⟨k, kp, fk⟩ := x.κ
  filter_upwards [hv, h, x.pos, y.pos, xp, yp, fa.eventually (lt_mem_nhds ap),
    fd.eventually (lt_mem_nhds dp),
    (fa.mul he).eventually_lt (fd.add x.w) (by rw [mul_zero, add_zero]; exact dp),
    fk.eventually (lt_mem_nhds kp), y.w.eventually_lt fk kp] with i v hi dx dy
      px py posx posy slack pk small
  have nx := chamber_sp hi.x_mem
  have ny := chamber_sp hi.y_mem
  have cx := v.reg hi.x_mem.1 (rad_angle (sp (X i)))
  have cy := v.reg hi.y_mem.1 (rad_angle (sp (Y i)))
  refine ⟨b.w_diff nx cx dx c f, b.w_diff ny cy dy c f, ?_, ?_⟩
  · intro r hr
    rw [w_gap _ _ _ _ (X i)] at hr
    apply le_of_mul_le_mul_left _ pk
    rarith [small, hr]
  intro vx vy r μ mot nonpos eqn
  have iy := deriv_bound b ny cy dy (v.sliced _) py mot.vy_time
  have px' := px (rad_angle _) (rad_angle _) nonpos
  have eq : (X i 0, th (Y i)) = base (Y i) := Prod.ext hi.time.symm rfl
  rw [eq] at px'
  have ix := deriv_bound b nx cx dx (v.sliced _) px' mot.vx_time
  rarith [iy, ix * mot.r_nn, mot.x * posx, mot.y * posy,
    slack * mot.μ_pos, eqn * (m.σ (H i) (G i) f c (base (Y i)))]

public theorem Good.stable (ho : 0 < o) : ∃ δ, m.Stable c o δ := by
  let z (n : ℕ) := (n + 1 : ℝ)⁻¹
  suffices hy : ∀ᶠ n in atTop, ∀ f h g x y, m.Valid o (z n) h g → m.Pair (z n) x y →
      m.Active f (x 0) (th x) (th y) → m.TestAt c (z n) h g x y f by
    obtain ⟨n, hn⟩ := hy.exists
    exact ⟨z n, b, by unfold z; positivity, fun {_ _ _ _ _} => hn _ _ _ _ _⟩
  refine eventually_all.mpr fun f => ?_
  by_contra! hn
  have hbad : ∀ n : ℕ, ∃ k ≥ n, ∃ h g x y, m.Valid o (z k) h g ∧ m.Pair (z k) x y ∧
      m.Active f (x 0) (th x) (th y) ∧ ¬ m.TestAt c (z k) h g x y f :=
    frequently_atTop.mp hn
  choose k hk hbad using hbad
  choose h g x y hv hp ha hf using hbad
  have hc : IsCompact (chamber m.window) := compact_chamber isCompact_Icc
  obtain ⟨_, _, u, hu, t⟩ := (hc.prod hc).tendsto_subseq
    (x := fun n => (x n, y n)) (fun n => ⟨(hp n).x_mem, (hp n).y_mem⟩)
  have he : Tendsto (fun n => z (k (u n))) atTop (𝓝 0) :=
    (tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop 1
      tendsto_natCast_atTop_atTop)).comp
      ((tendsto_atTop_mono hk tendsto_id).comp hu.tendsto_atTop)
  obtain ⟨i, hi⟩ := (test_limit b (H := h ∘ u) (G := g ∘ u) ho he (.of_forall fun _ => hv _)
    t.fst_nhds t.snd_nhds (.of_forall fun _ => hp _) (.of_forall fun _ => ha _)).exists
  exact hf _ hi

omit b

/-! ## Propagation on a block -/

def score (m : Block) (h : RadGraph) (c r : ℝ) (x y : V 4) :=
  m.height h y * Real.exp (c * m.d (x 0) (th x) (th y)) + r * m.height h x

namespace Stable
variable {δ : ℝ} (s : m.Stable c o δ)
variable {x y : V 4} {r : ℝ}

omit [SpeedAPI] in
lemma w_score (hy : y 0 = x 0) (f) :
    m.w h c f y + r * m.w h c f x =
      m.wt c f x *
        (m.height h y *
          Real.exp (c * (m.facet f (x 0, th x) - m.facet f (x 0, th y))) +
        r * m.height h x) := by
  have ex : (x 0, th x) = base x := rfl
  have ey : (x 0, th y) = base y := Prod.ext hy.symm rfl
  rw [ex, ey]
  have e : Real.exp (-c * m.facet f (base x)) *
      Real.exp (c * (m.facet f (base x) - m.facet f (base y))) =
      Real.exp (-c * m.facet f (base y)) := by rw [← Real.exp_add]; congr 1; rarith
  unfold w wt
  rarith [e * m.height h y]

omit [SpeedAPI] in
lemma eq_active (hy : y 0 = x 0) {f} (hf : m.Active f (x 0) (th x) (th y)) :
    m.w h c f y + r * m.w h c f x = m.wt c f x * m.score h c r x y := by
  rw [w_score hy, hf.1]; rfl

include s

omit [SpeedAPI] in
public lemma bound (v : m.Valid o δ h g) (pair : m.Pair δ x y)
    (h0 : m.test c h r x y) : -1 ≤ r * h.gap x := by
  obtain ⟨f, hf⟩ := m.active (x 0) (th x) (th y)
  apply (s.cert v pair hf).bound
  rw [eq_active pair.time hf]
  exact mul_nonneg (m.wt_pos _ _ _).le h0

omit [SpeedAPI] in
lemma le_score (pair : m.Pair δ x y) (hy : 0 ≤ m.height h y) (f) :
    m.w h c f y + r * m.w h c f x ≤ m.wt c f x * m.score h c r x y := by
  rw [w_score pair.time, score]
  gcongr
  · exact (m.wt_pos _ _ _).le
  · exact s.amp.le
  · exact m.supports _ pair.x_mem.1 _ _

/-- Comparison across one block. -/
public theorem propagate (v : m.Valid o δ h g) (X Y : ℝ → V 4) (R : ℝ → ℝ)
    (hp : ∀ t ∈ m.window, m.Pair δ (X t) (Y t))
    (hy : ∀ t ∈ m.window, 0 ≤ m.height h (Y t))
    (cx : ∀ t ∈ m.window, ContinuousAt X t) (cy : ∀ t ∈ m.window, ContinuousAt Y t)
    (cr : ∀ t ∈ m.window, ContinuousAt R t)
    (hm : ∀ t ∈ m.window, ∃ vx vy μ, HasDerivWithinAt X vx (Ici t) t ∧
      HasDerivWithinAt Y vy (Ici t) t ∧ HasDerivWithinAt R μ (Ici t) t ∧
      Motion δ g (X t) (Y t) vx vy (R t) μ)
    (h0 : m.test c h (R (-m.B)) (X (-m.B)) (Y (-m.B))) :
    m.test c h (R 0) (X 0) (Y 0) := by
  let S (t) := m.score h c (R t) (X t) (Y t)
  have hu t (ht : t ∈ m.window) : ContinuousAt (fun t => m.height h (X t)) t :=
    (s.height_cont (chamber_sp (hp t ht).x_mem)
      (v.reg (hp t ht).x_mem.1 (rad_angle _))).comp (cx t ht)
  have hc t (ht : t ∈ m.window) : ContinuousAt S t := by
    let p := hp t ht
    have ny := chamber_sp p.y_mem
    have vy := (s.height_cont ny (v.reg p.y_mem.1 (rad_angle _))).comp (cy t ht)
    have bx := (cd_base (k := 0) (chamber_sp p.x_mem)).continuousAt.comp (cx t ht)
    have by₀ := bx.fst.prodMk ((cd_base (k := 0) ny).continuousAt.comp (cy t ht)).snd
    have rx : rad (base (X t)).2 = 1 := rad_angle _
    have ry : rad ((X t 0, (base (Y t)).2)).2 = 1 := rad_angle _
    have l := ((s.cd_l rx).continuousAt.comp (f := base ∘ X) bx).dist
      ((s.cd_l (q := (X t 0, (base (Y t)).2)) ry).continuousAt.comp
        (f := fun u => (X u 0, (base (Y u)).2)) by₀)
    have r := ((s.cd_r rx).continuousAt.comp (f := base ∘ X) bx).dist
      ((s.cd_r (q := (X t 0, (base (Y t)).2)) ry).continuousAt.comp
        (f := fun u => (X u 0, (base (Y u)).2)) by₀)
    have hd := (bx.fst.neg.mul l).add (((continuousAt_const (y := m.B)).add bx.fst).mul r)
    exact (vy.mul (Real.continuous_exp.continuousAt.comp ((continuousAt_const
      (y := c)).mul hd))).add ((cr t ht).mul (hu t ht))
  have closed : IsClosed ({t | 0 ≤ S t} ∩ Icc (-m.B) 0) := by
    rw [inter_comm]
    exact (show ContinuousOn S m.window from fun t ht =>
      (hc t ht).continuousWithinAt).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  refine closed.Icc_subset_of_forall_mem_nhdsWithin h0 ?_
    (right_mem_Icc.mpr (neg_nonpos.mpr s.pos.le))
  rintro t ⟨(hs : 0 ≤ S t), hl, hr⟩
  have ht : t ∈ m.window := ⟨hl, hr.le⟩
  rcases hs.lt_or_eq with hpos|he
  · exact mem_nhdsWithin_of_mem_nhds ((hc t ht).eventually (le_mem_nhds hpos))
  have hw : m.window ∈ 𝓝[>] t :=
    mem_of_superset (Ioo_mem_nhdsGT hr) (fun _ u => ⟨hl.trans u.1.le, u.2.le⟩)
  rcases le_or_gt (m.height h (X t)) 0 with hz|hz
  · have p := hp t ht
    obtain ⟨f, hf⟩ := m.active (X t 0) (th (X t)) (th (Y t))
    let U t := m.w h c f (Y t) + R t * m.w h c f (X t)
    have tok := s.cert v p hf
    have u : U t = 0 := (eq_active p.time hf).trans
      ((congrArg _ he.symm).trans (mul_zero _))
    obtain ⟨vx, vy, μ, dx, dy, dr, M⟩ := hm t ht
    have hd := (tok.dy.hasFDerivAt.comp_hasDerivWithinAt t dy).add
      (dr.mul (tok.dx.hasFDerivAt.comp_hasDerivWithinAt t dx))
    have hd' : ∃ d > 0, HasDerivWithinAt U d (Ioi t) t :=
      ⟨_, tok.pos M hz u, hd.mono Ioi_subset_Ici_self⟩
    obtain ⟨d, hd, hd'⟩ := hd'
    filter_upwards [((hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).mp hd').eventually
      (lt_mem_nhds hd), hw, self_mem_nhdsWithin] with t' hsl ht' (htt : t < t')
    rw [slope_def_field, u, sub_zero, div_pos_iff_of_pos_right
      (sub_pos.mpr htt)] at hsl
    have hscore := hsl.trans_le (s.le_score (hp t' ht') (hy t' ht') f)
    exact (pos_of_mul_pos_right hscore (m.wt_pos _ _ _).le).le
  · filter_upwards [mem_nhdsWithin_of_mem_nhds ((hu t ht).eventually (le_mem_nhds hz)), hw]
      with t' hx ht'
    obtain ⟨_, _, _, _, _, _, M⟩ := hm t' ht'
    exact add_nonneg (mul_nonneg (hy t' ht') (Real.exp_pos _).le) (mul_nonneg M.r_nn hx)

end Stable
end Block

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Graph.Match

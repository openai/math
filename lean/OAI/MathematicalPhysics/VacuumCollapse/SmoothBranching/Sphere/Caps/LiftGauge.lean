module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Caps.LiftAxis
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Quiet.API
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith

/-!
# Shape of conformal caps

We use a positive smooth weight times the standard quadratic defining
function. Take weight the reciprocal of a cutoff-quadratic, times
a purely spatial correction for matching on the bottom in the far region.
Here we construct that correction and verify all shape requirements:
outflow of Scri, future null face and vertex structure of a whole cap.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Caps

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section
open scoped VacuumCollapse.Extensions.Matrix RealArith

open Filter Set DeckStat Bichar Cartan
open scoped ContDiff Topology Matrix Matrix.Norms.Elementwise FastInstances
  FastInstances.Elementwise

sb_fix_matrix

/-! ## Gauge choice -/

variable {R m : ℝ} {x : V 4} {y : V 3}

structure CapGauge.Tuned (G : CapGauge) (m R : ℝ) : Prop where
  T : G.T = 10*R
  cd : ContDiff ℝ ∞ G.ψ
  vertex_ψ : ∀ᶠ x in 𝓝 (tx G.T 0), G.ψ x = 1
  bottom {y : V 3} : rad y ≤ R → ∀ᶠ x in 𝓝 (tx 0 y), G.Ω x = 1
  edge {y : V 3} : Static.Outer m y → G.Ω (tx 0 y) = (Quiet.edge m R).Ω (tx 0 y)

namespace Tuning
open SmoothBranching.Extensions

def W (s : ℝ) := 1 + Real.smoothTransition (s-1) * (s-1)

lemma cd_W : ContDiff ℝ ∞ W :=
  contDiff_const.add ((Real.smoothTransition.contDiff.comp
    (contDiff_id.sub contDiff_const)).mul (contDiff_id.sub contDiff_const))

lemma small {s} (h : s ≤ 1) : W s = 1 := by
  simp [W,Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr h)]

lemma large {s} (h : 2 ≤ s) : W s = s := by
  rw [W, Real.smoothTransition.one_of_one_le (by rarith [h])]
  rarith

lemma pos (s) : 0 < W s := by
  rcases le_total s 1 with h|h
  · rw [small h]; exact zero_lt_one
  exact add_pos_of_pos_of_nonneg zero_lt_one
    (mul_nonneg (Real.smoothTransition.nonneg _) (sub_nonneg.mpr h))

def Q (R : ℝ) (y : V 3) := quad (10*R) (tx 0 y)

lemma cd_Q (R) : ContDiff ℝ ∞ (Q R) :=
  (cd_quad _).comp (contDiff_const.tx contDiff_id)

lemma Q_high (hr : 1 < R) (hy : rad y ≤ 4*R) : 2 < Q R y := by
  rw [Q,quad,uv,tx_zero,sp_tx]
  have p : 2 < 10*R-(0-rad y) := by rarith [hr,rad_nonneg y]
  exact p.trans_le (le_mul_of_one_le_right (by rarith [p]) (by dsimp; rarith [hr,hy]))

/-- Formula for the outer correction. The first factor is the angular
weight of the quiet edge divided by `rad y`; the second corresponds
to the two terms of `Static.B`, divided by `Q` and multiplied by
`W(Q)`. Smooth and positive for `Static.Outer` all the way to infinity. -/
def H (m R : ℝ) (y : V 3) :=
  let r := rad y
  let l := Static.Raw.lat (R/r)
  (Quiet.edgeWeight R (r⁻¹ * Static.B m R y) * r⁻¹) *
    (l * Static.F m y + (1-l) * (W (Q R y)/(10*r*(10*R+r))))

lemma H_eq (hr : 1 < R) (o : Static.Outer m y) :
    H m R y * Q R y = (Quiet.edge m R).Ω (tx 0 y) * W (Q R y) := by
  let r := rad y
  let l := Static.Raw.lat (R/r)
  have p : 0 < r := o.rad_pos
  have sn : 0 < 10*R+r := by rarith [hr,p]
  have f : Far.y (Static.bend m R (tx 0 y)) = (r⁻¹ * Static.B m R y) := by
    simp [Far.y,Far.t,Real.exp_neg,Real.exp_log o.rad_pos,r]
  have k : l * Q R y = l * W (Q R y) := by
    rcases le_total r (4*R) with e|e
    · rw [large (Q_high hr e).le]
    · have b : l = 0 := Real.smoothTransition.zero_of_nonpos (by field_simp; rarith [e])
      rw [b,zero_mul,zero_mul]
  have t : Q R y/(10*r*(10*R+r)) = R/r - 1/10 := by
    field_simp
    dsimp [r]
    rw [Q,quad,uv,tx_zero,sp_tx]; dsimp; rarith
  have u :
      (l * Static.F m y + (1-l) * (W (Q R y)/(10*r*(10*R+r)))) * Q R y =
      Static.B m R y * W (Q R y) := by
    change _ = (l * Static.F m y + (1-l)*(R/r-1/10)) * W (Q R y)
    rw [← t]
    simp only [div_eq_mul_inv]
    rarith [k * Static.F m y]
  dsimp only [H,Quiet.edge,Quiet.edgeΩ]
  rw [f,mul_assoc _ _ (Q R y),u]
  dsimp [r]; rarith

lemma mix {a b t : ℝ} (ha : 0 < a) (hb : 0 < b) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    0 < t*a + (1-t)*b := by
  rcases ht.eq_or_lt with e|p
  · rw [← e]; simpa
  exact add_pos_of_pos_of_nonneg (mul_pos p ha) (mul_nonneg (sub_nonneg.mpr ht') hb.le)

lemma H_good [Static.API] [Quiet.EdgeAPI] (hr : 0 < R) (o : Static.Outer m y) :
    0 < H m R y ∧ ContDiffAt ℝ ∞ (H m R) y := by
  have p := o.rad_pos
  have sn : 0 < 10*rad y*(10*R+rad y) := by positivity
  have f := Static.API.outerFacts o
  constructor
  · refine mul_pos (mul_pos (Quiet.EdgeAPI.edgeWeight_pos hr _) (inv_pos.mpr p)) ?_
    exact mix (by rarith [f.F_lower]) (div_pos (pos _) sn)
      (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)
  have d := contDiffAt_rad (k := ∞) o.ne_zero
  have l : ContDiffAt ℝ ∞ (fun x => Static.Raw.lat (R / rad x)) y :=
    Real.smoothTransition.contDiff.contDiffAt.comp y
      ((contDiffAt_const.mul (contDiffAt_const.div d p.ne')).sub contDiffAt_const)
  have w := (Quiet.EdgeAPI.contDiff_edgeWeight R).contDiffAt.comp y
    ((d.inv p.ne').mul (f.B_cd R))
  exact (w.mul (d.inv p.ne')).mul ((l.mul f.F_smooth.cd).add
    ((contDiffAt_const.sub l).mul ((cd_W.comp (cd_Q R)).contDiffAt.div
      ((contDiffAt_const.mul d).mul (contDiffAt_const.add d)) sn.ne')))

def factor (m R : ℝ) (y : V 3) := if rad y < R then 1 else H m R y

variable [Quiet.EdgeAPI] (hr : 1 < R) (me : 20000 * m < R)
include hr me

lemma H_one (o : Static.Outer m y) (h : rad y < 2*R) : H m R y = 1 := by
  have t := Q_high hr (y := y) (by rarith [h,hr])
  have e := H_eq hr o
  rw [(Quiet.EdgeAPI.inner me o h).1.self_of_nhds, large t.le] at e
  exact mul_right_cancel₀ (by rarith [t]) e

lemma outer (o : Static.Outer m y) : factor m R y = H m R y := by
  by_cases h : rad y < R
  · rw [factor, ite_eq_left h,H_one hr me o (by rarith [h,hr])]
  · exact ite_eq_right h

variable (pm : 0 ≤ m)
include pm

lemma inner (h : rad y < 2*R) : factor m R y = 1 := by
  rw [factor]; split
  · rfl
  · next e => exact H_one hr me ⟨pm,me.trans_le (not_lt.mp e)⟩ h

lemma good [Static.API] (y) : 0 < factor m R y ∧ ContDiffAt ℝ ∞ (factor m R) y := by
  rcases lt_or_ge (rad y) (2*R) with h|h
  · have e := (continuous_rad.continuousAt.eventually
      (gt_mem_nhds h)).mono fun _ => inner hr me pm
    exact ⟨by rw [e.self_of_nhds]; exact zero_lt_one,
      contDiffAt_const.congr_of_eventuallyEq e⟩
  have o : Static.Outer m y := ⟨pm, by rarith [h,hr,me]⟩
  obtain ⟨p,c⟩ := H_good (zero_lt_one.trans hr) o
  exact ⟨by rwa [outer hr me o], c.congr_of_eventuallyEq (o.eventually.mono fun _ => outer hr me)⟩

lemma gauge [Static.API] : ∃ G : CapGauge, G.Tuned m R := by
  let G : CapGauge :=
    ⟨10*R,fun x => factor m R (sp x) / W (quad (10*R) x), fun _ =>
      div_pos (good hr me pm _).1 (pos _)⟩
  have q := (cd_quad (k := ∞) (10*R)).continuous
  have e {x} (h : radius x < 2*R) : ∀ᶠ y in 𝓝 x, factor m R (sp y) = 1 :=
    (continuous_radius.continuousAt.eventually (gt_mem_nhds h)).mono fun _ => inner hr me pm
  refine ⟨G,rfl,?_,?_,?_,?_⟩
  · exact contDiff_iff_contDiffAt.mpr fun _ =>
      ((good hr me pm _).2.comp _ contDiff_sp.contDiffAt).div
        (cd_W.comp (cd_quad _)).contDiffAt (pos _).ne'
  · have p : quad (10*R) (tx G.T 0) < 1 := by simp [quad,uv,G]
    have v : radius (tx G.T 0) < 2*R := by rw [radius,sp_tx,rad_zero]; rarith [hr]
    filter_upwards [q.continuousAt.eventually (gt_mem_nhds p), e v] with x p v
    dsimp only [G]
    rw [v, small p.le,div_one]
  · intro y hy
    have v : radius (tx 0 y) < 2*R := by rw [radius,sp_tx]; rarith [hy,hr]
    have p := Q_high hr (y := y) (by rarith [hy,hr])
    filter_upwards [e v,q.continuousAt.eventually (lt_mem_nhds p)] with x v p
    dsimp only [CapGauge.Ω,G]
    rw [v,large p.le,div_mul_cancel₀ _ (zero_lt_two.trans p).ne']
  · intro y o
    dsimp only [CapGauge.Ω,G]
    rw [sp_tx,outer hr me o,div_mul_eq_mul_div]
    exact (div_eq_iff (pos _).ne').mpr (H_eq hr o)

end Tuning

/-! ## Outflow and gradients -/

def horizon (a : ℝ) (x : V 4) := rad (sp x) - (a + x 0)

lemma continuous_horizon (a) : Continuous (horizon a) :=
  continuous_radius.sub (continuous_const.add (continuous_apply _))

lemma cd_horizon {k} (a) (hx : sp x ≠ 0) : ContDiffAt ℝ k (horizon a) x :=
  (cd_radius hx).sub (contDiffAt_const.add Symmetry.τ.contDiff.contDiffAt)

lemma horizon_eq (a x) : horizon a x = -a - (uv x).1 := by
  rw [horizon,uv]; dsimp; rarith

lemma d_horizon (a) (hx : sp x ≠ 0) (w) : fderiv ℝ (horizon a) x w = -(uCov x ⬝ᵥ w) := by
  have t := (cd_uv hx).differentiableAt_one.hasFDerivAt
  rw [funext (horizon_eq a), (t.fst.const_sub (-a)).fderiv]
  change -(fderiv ℝ uv x w).1 = _
  rw [d_uv hx]

lemma raised {g : Met} {f : V 4 → ℝ} (l : Sliced (g x))
    {v} (e : ∀ w, bil (g x) w v = fderiv ℝ f x w) :
    Coord.gradUp g f x = v := by
  have h : g x *ᵥ v = fun i => pd i f x := by
    funext i
    rw [← bil_single_left, e]; rfl
  rw [Coord.gradUp, ← h, Matrix.mulVec_mulVec, mat_inv_mul l.det_ne, Matrix.one_mulVec]

lemma raised_clock {g : Met} (l : Sliced (g x)) (f : V 4 → ℝ) :
    bil (g x) (Coord.gradUp g f x) clock = fderiv ℝ f x clock := by
  rw [bil_comm l.isSymm,clock,tx_single_zero,bil_single_left, Coord.gradUp,
    Matrix.mulVec_mulVec,mat_mul_inv l.det_ne, Matrix.one_mulVec]
  rfl

open Symmetry in
lemma d_quad (T x w) :
    fderiv ℝ (quad T) x w = 2*((x 0-T)*w 0 - sp x ⬝ᵥ sp w) := by
  have u := τ.hasFDerivAt (x := x) |>.const_sub T
  have v := D.hasFDerivAt.clm_apply (hasFDerivAt_id x)
  have t := (u.mul u).sub v
  have e : quad T = fun y => (T-τ y)*(T-τ y) - D y y :=
    funext fun y => by rw [quad_eq,sq]; rfl
  rw [e]
  refine (DFunLike.congr_fun t.fderiv w).trans ?_
  change (T-x 0)*(-w 0) + (T-x 0)*(-w 0) - (sp x ⬝ᵥ sp w + sp w ⬝ᵥ sp x) = _
  rw [dotProduct_comm (sp w)]
  rarith

lemma d_quad_clock (T x) : fderiv ℝ (quad T) x clock = 2*(x 0-T) := by
  simp [d_quad,clock]

lemma crit_quad (T) : fderiv ℝ (quad T) (tx T 0) = 0 :=
  DFunLike.ext _ _ fun w => by simp [d_quad]

open Symmetry in
lemma hess_quad (g : Met) (T) {f : V 4 → ℝ}
    (e : f =ᶠ[𝓝 (tx T 0)] quad T) :
    Coord.hessian g f (tx T 0) = (-2:ℝ) • eta 4 := by
  let x := tx T (0 : V 3)
  have z (i) : pd i f (tx T 0) = 0 := by rw [pd,e.fderiv_eq,crit_quad]; rfl
  ext i j
  let v : V 4 := Pi.single i 1
  let w : V 4 := Pi.single j 1
  have eq : pd j f =ᶠ[𝓝 x] fun y => 2*((τ y-T)*w 0 - D.flip w y) := by
    filter_upwards [eventually_eventually_nhds.mpr e] with y p
    change f =ᶠ[𝓝 y] quad T at p
    rw [pd,p.fderiv_eq,d_quad]; rfl
  have d := (((τ.hasFDerivAt.sub_const T).mul_const (w 0)).sub
    ((D.flip w).hasFDerivAt (x := x))).const_mul 2
  have dp : pd i (pd j f) x = 2*(v 0 * w 0 - sp v ⬝ᵥ sp w) := by
    rw [pd, eq.fderiv_eq]
    refine (DFunLike.congr_fun d.fderiv v).trans ?_
    rw [mul_comm (v 0)]; rfl
  have b : bil (eta 4) v w = eta 4 i j := by
    rw [bil_single_left, Matrix.mulVec_single_one]; rfl
  simp only [Coord.hessian,Matrix.of_apply,z,mul_zero, Finset.sum_const_zero, sub_zero,
    Matrix.smul_apply,smul_eq_mul]
  rw [dp,← b,bil_eta]
  rarith

namespace CanvasCap

def vertex (T : ℝ) : V 4 := tx T 0

variable {s : CanvasCap}

lemma d_scri (cd : DifferentiableAt ℝ s.ψ x)
    (hv : (uv x).2 = s.T) (w) :
    fderiv ℝ s.Ω x w = -(s.ψ x * (s.T - (uv x).1)) * (vCov x ⬝ᵥ w) := by
  have q : quad s.T x = 0 := by simp [quad,hv]
  have d := cd.hasFDerivAt.mul ((cd_quad (k := 1) s.T).contDiffAt.differentiableAt_one.hasFDerivAt)
  have u : fderiv ℝ s.Ω x w =
      s.ψ x * fderiv ℝ (quad s.T) x w + quad s.T x * fderiv ℝ s.ψ x w :=
    DFunLike.congr_fun d.fderiv w
  rw [u,q,d_quad,v_dot,← hv]
  have p : sp x ⬝ᵥ sp w = rad (sp x) * (angle x ⬝ᵥ sp w) := by
    rw [← smul_eq_mul, ← smul_dotProduct]
    rw [← radius,amp]
  rw [p]
  dsimp [uv]; rarith

section

variable {h u : ℝ} (f : Form (s.g x) x h u)
include f

lemma horizon_grad (a) :
    Coord.gradUp s.g (horizon a) x = (u*h)⁻¹ • Vv x := by
  have n := (mul_pos f.scale f.pos).ne'
  refine raised f.sliced fun w => ?_
  rw [bil_smul_right,f.bil_Vv,d_horizon a f.ne,neg_mul,mul_neg,inv_mul_cancel_left₀ n]

lemma horizon_out (a) : Quiet.Outflow s.cap (horizon a) x := by
  change 0 < Coord.gradUp s.g _ x 0 ∧ bil (s.g x) (Coord.gradUp s.g _ x) (Coord.gradUp s.g _ x) = 0
  rw [horizon_grad f,Pi.smul_apply,smul_eq_mul,Vv_time,
    bil_smul_right,bil_smul_left, f.bil_Vv,(radial_Vv f.ne).1]
  exact ⟨mul_pos (inv_pos.mpr (mul_pos f.scale f.pos)) (by norm_num), by simp⟩

variable (cd : DifferentiableAt ℝ s.ψ x) (hv : (uv x).2 = s.T)
include cd hv

lemma scri_grad : ∃ r : ℝ, 0 < r ∧ Coord.gradUp s.g s.Ω x = r • U x := by
  have p := mul_pos f.scale f.pos
  have v := (times_lt f.ne).trans_eq hv
  refine ⟨_,div_pos (mul_pos (s.pos x) (sub_pos.mpr v)) p,raised f.sliced fun w => ?_⟩
  rw [d_scri cd hv,bil_smul_right,f.bil_U,← mul_assoc,mul_neg,div_mul_cancel₀ _ p.ne']

lemma scri_out : Quiet.Outflow s.cap s.Ω x := by
  obtain ⟨r,p,e⟩ := scri_grad f cd hv
  change 0 < Coord.gradUp s.g s.Ω x 0 ∧ bil (s.g x) (Coord.gradUp s.g _ x) (Coord.gradUp s.g _ x) = 0
  rw [e,Pi.smul_apply,smul_eq_mul,U_time,
    bil_smul_right,bil_smul_left,f.bil_U,(radial_U f.ne).2.1]
  exact ⟨mul_pos p (by norm_num),by simp⟩

lemma transverse (a) :
    bil (s.g x) (Coord.gradUp s.g s.Ω x) (Coord.gradUp s.g (horizon a) x) < 0 := by
  obtain ⟨r,p,e⟩ := scri_grad f cd hv
  have n := mul_pos f.scale f.pos
  rw [e,horizon_grad f,bil_smul_left,bil_smul_right,f.bil_Vv,(radial_U f.ne).1,mul_one]
  exact mul_neg_of_pos_of_neg p (mul_neg_of_pos_of_neg (inv_pos.mpr n) (neg_neg_of_pos n))

end

/-! ## Cap triangles -/

variable {a T : ℝ}

def body (a T : ℝ) : Set (V 4) :=
  {x | 0 ≤ x 0 ∧ (uv x).2 ≤ T ∧ (0 < a → (uv x).1 ≤ -a)}

lemma body_zero : x ∈ body 0 T ↔ 0 ≤ x 0 ∧ (uv x).2 ≤ T := by simp [body]

lemma bottom (ha : 0 ≤ a) : tx 0 y ∈ body a T ↔ rad y ∈ Icc a T := by
  simp [body,uv]
  rcases ha.eq_or_lt with e|h
  · simp [← e, rad_nonneg]
  · simp [h,and_comm]

lemma triangle (hx : sp x ≠ 0) (h : x ∈ body a T) : Triangle a T (uv x) :=
  ⟨times_lt hx,by rarith [h.1,time_mid x], h.2.1,h.2.2⟩

lemma time_le (h : x ∈ body a T) : x 0 ≤ T :=
  (le_add_of_nonneg_right (rad_nonneg _)).trans h.2.1

lemma axis_left (ha : 0 ≤ a) (hx : sp x = 0) (h : x ∈ body a T) : a = 0 := by
  by_contra ne
  have p := lt_of_le_of_ne ha (Ne.symm ne)
  have v : x 0 ≤ -a := by simpa [uv,hx] using h.2.2 p
  rarith [p,h.1,v]

lemma off (ha : 0 < a) (h : x ∈ body a T) : sp x ≠ 0 :=
  fun e => ha.ne' (axis_left ha.le e h)

lemma vertex_of_axis (hx : sp x = 0) (v : (uv x).2 = T) : x = vertex T := by
  have t : x 0 = T := by simpa [uv,hx] using v
  exact (tx_sp x).symm.trans (by rw [hx,t]; rfl)

lemma strict (h : x ∈ body a T) (ne : x ≠ vertex T) : (uv x).1 < T := by
  by_cases hx : sp x = 0
  · have lt := lt_of_le_of_ne h.2.1 (ne <| vertex_of_axis hx ·)
    simpa [uv,hx] using lt
  · exact (times_lt hx).trans_le h.2.1

lemma Ω_iff (h : (uv x).1 < s.T) : 0 ≤ s.Ω x ↔ (uv x).2 ≤ s.T := by
  rw [CapGauge.Ω,quad,mul_nonneg_iff_of_pos_left (s.pos x),
    mul_nonneg_iff_of_pos_left (sub_pos.mpr h), sub_nonneg]

lemma scri_eq (h : (uv x).1 < s.T) (e : s.Ω x = 0) : (uv x).2 = s.T := by
  rw [CapGauge.Ω,quad,← mul_assoc,mul_eq_zero] at e
  exact (sub_eq_zero.mp (e.resolve_left (mul_pos (s.pos x) (sub_pos.mpr h)).ne')).symm

lemma time_or_vertex (h : x 0 ≤ T) : (uv x).1 < T ∨ x = vertex T := by
  by_cases hx : sp x = 0
  · rcases h.lt_or_eq with lt|e
    · exact .inl (by simpa [uv,hx])
    · exact .inr (vertex_of_axis hx (by simp [uv,hx,e]))
  · exact .inl ((sub_lt_self _ (rad_pos_iff.mpr hx)).trans_le h)

lemma Ω_time_iff (h : x 0 ≤ s.T) : 0 ≤ s.Ω x ↔ (uv x).2 ≤ s.T := by
  rcases time_or_vertex h with lt|e
  · exact Ω_iff lt
  · simp [e,vertex,CapGauge.Ω,quad,uv]

lemma sign (h : x 0 ≤ s.T) :
    Real.sign (s.Ω x) = Real.sign (s.T - x 0 - rad (sp x)) := by
  rcases time_or_vertex h with lt|e
  swap
  · simp [e,vertex,CapGauge.Ω,quad,uv]
  rw [sub_sub,CapGauge.Ω,quad,← mul_assoc]
  have p := mul_pos (s.pos x) (sub_pos.mpr lt)
  change Real.sign (_ * (s.T - (uv x).2)) = Real.sign (s.T - (uv x).2)
  rcases lt_trichotomy (s.T - (uv x).2) 0 with n|z|a
  · rw [Real.sign_of_neg n,Real.sign_of_neg (mul_neg_of_pos_of_neg p n)]
  · rw [z,mul_zero]
  · rw [Real.sign_of_pos a,Real.sign_of_pos (mul_pos p a)]

/-! ## Soundness and shape -/

variable {k n : ℕ}

/-- Effective solution with the triangular boundary. -/
structure Sound (s : CanvasCap) (k : ℕ) (a m R : ℝ) : Prop
    extends s.toCapGauge.Tuned m R where
  pos : 0 < s.T
  wide : a < s.T
  good {y : V 4} : y ∈ body a s.T → s.Good k y
  axis : a = 0 → ∃ r : ℝ, 0 < r ∧ s.g (vertex s.T) = r • eta 4

lemma sound [CurvatureAPI] [DisplayAPI]
    (hk : 2 ≤ k) (le : 2*(k+1)+1 ≤ n)
    (g : s.toCapGauge.Tuned m R) (ha : 0 ≤ a) (ht : a < s.T)
    (off : ∀ {z}, Triangle a s.T z → s.F.Good n s.T z)
    (axis_h : a = 0 → ∀ t ∈ Icc 0 s.T, s.F.Axis n s.T t) : s.Sound k a m R := by
  have c (x) := (g.cd.contDiffAt (x := x)).of_le (show (k : ℕ∞ω) ≤ ∞ from
    WithTop.coe_le_coe.mpr (le_top (a := (k : ℕ∞))))
  refine ⟨g,ha.trans_lt ht,ht,?_,?_⟩
  · intro x hx
    by_cases e : sp x = 0
    · have t := time_le hx
      exact (axis hk le (c x) e t (axis_h (axis_left ha e hx) _ ⟨hx.1,t⟩)).1
    · exact offAxis hk (by omega) e (c x) hx.2.1 (off (triangle e hx))
  · intro z
    exact (axis hk le (c _) (sp_tx ..) le_rfl (axis_h z _ ⟨(ha.trans_lt ht).le,le_rfl⟩)).2

namespace Sound
variable (h : s.Sound k a m R)
include h

lemma scri (hx : x ∈ body a s.T) (ne : x ≠ vertex s.T)
    (e : s.Ω x = 0) : Quiet.Outflow s.cap s.Ω x := by
  have v := scri_eq (strict hx ne) e
  obtain ⟨_,f⟩ := (h.good hx).self_of_nhds.polar (ne <| vertex_of_axis · v)
  exact scri_out f (h.cd.differentiable (by simp) x) v

lemma quadratic : s.Ω =ᶠ[𝓝 (vertex s.T)] quad s.T := by
  filter_upwards [h.vertex_ψ] with _ e
  rw [CapGauge.Ω,e,one_mul]

omit h in
lemma time_grad (hx : s.Holds k x) (eq : s.Ω =ᶠ[𝓝 x] quad s.T) :
    0 ≤ Coord.gradUp s.g s.Ω x 0 ↔ x 0 ≤ s.T := by
  have j := raised_clock (show Sliced (s.g x) from hx.cap.sliced.self_of_nhds) s.Ω
  obtain ⟨u,p,e⟩ := hx.temporal
  rw [e,eq.fderiv_eq,d_quad_clock,neg_mul] at j
  rw [← mul_nonneg_iff_of_pos_left p]
  constructor <;> intro q <;> rarith [j,q]

lemma past (z : a = 0) (c : IsCompact (body a s.T)) :
    Quiet.PastShape s.cap (body a s.T) (vertex s.T) := by
  subst a
  have v : vertex s.T ∈ body 0 s.T := body_zero.mpr (by simp [vertex,uv,h.pos.le])
  have zero : s.Ω (vertex s.T) = 0 := by simp [vertex,CapGauge.Ω,quad,uv]
  refine ⟨c,?_,h.scri,v,h.pos,zero,h.quadratic.fderiv_eq.trans (crit_quad _),?_,?_⟩
  · intro p hp ne
    filter_upwards [continuous_uv.fst.continuousAt.eventually
      (gt_mem_nhds (strict hp ne))] with x e
    exact body_zero.trans (and_congr_right fun _ => (Ω_iff e).symm)
  · obtain ⟨r,p,e⟩ := h.axis rfl
    refine ⟨-2/r,div_neg_of_neg_of_pos (by norm_num) p,
      (hess_quad s.g _ h.quadratic).trans ?_⟩
    change _ = _ • s.g _
    rw [e,smul_smul,div_mul_cancel₀ _ p.ne']
  · have t : ∀ᶠ x in 𝓝 (vertex s.T), 0 < x 0 :=
      (continuous_apply _).continuousAt.eventually (lt_mem_nhds h.pos)
    filter_upwards [t,h.good v, eventually_eventually_nhds.mpr h.quadratic] with y p hy e
    change _ ↔ 0 ≤ s.Ω y ∧ 0 ≤ Coord.gradUp s.g s.Ω y 0
    rw [time_grad hy e]
    exact ⟨fun m => ⟨(Ω_time_iff (time_le m)).mpr m.2.1,time_le m⟩,
      fun r => body_zero.mpr ⟨p.le,(Ω_time_iff r.2).mp r.1⟩⟩

lemma future (ha : 0 < a) (c : IsCompact (body a s.T)) :
    Quiet.FutureShape 2 s.cap (body a s.T) (horizon a) 0 := by
  have ne {p} (hp : p ∈ body a s.T) : p ≠ vertex s.T := fun e => off ha hp (e.symm ▸ sp_tx ..)
  refine ⟨c,?_,fun hp => h.scri hp (ne hp),le_rfl,
    fun _ e => (continuous_horizon a).continuousAt.eventually (lt_mem_nhds e), ?_,?_⟩
  · intro p hp
    filter_upwards [continuous_uv.fst.continuousAt.eventually
      (gt_mem_nhds (strict hp (ne hp)))] with x e
    change _ ↔ _ ∧ 0 ≤ s.Ω x ∧ _
    rw [Ω_iff e,horizon_eq,sub_nonneg]
    simp [body,ha]
  · intro p hp _
    filter_upwards [off_axis (off ha hp), h.good hp] with y e k
    obtain ⟨_,f⟩ := k.polar e
    exact ⟨cd_horizon a e, horizon_out f a⟩
  · intro p hp hy e
    have v := scri_eq (strict hp (ne hp)) e
    obtain ⟨_,f⟩ := (h.good hp).self_of_nhds.polar (off ha hp)
    rw [horizon_eq] at hy
    exact ⟨by rarith [h.wide,v,hy,time_mid p], transverse f
      (h.cd.differentiable (by simp) p) v a⟩

end Sound
end CanvasCap

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Caps

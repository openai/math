module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.CompactHigh
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Model.Solution
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.C.CompactGeoBasic
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Model.API

/-!
# Stationary geometry: deformations

The explicit Kerr trapping identities and Schwarzschild redshift positivity.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.C.Geo

set_option autoImplicit false

noncomputable section
open scoped Extensions.Matrix

open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed SmoothBranching.FastInstances.Elementwise SmoothBranching.FastCLM
open scoped Matrix Matrix.Norms.Elementwise ContDiff Topology
sb_fix_matrix
open SmoothBranching.CEFE SmoothBranching.Ultra Filter

/-!
## Exterior commutant identities

We write the metric in a Boyer–Lindquist coframe and use the simple component
laws of X,Y,L in polar coordinates to compute Lie derivatives. This doesn't require
a BL patch or any explicit radial integrals (or local sphere coordinates).

In `Motion.lie_metric`, conformally stripping the factor sigma highlights the
deformation coupling: modulo pure trace, X's strain factors as a pairing with Y;
similarly Y's with X. The other factor is timelike in the Schwarzschild case.
-/

open SmoothBranching
open scoped SmoothBranching.RealArith

/-!
### Exterior metric in a Boyer–Lindquist coframe

The forms `bt` and `bn` are the Boyer–Lindquist time and angle differentials
(the latter twisted by the radial coordinate transition's rotation).
-/

section

variable (p z u : V 4)

def S : ℝ := Model.s p (x z) / root p z

def T : ℝ := S p z * R p z

/-- Normalized radial differential. -/
def ℓ : ℝ := dr z u / root p z

def bt : ℝ := clk u + T p z * ℓ p z u

def bn : V 3 := dn z u + (S p z * ℓ p z u) • Model.v p z

/-- Principal time form. -/
def τ : ℝ := (bt p z u - Model.v p z ⬝ᵥ bn p z u) / sigma p z

def δ : V 3 := bn p z u - τ p z u • Model.v p z

lemma clk_X : clk (X p z) = -T p z := by
  rw [X, map_sub, map_smul, map_smul, clk_Rv, clk_P, smul_zero, zero_sub]
  rfl

lemma clk_Y : clk (Y p z) = f p z := by
  rw [Y, map_sub, map_smul, clk_L, clk_J, sub_zero, smul_eq_mul, mul_one]

end

namespace Ext

variable {p z : V 4} (h : Ext p z)
include h

lemma dr_bl (v) : dr z v = root p z * ℓ p z v :=
  (mul_div_cancel₀ _ h.rootpos.ne').symm

lemma θ_bl (u) : Model.θ p z u = sigma p z * (τ p z u - S p z * ℓ p z u) := by
  rw [mul_sub, τ, mul_div_cancel₀ _ h.σpos.ne', bt, T, bn,
    dotProduct_add, dotProduct_smul, smul_eq_mul, h.v_sq]
  unfold Model.θ dn
  rw [clk_apply]
  rarith

lemma δ_bl (u) : Model.δ p z u = δ p z u := by
  have c : x z ^ 2 / Model.q p z * sigma p z = 1 := by
    rw [div_mul_eq_mul_div, ← h.q_eq, div_self (Model.q_pos ..).ne']
  rw [Model.δ, h.θ_bl, ← mul_assoc, c, one_mul, sub_smul, δ, bn, sub_sub_eq_add_sub]
  rfl

lemma s_bl : Model.s p (x z) = root p z * S p z :=
  (mul_div_cancel₀ _ h.rootpos.ne').symm

lemma metric_bl (u v) :
    g p z u v = sigma p z *
      (ℓ p z u * ℓ p z v - Δ p z * (τ p z u * τ p z v) + δ p z u ⬝ᵥ δ p z v) := by
  have prof := Model.profile h.hp (x z)
  rw [h.P_eq, ← h.rootsq, h.s_bl] at prof
  rw [h.metric, Model.gForm, h.θ_bl, h.θ_bl, h.δ_bl, h.δ_bl, h.dx_eq u, h.dx_eq v,
    h.dr_bl, h.dr_bl, h.P_eq, ← h.rootsq, h.q_eq, h.s_bl, r]
  have hx := h.hx
  have hs := h.σpos
  field_simp
  rarith [prof * (ℓ p z u * ℓ p z v)]

lemma metricQ_bl (v) :
    metricQ p (z,v) = sigma p z *
      (ℓ p z v ^ 2 - Δ p z * τ p z v ^ 2 + δ p z v ⬝ᵥ δ p z v) := by
  rw [metricQ, h.metric_bl, sq, sq]

lemma dn_X : dn z (X p z) = -(S p z • Model.v p z) := by
  rw [X, map_sub, map_smul, map_smul, h.dn_Rv, h.dn_P, smul_zero, zero_sub]
  rfl

lemma g_X (v) : g p z v (X p z) = sigma p z * ℓ p z v := by
  have eℓ : ℓ p z (X p z) = 1 := by rw [ℓ, h.dr_X, div_self h.rootpos.ne']
  have n : bn p z (X p z) = 0 := by rw [bn, h.dn_X, eℓ, mul_one, neg_add_cancel]
  have t : τ p z (X p z) = 0 := by simp [τ, n, bt, clk_X, eℓ]
  rw [h.metric_bl, δ.eq_def p z (X p z), t, n, eℓ]
  simp

lemma g_P (v) : g p z v (P p z) = -(sigma p z * Δ p z * τ p z v) := by
  have eℓ : ℓ p z (P p z) = 0 := by rw [ℓ, h.dr_P, zero_div]
  have n : bn p z (P p z) = Model.v p z := by simp [bn, h.dn_P, eℓ]
  have t : τ p z (P p z) = 1 := by
    simp [τ, n, bt, clk_P, eℓ, h.v_sq, h.σpos.ne']
  rw [h.metric_bl, δ.eq_def p z (P p z), t, n, eℓ, one_smul, sub_self, dotProduct_zero]
  rarith

lemma g_L (v) : g p z v L = -(Δ p z * τ p z v + δ p z v ⬝ᵥ Model.v p z) := by
  have eℓ : ℓ p z L = 0 := by rw [ℓ, h.dr_L, zero_div]
  have n : bn p z L = 0 := by simp [bn, h.dn_L, eℓ]
  have t : τ p z L = (sigma p z)⁻¹ := by simp [τ, n, bt, clk_L, eℓ]
  rw [h.metric_bl, δ.eq_def p z L, t, n, eℓ, zero_sub, dotProduct_neg,
    dotProduct_smul, smul_eq_mul]
  rarith [(mul_inv_cancel₀ h.σpos.ne') * (Δ p z * τ p z v + δ p z v ⬝ᵥ Model.v p z)]

lemma g_AY (v) :
    g p z v (A p z) * g p z v (Y p z) =
      - (2 * r z * root p z * g p z v L +
         (r z - Model.mass p) * sigma p z * root p z * τ p z v) * τ p z v := by
  have hY : Y p z = (f p z + R p z) • L - P p z := by
    rw [Y, add_smul, P, ← sub_sub, add_sub_cancel_right]
  rw [A, g_smul, hY, g_sub, g_smul, h.g_P, f, sub_add_cancel, ← h.rootsq]
  have hs := h.σpos
  have hr := h.rootpos
  have hm := h.subpos
  field_simp
  rarith

lemma bX (v) : b p z * g p z v (X p z) = κ p z * ℓ p z v := by
  rw [h.g_X, ← mul_assoc, b, div_mul_cancel₀ _ h.σpos.ne']

lemma g_BX (v) :
    g p z v (B p z) * g p z v (X p z) = g p z v L * (κ p z * ℓ p z v) := by
  rw [B, g_smul, ← h.bX]
  rarith

end Ext

/-!
### Radial derivatives in the exterior coefficient ℓ
-/

/-- Coefficient of dS relative to ℓ. -/
def dS (p z : V 4) : ℝ :=
  (deriv (Model.s p) (x z) * (-(x z ^ 2) * root p z) -
   S p z * (r z - Model.mass p)) / root p z

def dT (p z : V 4) : ℝ := dS p z * R p z + S p z * (2 * r z * root p z)

namespace Ext

variable {p z : V 4} (h : Ext p z)
include h

lemma vr (u) : Vary z u r (root p z * ℓ p z u) :=
  (h.varR u).change (h.dr_bl u)

lemma vR (u) : Vary z u (R p) (2 * r z * root p z * ℓ p z u) :=
  ((h.vr u).sq.add (Vary.const (Model.spinSq p))).change (by rarith)

lemma vΔ (u) : Vary z u (Δ p) (2 * (r z - Model.mass p) * root p z * ℓ p z u) :=
  ((h.vR u).sub ((h.vr u).const_mul (2 * Model.mass p))).change (by rarith)

lemma vroot (u) : Vary z u (root p) ((r z - Model.mass p) * ℓ p z u) := by
  have d := Vary.of_diff u (h.croot.fix.differentiableAt (by simp))
  have e := d.sq.uniq ((h.vΔ u).congr (h.eventually.mono fun _ hw => hw.rootsq))
  refine d.change (mul_left_cancel₀ h.rootpos.ne' ?_)
  rarith [e]

lemma vf (u) : Vary z u (f p) (κ p z * ℓ p z u) := by
  suffices v : Vary z u (fun y => 2 * r y * Δ p y / (r y - Model.mass p))
      (κ p z * ℓ p z u + 2 * r z * root p z * ℓ p z u) from
    (v.sub (h.vR u)).change (add_sub_cancel_right ..)
  refine (((h.vr u).const_mul 2).mul (h.vΔ u)).div_of
    ((h.vr u).sub (Vary.const (Model.mass p))) h.subpos.ne' ?_
  rw [κ, f']
  have := h.subpos
  field_simp
  rarith

lemma vS (u) : Vary z u (S p) (dS p z * ℓ p z u) := by
  have s := (Vary.of_diff _ ((Model.contDiff_s p).differentiable (by simp) (x z))).comp
    (h.varX u)
  refine s.div_of (h.vroot u) h.rootpos.ne' ?_
  rw [h.dx_eq, h.dr_bl, fderiv_eq_smul_deriv, smul_eq_mul, dS,
    mul_right_comm (_ / root p z), div_mul_cancel₀ _ h.rootpos.ne', S]
  rarith

lemma vT (u) : Vary z u (T p) (dT p z * ℓ p z u) :=
  ((h.vS u).mul (h.vR u)).change (by rw [dT]; rarith)

public lemma grad_f : grad (e p z) (fun i => pd i (f p) z) = b p z • Xi p z := by
  refine h.grad_eq fun v => ?_
  rw [map_smul, smul_eq_mul]
  change _ = _ * g p z v (X p z)
  rw [h.bX, ← (h.vf v).eq, fderiv_apply_eq_sum_pd, dotProduct_comm]
  rfl

end Ext

/-!
### Motion in polar coordinates

Component laws shared by our three commutants. Compute their bracket.
-/

def twist (p z : V 4) (a b : ℝ) : ℝ := -a * S p z - b

/-- The polar components of `a X + b Y + c L`. -/
structure Motion (p : V 4) (W : V 4 → V 4) (a b c : ℝ) : Prop where
  diff {z} : Ext p z → DifferentiableAt ℝ W z
  time {z} : Ext p z → clk (W z) = -a * T p z + b * f p z + c
  rad {z} : Ext p z → dr z (W z) = a * root p z
  ang {z} : Ext p z → dn z (W z) = twist p z a b • Model.v p z

lemma motionX (p) : Motion p (X p) 1 0 0 where
  diff h := h.cX.fix.differentiableAt (by simp)
  time _ := by simp [clk_X]
  rad h := by rw [h.dr_X, one_mul]
  ang h := by simp [h.dn_X, twist]

lemma motionY (p) : Motion p (Y p) 0 1 0 where
  diff h := h.cY.fix.differentiableAt (by simp)
  time _ := by simp [clk_Y]
  rad h := by simp [Y, h.dr_L, h.dr_J]
  ang h := by simp [Y, h.dn_L, h.dn_J, twist]

lemma motionL (p) : Motion p (fun _ => L) 0 0 1 where
  diff _ := differentiableAt_const _
  time _ := by simp [clk_L]
  rad h := by rw [h.dr_L, zero_mul]
  ang h := by simp [h.dn_L, twist]

namespace Motion

variable {p z : V 4} {W : V 4 → V 4} {a b c : ℝ}
  (m : Motion p W a b c) (h : Ext p z)
include m h

lemma ell : ℓ p z (W z) = a := by
  rw [ℓ, m.rad h, mul_div_cancel_right₀ _ h.rootpos.ne']

lemma vclk (u) :
    Vary z u (fun y => clk (W y))
      (-a * (dT p z * ℓ p z u) + b * (κ p z * ℓ p z u)) :=
  ((((h.vT u).const_mul (-a)).add ((h.vf u).const_mul b)).add (Vary.const c)).change
    (add_zero _) |>.congr (h.eventually.mono fun _ => m.time)

lemma vdr (u) :
    Vary z u (fun y => dr y (W y)) (a * ((r z - Model.mass p) * ℓ p z u)) :=
  ((h.vroot u).const_mul a).congr (h.eventually.mono fun _ => m.rad)

lemma vdn (u) :
    Vary z u (fun y => dn y (W y))
      ((-a * (dS p z * ℓ p z u)) • Model.v p z + twist p z a b • rot p (dn z u)) := by
  have t : Vary z u (fun y => twist p y a b) (-a * (dS p z * ℓ p z u)) :=
    (((h.vS u).const_mul (-a)).sub (Vary.const b)).change (sub_zero _)
  exact (t.smul (h.varV u)).congr (h.eventually.mono fun _ => m.ang)

/-- Commutator of two motions. Only the stationary-time component remains. -/
lemma commutator {U a' b' c'} (n : Motion p U a' b' c') :
    bracket W U z = ((a*b' - a'*b) * κ p z) • L := by
  have dw := m.diff h
  have du := n.diff h
  apply h.polar
  · rw [bracket_clk du dw (n.vclk h _) (m.vclk h _), m.ell h, n.ell h, map_smul,
      clk_L, smul_eq_mul]
    rarith
  · rw [map_smul, h.dr_L, smul_zero, dr,
      bracket_d h.cr.fix du dw (n.vdr h _) (m.vdr h _), m.ell h, n.ell h]
    rarith
  · rw [map_smul, h.dn_L, smul_zero, dn,
      bracket_d (contDiffAt_ang h.lt) du dw (n.vdn h _) (m.vdn h _),
      m.ell h, n.ell h, m.ang h, n.ang h, map_smul, map_smul, sub_eq_zero]
    congr 1
    · congr 1
      rarith
    · rw [smul_comm]

end Motion

public lemma Ext.bracketXY {p z} (h : Ext p z) (ht : Tor p z) :
    evalFrm (Xi p z) (nabla p z (Yi p)) - evalFrm (Yi p z) (nabla p z (Xi p)) =
      κ p z • Li p z := by
  have q := h.lift_bracket ht ((motionX p).diff h) ((motionY p).diff h)
  rw [(motionX p).commutator h (motionY p), map_smul, zero_mul, sub_zero, one_mul, one_mul] at q
  exact q

/-!
### Deformation tensors of the exterior fields

For a Motion = a X + b Y + c L we use the tangent-lift Lie derivative.
The radial gauge drops out, except for a twist term annihilated by the
dot products. Crucially the strain of X modulo conformal terms pairs Y with A;
similarly Y pairs X with B. We use timelikeness of A,B on Schwarzschild.
-/

namespace Motion

variable {p z : V 4} {W : V 4 → V 4} {a b c : ℝ}
  (m : Motion p W a b c) (h : Ext p z)
include m h

lemma lie_ℓ (u) : IsLie W z u (fun q => ℓ p q.1 q.2) 0 := by
  refine (h.lie_dr (m.diff h) (m.vdr h u)).div_of
    (varyLie W u (h.vroot _)) h.rootpos.ne' ?_
  change 0 * root p z + ℓ p z u * _ = _
  rw [m.ell h]
  rarith

lemma lie_bt (u) : IsLie W z u (fun q => bt p q.1 q.2) (b * (κ p z * ℓ p z u)) := by
  have d := lie_clk (m.diff h) (m.vclk h u)
  refine (d.add ((varyLie W u (h.vT _)).mul (m.lie_ℓ h u))).change ?_
  rw [m.ell h]
  rarith

lemma lie_v (u) :
    IsLie W z u (fun q => Model.v p q.1) (twist p z a b • rot p (Model.v p z)) :=
  (varyLie W u (h.varV _)).change (by rw [m.ang h, map_smul])

lemma lie_bn (u) :
    IsLie W z u (fun q => bn p q.1 q.2) (twist p z a b • rot p (bn p z u)) := by
  have d := h.lie_dn (m.diff h) (m.vdn h u)
  have s := (varyLie W u (h.vS _)).mul (m.lie_ℓ h u)
  refine (d.add (s.smul (m.lie_v h u))).change ?_
  rw [m.ell h, bn, map_add, map_smul]
  module

lemma lie_dot (u) : IsLie W z u (fun q => Model.v p q.1 ⬝ᵥ bn p q.1 q.2) 0 :=
  ((m.lie_v h u).dot (m.lie_bn h u)).change (by
    rw [smul_dotProduct, dotProduct_smul, rot_dot, smul_neg, neg_add_cancel])

lemma lie_σ (u) :
    IsLie W z u (fun q => sigma p q.1) (2 * a * r z * root p z) := by
  have d : Vary z (W z) (Model.μ p) 0 :=
    ((Vary.const (Model.spin p)).dot (h.varAng (W z))).change (by
      rw [m.ang h, dotProduct_smul, zero_dotProduct, Model.v, dot_self_cross, smul_zero,
        zero_add])
  refine (varyLie W u ((h.vr _).sq.add d.sq)).change ?_
  rw [m.ell h]
  rarith

lemma lie_τ (u) :
    ∃ d, IsLie W z u (fun q => τ p q.1 q.2) d ∧
      d * sigma p z = b * (κ p z * ℓ p z u) - τ p z u * (2 * a * r z * root p z) := by
  refine ⟨_ / sigma p z, ?_, div_mul_cancel₀ _ h.σpos.ne'⟩
  refine ((m.lie_bt h u).sub (m.lie_dot h u)).div_of (m.lie_σ h u) h.σpos.ne' ?_
  rw [div_mul_cancel₀ _ h.σpos.ne', τ, sub_add_cancel, sub_zero]

lemma lie_δ {u d} (hd : IsLie W z u (fun q => τ p q.1 q.2) d) :
    IsLie W z u (fun q => δ p q.1 q.2)
      (twist p z a b • rot p (δ p z u) - d • Model.v p z) := by
  refine ((m.lie_bn h u).sub (hd.smul (m.lie_v h u))).change ?_
  rw [δ, map_sub, map_smul]
  module

lemma lie_angular {u d} (hd : IsLie W z u (fun q => τ p q.1 q.2) d) :
    IsLie W z u (fun q => δ p q.1 q.2 ⬝ᵥ δ p q.1 q.2)
      (-2 * d * (δ p z u ⬝ᵥ Model.v p z)) := by
  have e := m.lie_δ h hd
  refine (e.dot e).change ?_
  rw [dotProduct_comm (δ p z u), sub_dotProduct, smul_dotProduct, smul_dotProduct,
    rot_perp, dotProduct_comm (Model.v p z)]
  simp only [smul_eq_mul]
  rarith

lemma lie_conformal {u d} (hd : IsLie W z u (fun q => τ p q.1 q.2) d) :
    IsLie W z u
      (fun q => ℓ p q.1 q.2 ^ 2 - Δ p q.1 * τ p q.1 q.2 ^ 2 +
        δ p q.1 q.2 ⬝ᵥ δ p q.1 q.2)
      (2 * d * g p z u L -
        2 * a * (r z - Model.mass p) * root p z * τ p z u ^ 2) := by
  refine (((m.lie_ℓ h u).sq.sub ((varyLie W u (h.vΔ _)).mul hd.sq)).add
    (m.lie_angular h hd)).change ?_
  rw [m.ell h, h.g_L]
  rarith

lemma lie_metric (u) : IsLie W z u (metricQ p)
    (2 * (a * (α p z * g p z u u + g p z u (A p z) * g p z u (Y p z)) +
      b * (g p z u (B p z) * g p z u (X p z)))) := by
  obtain ⟨d, hd, he⟩ := m.lie_τ h u
  have k := (m.lie_σ h u).mul (m.lie_conformal h hd)
  refine lie_congr (k.change ?_) (h.eventually.mono fun _ hw => hw.metricQ_bl)
  rw [h.g_AY, h.g_BX, show g p z u u = metricQ p (z,u) from rfl, h.metricQ_bl,
    ← mul_assoc (α p z), α, div_mul_cancel₀ _ h.σpos.ne']
  rarith [he * g p z u L]

end Motion

namespace Ext

variable {p z : V 4} (h : Ext p z) (ht : Tor p z)
include h ht

public lemma deform_L : symPart (nabla p z (Li p)) = 0 := by
  rw [← map_zero symPart]
  change symPart (nablaLift p z (fun _ => L)) = _
  exact h.strain_eq ht ((motionL p).diff h) fun u =>
    ((motionL p).lie_metric h u).change (by simp)

public lemma deform_X :
    symPart (nabla p z (Xi p) - (α p z • e4 + rankOne (Ai p z) (Yi p z))) = 0 := by
  rw [map_sub, sub_eq_zero]
  change symPart (nablaLift p z (X p)) =
    symPart (_ + rankOne (lift p z (A p z)) (lift p z (Y p z)))
  refine h.strain_eq ht ((motionX p).diff h) fun u =>
    ((motionX p).lie_metric h u).change ?_
  rw [map_add, map_add, rank_eq, map_smul, evalFrm_e4_field,
    map_smul, one_mul, zero_mul, add_zero]
  rfl

public lemma deform_Y :
    symPart (nabla p z (Yi p) - rankOne (Bi p z) (Xi p z)) = 0 := by
  rw [map_sub, sub_eq_zero]
  change symPart (nablaLift p z (Y p)) =
    symPart (rankOne (lift p z (B p z)) (lift p z (X p z)))
  refine h.strain_eq ht ((motionY p).diff h) fun u =>
    ((motionY p).lie_metric h u).change ?_
  rw [rank_eq, zero_mul, one_mul, zero_add]

end Ext

/-!
## Strict positivity of redshift strain

In the region near and inside the horizon, we use an explicit exponential-in-radius
weight on the stationary plus ingoing field. Positivity is exhibited by decomposing
the raised strain into positive terms in duality with energy tensors.
-/

/-!
### Advanced Eddington–Finkelstein calculation

Lie derivative for the redshift field.
-/

public lemma static_Zi (z t) : Zi (tx t (sp z)) = Zi z := by
  simp only [Zi, Z, N, static_θ, static_Rv, static_r, static_x]

namespace Here

variable {z : V 4} (h : Here 0 z)
include h

lemma cN : ContDiffAt ℝ ∞ N z :=
  (((contDiffAt_x h.lt).pow 2).smul contDiffAt_const).sub h.cRv.fix

lemma cZ : ContDiffAt ℝ ∞ Z z :=
  (contDiffAt_const.mul h.cr.fix).exp.smul (contDiffAt_const.add h.cN)

public lemma cZi : ContDiffAt ℝ ∞ Zi z :=
  h.clift.fix.clm_apply h.cZ

lemma diffZ : DifferentiableAt ℝ Z z := h.cZ.differentiableAt (by simp)

end Here

namespace EF

/-- Region of the explicit EF profile. -/
structure Inside (z : V 4) : Prop extends Here 0 z where
  hz : 38/100 < x z

def d (z : V 4) : ℝ := 1/2 - x z

/-- Advanced time. -/
def adv (z : V 4) : ℝ := clk z - x z

def dv := fderiv ℝ adv

def wt (z : V 4) : ℝ := Real.exp (64 * r z)

lemma wt_pos (z) : 0 < wt z := Real.exp_pos _

lemma clk_N (z) : clk (N z) = x z ^ 2 := by
  rw [N, map_sub, map_smul, clk_L, clk_Rv, sub_zero, smul_eq_mul, mul_one]

namespace Inside

variable {z : V 4} (h : Inside z)
include h

lemma eventually : ∀ᶠ y in nhds z, Inside y := by
  filter_upwards [h.toHere.eventually, continuous_x.continuousAt.eventually (lt_mem_nhds h.hz)]
    with y hy hz
  exact ⟨hy, hz⟩

lemma cadv : ContDiffAt ℝ ∞ adv z :=
  clk.contDiff.contDiffAt.sub (contDiffAt_x h.lt)

lemma dv_eq (u) : dv z u = clk u - fderiv ℝ x z u := by
  unfold dv adv
  rw [fderiv_fun_sub clk.differentiableAt (h.varX u).diff, clk.fderiv]
  rfl

lemma dr_N : dr z (N z) = -1 := by simp [N, h.dr_L, h.dr_Rv]

lemma dv_N : dv z (N z) = 0 := by rw [h.dv_eq, clk_N, h.dx_eq, h.dr_N]; rarith

lemma dv_L : dv z L = 1 := by rw [h.dv_eq, clk_L, h.dx_L, sub_zero]

lemma dn_N : dn z (N z) = 0 := by simp [N, h.dn_L, h.dn_Rv]

lemma dv_Z : dv z (Z z) = wt z := by simp [Z, h.dv_L, h.dv_N, wt]

lemma dr_Z : dr z (Z z) = -wt z := by simp [Z, h.dr_L, h.dr_N, wt]

lemma dn_Z : dn z (Z z) = 0 := by simp [Z, h.dn_L, h.dn_N]

lemma metric_ef (u w) :
    g 0 z u w =
      dv z u * dr z w + dv z w * dr z u - 2 * d z * dv z u * dv z w +
      r z ^ 2 * (dn z u ⬝ᵥ dn z w) := by
  rw [h.metric, Model.gForm, Model.s_inner _ h.hz.le, Model.b_inner _ h.hz.le,
    Model.P_zero, Model.q_zero, Model.θ_zero, Model.θ_zero, Model.δ_zero, Model.δ_zero,
    h.dv_eq, h.dv_eq, clk_apply, clk_apply, h.dr_eq u, h.dr_eq w, dn, d, r]
  have := h.hx
  field_simp
  rarith

lemma g_N (u) : g 0 z u (N z) = -dv z u := by
  simp [h.metric_ef, h.dr_N, h.dv_N, h.dn_N]

lemma g_L (u) : g 0 z u L = dr z u - 2 * d z * dv z u := by
  simp [h.metric_ef, h.dr_L, h.dv_L, h.dn_L]

lemma vwt (u) : Vary z u wt (64 * wt z * dr z u) := by
  have d := (h.varR u).const_mul 64
  refine ⟨d.diff.exp, ?_⟩
  unfold wt
  rw [fderiv_exp d.diff, smul_apply, d.eq, smul_eq_mul]
  rarith

lemma lie_dv (u) :
    IsLie Z z u (fun q => dv q.1 q.2) (64 * wt z * dr z u) :=
  lie_d h.cadv h.diffZ ((h.vwt u).congr (h.eventually.mono fun _ hw => hw.dv_Z))

lemma lie_dr (u) :
    IsLie Z z u (fun q => dr q.1 q.2) (-(64 * wt z * dr z u)) :=
  h.toHere.lie_dr h.diffZ ((((Vary.const 0).sub (h.vwt u)).change (zero_sub _)).congr
    (h.eventually.mono fun _ hw => hw.dr_Z.trans (zero_sub _).symm))

lemma lie_dn (u) : IsLie Z z u (fun q => dn q.1 q.2) 0 :=
  h.toHere.lie_dn h.diffZ ((Vary.const 0).congr (h.eventually.mono fun _ hw => hw.dn_Z))

lemma lie_d (u) :
    IsLie Z z u (fun q => d q.1) (-(x z ^ 2 * wt z)) :=
  (varyLie Z u ((Vary.const (1/2)).sub (h.varX _))).change (by
    rw [h.dx_eq, h.dr_Z]; rarith)

lemma lie_metric (u) :
    IsLie Z z u (metricQ 0)
      (2 * wt z *
        (64 * dr z u * (dr z u - (1 + 2 * d z) * dv z u) +
          x z ^ 2 * dv z u ^ 2 - r z * (dn z u ⬝ᵥ dn z u))) := by
  have dv' := h.lie_dv u
  have cross := dv'.mul (h.lie_dr u)
  have dn' := h.lie_dn u
  have sphere := (varyLie Z u (h.varR _)).sq.mul (dn'.dot dn')
  have q := ((cross.add cross).sub ((((h.lie_d u).const_mul 2).mul dv').mul dv')).add sphere
  refine lie_congr (q.change ?_) (h.eventually.mono fun _ hw v => hw.metric_ef v v)
  rw [h.dr_Z, zero_dotProduct, dotProduct_zero]
  rarith

end Inside

/-!
### Strict redshift strain

A dual-cone decomposition, valid even a little outside the horizon.
-/

/-- Outgoing null. -/
def O (z : V 4) : V 4 := L - d z • N z

/-- Unit timelike, tilted toward O. -/
def K (z : V 4) : V 4 := (2:ℝ) • O z + (1/4:ℝ) • N z

def proj (z : V 4) (i : Fin 3) : V 3 := Pi.single i 1 - ang z i • ang z

/-- Angular projected unit vectors in the physical metric. -/
def U (z : V 4) (i : Fin 3) : V 4 := dpolar z 0 0 (x z • proj z i)

namespace Inside

variable {z : V 4} (h : Inside z)
include h

lemma tang (i) : ang z ⬝ᵥ x z • proj z i = 0 := by
  simp [dotProduct_smul, proj, dotProduct_sub, ang_dot h.lt]

lemma dr_U (i) : dr z (U z i) = 0 := by
  rw [h.dr_eq, U, fderiv_x_dpolar h.lt (h.tang i), mul_zero]

lemma dv_U (i) : dv z (U z i) = 0 := by
  rw [h.dv_eq, h.dx_eq, h.dr_U, mul_zero, sub_zero]
  rfl

lemma dn_U (i) : dn z (U z i) = x z • proj z i :=
  fderiv_ang_dpolar h.lt (h.tang i) _ _

lemma g_U (u i) : g 0 z u (U z i) = r z * dn z u i := by
  have ort : dn z u ⬝ᵥ ang z = 0 := by rw [dotProduct_comm]; exact ang_dot_fderiv h.lt u
  rw [h.metric_ef, h.dr_U, h.dv_U, h.dn_U, dotProduct_smul, proj,
    dotProduct_sub, dotProduct_single, dotProduct_smul, ort]
  simp only [smul_eq_mul]
  rarith [h.rx * (r z * dn z u i)]

lemma g_U_sq (i) : g 0 z (U z i) (U z i) ≤ 1 := by
  rw [h.g_U, h.dn_U, Pi.smul_apply, smul_eq_mul, ← mul_assoc, h.rx, one_mul]
  simp [proj, mul_self_nonneg]

lemma g_O (u) : g 0 z u (O z) = dr z u - d z * dv z u := by
  rw [O, g_sub, g_smul, h.g_L, h.g_N]
  rarith

lemma g_K (u) : g 0 z u (K z) = 2 * (dr z u - d z * dv z u) - dv z u / 4 := by
  rw [K, g_add, g_smul, g_smul, h.g_O, h.g_N]
  rarith

lemma dr_O : dr z (O z) = d z := by simp [O, h.dr_L, h.dr_N]
lemma dv_O : dv z (O z) = 1 := by simp [O, h.dv_L, h.dv_N]

lemma K_sq : g 0 z (K z) (K z) = -1 := by
  rw [h.g_K]
  simp only [K, map_add, map_smul, h.dr_O, h.dr_N, h.dv_O, h.dv_N, smul_eq_mul]
  rarith

lemma K_U (i) : g 0 z (U z i) (K z) = 0 := by simp [h.g_K, h.dr_U, h.dv_U]

lemma tO : 0 ≤ clk (O z) := by
  rw [O, map_sub, clk_L, map_smul, clk_N, smul_eq_mul]
  have hx : x z < 1 := by rarith [h.hx']
  have s : x z ^ 2 ≤ 1 := by rarith [hx, hx * h.hx]
  have dlt : d z < 1 := by rw [d]; rarith [h.hx]
  rarith [dlt * h.hx * h.hx, s]

lemma tK : 0 ≤ clk (K z) := by
  rw [K, map_add, map_smul, map_smul, clk_N, smul_eq_mul, smul_eq_mul]
  have := h.tO
  positivity

lemma cN : Causal (lift 0 z (N z)) :=
  h.causal (show 0 ≤ clk (N z) by rw [clk_N]; positivity)
    (by rw [h.g_N, h.dv_N, neg_zero])

lemma cO : Causal (lift 0 z (O z)) :=
  h.causal h.tO (by simp [h.g_O, h.dr_O, h.dv_O])

lemma cK : Timelike (lift 0 z (K z)) :=
  h.timelike h.tK (by rw [h.K_sq]; norm_num)

lemma cPlus (i) : Causal (lift 0 z (K z + U z i)) := by
  refine h.causal (add_nonneg h.tK (le_refl 0)) ?_
  rw [g_add, g_comm, g_add, h.K_sq, g_comm, h.K_U, g_comm, g_add, h.K_U]
  rarith [h.g_U_sq i]

lemma cMinus (i) : Causal (lift 0 z (K z - U z i)) := by
  refine h.causal (sub_nonneg.mpr h.tK) ?_
  rw [g_sub, g_comm, g_sub, h.K_sq, g_comm, h.K_U, g_comm, g_sub, h.K_U]
  rarith [h.g_U_sq i]

lemma timelike_Z : Timelike (Zi z) := by
  change Timelike (lift 0 z (wt z • (L + N z)))
  rw [map_smul]
  refine Timelike.smul (h.timelike (show 0 ≤ clk (L + N z) from ?_) ?_) (wt_pos _)
  · rw [map_add, clk_L, clk_N]
    positivity
  · rw [g_add, h.g_N, h.g_L, map_add, map_add, h.dv_L, h.dv_N, h.dr_L, h.dr_N, d]
    rarith [h.hx']

end Inside

def coeff (z : V 4) : ℝ := x z ^ 2 - 64 * d z * (1 + d z) - 1/8

structure Layer (z : V 4) : Prop extends Inside z where
  lo : 499/1000 ≤ x z
  hi : x z ≤ 66/100

lemma layer {z} (hz : x z ∈ Set.Icc 0.499 0.66) : Layer z := by
  have l : 499/1000 ≤ x z := by linarith [hz.1]
  have u : x z ≤ 66/100 := by linarith [hz.2]
  exact ⟨⟨⟨Model.zero_small, by rarith [l], by rarith [u]⟩, by rarith [l]⟩, l, u⟩

lemma Layer.bound {z} (h : Layer z) : 0 ≤ coeff z := by
  have s : 0 ≤ 1 + d z := by rw [d]; rarith [h.hi]
  rw [d] at s
  rw [coeff, d]
  rarith [h.lo, h.lo * h.lo, h.lo * s]

def pair (z u v : V 4) : Frm (V 4) :=
  rankOne (lift 0 z u) (lift 0 z v)

def angular (z : V 4) : Frm (V 4) :=
  ∑ i : Fin 3, pair z (K z + U z i) (K z - U z i)

/-- Explicit dual-cone representative of the redshift strain (up to symmetrization).
Starting from the angular term `-x ∑ U⊗U`, add `3x K⊗K` to obtain
`x ∑ (K+U)⊙(K-U)`. Here K has a small N-component to spend little of
the `N⊗N` coefficient. -/
def decomp (z : V 4) : Frm (V 4) :=
  wt z • ((56:ℝ) • pair z (O z) (O z)
    + (62:ℝ) • pair z (O z) (N z)
    + coeff z • pair z (N z) (N z)
    + x z • angular z
    + (2 - 3 * x z) • pair z (K z) (K z))

def quad (z u : V 4) : Frm (V 4) →L[ℝ] ℝ :=
  (mdotL (lift 0 z u)).comp (evalFrm (lift 0 z u))

lemma quad_pair (z u v w) :
    quad z u (pair z v w) = g 0 z u v * g 0 z u w :=
  rank_eq ..

variable {z : V 4}

lemma quad_angular (h : Inside z) (u) :
    quad z u (angular z) =
      3 * (g 0 z u (K z))^2 - r z ^ 2 * (dn z u ⬝ᵥ dn z u) := by
  have q (i) :
      quad z u (pair z (K z + U z i) (K z - U z i)) =
        (g 0 z u (K z))^2 - r z ^ 2 * (dn z u i * dn z u i) := by
    rw [quad_pair, g_add, g_sub, h.g_U]
    rarith
  simp [angular, map_sum, q, Finset.sum_sub_distrib, ← Finset.mul_sum, dotProduct]

lemma strain (h : Inside z) (ht : Tor 0 z) :
    symPart (nabla 0 z Zi) = symPart (decomp z) := by
  change symPart (nablaLift 0 z Z) = _
  refine h.strain_eq ht h.diffZ fun u => (h.lie_metric u).change ?_
  change _ = 2 * quad z u (decomp z)
  simp only [decomp, map_smul, map_add, quad_pair, quad_angular h, smul_eq_mul,
    h.g_O, h.g_N, h.g_K, coeff]
  rarith [h.rx * (wt z * r z * (dn z u ⬝ᵥ dn z u))]

lemma Layer.strict (h : Layer z) (ht : Tor 0 z) : Strict (nabla 0 z Zi) := by
  intro q hp hpos
  rw [strain h.toInside ht]
  let Q := q.comp symPart.toLinearMap
  change 0 < Q (decomp z)
  have ang : 0 ≤ Q (angular z) := by
    rw [angular, map_sum]
    exact Finset.sum_nonneg fun i _ => hp _ _ (h.cPlus i) (h.cMinus i)
  simp only [decomp, map_add, map_smul, smul_eq_mul]
  refine mul_pos (wt_pos _) (add_pos_of_nonneg_of_pos ?_
    (mul_pos (by rarith [h.hi]) (hpos _ h.cK)))
  refine add_nonneg ?_ (mul_nonneg h.hx.le ang)
  refine add_nonneg ?_ (mul_nonneg h.bound (hp _ _ h.cN h.cN))
  exact add_nonneg (mul_nonneg (by norm_num) (hp _ _ h.cO h.cO))
    (mul_nonneg (by norm_num) (hp _ _ h.cO h.cN))

end EF

/-!
## Final inputs

We use the model solution here to supply torsion freedom (`Tor`);
the rest of the deformation calculations only needed the explicit frame background.
-/

public lemma Here.tor [CartanAPI] [Model.Solution] {p z} (h : Here p z) : Tor p z :=
  Phy.torsionFree (Model.rawVac h.hp h.band) h.hx.ne'

public lemma timelike_Z {z} (hx : x z ∈ Set.Icc 0.499 0.66) : Timelike (Zi z) :=
  (EF.layer hx).timelike_Z

public lemma strict [CartanAPI] [Model.Solution] {z} (hx : x z ∈ Set.Icc 0.499 0.66) :
    Strict (nabla 0 z Zi) :=
  (EF.layer hx).strict (EF.layer hx).tor

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.C.Geo

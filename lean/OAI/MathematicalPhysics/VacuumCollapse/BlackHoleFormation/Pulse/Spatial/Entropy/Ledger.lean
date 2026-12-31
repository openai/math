module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Spatial.Entropy.Frame
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Spatial.Entropy.Squares
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Currents and the energy ledger

Reduction to a few scalar quantities and a current. Up to an error,
divergence is favorable, giving a strictly positive payment on the
"reserve": all curvature squares times the weight. Since at the singular
end the energy is degenerate compared with the reserve, this will be
important for the absorption.

The divergence calculation is the same for both wings; `damping` is picked so
the bad-bad interaction in the error vanishes in the corner.

* Past: damping is negative. We march toward positive x.
* Future: damping is positive. We estimate from x=1 toward zero.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Spatial.Entropy

set_option autoImplicit false

noncomputable section
open SmoothBranching
open scoped SmoothBranching.RealArith

open SmoothBranching.Ultra
open Set Filter Topology
open scoped ContDiff SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

variable {p : Pt}

@[expose] public section

/-! ## Currents and ledgers -/

inductive Component
  | depth
  | time
  | one
  | two

abbrev Current := Component → Pt → ℝ

namespace Current

def Regular (j : Current) (p : Pt) : Prop :=
  ∀ c, ContDiffAt ℝ 1 (j c) p

def div (j : Current) (p : Pt) :=
  Dir.X.D (j .depth) p + Dir.T.D (j .time) p +
  Dir.H₁.D (j .one) p + Dir.H₂.D (j .two) p

theorem Regular.continuous_div {j : Current} (h : Regular j p) :
    ContinuousAt j.div p := by
  have c (i) (a : Dir) : ContinuousAt (a.D (j i)) p :=
    (a.cd_D (k := 0) (by rw [zero_add]; exact h i)).continuousAt
  exact (((c _ .X).add (c _ .T)).add (c _ .H₁)).add (c _ .H₂)

variable {ι : Type} {j : ι → Current} {s : Finset ι}

def sum (s : Finset ι) (j : ι → Current) : Current :=
  fun c p => ∑ i ∈ s, j i c p

theorem regular_sum (h : ∀ i ∈ s, Regular (j i) p) : Regular (sum s j) p :=
  fun c => .sum (fun i hi => h i hi c)

theorem div_sum (h : ∀ i ∈ s, Regular (j i) p) :
    (sum s j).div p = ∑ i ∈ s, (j i).div p := by
  have e (c) (a : Dir) : a.D (sum s j c) p = ∑ i ∈ s, a.D (j i c) p := by
    unfold Dir.D sum
    rw [fderiv_fun_sum (fun i hi => (h i hi c).differentiableAt one_ne_zero), sum_apply]
  simp only [div, e, Finset.sum_add_distrib]

end Current

def orientation : Wing → ℝ
  | .past => 1
  | .future => -1

/-- Scalar accounting:

* `core`: energy density, the reference form (not using coefficients).
* `reserve`: analogous for the full curvature vector.
* `j`: energy current using actual coefficients; we want its depth
component comparable to `core`.
-/
structure Ledger (w : Wing) where
  core : Pt → ℝ
  reserve : Pt → ℝ
  j : Current

namespace Ledger

variable {w : Wing} (l : Ledger w)

/-- Failure of divergence to have the right sign and pay for
one eighth of the reserve. -/
def loss (p : Pt) :=
  max (orientation w * l.j.div p + l.reserve p / 8) 0

/-- Available even away from the bootstrap regime. -/
structure Regular (p : Pt) : Prop where
  cd : ContDiffAt ℝ 1 l.core p
  reserve : ContDiffAt ℝ 1 l.reserve p
  nonneg : 0 ≤ l.reserve p
  le : p.x * l.reserve p ≤ l.core p

/-- Good current. -/
structure OK (p : Pt) : Prop where
  cd : l.j.Regular p
  lo : l.core p ≤ 5 * l.j .depth p
  hi : l.j .depth p ≤ 2 * l.core p
  nonneg : 0 ≤ l.j .time p
  time : l.j .time p ≤ l.reserve p

variable {l : Ledger w}

theorem Regular.core_nonneg (h : l.Regular p) (hx : 0 ≤ p.x) : 0 ≤ l.core p :=
  (mul_nonneg hx h.nonneg).trans h.le

theorem Regular.loss (h : l.Regular p) (ok : l.OK p) : ContinuousAt l.loss p :=
  ((ok.cd.continuous_div.const_mul _).add (h.reserve.continuousAt.div_const _)).max continuousAt_const

variable {ι : Type} {s : Finset ι} {f : ι → Ledger w}

def sum (s : Finset ι) (f : ι → Ledger w) : Ledger w where
  core p := ∑ i ∈ s, (f i).core p
  reserve p := ∑ i ∈ s, (f i).reserve p
  j := Current.sum s (fun i => (f i).j)

theorem regular_sum (h : ∀ i ∈ s, (f i).Regular p) : (sum s f).Regular p := by
  constructor
  · exact .sum fun i hi => (h i hi).cd
  · exact .sum fun i hi => (h i hi).reserve
  · exact Finset.sum_nonneg fun i hi => (h i hi).nonneg
  · simp only [sum, Finset.mul_sum]
    exact Finset.sum_le_sum fun i hi => (h i hi).le

theorem ok_sum (h : ∀ i ∈ s, (f i).OK p) : (sum s f).OK p := by
  constructor
  · exact Current.regular_sum fun i hi => (h i hi).cd
  · simp only [sum, Current.sum, Finset.mul_sum]
    exact Finset.sum_le_sum fun i hi => (h i hi).lo
  · simp only [sum, Current.sum, Finset.mul_sum]
    exact Finset.sum_le_sum fun i hi => (h i hi).hi
  · exact Finset.sum_nonneg fun i hi => (h i hi).nonneg
  · exact Finset.sum_le_sum fun i hi => (h i hi).time

theorem loss_sum (h : ∀ i ∈ s, (f i).OK p) :
    (sum s f).loss p ≤ ∑ i ∈ s, (f i).loss p := by
  apply max_le
  · simp only [sum, Current.div_sum (fun i hi => (h i hi).cd), Finset.mul_sum,
      Finset.sum_div, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun _ _ => le_max_left ..
  · exact Finset.sum_nonneg fun _ _ => le_max_right ..

end Ledger

/-! ## Squares and costs -/

namespace Square

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Square E)

theorem cost {A B : Hy ℝ} {x y : Hy E} (hx : x ◁ A) (hy : y ◁ B) :
    s.bil x y ≲ A * B :=
  ((hx.map s.bil).act hy).real

theorem cost_sq {A : Hy ℝ} {x : Hy E} (hx : x ◁ A) :
    s.sq x ≲ A ^ 2 := by
  simpa only [sq, pow_two] using s.cost hx hx

theorem cd {f : Pt → E} {p : Pt} (h : ContDiffAt ℝ 1 f p) :
    ContDiffAt ℝ 1 (fun p => s.sq (f p)) p :=
  (s.bil.contDiff.contDiffAt.comp _ h).clm_apply h

end Square

theorem Costs.dot {v w : Hy V} {A B : Hy ℝ} (hv : v ◁ A) (hw : w ◁ B) :
    vdot v w ≲ A * B := vsquare.cost hv hw

/-! ## Depth weight -/

def weight (w : Wing) (x : ℝ) := x ^ w.a

def rate (w : Wing) (x : ℝ) := w.a * x ^ (w.a - 1)

def damping (w : Wing) := 1 + w.a + 2 * reaction w

variable {w : Wing}

theorem weight_past (x : ℝ) : weight .past x = 1 := Real.rpow_zero _

theorem rate_past (x : ℝ) : rate .past x = 0 := zero_mul _

theorem weight_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ weight w x :=
  Real.rpow_nonneg hx _

theorem weight_deriv (x : ℝ) : HasDerivAt (weight w) (rate w x) x := by
  cases w
  · rw [funext weight_past, rate_past]; exact hasDerivAt_const _ _
  · exact Real.hasDerivAt_rpow_const (.inr (by norm_num [Wing.a]))

theorem weight_cd {x : ℝ} : ContDiffAt ℝ 1 (weight w) x := by
  cases w
  · rw [funext weight_past]; exact contDiffAt_const
  · rw [← Nat.cast_one]
    exact contDiffAt_id.rpow_const_of_le (by norm_num [Wing.a])

theorem rate_mul (w : Wing) (x : ℝ) : rate w x * x = w.a * weight w x := by
  unfold rate weight
  by_cases hx : x = 0
  · subst x
    cases w <;> norm_num [Wing.a, Real.zero_rpow]
  · rw [mul_assoc, ← Real.rpow_add_one hx, sub_add_cancel]

/-! ## A single mode -/

/-- Unknowns and coefficients for a single commuted equation. -/
structure Mode (U : Type) (w : Wing) where
  u : Pt → U
  v : Pt → V
  m : Pt → MatrixV
  c₁ : Pt → MatrixV
  c₂ : Pt → MatrixV

namespace Mode

variable {U : Type} (g : Mode U w)

/-- Spatial terms and nominal reaction. -/
def side (p : Pt) :=
  Tproj (Dir.T.D g.v p) + g.c₁ p (Dir.H₁.D g.v p) +
    g.c₂ p (Dir.H₂.D g.v p) - reaction w • g.v p

def conormal (p : Pt) := g.m p (Dir.N.D g.v p) + g.side p

/-- Principal terms minus nominal reaction. -/
def residual (p : Pt) := Gproj (dx g.v p) + g.conormal p

theorem residual_eq (p : Pt) :
    g.residual p = normal p.x (g.m p) (dx g.v p) + g.side p := by
  rw [residual, conormal, D_N, map_smul, ← add_assoc]
  rfl

def variation (p : Pt) :=
  Dir.N.D g.m p + Dir.H₁.D g.c₁ p + Dir.H₂.D g.c₂ p

/-- Lower-order errors besides the residual. -/
def excess (p : Pt) : V :=
  (1+w.a) • (g.m p (g.v p) - g.v p) + g.variation p (g.v p)

/-- Terms in the divergence controlled by sign. -/
def leading (p : Pt) : ℝ :=
  rate w p.x * vsq (Gproj (g.v p)) + weight w p.x * damping w * vsq (g.v p)

variable [NormedAddCommGroup U] [NormedSpace ℝ U]

/-- Current for a single probe. -/
def current (s : Square U) : Current
  | .depth, p =>
    s.sq (g.u p) + weight w p.x *
      (vdot (g.v p) (Gproj (g.v p)) + p.x * vdot (g.v p) (g.m p (g.v p)))
  | .time, p => weight w p.x * vdot (g.v p) (Tproj (g.v p))
  | .one, p => weight w p.x * vdot (g.v p) (g.c₁ p (g.v p))
  | .two, p => weight w p.x * vdot (g.v p) (g.c₂ p (g.v p))

/-- Conditions for the divergence identity. -/
structure Regular (p : Pt) : Prop where
  u : ContDiffAt ℝ 1 g.u p
  v : ContDiffAt ℝ 1 g.v p
  m : ContDiffAt ℝ 1 g.m p
  c₁ : ContDiffAt ℝ 1 g.c₁ p
  c₂ : ContDiffAt ℝ 1 g.c₂ p
  sm : PDE.IsSym vdot (g.m p)
  s₁ : PDE.IsSym vdot (g.c₁ p)
  s₂ : PDE.IsSym vdot (g.c₂ p)

end Mode

/-! ## Leibniz bookkeeping -/

end

section

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

structure Records (a : Dir) (p : Pt) (f : Pt → E) (r : E) : Prop where
  cd : ContDiffAt ℝ 1 f p
  eq : a.D f p = r

namespace Records

variable {a : Dir} {f : Pt → E} {r : E}

theorem self (a : Dir) (h : ContDiffAt ℝ 1 f p) : Records a p f (a.D f p) :=
  ⟨h, rfl⟩

theorem map (hf : Records a p f r) (L : E →L[ℝ] F) :
    Records a p (fun x => L (f x)) (L r) :=
  ⟨L.contDiff.contDiffAt.comp _ hf.cd,
    by rw [a.D_map L (hf.cd.differentiableAt one_ne_zero), hf.eq]⟩

theorem act {m : Pt → E →L[ℝ] F} {m' : E →L[ℝ] F} (hm : Records a p m m')
    (hf : Records a p f r) :
    Records a p (fun x => m x (f x)) (m p r + m' (f p)) :=
  ⟨hm.cd.clm_apply hf.cd, by
    rw [a.D_apply (hm.cd.differentiableAt one_ne_zero) (hf.cd.differentiableAt one_ne_zero),
      hm.eq, hf.eq]⟩

theorem add {g : Pt → E} {s} (hf : Records a p f r) (hg : Records a p g s) :
    Records a p (fun x => f x + g x) (r+s) := by
  refine ⟨hf.cd.add hg.cd, ?_⟩
  rw [Dir.D, fderiv_fun_add (hf.cd.differentiableAt one_ne_zero)
    (hg.cd.differentiableAt one_ne_zero), ← hf.eq, ← hg.eq]
  rfl

theorem mul {f g : Pt → ℝ} {r s} (hf : Records a p f r) (hg : Records a p g s) :
    Records a p (fun x => f x * g x) (f p * s + r * g p) :=
  (hf.map (.mul ℝ ℝ)).act hg

theorem square (hf : Records a p f r) (s : Square E) :
    Records a p (fun x => s.sq (f x)) (2 * s.bil (f p) r) := by
  have h := (hf.map s.bil).act hf
  rw [s.comm r, ← two_mul] at h
  exact h

variable {v : Pt → V} {v' : V}

theorem flux_const (hv : Records a p v v') {m : MatrixV} (hs : PDE.IsSym vdot m) :
    Records a p (fun x => vdot (v x) (m (v x))) (2 * vdot (v p) (m v')) := by
  have h := (hv.map vdot).act (hv.map m)
  rw [vdot_comm v', hs, ← two_mul] at h
  exact h

theorem flux (hv : Records a p v v') {m : Pt → MatrixV} {m' : MatrixV}
    (hm : Records a p m m') (hs : PDE.IsSym vdot (m p)) :
    Records a p (fun x => vdot (v x) (m x (v x)))
      (2 * vdot (v p) (m p v') + vdot (v p) (m' (v p))) := by
  have h := (hv.map vdot).act (hm.act hv)
  rw [vdot_comm v', hs, map_add, add_right_comm, ← two_mul] at h
  exact h

theorem x_coord (p : Pt) : Records .X p Pt.x 1 := by
  change Records .X p xform 1
  refine ⟨xform.contDiff.contDiffAt, ?_⟩
  rw [Dir.D, xform.hasFDerivAt.fderiv]
  rfl

theorem weight_der (a : Dir) (p : Pt) (w : Wing) :
    Records a p (fun p => weight w p.x) ((a.val p).x * rate w p.x) := by
  change Records a p (weight w ∘ xform) _
  refine ⟨weight_cd.comp _ xform.contDiff.contDiffAt, ?_⟩
  rw [Dir.D, (((weight_deriv _).hasFDerivAt).comp p xform.hasFDerivAt).fderiv]
  rfl

theorem weightX (p : Pt) (w : Wing) :
    Records .X p (fun p => weight w p.x) (rate w p.x) := by
  rw [← one_mul (rate ..)]
  exact weight_der _ p w

theorem weighted {f : Pt → ℝ} {r} (h : Records a p f r)
    (hz : (a.val p).x = 0) (w : Wing) :
    Records a p (fun p => weight w p.x * f p) (weight w p.x * r) := by
  have t := (weight_der a p w).mul h
  rw [hz, zero_mul, zero_mul, add_zero] at t
  exact t

end Records
end

private theorem dx_eq {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : Pt → E) :
    dx f = Dir.X.D f := rfl

private theorem combine {J : Current} {x t a b d : ℝ}
    (hx : Records .X p (J .depth) x)
    (ht : Records .T p (J .time) t)
    (ha : Records .H₁ p (J .one) a)
    (hb : Records .H₂ p (J .two) b)
    (e : x+t+a+b = d) :
    J.Regular p ∧ J.div p = d := by
  constructor
  · rintro (_|_|_|_)
    · exact hx.cd
    · exact ht.cd
    · exact ha.cd
    · exact hb.cd
  · rw [Current.div, hx.eq, ht.eq, ha.eq, hb.eq, e]

namespace Mode

variable {U : Type} [NormedAddCommGroup U] [NormedSpace ℝ U] {w : Wing} {g : Mode U w}

/-- Divergence identity for a single mode. -/
public theorem divergence (h : g.Regular p) (s : Square U) :
    (g.current s).Regular p ∧
    (g.current s).div p = g.leading p +
      2 * s.bil (g.u p) (dx g.u p) +
      weight w p.x * (2 * vdot (g.v p) (g.residual p) + vdot (g.v p) (g.excess p)) := by
  have v (a) := Records.self a h.v
  have u := (Records.self .X h.u).square s
  have m := (v .X).flux (.self _ h.m) h.sm
  have G := (v .X).flux_const (skip_sym 4)
  have x := u.add ((Records.weightX p w).mul (G.add ((Records.x_coord p).mul m)))
  have t := (v .T).flux_const (skip_sym 0)
  have a := (v .H₁).flux (.self _ h.c₁) h.s₁
  have b := (v .H₂).flux (.self _ h.c₂) h.s₂
  refine combine x (t.weighted rfl w) (a.weighted rfl w) (b.weighted rfl w) ?_
  clear u m G x t a b v
  simp only [leading, excess, residual, conormal, side, Gproj, Tproj, D_N, dx_eq,
    variation, damping, add_apply, smul_apply, map_add, map_sub, map_smul,
    smul_eq_mul, vdot_skip]
  unfold vsq
  rarith [rate_mul w p.x * vdot (g.v p) (g.m p (g.v p))]

end Mode

/-! ## Ledger entry for a mode -/

@[expose] public section

variable {U : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]

namespace Mode

variable {w : Wing} (g : Mode U w) (s : Square U) (p : Pt)

def entry : Ledger w where
  core p := s.sq (g.u p) + weight w p.x * refSq p.x (g.v p)
  reserve p := weight w p.x * vsq (g.v p)
  j := g.current s

theorem reg (hx : 0 ≤ p.x) (hu : ContDiffAt ℝ 1 g.u p) (hv : ContDiffAt ℝ 1 g.v p) :
    (g.entry s).Regular p := by
  have x : ContDiffAt ℝ 1 Pt.x p := contDiffAt_fst.snd
  have a := (weight_cd (w := w)).comp p x
  have v := vsquare.cd hv
  have good := vsquare.cd (Gproj.contDiff.contDiffAt.comp _ hv)
  have pos : 0 ≤ weight w p.x := weight_nonneg hx
  refine ⟨(s.cd hu).add (a.mul (good.add (x.mul v))), a.mul v,
    mul_nonneg pos (vsq_nonneg _), ?_⟩
  dsimp only [entry, refSq]
  rarith [s.nonneg (g.u p), pos * vsq_nonneg (Gproj (g.v p))]

theorem ok (hx : 0 ≤ p.x) (hr : g.Regular p) (hm : Coercive p.x (g.m p)) :
    (g.entry s).OK p := by
  have vg : vdot (g.v p) (Gproj (g.v p)) = vsq (Gproj (g.v p)) := vdot_skip 4 _
  have h : 0 ≤ weight w p.x := weight_nonneg hx
  constructor
  · exact (g.divergence hr s).1
  · simp only [entry, current, vg, ← normal_flux]
    rarith [(hm (g.v p)).1 * h, s.nonneg (g.u p)]
  · simp only [entry, current, vg, ← normal_flux]
    rarith [(hm (g.v p)).2 * h, s.nonneg (g.u p)]
  · simp only [entry, current, Tproj, vdot_skip]
    exact mul_nonneg h (vsq_nonneg _)
  · simp only [entry, current, Tproj, vdot_skip]
    exact mul_le_mul_of_nonneg_left (skip_le 0 _) h

/-- Both wings work because of our choice of depth weights. -/
theorem dissipates (hx : 0 ≤ p.x) :
    orientation w * g.leading p + (g.entry s).reserve p / 8 ≤ 0 := by
  have hr : orientation w * rate w p.x ≤ 0 := by
    cases w
    · rw [rate_past, mul_zero]
    · exact mul_nonpos_of_nonpos_of_nonneg (by norm_num [orientation])
        (mul_nonneg (by norm_num [Wing.a]) (Real.rpow_nonneg hx _))
  have hd : orientation w * damping w ≤ -(1/8) := by
    cases w <;> norm_num [orientation, damping, reaction, Wing.a, Wing.κ]
  dsimp only [leading, entry]
  rarith [hr * vsq_nonneg (Gproj (g.v p)),
    hd * mul_nonneg (weight_nonneg (w := w) hx) (vsq_nonneg (g.v p))]

theorem loss (hx : 0 ≤ p.x) (hr : g.Regular p) :
    (g.entry s).loss p ≤
      |2 * s.bil (g.u p) (dx g.u p) +
        weight w p.x * (2 * vdot (g.v p) (g.residual p) + vdot (g.v p) (g.excess p))| := by
  apply max_le _ (abs_nonneg _)
  change orientation w * (g.current s).div p + _ ≤ _
  rw [(g.divergence hr s).2, add_assoc, mul_add, add_right_comm]
  exact (add_le_of_nonpos_left (g.dissipates s p hx)).trans (sign_le w _)
where
  sign_le (w : Wing) (a : ℝ) : orientation w * a ≤ |a| := by
    cases w
    · simpa only [orientation, one_mul] using le_abs_self a
    · simpa only [orientation, neg_mul, one_mul] using neg_le_abs a

end Mode

end

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Spatial.Entropy

module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Cone.Carve.Causal.Ship
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith

/-!
# Preparing launch jets of a wave solution

A preliminary smooth function is to be corrected by the outgoing wave
solver without changing its launch data. We will need high vanishing of
the residual at launch in order to split it. Here we show how to achieve
that. This works also with a feedback term that respects launch jet
vanishing, and is for the causal solver for PRS I.G.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Cone.Carve.Causal

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped RealArith

open Filter Cyl
open scoped ContDiff Topology FastInstances
open scoped FastInstances.Normed
attribute [local instance 1002] Pi.addCommGroup Pi.addCommMonoid Pi.module

/-! ## Finite vanishing

We use local bounds by a power of the transverse linear coordinate, convenient
also for vanishing proofs for stress. For sufficiently differentiable functions
one could equivalently use vanishing of jets. The differentiation lemmas below
all follow by Taylor's theorem; we give a direct induction using just
mean value.
-/

variable {n : ℕ} {E F G : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

variable {k l : ℕ} {ι : Type} [Fintype ι]

structure Axis (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] where
  t : X →L[ℝ] ℝ
  u : X
  unit : t u = 1
  s : Set X
  op : IsOpen s

namespace Axis

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

def Van (a : Axis X) (k : ℕ) (f : X → E) : Prop :=
  ∀ x ∈ a.s, a.t x = 0 → ∃ C ≥ 0, ∀ᶠ y in 𝓝 x, ‖f y‖ ≤ C * |a.t y| ^ k

def Cd (a : Axis X) (k : ℕ) (f : X → E) : Prop :=
  ∀ x ∈ a.s, ContDiffAt ℝ k f x

variable {a : Axis X} {f g : X → E} {h : X → F} {x : X}

section

omit [NormedSpace ℝ E] [NormedSpace ℝ F]

lemma Van.zero : a.Van k (fun _ => (0 : E)) :=
  fun _ _ _ => ⟨0, le_rfl, Eventually.of_forall fun _ => by rw [norm_zero, zero_mul]⟩

lemma Van.eq (hf : a.Van k f) (e : ∀ y ∈ a.s, f y = g y) : a.Van k g := by
  intro x hx hz
  obtain ⟨C,hc,h⟩ := hf x hx hz
  exact ⟨C, hc, (h.and (a.op.eventually_mem hx)).mono fun y hy => by
    rw [← e y hy.2]
    exact hy.1⟩

lemma Van.low (hf : a.Van k f) (hl : l ≤ k := by omega) : a.Van l f := by
  intro x hx hz
  obtain ⟨C,hc,h⟩ := hf x hx hz
  have h1 : ∀ᶠ y in 𝓝 x, |a.t y| < 1 :=
    (a.t.continuous.abs.tendsto x).eventually (gt_mem_nhds (by simp [hz]))
  exact ⟨C, hc, (h.and h1).mono fun _ hy =>
    hy.1.trans (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (abs_nonneg _) hy.2.le hl) hc)⟩

lemma Van.az (hf : a.Van k f) (hx : x ∈ a.s) (hz : a.t x = 0)
    (hk : 1 ≤ k := by omega) : f x = 0 := by
  obtain ⟨_,_,h⟩ := hf.low hk x hx hz
  simpa [hz] using h.self_of_nhds

lemma Van.bound (hf : a.Van k f) {D : ℝ} (hd : 0 ≤ D)
    (e : ∀ y ∈ a.s, ‖h y‖ ≤ D * ‖f y‖) : a.Van k h := by
  intro x hx hz
  obtain ⟨C,hc,hb⟩ := hf x hx hz
  refine ⟨_, mul_nonneg hd hc, ?_⟩
  filter_upwards [hb, a.op.eventually_mem hx] with y hy hy'
  rw [mul_assoc]
  exact (e y hy').trans (mul_le_mul_of_nonneg_left hy hd)

lemma Van.mono (hf : a.Van k f) (e : ∀ y ∈ a.s, ‖h y‖ ≤ ‖f y‖) : a.Van k h :=
  hf.bound zero_le_one fun y hy => by rw [one_mul]; exact e y hy

lemma Van.add (hf : a.Van k f) (hg : a.Van k g) :
    a.Van k (fun y => f y + g y) := by
  intro x hx hz
  obtain ⟨C,hc,h⟩ := hf x hx hz
  obtain ⟨D,hd,i⟩ := hg x hx hz
  refine ⟨_, add_nonneg hc hd, (h.and i).mono fun y hy => ?_⟩
  rw [add_mul]
  exact (norm_add_le ..).trans (add_le_add hy.1 hy.2)

lemma Van.neg (hf : a.Van k f) : a.Van k (fun y => - f y) :=
  hf.mono fun _ _ => (norm_neg _).le

lemma Van.sub (hf : a.Van k f) (hg : a.Van k g) :
    a.Van k (fun y => f y - g y) :=
  (hf.add hg.neg).eq fun _ _ => (sub_eq_add_neg ..).symm

lemma Van.norm (hf : a.Van k f) : a.Van k (fun y => ‖f y‖) :=
  hf.mono fun _ _ => (norm_norm _).le

lemma Van.pair (hf : a.Van k f) (hh : a.Van k h) : a.Van k (fun y => (f y, h y)) :=
  (hf.norm.add hh.norm).mono fun y _ => by
    rw [Prod.norm_def]
    exact (max_le (le_add_of_nonneg_right (norm_nonneg _))
      (le_add_of_nonneg_left (norm_nonneg _))).trans (le_abs_self _)

lemma Van.sum {p : ι → X → E} (hp : ∀ i, a.Van k (p i)) :
    a.Van k (fun y => ∑ i, p i y) := by
  classical
  induction (Finset.univ (α := ι)) using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact .zero
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hp i).add ih

lemma van_ct (hf : ∀ y ∈ a.s, ContinuousAt f y) : a.Van 0 f := by
  intro x hx _
  refine ⟨‖f x‖ + 1, by positivity, ?_⟩
  filter_upwards [(hf x hx).norm.eventually (gt_mem_nhds (lt_add_one _))] with y hy
  rw [pow_zero, mul_one]
  exact le_of_lt hy

lemma van_t (a : Axis X) : a.Van 1 a.t :=
  fun _ _ _ => ⟨1, zero_le_one, Eventually.of_forall fun _ => by rw [one_mul,pow_one]; exact le_rfl⟩

lemma Van.const (v : E) : a.Van 0 (fun _ => v) := van_ct fun _ _ => continuousAt_const

lemma Van.mul {p q : X → ℝ} (hp : a.Van k p) (hq : a.Van l q) :
    a.Van (k+l) (fun y => p y * q y) := by
  intro x hx hz
  obtain ⟨C,hc,h⟩ := hp x hx hz
  obtain ⟨D,hd,i⟩ := hq x hx hz
  refine ⟨_, mul_nonneg hc hd, (h.and i).mono fun y hy => ?_⟩
  rw [pow_add, mul_mul_mul_comm C, norm_mul]
  exact mul_le_mul hy.1 hy.2 (norm_nonneg _) ((norm_nonneg _).trans hy.1)

end

lemma Van.scale (hf : a.Van k f) {p : X → ℝ} (hp : a.Van l p) :
    a.Van (k+l) (fun y => p y • f y) :=
  (hf.norm.mul hp.norm).mono fun _ _ => by
    rw [norm_smul, mul_comm]
    exact le_abs_self _

lemma Van.act (hf : a.Van k f) {A : X → E →L[ℝ] F} (hA : a.Van 0 A) :
    a.Van k (fun y => A y (f y)) :=
  (hf.norm.mul hA.norm).mono fun y _ =>
    ((A y).le_opNorm _).trans ((mul_comm ..).le.trans (le_abs_self _))

omit [NormedSpace ℝ E] in
lemma Van.pi {p : X → ι → E} (hp : ∀ i, a.Van k (fun y => p y i)) : a.Van k p := by
  refine (Van.sum (fun i => (hp i).norm)).mono fun y _ => le_trans ?_ (le_abs_self _)
  exact (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)).mpr fun i =>
    Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ i)

lemma Cd.low (hf : a.Cd k f) (hl : l ≤ k := by omega) : a.Cd l f :=
  fun y hy => (hf y hy).of_le (by exact_mod_cast hl)

lemma Cd.ct (hf : a.Cd k f) (y : X) (hy : y ∈ a.s) : ContinuousAt f y :=
  (hf y hy).continuousAt

lemma Cd.v (hf : a.Cd k f) : a.Van 0 f := van_ct hf.ct

lemma Cd.d (hf : a.Cd k f) (hx : x ∈ a.s) (hk : 1 ≤ k := by omega) :
    DifferentiableAt ℝ f x :=
  (hf x hx).differentiableAt (by exact_mod_cast Nat.ne_zero_of_lt hk)

def der (v : X) (f : X → E) (x : X) := fderiv ℝ f x v

lemma Cd.diff (hf : a.Cd k f) (v : X) (hl : l + 1 ≤ k := by omega) :
    a.Cd l (der v f) :=
  fun _ hx => ((hf _ hx).fderiv_right (by exact_mod_cast hl)).clm_apply contDiffAt_const

lemma line (hf : a.Cd 1 f) (x v : X) (t : ℝ) (h : x + t • v ∈ a.s) :
    HasDerivAt (fun r : ℝ => f (x + r • v)) (der v f (x + t • v)) t :=
  (hf.d h).hasFDerivAt.comp_hasDerivAt t (by
    simpa only [one_smul] using ((hasDerivAt_id' t).smul_const v).const_add x)

lemma primitive (hf : a.Cd 1 f) (hz : ∀ x ∈ a.s, a.t x = 0 → f x = 0)
    (h : a.Van k (der a.u f)) : a.Van (k+1) f := by
  intro x hx ht
  obtain ⟨C,hc,hb⟩ := h x hx ht
  obtain ⟨ε,he,hε⟩ := Metric.eventually_nhds_iff_ball.mp ((a.op.eventually_mem hx).and hb)
  let b y := y - a.t y • a.u
  have cb : Continuous b :=
    continuous_id.sub (a.t.continuous.smul continuous_const)
  have bx : b x = x := by simp [b,ht]
  have hb : ∀ᶠ y in 𝓝 x, b y ∈ Metric.ball x ε :=
    (cb.tendsto x).eventually (by rw [bx]; exact Metric.ball_mem_nhds x he)
  refine ⟨C, hc, (hb.and (Metric.eventually_nhds_iff_ball.mpr ⟨ε, he, fun _ hy => hy⟩)).mono
    fun y ⟨hy',hy⟩ => ?_⟩
  have e : y - b y = a.t y • a.u := sub_sub_cancel ..
  let z (r : ℝ) := b y + r • (y - b y)
  have mem r (hr : r ∈ Set.Icc (0:ℝ) 1) :=
    hε _ ((convex_ball x ε).add_smul_sub_mem hy' hy hr)
  have zero : a.t (b y) = 0 := by simp [b, a.unit]
  have bd (r) (hr : r ∈ Set.Icc (0:ℝ) 1) :
      ‖der (y - b y) f (z r)‖ ≤ C * |a.t y| ^ (k+1) := by
    have le : |a.t (z r)| ≤ |a.t y| := by
      simp only [z, map_add, map_smul, map_sub, zero, sub_zero, zero_add,
        smul_eq_mul, abs_mul, abs_of_nonneg hr.1]
      exact mul_le_of_le_one_left (abs_nonneg _) hr.2
    rw [der, e, map_smul, norm_smul, Real.norm_eq_abs, pow_succ, ← mul_assoc, mul_comm]
    exact mul_le_mul_of_nonneg_right ((mem r hr).2.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (abs_nonneg _) le _) hc)) (abs_nonneg _)
  simpa [hz _ (hε _ hy').1 zero] using (convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun r hr => (line hf _ _ r (mem r hr).1).hasDerivWithinAt) bd
    (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)

lemma from_right {x : X} (hz : a.t x = 0) (P : X → Prop)
    (hc : ∀ z : ℝ → X, Tendsto z (𝓝[>] 0) (𝓝 x) → (∀ᶠ t in 𝓝[>] 0, P (z t)) → P x)
    (h : ∀ᶠ y in 𝓝 x, 0 < a.t y → P y) : P x := by
  let z (r : ℝ) := x + r • a.u
  have ct : Continuous z := continuous_const.add (continuous_id.smul continuous_const)
  have t : Tendsto z (𝓝[>] 0) (𝓝 x) := by
    nth_rw 1 [show x = z 0 by simp [z]]
    exact (ct.tendsto 0).mono_left nhdsWithin_le_nhds
  apply hc z t
  filter_upwards [self_mem_nhdsWithin, t.eventually h] with r hr h
  exact h (by simpa [z, hz, a.unit] using (hr : 0 < r))

lemma cancel (hf : a.Cd 0 f) (h : a.Van (k+1) (fun y => a.t y • f y)) : a.Van k f := by
  intro x hx ht
  obtain ⟨C,hc,hb⟩ := h x hx ht
  have e : ∀ᶠ y in 𝓝 x, a.t y ≠ 0 → ‖f y‖ ≤ C * |a.t y| ^ k :=
    hb.mono fun y hy h => le_of_mul_le_mul_left (by
      rwa [norm_smul, Real.norm_eq_abs, pow_succ, ← mul_assoc, mul_comm (_ * _)] at hy)
      (abs_pos.mpr h)
  refine ⟨C, hc, ?_⟩
  filter_upwards [eventually_eventually_nhds.mpr e, a.op.eventually_mem hx] with y hy hs
  by_cases ht : a.t y = 0
  · exact from_right ht (fun y => ‖f y‖ ≤ C * |a.t y| ^ k)
      (fun _ hz => le_of_tendsto_of_tendsto
        ((hf.ct _ hs).norm.tendsto.comp hz)
        (((continuous_const.mul (a.t.continuous.abs.pow k)).tendsto y).comp hz))
      (hy.mono fun _ hy h => hy h.ne')
  · exact hy.self_of_nhds ht

lemma Van.smul (hf : a.Van k f) {p : X → ℝ} (hp : a.Van 0 p) :
    a.Van k (fun y => p y • f y) := hf.scale hp

/-- Euler operator with leading-order eigenvalue removed.

Use the preceding order to control the transverse derivative. Indeed,
if f already vanishes to order k+1, the order k Euler identity shows
`t ∂u f` vanishes to order k+1, giving order k for the derivative.
Then reapply the order k identity to that derivative and integrate.
-/
lemma Van.euler (h : a.Van k f) (hf : a.Cd (k+1) f) :
    a.Van (k+1) (fun y => a.t y • der a.u f y - (k:ℝ) • f y) := by
  induction k generalizing f with
  | zero =>
    simp only [Nat.cast_zero, zero_smul, sub_zero]
    exact (hf.diff (l := 0) a.u).v.scale a.van_t
  | succ k ih =>
    have hd := hf.diff a.u (l := k+1)
    have hv : a.Van k (der a.u f) :=
      cancel hd.low (((ih h.low hf.low).add (h.smul (.const (k:ℝ)))).eq
        fun _ _ => sub_add_cancel ..)
    let e y := a.t y • der a.u f y - ((k+1:ℕ):ℝ) • f y
    have ce : a.Cd 1 e :=
      fun y hy => ((a.t.contDiff.contDiffAt).fun_smul (hd.low (l := 1) (by omega) y hy)).sub
        (contDiffAt_const.fun_smul (hf.low (l := 1) (by omega) y hy))
    apply primitive ce
    · exact fun y hy hz => by unfold e; rw [hz, h.az hy hz, smul_zero, zero_smul, sub_zero]
    refine (ih hv hd).eq fun y hy => ?_
    have hy' : y + (0:ℝ) • a.u ∈ a.s := by simpa
    have dt : HasDerivAt (fun s : ℝ => a.t (y + s • a.u)) 1 0 := by
      simp only [map_add, map_smul, a.unit, smul_eq_mul, mul_one]
      exact (hasDerivAt_id' (0:ℝ)).const_add _
    have eq := ((dt.smul (line hd.low y a.u 0 hy')).sub
      ((line hf.low y a.u 0 hy').const_smul (((k+1:ℕ):ℝ)))).unique (line ce y a.u 0 hy')
    simpa only [zero_smul, add_zero, one_smul, Nat.cast_succ, add_smul,
      add_sub_add_right_eq_sub] using eq

lemma Van.normal (h : a.Van (k+1) f) (hf : a.Cd (k+1) f) :
    a.Van k (der a.u f) :=
  cancel (hf.diff a.u)
    (((h.low.euler hf).add (h.smul (.const (k:ℝ)))).eq fun _ _ => sub_add_cancel ..)

lemma commute (hf : a.Cd 2 f) (hx : x ∈ a.s) (v w : X) :
    der v (der w f) x = der w (der v f) x := by
  have h : DifferentiableAt ℝ (fderiv ℝ f) x :=
    ((hf x hx).fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have e p q : der p (der q f) x = fderiv ℝ (fderiv ℝ f) x p q := by
    unfold der
    rw [fderiv_clm_apply h (differentiableAt_const q), fderiv_fun_const, Pi.zero_apply,
      ContinuousLinearMap.comp_zero, zero_add]
    rfl
  rw [e, e]
  exact (hf x hx).isSymmSndFDerivAt (by norm_num) v w

lemma Van.tan (h : a.Van k f) (hf : a.Cd (k+1) f) {v : X} (hv : a.t v = 0) :
    a.Van k (der v f) := by
  induction k generalizing f with
  | zero => exact (hf.diff (l := 0) v).v
  | succ k ih =>
    refine primitive (hf.diff v) ?_ ((ih (h.normal hf.low) (hf.diff a.u)).eq
      (fun _ hy => commute hf.low hy _ _))
    intro y hy hz
    have eq : (fun r : ℝ => f (y + r • v)) =ᶠ[𝓝 0] fun _ => 0 := by
      have ct : Continuous (fun r : ℝ => y + r • v) :=
        continuous_const.add (continuous_id.smul continuous_const)
      filter_upwards [(ct.tendsto 0).eventually (a.op.eventually_mem (by simpa))] with r hr
      exact h.az hr (by simp [hz,hv])
    simpa only [zero_smul, add_zero] using (line hf.low y v 0 (by simpa)).unique
      ((hasDerivAt_const ..).congr_of_eventuallyEq eq)

lemma Van.diff (h : a.Van (k+1) f) (hf : a.Cd (k+1) f) (v : X) :
    a.Van k (der v f) := by
  have hz : a.t (v - a.t v • a.u) = 0 := by simp [a.unit]
  refine ((h.low.tan hf hz).add ((h.normal hf).smul (.const (a.t v)))).eq fun _ _ => ?_
  unfold der
  rw [map_sub, map_smul, sub_add_cancel]

end Axis

/-! ## Equatorial launch -/

def launch : Axis (V 4) where
  t := .proj 0
  u := Pi.single 0 1
  unit := by simp
  s := {0}ᶜ
  op := isOpen_compl_singleton

def lat (x : V 4) : ℝ := dir x 0

variable {L : Cloak 4} {f g : V 4 → E} {x : V 4}

lemma rad_lat (x : V 4) : rad x * lat x = x 0 :=
  congrFun (rad_smul_dir x) 0

lemma tame_lat : Tame k lat := Tame.dir.val _

lemma D_lat (hx : x ≠ 0) (i : Fin 4) :
    rpd i lat x = (Pi.single 0 1 : V 4) i - dir x i * lat x := by
  unfold lat
  rw [D_val (Tame.dir (k := 1)).d, D_dir hx, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  congr 1
  simp only [Pi.single_apply, eq_comm]

lemma lat_zero : lat x = 0 ↔ x 0 = 0 := by
  by_cases hx : x = 0
  · simp [hx,lat]
  rw [← rad_lat x, mul_eq_zero, or_iff_right (rad_pos_iff.mpr hx).ne']

lemma van_lat : launch.Van 1 lat := by
  have v := Axis.van_ct (a := launch) (f := fun x => (rad x)⁻¹)
    (fun x hx => continuous_rad.continuousAt.inv₀ (rad_pos_iff.mpr hx).ne')
  exact (v.mul launch.van_t).eq fun x hx => by
    change (rad x)⁻¹ * x 0 = _
    rw [← rad_lat x, inv_mul_cancel_left₀ (rad_pos_iff.mpr hx).ne']

/-- Positive and negative time; `true` denotes future. -/
def sign : Bool → ℝ
  | true => 1
  | false => -1

def side (b : Bool) : Reach 4 where
  lat y := sign b * lat y
  tame := (Tame.const _).mul tame_lat

lemma sign_ne (b : Bool) : sign b ≠ 0 := by cases b <;> simp [sign]

lemma sign_flip (b : Bool) : sign (!b) = - sign b := by cases b <;> simp [sign]

lemma side_zero (b : Bool) : (side b).lat x = 0 ↔ x 0 = 0 :=
  (mul_eq_zero.trans (or_iff_right (sign_ne b))).trans lat_zero

lemma side_flip (b : Bool) : (side (!b)).lat x = -(side b).lat x := by
  simp only [side, sign_flip, neg_mul]

lemma side_e (b : Bool) (hx : x ≠ 0) :
    (side b).e x = sign b • Pi.single 0 1 := by
  funext i
  rw [Reach.e, Pi.smul_apply, smul_eq_mul]
  simp only [side]
  rw [D_mul (Tame.const (k := 1) (sign b)).d (tame_lat (k := 1)).d, D_const, D_lat hx]
  rarith

omit [NormedSpace ℝ E] in
lemma Reach.Keeps.az {b : Bool} (h : (side b).Keeps f)
    (hx : x ≠ 0) (ht : x 0 = 0) (hc : ContinuousAt f x) :
    f x = 0 := by
  let z (r : ℝ) := x - (sign b * r) • (Pi.single 0 1 : V 4)
  have hz : Tendsto z (𝓝[>] 0) (𝓝 x) := by
    have c : Continuous z :=
      continuous_const.sub ((continuous_const.mul continuous_id).smul continuous_const)
    have t := (c.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    rwa [show z 0 = x by simp [z]] at t
  apply isClosed_singleton.mem_of_tendsto (hc.tendsto.comp hz)
  filter_upwards [self_mem_nhdsWithin, hz.eventually (eventually_ne_nhds hx)] with r hr hzr
  apply h
  change sign b * Causal.lat (z r) < 0
  apply neg_of_mul_neg_right _ (rad_pos_iff.mpr hzr).le
  rw [mul_left_comm, rad_lat]
  cases b <;> simpa [z, ht, sign] using (hr : 0 < r)

lemma Reach.Keeps.launch {b : Bool} (h : (side b).Keeps f)
    (hf : Good L k f) (ht : x 0 = 0) : f x = 0 := by
  by_cases hx : x = 0
  · exact hx ▸ hf.az
  exact h.az hx ht (hf.ct hx)

lemma Reach.Keeps.zero_jet {b : Bool} (h : (side b).Keeps f)
    (hf : Good L 1 f) (ht : x 0 = 0) : jet f x = 0 :=
  Prod.ext (h.launch hf ht) (funext fun i => (h.D i).launch (hf.D (l := 0) i) ht)

lemma Good.cd_launch (hf : Good L k f) : launch.Cd k f := fun _ => hf.cd

lemma Good.v (hf : Good L k f) : launch.Van 0 f := hf.cd_launch.v

lemma Tame.v (hf : Tame k f) : launch.Van 0 f :=
  Axis.van_ct fun _ => hf.ct

lemma v_rad : launch.Van 0 rad := Axis.van_ct fun _ _ => continuous_rad.continuousAt

namespace Axis.Van

lemma zero_launch (h : launch.Van k f) (hf : Good L l f)
    (ht : x 0 = 0) (hk : 1 ≤ k := by omega) : f x = 0 := by
  by_cases hx : x = 0
  · exact hx ▸ hf.az
  exact h.az hx ht hk

lemma peel (h : launch.Van k f) (L : Cloak 4) : launch.Van k (L.peel f) :=
  h.smul (van_ct fun _ hx => (L.cd (k := 0) hx).neg.exp.continuousAt)

lemma D (h : launch.Van (k+1) f) (hf : Good L (k+1) f) (i : Fin 4) :
    launch.Van k (rpd i f) :=
  (h.diff hf.cd_launch (Pi.single i 1)).smul v_rad

lemma tanD (h : launch.Van k f) (hf : Good L (k+1) f) {i : Fin 4} (hi : i ≠ 0) :
    launch.Van k (rpd i f) := by
  have hv : launch.t (Pi.single i 1) = 0 := by
    change (Pi.single i 1 : V 4) 0 = 0
    simp [Ne.symm hi]
  exact (h.tan hf.cd_launch hv).smul v_rad

lemma jet (h : launch.Van (k+1) f) (hf : Good L (k+1) f) :
    launch.Van k (jet f) :=
  h.low.pair (.pi (h.D hf))

lemma cut_cd (h : launch.Van (k+1) f) (hf : Good L (k+1) f) (b : Bool) :
    IsCd k ((side b).part f) := by
  induction k generalizing f with
  | zero =>
    rw [Nat.cast_zero, isCd_zero_iff]
    exact ⟨by simp [Reach.part,hf.az], fun x hx =>
      (side b).part_ct hx (hf.ct hx) fun hz => h.az hx ((side_zero b).mp hz)⟩
  | succ k ih =>
    have hd i := h.D hf i
    have hf1 : IsCd 1 f := by simpa using (hf.low (l := 1)).isCd
    obtain ⟨hc,hd'⟩ := (side b).cut hf1 fun x hx hz =>
      ⟨h.az hx ((side_zero b).mp hz), fun i => (hd i).az hx ((side_zero b).mp hz)⟩
    rw [Nat.cast_succ]
    refine ⟨hc.at_zero, fun {x} hx => contDiffAt_succ_of_pd
      ((eventually_ne_nhds hx).mono fun _ hy => hc.differentiableAt hy one_ne_zero) (fun i => ?_)⟩
    have ct : IsCd k (rpd i ((side b).part f)) := by
      rw [hd']
      exact ih (hd i) (hf.D i)
    exact (((contDiffAt_rad hx).inv (rad_pos_iff.mpr hx).ne').fun_smul
      (ct.contDiffAt hx)).congr_of_eventuallyEq ((eventually_ne_nhds hx).mono
        fun y hy => (inv_smul_smul₀ (rad_pos_iff.mpr hy).ne' _).symm)

lemma cut (h : launch.Van (k+1) f) (hf : Good L (k+1) f) (b : Bool) :
    Good L k ((side b).part f) := by
  let v := L.peel f
  have eq : L.peel ((side b).part f) = (side b).part v := by
    funext y
    rw [Cloak.peel_apply, Reach.part, Reach.part]
    split
    · rfl
    · exact smul_zero _
  have hc := (h.peel L).cut_cd (Good.plain.mpr hf) b
  rw [Good, eq]
  obtain ⟨R,hr⟩ := (show (cdGauge k).mem v from hf.low)
  let p := cnorm k ((side b).part v)
  have bd {x} (ht : launch.t x ≠ 0) : p x ≤ R := by
    have hx : x ≠ 0 := fun he => ht (he ▸ map_zero _)
    unfold p
    rcases lt_or_gt_of_ne (mt (side_zero b).mp ht) with hl | hl
    · exact (cnorm_congr ((side b).part_neg hx hl)).le.trans
        (cnorm_zero_fun.le.trans hr.nonneg)
    · exact (cnorm_congr ((side b).part_pos hx hl)).le.trans (hr.bound hx)
  refine ⟨R, hc, hr.nonneg, fun {x} hx => ?_⟩
  by_cases ht : launch.t x = 0
  · exact from_right ht (fun x => p x ≤ R)
      (fun _ hz => le_of_tendsto ((continuousAt_cnorm hx (hc.contDiffAt hx)).tendsto.comp hz))
      (Eventually.of_forall fun _ hy => bd hy.ne')
  · exact bd ht

end Axis.Van

/-! ## One-order correction for the wave -/

/-- Integrate a field vanishing to order `k`, up to higher order error. -/
def raise (k : ℕ) (f : V 4 → E) (x : V 4) :=
  ((k:ℝ)+1)⁻¹ • lat x • f x

lemma Good.raise (hf : Good L l f) (k : ℕ) : Good L l (raise k f) :=
  (hf.smul tame_lat).smul (.const _)

namespace Axis.Van

lemma raise_v (h : launch.Van k f) : launch.Van (k+1) (raise k f) :=
  (h.scale van_lat).smul (.const _)

lemma raise_D (h : launch.Van k f) (hf : Good L (k+1) f) :
    launch.Van (k+1) (fun y => rpd 0 (raise k f) y - f y) := by
  have hv := (h.scale van_lat).smul ((Tame.dir (k := 0)).val 0).v
  refine (((h.euler hf.cd_launch).sub hv).smul (.const ((k:ℝ)+1)⁻¹)).eq fun y hy => ?_
  change _ = rpd 0 (((k:ℝ)+1)⁻¹ • (fun t => lat t • f t)) y - f y
  rw [rpd_const_smul, Pi.smul_apply, D_smul (tame_lat (k := 1)).d hf.d, D_lat hy,
    Pi.single_eq_same]
  have eq : lat y • rpd 0 f y = launch.t y • der launch.u f y := by
    rw [rpd, ← mul_smul, mul_comm, rad_lat]
    rfl
  rw [eq, sub_smul, mul_smul, one_smul]
  have hne : (k:ℝ)+1 ≠ 0 := by positivity
  apply smul_right_injective _ hne
  dsimp only
  rw [smul_inv_smul₀ hne, smul_sub, smul_inv_smul₀ hne, add_smul, one_smul]
  abel

lemma raise_bend (h : launch.Van k f) (hf : Good L (k+3) f) :
    launch.Van (k+1)
      (fun y => bend (raise (k+1) (raise k f)) y 0 0 - f y) := by
  let p := raise k f
  let q := raise (k+1) p
  have gp := hf.raise k
  have gq := gp.raise (k+1)
  have gdq := gq.D 0 (l := k+2)
  have he := (h.raise_v.raise_D gp.low).D (gdq.sub gp.low) 0
  have hz := h.raise_v.raise_v.D gq.low 0
  refine ((he.add (h.raise_D hf.low)).sub (hz.smul ((Tame.dir (k := 0)).val 0).v)).eq fun y _ => ?_
  change rpd 0 (fun t => rpd 0 q t - p t) y + (rpd 0 p y - f y) - dir y 0 • rpd 0 q y =
    bend q y 0 0 - f y
  rw [D_sub gdq.d gp.d, sub_add_sub_cancel, bend, sub_right_comm]

lemma tan_bend (h : launch.Van (k+2) f) (hf : Good L (k+3) f)
    (i j : Fin 4) (hij : i ≠ 0 ∨ j ≠ 0) :
    launch.Van (k+1) (fun y => bend f y i j) := by
  have t (i j : Fin 4) (hi : i ≠ 0) : launch.Van (k+1) (fun y => bend f y i j) :=
    let v := h.D hf.low j
    (v.tanD (hf.D j) hi).sub (v.smul ((Tame.dir (k := 0)).val i).v)
  exact hij.elim (t i j) fun hj => (t j i hj).eq fun y _ => hf.comm y j i

end Axis.Van

namespace Wave

variable (W : Wave 4 E)

/-- Noncharacteristic, with controlled inverse normal coefficient. -/
def Transverse (l : ℕ) : Prop :=
  (∀ x, x ≠ 0 → W.A x 0 0 ≠ 0) ∧ Tame l (fun x => (W.A x 0 0)⁻¹)

variable {W}

lemma Transverse.down (h : W.Transverse l) (hk : k ≤ l := by omega) :
    W.Transverse k := ⟨h.1,h.2.low hk⟩

/-- Integrate twice in the normal to solve to leading order. -/
lemma correct (hw : W.Sound l) (ht : W.Transverse l)
    (hf : Good L l f) (h : launch.Van k f) (hl : k+3 ≤ l) :
    ∃ u, Good L l u ∧ launch.Van (k+2) u ∧ launch.Van (k+1) (f - W.op u) := by
  let g x := - ((W.A x 0 0)⁻¹ • f x)
  let u := raise (k+1) (raise k g)
  have hg := (hf.smul ht.2).neg
  have vg := (h.smul ht.2.v).neg
  have hu : Good L l u := (hg.raise _).raise _
  have vu : launch.Van (k+2) u := vg.raise_v.raise_v
  have vb (i j : Fin 4) : launch.Van (k+1) (fun y =>
      W.A y i j • bend u y i j + if i = 0 then (if j = 0 then f y else 0) else 0) := by
    by_cases h0 : i = 0 ∧ j = 0
    · obtain ⟨rfl,rfl⟩ := h0
      refine ((vg.raise_bend (hg.low hl)).smul (hw.A 0 0).v).eq fun y hy => ?_
      rw [smul_sub, smul_neg, smul_inv_smul₀ (ht.1 y hy), sub_neg_eq_add, ite_eq_left rfl, ite_eq_left rfl]
    · refine ((vu.tan_bend (hu.low hl) i j (not_and_or.mp h0)).smul (hw.A i j).v).eq fun y _ => ?_
      by_cases hi : i = 0
      · rw [ite_eq_left hi, ite_eq_right (fun hj => h0 ⟨hi,hj⟩), add_zero]
      · rw [ite_eq_right hi, add_zero]
  refine ⟨_,hu,vu, ((Axis.Van.sum fun i => Axis.Van.sum (vb i)).sub
    ((vu.jet hu.low).act hw.low.v)).eq fun y _ => ?_⟩
  simp [Finset.sum_add_distrib, Finset.sum_ite_irrel, op]
  abel

/-! ## Assembling a launch solution -/

variable {j : ℕ} {T : (V 4 → E) → V 4 → E}

/-- Properties required of the feedback term: linearity (only additivity
needed), loose regularity and launch vanishing, and the outgoing solvers.
We keep explicit the derivative orders that suffice. -/
structure Driven (W : Wave 4 E) (L : Cloak 4) (j : ℕ)
    (T : (V 4 → E) → V 4 → E) : Prop where
  add : ∀ {u v}, Good L j u → Good L j v → T (u+v) = T u + T v
  reg : ∀ k, j ≤ k → k + 4 ≤ 9*j → ∀ u, Good L (k+4) u → Good L k (T u)
  van : ∀ k, k ≤ j+8 → ∀ u, Good L (3*j) u →
    launch.Van (k+2) u → launch.Van (k+1) (T u)
  solve : ∀ b f, Good L (j+8) f → (side b).Keeps f →
    ∃ u, Good L (j+5) u ∧ (side b).Keeps u ∧ W.op u - T u = f

def move (W : Wave 4 E) (T : (V 4 → E) → V 4 → E) (u : V 4 → E) :=
  W.op u - T u

lemma Driven.sum (h : W.Driven L j T) (hj : 200 ≤ j) (hf : Good L j f) (hg : Good L j g) :
    W.move T (f+g) = W.move T f + W.move T g := by
  rw [move, W.op_add hf.low hg.low, h.add hf hg, add_sub_add_comm]
  rfl

lemma Driven.step_reg (h : W.Driven L j T) (hw : W.Sound (9*j))
    (hf : Good L (k+4) f)
    (hj : j ≤ k := by omega) (hk : k + 4 ≤ 9*j := by omega) :
    Good L k (W.move T f) :=
  (hw.down.op hf.low).sub (h.reg k hj hk _ hf)

lemma Driven.flat_solve (h : W.Driven L j T) (hj : 200 ≤ j)
    (hf : Good L (j+9) f) (hv : launch.Van (j+9) f) :
    ∃ u, Good L (j+5) u ∧ W.move T u = f ∧ (∀ x, x 0 = 0 → jet u x = 0) := by
  have hs b : (side b).Keeps ((side b).part f) := fun _ hx => ite_eq_right hx.not_gt
  choose u hu hk he using fun b => h.solve b _ (hv.cut hf b) (hs b)
  refine ⟨u true + u false, (hu true).add (hu false), ?_, fun x hx => ?_⟩
  · change ∀ b, W.move T (u b) = _ at he
    rw [h.sum hj (hu _).low (hu _).low, he, he]
    funext x
    rw [Pi.add_apply, Reach.part, Reach.part,
      show (side false).lat x = _ from side_flip true]
    rcases lt_trichotomy ((side true).lat x) 0 with hn | hz | hp
    · rw [ite_eq_right hn.not_gt, ite_eq_left (neg_pos.mpr hn), zero_add]
    · simp [hz, hv.zero_launch hf ((side_zero true).mp hz)]
    · rw [ite_eq_left hp, ite_eq_right (neg_neg_of_pos hp).not_gt, add_zero]
  · have hz b := (hk b).zero_jet (hu b).low hx
    rw [jet_add (hu _).d (hu _).d, hz, hz, add_zero]

/-- Solve from zero data. Raise vanishing order of the residual till the
flat case applies. Four derivatives to spend per step. -/
lemma Driven.van_solve (h : W.Driven L j T) (hj : 200 ≤ j)
    (hw : W.Sound (9*j)) (ht : W.Transverse (9*j)) {r : ℕ} (hk : k+r = j+9)
    (hf : Good L (4*j + 4*r) f) (hv : launch.Van k f) :
    ∃ u, Good L (j+5) u ∧ W.move T u = f ∧ (∀ x, x 0 = 0 → jet u x = 0) := by
  induction r generalizing k f with
  | zero =>
    rw [Nat.add_zero] at hk
    exact h.flat_solve hj hf.low (hk ▸ hv)
  | succ r ih =>
    obtain ⟨u,hu,vu,ve⟩ := correct hw.down ht.down hf hv (by omega)
    have vr : launch.Van (k+1) (f - W.move T u) := by
      rw [move, sub_sub_eq_add_sub, add_sub_right_comm]
      exact ve.add (h.van k (by omega) u hu.low vu)
    obtain ⟨v,hv',he,hz⟩ := ih (f := f - W.move T u) (k := k+1) (by omega)
      (hf.low.sub (h.step_reg hw hu.low)) vr
    refine ⟨v + u, hv'.add hu.low, ?_, fun x hx => ?_⟩
    · rw [h.sum hj hv'.low hu.low, he, sub_add_cancel]
    · rw [jet_add hv'.d hu.d, hz x hx, zero_add]
      exact (vu.jet hu.low).zero_launch (hu.jet (s := 0)) hx

/-- Solve with a prescribed first jet, specified via `g`. -/
theorem Driven.run (h : W.Driven L j T) (hj : 200 ≤ j)
    (hw : W.Sound (9*j)) (ht : W.Transverse (9*j))
    (hf : Good L (9*j) f) (hg : Good L (9*j) g) :
    ∃ u, Good L (j+5) u ∧ W.op u - T u = f ∧
      ∀ x, x 0 = 0 → jet u x = jet g x := by
  have hr : Good L (4*j + 4*(j+9)) (f - W.move T g) := hf.low.sub (h.step_reg hw hg.low)
  obtain ⟨v,hv,he,hz⟩ := h.van_solve hj hw ht (Nat.zero_add _) hr hr.v
  refine ⟨v+g, hv.add hg.low, ?_, fun x hx => ?_⟩
  · change W.move T (v+g) = _
    rw [h.sum hj hv.low hg.low, he, sub_add_cancel]
  · rw [jet_add hv.d hg.d, hz x hx, zero_add]

end Wave

/-! ## Prescribing the launch data explicitly -/

lemma Tame.pull {m : ℕ} (P : V n →L[ℝ] V m)
    {χ : V n → ℝ} (hc : Tame k χ) {f : V m → E} (hf : Tame k f)
    (h : ∀ x, x ≠ 0 → rad x ≤ 2*rad (P x) ∨ χ =ᶠ[𝓝 x] 0) :
    Tame k (fun x => χ x • f (P x)) := by
  obtain ⟨M,hM⟩ := hf.jets
  obtain ⟨B,hB⟩ := hc.jets
  have pos {x} (hx : x ≠ 0) (he : rad x ≤ 2*rad (P x)) : P x ≠ 0 :=
    rad_pos_iff.mp (by rarith [he, rad_pos_iff.mpr hx])
  have zero {x} (hz : χ =ᶠ[𝓝 x] 0) : (fun y => χ y • f (P y)) =ᶠ[𝓝 x] 0 :=
    hz.mono fun y hy => by simp only [hy, Pi.zero_apply, zero_smul]
  let D := max 1 (2*‖P‖)
  refine mk ?_ (2^k * max 0 B * (D^k * max 0 M)) ?_
  · intro x hx
    rcases h x hx with he | hz
    · exact (hc.cd hx).fun_smul ((hf.cd (pos hx he)).comp _ P.contDiff.contDiffAt)
    · exact contDiffAt_const.congr_of_eventuallyEq (zero hz)
  intro x hx
  rcases h x hx with he | hz
  swap
  · rw [cnorm_congr (zero hz), cnorm_zero_fun]; unfold D; positivity
  let L := (rad (P x))⁻¹ • rad x • P
  let g z := f (rad (P x) • z)
  have hx' := pos hx he
  have hp := rad_pos_iff.mpr hx'
  have lx : L (SmoothBranching.dir x) = SmoothBranching.dir (P x) := by
    unfold L
    rw [smul_apply, smul_apply, ← map_smul, rad_smul_dir]
    rfl
  have eq y : f (P (rad x • y)) = g (L y) := by
    unfold g L
    rw [smul_apply, smul_apply, smul_inv_smul₀ hp.ne', map_smul]
  have ld : max 1 ‖L‖ ≤ D := by
    unfold L
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (inv_pos.mpr hp).le,
      Real.norm_of_nonneg (rad_nonneg x), ← mul_assoc]
    exact max_le_max le_rfl (mul_le_mul_of_nonneg_right ((inv_mul_le_iff₀ hp).mpr
      (by rwa [mul_comm])) (norm_nonneg P))
  have cg : ContDiffAt ℝ k g (L (SmoothBranching.dir x)) := lx.symm ▸ hf.unit hx'
  simp only [cnorm,eq]
  refine (jnorm_smul (hc.unit hx) (cg.comp _ L.contDiff.contDiffAt)).trans ?_
  refine mul_le_mul (mul_le_mul_of_nonneg_left ((hB x hx).trans (le_max_right ..))
    (by positivity)) ((jnorm_comp_clm L cg).trans ?_) (jnorm_nonneg ..) (by positivity)
  rw [lx]
  exact mul_le_mul (pow_le_pow_left₀ (by positivity) ld _)
    ((hM _ hx').trans (le_max_right ..)) (jnorm_nonneg ..)
    (pow_nonneg ((by positivity : 0 ≤ max 1 ‖L‖).trans ld) _)

def shore : V 3 →L[ℝ] V 4 :=
  .pi (Fin.cases 0 ContinuousLinearMap.proj)

def land : V 4 →L[ℝ] V 3 :=
  .pi fun i => .proj i.succ

variable {a : ℝ} {y : V 3}

lemma shore_zero (y : V 3) : shore y 0 = 0 := rfl
lemma shore_succ (y : V 3) (i : Fin 3) : shore y i.succ = y i := rfl
lemma land_shore (y : V 3) : land (shore y) = y := rfl
lemma shore_tx (y : V 3) : shore y = tx 0 y := by
  funext i; cases i using Fin.cases <;> rfl

lemma shore_land (ht : x 0 = 0) : shore (land x) = x := by
  funext i
  cases i using Fin.cases
  · exact ht.symm
  · rfl

lemma shore_ne (hy : y ≠ 0) : shore y ≠ 0 :=
  fun h => hy (congrArg land h)

lemma rad_land (x : V 4) : rad x ^ 2 = x 0 ^ 2 + rad (land x) ^ 2 := by
  rw [rad_sq, dotProduct, Fin.sum_univ_succ, rad_sq, sq]
  rfl

lemma rad_shore (y : V 3) : rad (shore y) = rad y :=
  (sq_eq_sq₀ (rad_nonneg _) (rad_nonneg _)).mp (by
    rw [rad_land, shore_zero, zero_pow (by decide), zero_add, land_shore])

lemma p_shore (a : ℝ) (y : V 3) :
    (Cloak.power a).p (shore y) = (Cloak.power a).p y := by
  simp only [Cloak.power_p, ell, rad_shore]

lemma dir_shore (y : V 3) : dir (shore y) = shore (dir y) := by
  simp only [dir, rad_shore, map_smul]

lemma shore_single (i : Fin 3) : shore (Pi.single i 1) = Pi.single i.succ 1 := by
  funext j
  cases j using Fin.cases <;> simp [shore_zero,shore_succ,Pi.single_apply]

lemma land_single : land (Pi.single 0 1) = 0 :=
  funext fun i => by
    change (Pi.single 0 1 : V 4) i.succ = 0
    simp

lemma D_shore (hf : DF f (shore y)) (i : Fin 3) :
    rpd i (fun t => f (shore t)) y = rpd i.succ f (shore y) := by
  by_cases hy : y = 0
  · simp [hy]
  simp only [rpd, pd, rad_shore, fderiv_fun_comp _ (hf (shore_ne hy)) shore.differentiableAt,
    shore.fderiv, ContinuousLinearMap.comp_apply, shore_single]

lemma Tame.trace (hf : Tame k f) : Tame k (fun y => f (shore y)) :=
  ((Tame.const 1).pull shore hf (fun y _ => .inl (by rw [rad_shore]; rarith [rad_nonneg y]))).congr
    fun _ _ => one_smul ..

lemma Good.trace (hf : Good (Cloak.power a) k f) :
    Good (Cloak.power a) k (fun y => f (shore y)) :=
  mk (by rw [map_zero,hf.az]) (hf.peel.trace.congr fun _ _ => by
    rw [Cloak.peel_apply, Cloak.peel_apply, p_shore])

private def foam (x : V 4) := Real.smoothTransition (2 - 8 * (lat x * lat x))

private lemma foam_tame : Tame k foam :=
  ((Tame.const 2).sub ((Tame.const 8).mul (tame_lat.mul tame_lat))).post _
    Real.smoothTransition.contDiff

private lemma lat_sq_ct (hx : x ≠ 0) : ContinuousAt (fun x => lat x * lat x) x :=
  ((tame_lat (k := 0)).mul tame_lat).ct hx

private lemma foam_shore (hy : y ≠ 0) :
    ∀ᶠ z in 𝓝 (shore y), foam z = 1 := by
  have h : lat (shore y) * lat (shore y) < 1/8 := by
    rw [lat_zero.mpr (shore_zero y)]; norm_num
  filter_upwards [(lat_sq_ct (shore_ne hy)).eventually (gt_mem_nhds h)] with z hz
  change lat z * lat z < 1/8 at hz
  exact Real.smoothTransition.one_of_one_le (by rarith [hz])

private lemma foam_cut (x : V 4) (hx : x ≠ 0) :
    rad x ≤ 2*rad (land x) ∨ foam =ᶠ[𝓝 x] 0 := by
  rcases le_or_gt (lat x * lat x) (1/4) with h|h
  · have e : (rad x)^2 = (rad x * lat x)^2 + (rad (land x))^2 := by
      rw [rad_lat]; exact rad_land x
    left
    apply le_of_sq_le_sq _ (mul_nonneg (by norm_num) (rad_nonneg _))
    rarith [e,h * sq_nonneg (rad x),sq_nonneg (rad x)]
  · right
    filter_upwards [(lat_sq_ct hx).eventually (lt_mem_nhds h)] with z hz
    change 1/4 < lat z * lat z at hz
    exact Real.smoothTransition.zero_of_nonpos (by rarith [hz])

variable {p q : V 3 → E}

/-- Extend using constant-in-time continuation of the peeled field
locally, so tangent to a time-constant extension at launch. -/
lemma stretch (hp : Good (Cloak.power a) k p) (hk : 1 ≤ k) :
    ∃ u : V 4 → E, Good (Cloak.power a) k u ∧ (∀ y, u (shore y) = p y) ∧
      (∀ y, rpd 0 u (shore y) = 0) := by
  let v := (Cloak.power a).peel p
  have hv : Tame k v := hp.peel
  have hv0 : v 0 = 0 := (Cloak.power a).peel_ker.mpr hp.az
  let u := (Cloak.power a).peel.symm (fun x => foam x • v (land x))
  have e : (Cloak.power a).peel u = _ := (Cloak.power a).peel.apply_symm_apply _
  have hu : Good (Cloak.power a) k u :=
    .lift ((foam_tame.pull land hv foam_cut).mem (by rw [map_zero,hv0,smul_zero]))
  have ev {y} (hy : y ≠ 0) :
      (Cloak.power a).peel u =ᶠ[𝓝 (shore y)] fun z => v (land z) := by
    rw [e]
    filter_upwards [foam_shore hy] with z hz
    rw [hz, one_smul]
  refine ⟨u,hu,fun y => ?_,fun y => ?_⟩
  · by_cases hy : y = 0
    · rw [hy,map_zero, hu.az,hp.az]
    have he : (Cloak.power a).peel u (shore y) = (Cloak.power a).peel p y :=
      (ev hy).self_of_nhds
    rw [Cloak.peel_apply, Cloak.peel_apply, p_shore] at he
    exact smul_right_injective _ (Real.exp_pos _).ne' he
  · by_cases hy : y = 0
    · simp [hy]
    have vd : DifferentiableAt ℝ v (land (shore y)) := hv.df hy
    apply (Cloak.power a).peel_ker.mp
    rw [Cloak.twist_D _ _ hu.peel.d, Cloak.power_D, dir_shore, shore_zero, mul_zero,
      zero_smul, add_zero, rpd_congr _ (ev hy), rpd, pd,
      fderiv_fun_comp _ vd land.differentiableAt, land.fderiv, ContinuousLinearMap.comp_apply,
      land_single, map_zero, smul_zero]

def Data (p q : V 3 → E) (u : V 4 → E) : Prop :=
  (∀ y, u (shore y) = p y) ∧ ∀ y, rpd 0 u (shore y) = q y

lemma extend (hp : Good (Cloak.power a) k p) (hq : Good (Cloak.power a) k q) (hk : 1 ≤ k) :
    ∃ u, Good (Cloak.power a) k u ∧ Data p q u := by
  obtain ⟨u,hu,tu,du⟩ := stretch hp hk
  obtain ⟨v,hv,tv,_⟩ := stretch hq hk
  refine ⟨_, hu.add (hv.smul tame_lat), fun y => ?_, fun y => ?_⟩
  · simp only [tu, lat_zero.mpr (shore_zero y), zero_smul, add_zero]
  · by_cases hy : y = 0
    · rw [hy,map_zero,rpd_at_zero,hq.az]
    rw [D_add hu.d (hv.smul tame_lat).d, du, zero_add, D_smul (tame_lat (k := 1)).d hv.d,
      D_lat (shore_ne hy), lat_zero.mpr (shore_zero y), mul_zero, sub_zero, Pi.single_eq_same,
      one_smul, zero_smul, add_zero, tv]

theorem Wave.Driven.launch {W : Wave 4 E} {T j}
    (h : W.Driven (Cloak.power a) j T) (hj : 200 ≤ j)
    (hw : W.Sound (9*j)) (ht : W.Transverse (9*j))
    (hf : Good (Cloak.power a) (9*j) f)
    (hp : Good (Cloak.power a) (9*j) p) (hq : Good (Cloak.power a) (9*j) q) :
    ∃ u, Good (Cloak.power a) (j+5) u ∧ W.op u - T u = f ∧ Data p q u := by
  obtain ⟨v,hv,d⟩ := extend hp hq (by omega)
  obtain ⟨u,hu,e,t⟩ := h.run hj hw ht hf hv
  exact ⟨u,hu,e,fun y => (congrArg Prod.fst (t _ (shore_zero y))).trans (d.1 y),
    fun y => (congrFun (congrArg Prod.snd (t _ (shore_zero y))) 0).trans (d.2 y)⟩

lemma Data.spatial (h : Data p q f) (hf : DF f (shore y)) (i : Fin 3) :
    rpd i.succ f (shore y) = rpd i p y := by
  rw [← D_shore hf, funext h.1]

lemma Data.extends_zero (h : Data 0 0 f) (hf : Good L 1 f) (ht : x 0 = 0) : jet f x = 0 := by
  rw [← shore_land ht]
  refine Prod.ext (h.1 _) (funext fun i => ?_)
  change rpd i f (shore _) = 0
  cases i using Fin.cases with
  | zero => exact h.2 _
  | succ i => rw [h.spatial hf.d, rpd_zero]; rfl

def Wave.Unique (W : Wave 4 E) (a : ℝ) : Prop :=
  ∀ f, Good (Cloak.power a) 2 f → W.op f = 0 → Data 0 0 f → f = 0

theorem Wave.Sound.unique [FiniteDimensional ℝ E]
    {W : Wave 4 E} (h : W.Sound 1) (hp : ∀ b, W.Time (side b)) :
    ∀ᶠ a in atTop, W.Unique a := by
  filter_upwards [eventually_all.mpr (fun b => h.no_out (hp b))] with a ha f hf he hd
  have hz b x (hx : (side b).lat x = 0) : jet f x = 0 :=
    hd.extends_zero hf.low ((side_zero b).mp hx)
  funext x
  rcases lt_trichotomy ((side true).lat x) 0 with hn | ht | hp
  · exact ha (!true) f hf (hz _) he x (by rw [side_flip]; exact neg_pos.mpr hn)
  · exact congrArg Prod.fst (hz true x ht)
  · exact ha true f hf (hz _) he x hp

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Cone.Carve.Causal

module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Axial.Closed
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Axial.Halo -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Strip.RadBand -- internal
import Mathlib.Analysis.SpecialFunctions.ExpDeriv -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcReprice -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcBounds -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPD -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.CalcSymShort -- internal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Packet estimates through axial circuits

At points in reading collars with slow coefficients, circuits respect
the single-phase ansatz. For ordered circuits, output sizes are
according to order. This uses the transverse band and approximation
principle for the longitudinal integral.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Axial

set_option autoImplicit false
open scoped Accelerate FastAdditive

noncomputable section

open Torus

@[expose] public section

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Pointwise slow symbol of size exponent a at derivative scale w. -/
abbrev Slow (S : Strip) (w : ℝ) (x : ℋ (X 4)) (a : ℝ) (f : ℋ (X 4 → V)) :=
  S.K.g.Sym ⊤ f x (fun _ => S.K.val ^ w) (S.K.val ^ a)

/-- Phase p varying at the frequency scale with slow gradient. -/
structure Calm (S : Strip) (w : ℝ) (x : ℋ (X 4)) (p : ℋ (X 4 → ℝ)) : Prop where
  le : w ≤ S.m
  uc : UCAt ⊤ p x
  grad (i : Fin 4) : Slow S w x S.m (pd i p)

/-- Pointwise packet property. -/
def WPK (S : Strip) (w : ℝ) (x : ℋ (X 4)) (p : ℋ (X 4 → ℝ)) (a : ℝ) (f : ℋ Signal) :=
  Slow S w x a (fun y => Complex.exp (Complex.I * ((-p y : ℝ) : ℂ)) * f y)

/-- Pointwise slow coefficient conditions. -/
structure Quiet (S : Strip) (c : ℝ) (M : ℋ Medium) (w : ℝ) (x : ℋ (X 4)) : Prop where
  coef (z : Coef) : Slow S w x ((z.cost + 1 : ℝ) * c) (M.coef z)
  basic {z : Coef} : Basic z → Slow S w x 0 (M.coef z)
  reg (i j : Fin 4) : Slow S w x 0 (M.reg i j)
  beta (i : Fin 2) : Slow S w x 0 (M.beta i)
  l (i : Fin 4) : Slow S w x 0 (M.l i)
  e (i j : Fin 2) : Slow S w x 0 (M.e i j)

end

variable {S : Strip} {c w a b : ℝ} {M : ℋ Medium} {x : ℋ (X 4)} {p : ℋ (X 4 → ℝ)}
  {f g : ℋ Signal}

-- begin internal

open Filter
open scoped Topology

def pulse (p : X 4 → ℝ) : Signal :=
  fun y => Complex.exp (Complex.I * p y)

lemma undo (p : X 4 → ℝ) (f : Signal) : pulse p * (pulse (-p) * f) = f := by
  funext y
  simp [pulse, ← mul_assoc, ← Complex.exp_add]

lemma wpk : WPK S w x p a f ↔ Slow S w x a (pulse (-p) * f) := Iff.rfl

lemma dom_size (S : Strip) (h : a ≤ b) :
    S.K.g.Dom (S.K.val ^ a) (S.K.val ^ b) :=
  ((S.K.pow_mag _).bd.mono h).dom

lemma dom_size_add (S : Strip) {z} (h : a + b ≤ z) :
    S.K.g.Dom (S.K.val ^ a * S.K.val ^ b) (S.K.val ^ z) :=
  (dom_size S h).congr (Ev.all (Real.rpow_add S.K.pos _ _))

lemma Calm.drift (hp : Calm S w x p) :
    S.K.g.Drift ⊤ p x (fun _ => S.K.val ^ S.m) 1 := by
  refine .of_pd_top hp.uc fun i => ?_
  simp only [one_mul]
  exact (hp.grad i).cost fun _ => dom_size S hp.le

lemma Calm.osc (hp : Calm S w x p) :
    Slow S S.m x 0 (pulse (-p)) := by
  unfold Slow pulse
  simpa only [Real.rpow_zero, mul_comm _ Complex.I] using! hp.drift.neg.phase

def imag : ℝ →L[ℝ] ℂ :=
  (ContinuousLinearMap.mul ℝ ℂ Complex.I).comp Complex.ofRealCLM

lemma dop_pulse {p : X 4 → ℝ} {g : Signal} {x : X 4}
    (hp : DifferentiableAt ℝ p x) (hg : DifferentiableAt ℝ g x) (i) :
    pulse (-p) x * Dop i (pulse p * g) x =
      pd i g x + imag (pd i p x) * g x := by
  have dh := (imag.hasFDerivAt.comp x hp.hasFDerivAt).cexp
  have dp : DifferentiableAt ℝ (pulse p) x := dh.differentiableAt
  have he : pd i (pulse p) x = pulse p x * imag (pd i p x) :=
    congrArg (fun L => L (axis _ i)) dh.fderiv
  rw [Dop_eq _ (dp.mul hg)]
  simp only [Pi.mul_def, pd_mul _ dp hg, he]
  have hc : pulse (-p) x * pulse p x = 1 := by simp [pulse, ← Complex.exp_add]
  linear_combination (pd i g x + imag (pd i p x) * g x) * hc

lemma WPK.mul {g : ℋ Signal} (h : WPK S w x p a f) (hg : Slow S w x b g) :
    WPK S w x p (a+b) (g*f) := by
  rw [wpk] at h ⊢
  have e [Cur] := mul_comm g f
  simp only [e, ← mul_assoc]
  exact (h.mul hg).mono (dom_size_add S le_rfl)

-- end internal

namespace WPK

public lemma mono (h : WPK S w x p a f) (le : a ≤ b) : WPK S w x p b f := /-impl-/
  wpk.mpr ((wpk.mp h).mono (dom_size S le))

public lemma zero : WPK S w x p a 0 := /-impl-/ by
  rw [wpk]; simp only [mul_zero]; exact Gauge.Sym.zero

public lemma add (h : WPK S w x p a f) (g' : WPK S w x p a g) : WPK S w x p a (f+g) := /-impl-/ by
  rw [wpk] at *
  simp only [mul_add]
  exact h.add g'

public lemma neg (h : WPK S w x p a f) : WPK S w x p a (-f) := /-impl-/ by
  rw [wpk] at h ⊢; simp only [mul_neg]; exact h.neg

public lemma mul_real (h : WPK S w x p a f) {r : ℋ (X 4 → ℝ)}
    (hr : Slow S w x b r) : WPK S w x p (a+b) (cx r * f) := /-impl-/
  h.mul (hr.clm Complex.ofRealCLM)

public lemma dop (h : WPK S w x p a f) (hp : Calm S w x p) (i : Fin 4) :
    WPK S w x p (a+S.m) (Dop i f) := /-impl-/ by
  rw [wpk] at h ⊢
  have h₁ := (h.pd (l := ⊤) i le_top).mono (dom_size_add S (add_le_add le_rfl hp.le))
  have h₂ := (((hp.grad i).clm imag).mul h).mono (dom_size_add S (add_comm S.m a).le)
  apply (h₁.add h₂).congr
  evt [hp.uc 1 le_top, h.uc 1 le_top] with dp dg
  filter_upwards [dp.ev (by simp), dg.ev (by simp)] with y dy gy
  have ht := dop_pulse dy.diff1 gy.diff1 i
  rw [undo] at ht
  exact ht

-- begin internal

lemma mul_zero_fee (h : WPK S w x p a f) {r : ℋ (X 4 → ℝ)}
    (hr : Slow S w x 0 r) : WPK S w x p a (cx r * f) := by
  simpa only [add_zero] using h.mul_real hr

lemma frame (hq : Quiet S c M w x) : FrameStable M (WPK S w x p a) where
  zero := WPK.zero
  add := WPK.add
  neg := WPK.neg
  invJ _ _ _ h := h.mul_zero_fee (hq.reg _ _)
  beta _ _ h := h.mul_zero_fee (hq.beta _)
  l _ _ h := h.mul_zero_fee (hq.l _)
  e _ _ _ h := h.mul_zero_fee (hq.e _ _)

-- end internal

public lemma reg (h : WPK S w x p a f) (hp : Calm S w x p) (hq : Quiet S c M w x) (i : Fin 4) :
    WPK S w x p (a+S.m) (M.ops.reg i f) := /-impl-/
  (frame hq).reg_of_dop i (h.dop hp)

public lemma der (h : WPK S w x p a f) (hp : Calm S w x p) (hq : Quiet S c M w x) (i : Fin 4) :
    WPK S w x p (a+S.m) (M.ops.der i f) := /-impl-/
  (frame hq).der_of_dop i (h.dop hp)

-- begin internal

lemma smul (h : WPK S w x p a f) {z : ℋ ℂ} (hz : S.K.Bd b z) :
    WPK S w x p (a+b) (z • f) :=
  h.mul (Gauge.Sym.const hz.dom)

lemma coarse (hp : Calm S w x p) (hf : S.Band f) (hb : S.K.SupT b f) :
    Slow S S.w x b (pulse (-p) * f) := by
  have hw := S.mq.trans S.qw
  have hf' : Slow S S.w x b f := by
    refine (hf.sym S.hτ.bd hb x).cost fun i => dom_size S ?_
    unfold Strip.cost
    split_ifs
    · exact le_rfl
    · exact hw
    · exact S.qw
  have ho : Slow S S.w x 0 (pulse (-p)) :=
    hp.osc.cost fun _ => dom_size S hw
  exact (ho.mul hf').mono (dom_size_add S (zero_add _).le)

lemma refine_cost (n : ℕ) (hw : w ≤ S.w)
    (h : Slow S S.w x (a-(S.w-w)*n) f) :
    S.K.g.Sym n f x (fun _ => S.K.val ^ w) (S.K.val ^ a) := by
  refine (h.lower le_top).trade (S.K.val ^ (S.w-w)) (fun _ => ?_) ?_
  · refine (dom_size S (sub_add_cancel S.w w).ge).congr_right ?_
    exact Ev.all (Real.rpow_add S.K.pos _ _)
  intro i hi
  refine (((S.K.pow_mag _).bd.mul ((S.K.pow_mag _).bd.pow i)).mono ?_).dom
  have hi' : (i : ℝ) ≤ n := by exact_mod_cast (WithTop.coe_le_coe.mp hi)
  linarith only [mul_le_mul_of_nonneg_left hi' (sub_nonneg.mpr hw)]

/-- Closedness by coarse control of each remainder.
Use arbitrarily good approximations to absorb the rate difference
at each finite order. -/
lemma limit (hp : Calm S w x p) (hf : S.Band f)
    (h : ∀ b : ℝ, ∃ g : ℋ Signal, S.Band g ∧ WPK S w x p a g ∧ S.K.SupT b (f-g)) :
    WPK S w x p a f := by
  rw [wpk]
  apply Gauge.Sym.of_fin
  intro n _
  obtain ⟨g, hg, hw, hb⟩ := h (a-(S.w-w)*n)
  have hr := refine_cost n (hp.le.trans (S.mq.trans S.qw)) (coarse hp (hf.sub hg) hb)
  simpa only [Pi.mul_def, Pi.sub_apply, ← mul_add, sub_add_cancel] using
    hr.add ((wpk.mp hw).lower le_top)

-- end internal

end WPK

variable {ι : Type} {u : ℋ (ι → Signal)}
  (hm : Medium.Ok S c M) (hp : Calm S w x p) (hq : Quiet S c M w x)

-- begin internal

include hp hq in
lemma WPK.long {n} (A : DMat n) {v : ℋ (Fin n → Signal)}
    (h : ∀ i, WPK S w x p a (v i)) (i) :
    WPK S w x p (a+S.m) (M.ops.long A v i) :=
  (WPK.frame hq).sub ((h i).der hp hq _) ((WPK.frame hq).sum _ fun j =>
    ((h j).mul_zero_fee (hq.basic (.tagged (A.good i j)))).mono
      (le_add_of_nonneg_right S.m_pos.le))

-- end internal

include hm hp hq in
public lemma Quiet.sol {n} (A : DMat n) {v : ℋ (Fin n → Signal)}
    (hv : ∀ i, S.Band (v i)) (hw : ∀ i, WPK S w x p a (v i)) (i : Fin n) :
    WPK S w x p (a-S.m) (M.ops.sol A v i) := /-impl-/ by
  refine hm.sol_induction A hv _ WPK.zero ?_ (fun _ hb => WPK.limit hp hb) i
  intro y _ hy z hz i
  have hl := WPK.long hp hq A hy i
  rw [sub_add_cancel] at hl
  exact (hy i).add (((WPK.frame hq).sub (hw i) hl).smul hz)

include hm hp hq in
public lemma OrderCost.estimate {n r} {t : Circuit ι} (ht : OrderCost n r t)
    (hu : ∀ i, S.Band (u i)) (hw : ∀ i, WPK S w x p a (u i)) :
    WPK S w x p (a + r*c + n*S.m) (M.ops.eval u t) := /-impl-/ by
  induction ht with
  | zero => simp only [Ops.eval_zero]; exact WPK.zero
  | var i => simpa using hw i
  | add _ _ a b => simp only [Ops.eval_add]; exact a.add b
  | neg _ a => simp only [Ops.eval_neg]; exact a.neg
  | mul hc _ h => simp only [Ops.eval_mul]; exact h.mul_zero_fee (hq.basic hc)
  | pay z _ h =>
    simp only [Ops.eval_mul]
    exact (h.mul_real (hq.coef z)).mono (by push_cast; apply le_of_eq; ring)
  | reg i _ h =>
    simp only [Ops.eval_reg, Int.cast_add, Int.cast_one, add_mul, one_mul, ← add_assoc]
    exact h.reg hp hq i
  | der i _ h =>
    simp only [Ops.eval_der, Int.cast_add, Int.cast_one, add_mul, one_mul, ← add_assoc]
    exact h.der hp hq i
  | sol A i _ h =>
    simp only [Ops.eval_sol, Int.cast_sub, Int.cast_one, sub_mul, one_mul, ← add_sub_assoc]
    exact Quiet.sol hm hp hq A (fun _ => hm.closed.eval hu _) h i
  | mono _ hn hr h =>
    exact h.mono <| add_le_add
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right (by exact_mod_cast hr) hm.pos.le))
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hn) S.m_pos.le)

include hm hp hq in
public lemma Ordered.packet {n} {t : Circuit ι} (ht : Ordered n t)
    (hu : ∀ i, S.Band (u i)) (hw : ∀ i, WPK S w x p a (u i)) :
    WPK S w x p (a + n*S.m) (M.ops.eval u t) := /-impl-/ by
  simpa only [Int.cast_zero, zero_mul, add_zero] using ht.estimate hm hp hq hu hw

-- begin internal

lemma eventually_pays (t : Circuit ι) : ∀ᶠ n in atTop, OrderCost n n t := by
  have shift {P : ℤ → Prop} (h : ∀ᶠ n in atTop, P n) (k) : ∀ᶠ n in atTop, P (n-k) :=
    (tendsto_atTop_add_const_right _ (-k) tendsto_id).eventually h
  induction t using Circuit.induction with
  | zero => exact Eventually.of_forall fun _ => .zero ..
  | var i => exact (eventually_ge_atTop 0).mono fun _ h => .mono (.var i) h h
  | add _ _ h g => exact (h.and g).mono fun _ hn => hn.1.add hn.2
  | neg _ h => exact h.mono fun _ hn => hn.neg
  | mul z _ h =>
    exact (shift h (z.cost+1)).mono fun _ hn => (hn.pay z).mono (by omega) (by omega)
  | reg i _ h => exact (shift h 1).mono fun _ hn => (hn.reg i).mono (by omega) (by omega)
  | der i _ h => exact (shift h 1).mono fun _ hn => (hn.der i).mono (by omega) (by omega)
  | sol A _ i h =>
    exact (eventually_all.mpr h).mono fun _ hn => .mono (.sol A i hn) (by omega) le_rfl

lemma pay_exists (t : Circuit ι) : ∃ n, 0 ≤ n ∧ OrderCost n n t :=
  ((eventually_ge_atTop 0).and (eventually_pays t)).exists

-- end internal

/-- Uniform loss coefficient for packet estimates. -/
public def Circuit.charge (t : Circuit ι) : ℝ := /-impl-/
  (pay_exists t).choose

public lemma Circuit.charge_nonneg (t : Circuit ι) : 0 ≤ t.charge := /-impl-/
  Int.cast_nonneg (pay_exists t).choose_spec.1

include hm hp hq in
public lemma Circuit.packet (t : Circuit ι) (hu : ∀ i, S.Band (u i))
    (hw : ∀ i, WPK S w x p a (u i)) :
    WPK S w x p (a + t.charge * (S.m+c)) (M.ops.eval u t) := /-impl-/ by
  rw [add_comm S.m, mul_add, ← add_assoc]
  exact (pay_exists t).choose_spec.2.estimate hm hp hq hu hw

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Axial

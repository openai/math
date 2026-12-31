module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port.Tester
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port.Roof
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port.Beat.Sun
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port.Adj.API
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port.FrontSeal
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.Artinian.Module
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port.Finish

/-!
# No adjoint darkness

See Hj5, Hi1.3. At a scope passing the first PBH test and minimizing
the second dark dimension, suppose a dark vector remains. We choose
a dark left eigenvector and dual Jordan chain. The chain generates a
Jordan lift, pairing nontrivially with the eigenvector by construction.
Meanwhile the latter generates a dark adjoint field, which continues,
hence is pure gauge by beat rigidity and tent filling. This is a
contradiction by the adjoint Ward identity for the lift.

Uses the Cx realification convention: act on complex probes with
real outputs. In particular we can apply beat rigidity for two real
dark vectors separately, and extend the result linearly to complex
probes, getting shift covariance by uniqueness.
-/

set_option autoImplicit false
noncomputable section

section
open scoped Extensions.Matrix
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Port

open Filter Set Topology
open scoped Matrix Matrix.Norms.Elementwise SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

/-! ## A left eigenvector and a right Jordan chain -/

open scoped SmoothBranching.Ultra.UPar

variable {n : ℕ}

def Left (A : V n ≃ₗ[ℝ] V n) (z : ℂ) (v : Cx (V n)) : Prop :=
  ∀ s x, v s ⬝ᵥ A x = v (s*z) ⬝ᵥ x

theorem exists_left {e : Cal.Env} [Tracks] {b : Scope e n} (r : b.Reply)
    (h : b.darkSpace .send ≠ ⊥) :
    ∃ (z : ℂ) (v : Cx (V n)), v ≠ 0 ∧ Left b.A z v ∧ ∀ s, b.Dark .send (v s) := by
  let D := b.darkSpace .send
  have : Nontrivial D := Submodule.nontrivial_iff_ne_bot.mpr h
  let L := Matrix.vecMulLinear (LinearMap.toMatrix' b.A.toLinearMap)
  have he (x y : V n) : y ⬝ᵥ b.A x = (L y) ⬝ᵥ x := by
    simpa only [LinearMap.toMatrix'_mulVec] using!
      Matrix.dotProduct_mulVec y (LinearMap.toMatrix' b.A.toLinearMap) x
  have preserves (y) (hy : y ∈ D) : L y ∈ D := by
    apply (r.dark_iff ..).mp (r.dark_send_shift ((r.dark_iff ..).mpr hy) _)
    intro a
    rw [dotProduct_comm, he, dotProduct_comm]
  let m : Module.End ℂ (Cx D) := Cx.map (L.restrict preserves)
  obtain ⟨z, hz⟩ := m.exists_eigenvalue
  obtain ⟨w, hw⟩ := hz.exists_hasEigenvector
  refine ⟨z, Cx.map D.subtype w, ?_, ?_, fun s => (r.dark_iff ..).mpr (w s).property⟩
  · intro h0
    exact hw.2 (Cx.ext fun s => Subtype.ext (DFunLike.congr_fun h0 s))
  · intro s x
    rw [he]
    exact congrArg (fun v : D => v.val ⬝ᵥ x) (DFunLike.congr_fun hw.apply_eq_smul s)

/-- Real part of the (bilinear) pairing after complexification. -/
def pair (v u : Cx (V n)) : ℝ :=
  v.re ⬝ᵥ u.re - v.im ⬝ᵥ u.im

def diff (A : V n ≃ₗ[ℝ] V n) (z : ℂ) : Module.End ℂ (Cx (V n)) :=
  Cx.map A.toLinearMap - z • LinearMap.id

variable {A : V n ≃ₗ[ℝ] V n} {z : ℂ} {v : Cx (V n)}

theorem Left.pair_diff (h : Left A z v) (u : Cx (V n)) :
    pair v (diff A z u) = 0 := by
  change v 1 ⬝ᵥ (A (u 1) - u (1*z)) -
    v (-Complex.I) ⬝ᵥ (A (u (-Complex.I)) - u (-Complex.I*z)) = 0
  rw [dotProduct_sub, dotProduct_sub, h, h, one_mul,
      v.formula z, v.formula (-Complex.I*z), u.formula z, u.formula (-Complex.I*z)]
  simp only [Cx.re, Cx.im, dotProduct_sub, sub_dotProduct, dotProduct_smul,
    smul_dotProduct, smul_eq_mul, neg_mul, Complex.neg_re, Complex.neg_im,
    Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, one_mul, zero_mul,
    zero_add, zero_sub, neg_neg]
  abel

/-- Choose a vector in the generalized eigenspace pairing nontrivially.
No semisimplicity assumption (we use the Fitting decomposition). -/
theorem Left.chain (h : Left A z v) (hv : v ≠ 0) :
    ∃ (u : ℕ → Cx (V n)), pair v (u 0) ≠ 0 ∧ (∃ k, u k = 0) ∧
      ∀ j s, A (u j s) - u j (s*z) = u (j+1) s := by
  have : ∃ a, pair v a ≠ 0 := by
    by_contra! hc
    apply hv
    apply Cx.ext_pair
    · simpa [pair, dotProduct_self_eq_zero] using! hc (Cx.pair v.re 0)
    · simpa [pair, dotProduct_self_eq_zero] using! hc (Cx.pair 0 v.im)
  obtain ⟨a, ha⟩ := this
  let d := diff A z
  obtain ⟨k, hk, hd⟩ :=
    ((eventually_gt_atTop 0).and (LinearMap.eventually_isCompl_ker_pow_range_pow d)).exists
  have : a ∈ LinearMap.ker (d^k) ⊔ LinearMap.range (d^k) := by
    rw [hd.sup_eq_top]; trivial
  obtain ⟨x, hx, y, ⟨t, rfl⟩, rfl⟩ := Submodule.mem_sup.mp this
  refine ⟨(fun i => (d^i) x), ?_, ⟨k, hx⟩, fun j s => ?_⟩
  · dsimp only
    intro h0
    obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    rw [pow_zero] at h0
    rw [pow_succ', Module.End.mul_apply] at ha
    have add (p q : Cx (V n)) : pair v (p+q) = pair v p + pair v q := by
      simp only [pair, Cx.re, Cx.im, Cx.add_apply, dotProduct_add]
      abel
    exact ha (by rw [add, h.pair_diff, add_zero]; exact h0)
  · dsimp only
    rw [pow_succ', Module.End.mul_apply]; rfl

theorem Left.pow (h : Left A z v) (k : ℕ) (s : ℂ) (x : V n) :
    v s ⬝ᵥ (A ^ k) x = v (s*z^k) ⬝ᵥ x := by
  induction k generalizing s with
  | zero => rw [pow_zero, pow_zero, mul_one]; rfl
  | succ k ih => rw [pow_succ', LinearEquiv.mul_apply, h, ih, mul_assoc, pow_succ']

theorem Left.norm {e : Cal.Env} [Tracks] {b : Scope e n}
    (h : Left b.A z v) (hv : v ≠ 0) (m : b.Macros) :
    Real.exp (-(b.η * b.P)) ≤ ‖z‖ := by
  obtain ⟨C, hC, m⟩ := m.A_back
  by_contra! hr
  let a := Real.exp (b.η * b.P)
  have ap : 0 < a := Real.exp_pos _
  have r : ‖z‖*a < 1 := (lt_div_iff₀ ap).mp (by rwa [one_div, ← Real.exp_neg])
  have t := tendsto_pow_atTop_nhds_zero_of_lt_one (mul_nonneg (norm_nonneg _) ap.le) r
  apply hv
  refine Cx.ext fun s => dotProduct_self_eq_zero.mp ?_
  let x := v s
  let L := v.toLinear.toContinuousLinearMap
  let D := (√n * (‖L‖ * ‖s‖)) * (√n * (C * ‖x‖))
  have bound (k : ℕ) : |x ⬝ᵥ x| ≤ D * (‖z‖*a)^k := by
    let y := (b.A ^ (-(k : ℤ))) x
    have e : (b.A ^ k) y = x := by
      dsimp only [y]
      rw [← LinearEquiv.mul_apply, zpow_neg, zpow_natCast, mul_inv_cancel]
      rfl
    have hp := h.pow k s y
    rw [e] at hp
    have hb := m (-k) (by simp) x
    have ee : Real.exp (-b.η * ((-(k : ℤ) : ℤ) * b.P)) = a^k := by
      rw [← Real.exp_nat_mul]
      push_cast
      rw [neg_mul, neg_mul, mul_neg, neg_neg, mul_left_comm]
    rw [ee] at hb
    rw [hp]
    calc
      _ ≤ rad (v (s*z^k)) * rad y := abs_dotProduct_le ..
      _ ≤ (√n * (‖L‖ * ‖s*z^k‖)) * (√n * (C * a^k * ‖x‖)) :=
        mul_le_mul
          ((rad_le _).trans (mul_le_mul_of_nonneg_left (L.le_opNorm _) (Real.sqrt_nonneg _)))
          ((rad_le _).trans (mul_le_mul_of_nonneg_left hb (Real.sqrt_nonneg _)))
          (rad_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _)))
      _ = _ := by rw [norm_mul, norm_pow, mul_pow]; dsimp only [D]; ac_rfl
  have l := ge_of_tendsto' (t.const_mul D) bound
  rwa [mul_zero, abs_nonpos_iff] at l

theorem Left.eigen (h : Left A z v) (w a) :
    A a ⬝ᵥ v w = a ⬝ᵥ v (w * z) := by
  rw [dotProduct_comm, h, dotProduct_comm]

/-! ## Lifting the chain -/

open Play.Ray Branching.Wedge SmoothBranching.Wedge

variable {e : Cal.Env} [Cal.SiteCore] [Tracks] [Stage] {b : Scope e n}

theorem heavy (ok : b.OK) (p : b.Hut) (h : Real.exp (-(b.η * b.P)) ≤ ‖z‖) :
    Heavy b.τ z := by
  refine le_trans (Real.exp_le_exp.mpr ?_) h
  rw [neg_mul, neg_mul]
  refine neg_le_neg (mul_le_mul_of_nonneg_right ?_ p.pos.le)
  have le : b.η ≤ 6 * b.τ.γ := by linarith only [ok.slack, ok.fast]
  rw [Take.γ, ← mul_assoc] at le
  exact le.trans (mul_le_mul_of_nonneg_right (by upar at p.valid.tower)
    p.rates_valid.κ_pos.le)

theorem Left.lift [WardReceiveAPI] [Cusp.Engine] [Gear.Climate] [StrongAPI] [JordanAPI]
    (h : Left b.A z v) (hv : v ≠ 0)
    (ok : b.OK) (m : b.Macros) (p : b.Hut)
    {M} (voc : Vocal b.s b.τ M) :
    ∃ u, pair v u ≠ 0 ∧ JordanLift b.τ M z (Cx.map b.mode u) := by
  obtain ⟨u, nonzero, ⟨k, zero⟩, chain⟩ := h.chain hv
  have j : JordanChain b.τ z (fun i => Cx.map b.mode (u i)) := {
    finite := ⟨k, by rw [zero, map_zero]⟩
    step := fun i w => by
      change Song.shift b.P 1 (b.mode (u i w)) - b.mode (u i (w*z)) = b.mode (u (i+1) w)
      rw [m.mode_shift, zpow_one, ← map_sub, chain]
    plays := fun i w => (m.mode (u i w)).plays
    drive := fun i w => (m.mode (u i w)).drive.trans (map_zero _)
    clear := fun w => WardReceiveAPI.constraint ok (u 0 w)
  }
  exact ⟨u 0, nonzero, JordanAPI.lift ok.strong voc (heavy ok p (h.norm hv m)) j⟩

/-! ## Filling and echo -/

open Tent Branching.Stab.Port.Beat SmoothBranching.Stab.Port.Beat SmoothBranching.Distr

local notation "Vec" => V 4 → V 4
variable [Tent.API] [HutAPI]

theorem fill [DayAPI] [SunAPI] (best : b.Best .send)
    {v : V n} (d : b.Dark .send v) :
    ∃ X : Sq Vec, Rear b (b.hSend v) X := by
  have day := DayAPI.shade best v d
  obtain ⟨X, f, g⟩ := SunAPI.recover day
  refine Tent.API.fill_rear best.ok.hut.toRoof (X₀ := X) (f := f) (y := b.ySend v)
    (fun _ m => day.vacuum m) (fun x m t => ?_) (day.exterior_w rfl) (g.exterior rfl)
  obtain ⟨i, j, k⟩ := g.trace m t
  exact ⟨i, j, k⟩

variable [TesterAPI]

theorem combine (ok : b.OK) {a c : V n} {X Y : Sq Vec}
    (hx : Rear b (b.hSend a) X) (hy : Rear b (b.hSend c) Y) (s t : ℝ) :
    Rear b (b.hSend (s • a - t • c)) (s • X - t • Y) := by
  have r := ok.hut.toRoof
  have k := Tent.API.rear_add r (Tent.API.rear_smul r s hx) (Tent.API.rear_smul r (-t) hy)
  simp only [sub_eq_add_neg, ← neg_smul]
  refine ⟨k.weak, fun x m => ?_, k.zero⟩
  have w := ok.hut.warm m
  exact (ok.testing.h_add w _ _).trans
    (((ok.testing.h_smul w s a).add (ok.testing.h_smul w (-t) c)).trans (k.eq x m))

theorem Left.echo (ok : b.OK) (h : Left b.A z v)
    {X : Sq (Cx Vec)} (rear : ∀ w, Rear b (b.hSend (v w)) (X w))
    (w) :
    ∀ x ∈ b.punctured,
      (fun y => X (w*z) (y + tx b.P 0)) =ᵈ[x] Real.exp (2*b.P) • X w := by
  have r := ok.hut.toRoof
  exact Tent.API.rear_uniq r (Tent.API.rear_shift r (rear (w*z)))
    (Tent.API.rear_smul r _ (rear w))
    (fun _ m => ok.testing.h_shift (h.eigen w) (ok.hut.warm m))

variable [DayAPI] [SunAPI]

theorem gauges (best : b.Best .send) (d : ∀ w, b.Dark .send (v w)) :
    ∃ X : Sq (Cx Vec), ∀ w, Rear b (b.hSend (v w)) (X w) := by
  obtain ⟨X, x⟩ := fill best (d 1)
  obtain ⟨Y, y⟩ := fill best (d (-Complex.I))
  refine ⟨Cx.pair X Y, fun w => ?_⟩
  rw [v.formula w]
  exact combine best.ok x y _ _

/-! ## No dark space -/

variable [WardReceiveAPI] [Cusp.Engine] [Gear.Climate] [StrongAPI] [JordanAPI]
  [StageAPI] [MacroAPI] [ReplyAPI] [Adj.IBPAPI]

theorem no_dark (best : b.Best .send) : b.darkSpace .send = ⊥ := by
  by_contra ne
  obtain ⟨z, v, hv, h, d⟩ := exists_left best.ok.reply ne
  obtain ⟨X, rear⟩ := gauges best d

  obtain ⟨_, g⟩ := (StageAPI.exists_vocal best.ok.render).exists
  obtain ⟨_, l⟩ := g.exists
  obtain ⟨M, voc, _⟩ := l 1 one_pos
  obtain ⟨u, nonzero, lift⟩ := h.lift hv best.ok best.ok.macros best.ok.hut voc

  have nz := norm_pos_iff.mp ((Real.exp_pos _).trans_le (h.norm hv best.ok.macros))
  have eq := Adj.IBPAPI.annihilate best.ok best.ok.hut.toRoof (best.listen rfl)
    nz h.eigen rear (h.echo best.ok rear) voc lift
  exact nonzero (sub_eq_zero.mpr (by rw [dotProduct_comm, eq, dotProduct_comm]))

public theorem passed [GeometryAPI] [EarnAPI] : PBHAPI where
  exists_pbh := by
    rintro e ⟨s, render⟩
    obtain ⟨_, _, ok, _⟩ := GeometryAPI.scope render
    obtain ⟨_, _, best⟩ := Scope.exists_best (side := .receive) ⟨_, _, ok, by simp⟩
    obtain ⟨_, c, ls⟩ := EarnAPI.earn best
    obtain ⟨_, b, best⟩ := Scope.exists_best (side := .send) ⟨_, _, c, fun _ => ls⟩
    refine ⟨_, b, best.ok, best.listen rfl, fun v d => ?_⟩
    have m := (best.ok.reply.dark_iff .send v).mp d
    rwa [no_dark best] at m

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Stab.Port.Finish.passed

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port.Finish

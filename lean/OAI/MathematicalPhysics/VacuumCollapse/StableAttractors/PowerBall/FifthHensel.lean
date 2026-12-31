module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthPlotBall
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthPlotAlgebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PowerBall.FifthPlotOn -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPowerComplete
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthNeumann

/-!
# Hensel lifting in a power ball

For closing oscillator returns (Master and DAC). We only need a *one-step gain* estimate for
the preconditioned map around the pilot: analyticity turns this into
strict contraction.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PowerBall

set_option autoImplicit false
open scoped Accelerate FastAdditive

open Neumann

variable {K : Scale} {A : ℋ (Type*)}
  [∀ [Cur], AddCommGroup A] [∀ [Cur], Module ℝ A]
  (B : PowerBall K A)

@[expose] public section

/-- The preconditioned step. -/
def henselStep {M : Type*} [AddCommGroup M] [Module ℝ M]
    (R : M → M) (N : M →ₗ[ℝ] M) (x : M) : M :=
  x - N (x - R x)

/-- Linear map preserving sizes. -/
def NoLoss (N : ℋ (A →ₗ[ℝ] A)) : Prop :=
  ∀ (a : ℝ) (x : ℋ A), B.Bd a x → B.Bd a (N x)

/-- Ball of radius with size exponent `-q` centered at a pilot `p`. -/
def Near (q : ℝ) (p x : ℋ A) : Prop :=
  B.Bd (-q) (x - p)

/-- Hypotheses of the Hensel lemma for return `R`, pilot `p`,
preconditioner `N` and small positive exponent `q`. -/
structure Hensel (q : ℝ) (p : ℋ A) (R : ℋ (A → A)) (N : ℋ (A →ₗ[ℝ] A)) : Prop where
  pos : 0 < q
  pilot : B.Bd 0 p
  unit : ∀ x : ℋ A, B.Bd 0 x → B.Bd 0 (R x)
  arc : ∀ x : ℋ (ℝ → A), B.Plot .arc x →
    (∀ t : ℋ ℝ, K.Bd 0 t → B.Bd 0 (x t)) → B.Plot .arc (fun t => R (x t))
  noLoss : B.NoLoss N
  inject : ∀ x : ℋ A, B.Bd 0 x → B.Negl (N x) → B.Negl x
  gain : ∀ x : ℋ A, B.Near q p x → B.Near (2 * q) p (henselStep R N x)

/-- A solution in powers near the pilot. -/
structure Solves (q : ℝ) (p : ℋ A) (R : ℋ (A → A)) (x : ℋ A) : Prop where
  near : B.Near q p x
  residual : B.Negl (x - R x)

end

/-- Internal solver. The exponent `C` allows computing in a coarser ball,
with up to that much loss; otherwise use zero.
We use ordinary implicits for the typeclasses on `A`, so the ball determines
them even when applying the solver under `[Cur]`. -/
public def henselSolve {K : Scale} {A : ℋ (Type*)}
    {add : ∀ [Cur], AddCommGroup A} {mod : ∀ [Cur], Module ℝ A}
    (B : PowerBall K A) (q C : ℝ) :
    ℋ (A → (A → A) → (A →ₗ[ℝ] A) → A) :=
  fun p R N => B.iterLimit (fun n => C + -(q * n)) (fun n => (henselStep R N)^[n] p)

public section

variable {B} {q a : ℝ} {p x y : ℋ A} {R : ℋ (A → A)} {N : ℋ (A →ₗ[ℝ] A)}

theorem Near.bd (h : B.Near q p x) : B.Bd (-q) (x - p) := h

theorem Near.refl : B.Near q p p := Bd.sub_refl

namespace Hensel

/-- Use the truncated Neumann series preconditioner when lossless and truncated
so far that the next term is negligible; sufficient to approximate the return by
its linearization, with quadratic accuracy at the chosen scale. -/
theorem of_neumann (L : ℋ (A →ₗ[ℝ] A)) (n : ℋ ℕ)
    (pos : 0 < q)
    (pilot : B.Bd 0 p)
    (unit : ∀ x : ℋ A, B.Bd 0 x → B.Bd 0 (R x))
    (arc : ∀ x : ℋ (ℝ → A), B.Plot .arc x →
      (∀ t : ℋ ℝ, K.Bd 0 t → B.Bd 0 (x t)) → B.Plot .arc (fun t => R (x t)))
    (hL : B.NoLoss L) (hcorr : B.NoLoss (corr L n))
    (next : ∀ x : ℋ A, B.Bd 0 x → B.Negl (corr L (n + 1) x - corr L n x))
    (approx : ∀ v : ℋ A, B.Bd (-q) v → B.Bd (-(2 * q)) (R (p + v) - p - L v)) :
    B.Hensel q p R (neumann L (n + 1)) := /-impl-/ by
  let N : ℋ (A →ₗ[ℝ] A) := neumann L (n + 1)
  have hN : B.NoLoss N := fun _ _ hx => hx.add (hcorr _ _ hx)
  have right (x : ℋ A) (hx : B.Bd 0 x) : B.Negl (x - (N x - L (N x))) := by
    refine (next x hx).congr ?_
    evt []
    rw [id_corr, sub_sub_eq_add_sub, add_sub_add_left_eq_sub]
    rfl
  have left (x : ℋ A) (hx : B.Bd 0 x) : B.Negl (x - N (x - L x)) := by
    simpa only [N, map_sub, neumann_comm] using right x hx
  refine ⟨pos, pilot, unit, arc, hN, ?_, ?_⟩
  · intro x hx hn a
    exact ((right _ hx a).add ((hn a).sub (hL _ _ (hn a)))).congr
      (Ev.all (sub_add_cancel ..))
  · intro x hx
    have hv := hx.bd
    have h₁ := left _ (hv.mono (neg_nonpos.mpr pos.le)) (-(2 * q))
    have h₂ := hN _ _ (approx _ hv)
    refine (h₁.add h₂).congr ?_
    evt []
    -- v − N(v−Lv) + N(R(p+v)−p−Lv) = (x − N(x−R x)) − p
    rw [add_sub_cancel, sub_add, ← map_sub, sub_sub_sub_cancel_right,
      sub_sub_sub_cancel_right, henselStep, sub_right_comm]

variable (h : B.Hensel q p R N)
include h

theorem near_bd (hx : B.Near q p x) : B.Bd 0 x :=
  ((hx.bd.mono (neg_nonpos.mpr h.pos.le)).add h.pilot).congr (Ev.all (sub_add_cancel ..))

theorem step_near (hx : B.Near q p x) : B.Near q p (henselStep R N x) :=
  (h.gain x hx).bd.mono (by linarith only [h.pos])

/-- One-step gain on the pilot ball upgrades to a strict contraction:
use plot Lipschitz control on the line from `y` to `x`, extended so that
the direction vector is scaled to the pilot-ball radius. -/
theorem step_contracts (hx : B.Near q p x) (hy : B.Near q p y) (hxy : B.Bd a (x - y)) :
    B.Bd (a - q) (henselStep R N x - henselStep R N y) := /-impl-/ by
  have hg : B.On B (-q) (-(2 * q)) (fun v => henselStep R N (p + v) - p) := by
    constructor
    · exact fun hv => h.gain _ (hv.congr (Ev.all (add_sub_cancel_left ..).symm))
    · intro f hf
      have hu := (Arc.const h.pilot).add (hf.mono (neg_nonpos.mpr h.pos.le))
      have hR := h.arc _ hu.plot hu.bd
      exact (hu.plot.sub ((hu.plot.sub hR).map N (h.noLoss 0))).sub (.const_bd h.pilot)
  have hd := hg.lip hx.bd hy.bd (hxy.congr (Ev.all (sub_sub_sub_cancel_right ..).symm))
  simpa only [add_sub_cancel, sub_sub_sub_cancel_right] using
    hd.mono (show -(2 * q) + (a - -q) ≤ a - q by linarith only)

/-- The preconditioned map has this residual. -/
private theorem step_negl (hx : B.Solves q p R x) : B.Negl (x - henselStep R N x) :=
  fun a => (h.noLoss _ _ (hx.residual a)).congr (Ev.all (sub_sub_cancel ..).symm)

private theorem solves_step (hx : B.Near q p x) (hn : B.Negl (x - henselStep R N x)) :
    B.Solves q p R x :=
  ⟨hx, h.inject _ ((h.near_bd hx).sub (h.unit _ (h.near_bd hx)))
    (hn.congr (Ev.all (sub_sub_cancel ..)))⟩

private theorem contracts :
    B.ContractsOn q (B.Near q p) (fun x => henselStep R N x) :=
  ⟨h.pos, fun _ => h.step_near, fun _ _ hx hy _ => h.step_contracts hx hy⟩

/-- Existence for saturated balls. -/
theorem exists_solution (hs : B.IsSat) :
    ∃ x : ℋ A, B.Solves q p R x := by
  have hs' : Sat (B.Near q p) := (hs (-q)).comp (fun x => x - p)
  obtain ⟨x, hx, _, hn⟩ := h.contracts.exists_fixed hs hs' .refl (h.step_near .refl).bd
  exact ⟨x, h.solves_step hx (fun a => (hn a).sub_symm)⟩

theorem iterate_near (n : ℕ) : B.Near q p ((henselStep R N)^[n] p) := by
  induction n with
  | zero => exact .refl
  | succ n ih =>
    simpa only [Function.iterate_succ_apply'] using h.step_near ih

theorem iterate_bd (hx : B.Solves q p R x) (n : ℕ) :
    B.Bd (-(q * n)) (x - (henselStep R N)^[n] p) := by
  induction n with
  | zero =>
    rw [Nat.cast_zero, mul_zero, neg_zero]
    exact hx.near.bd.mono (neg_nonpos.mpr h.pos.le)
  | succ n ih =>
    simp only [Nat.cast_succ, mul_add, mul_one, neg_add, ← sub_eq_add_neg,
      Function.iterate_succ_apply']
    exact (h.step_negl hx _).sub_trans (h.step_contracts hx.near (h.iterate_near _) ih)

/-- The mismatch bounds the distance to the solution. -/
theorem stable (hx : B.Near q p x) (hy : B.Solves q p R y) (hr : B.Bd a (x - R x)) :
    B.Bd a (x - y) :=
  h.contracts.stable hx hy.near (hx.bd.sub_trans hy.near.bd.sub_symm).modt
    ((h.noLoss _ _ hr).congr (Ev.all (sub_sub_cancel ..).symm)).sub_symm
    (h.step_negl hy _).sub_symm

theorem unique (hx : B.Solves q p R x) (hy : B.Solves q p R y) :
    B.Negl (x - y) :=
  fun a => h.stable hx.near hy (hx.residual a)

theorem solves_of_negl (hx : B.Solves q p R x) (hxy : B.Negl (x - y)) :
    B.Solves q p R y := by
  have hy : B.Near q p y := (hxy _).sub_symm.sub_trans hx.near.bd
  refine h.solves_step hy fun a => (hxy a).sub_symm.sub_trans ((h.step_negl hx a).sub_trans ?_)
  exact (h.step_contracts hx.near hy (hxy a)).mono (sub_le_self _ h.pos.le)

omit h in
private theorem exists_n (hq : 0 < q) (C a : ℝ) : ∃ n : ℕ, C + -(q * n) ≤ a := by
  obtain ⟨n, hn⟩ := Archimedean.arch (C - a) hq
  rw [nsmul_eq_mul, mul_comm] at hn
  exact ⟨n, sub_le_comm.mpr hn⟩

/-- The internal solver may use a coarser ball, if it has the same notion
of negligible and a fixed bound on the exponent loss. -/
theorem solves_coarse (hs : B.IsSat) (B₀ : PowerBall K A) (C : ℝ) (hs₀ : B₀.IsSat)
    (hle : ∀ (a : ℝ) (z : ℋ A), B.Bd a z → B₀.Bd (C + a) z)
    (hnegl : ∀ z : ℋ A, B₀.Negl z → B.Negl z) :
    B.Solves q p R (B₀.henselSolve q C p R N) := by
  obtain ⟨x, hx⟩ := h.exists_solution hs
  let r (n : ℕ) := C + -(q * n)
  let u : ℋ (ℕ → A) := fun n => (henselStep R N)^[n] p
  have hx' (n : ℕ) : B₀.Bd (r n) (x - u n) := hle _ _ (h.iterate_bd hx n)
  have hy := hs₀.iterLimit_bd (r := r) (u := u) ⟨x, hx'⟩
  refine h.solves_of_negl hx (hnegl _ fun a => ?_)
  obtain ⟨n, hn⟩ := exists_n h.pos C a
  exact ((hx' n).sub_trans (hy n).sub_symm).mono hn

theorem solves (hs : B.IsSat) :
    B.Solves q p R (B.henselSolve q 0 p R N) :=
  h.solves_coarse hs B 0 hs (fun _ _ hx => hx.mono (zero_add _).ge) (fun _ => id)

omit h

/-- Solutions depend analytically on parameters. -/
theorem plot {m : PlotKind} {R : ℋ (ℝ → A → A)} {x : ℋ (ℝ → A)}
    (hh : ∀ t : ℋ ℝ, K.PlotDom m t → B.Hensel q p (R t) N)
    (hp : ∀ y : ℋ (ℝ → A), B.Plot m y →
      (∀ t : ℋ ℝ, K.PlotDom m t → B.Bd 0 (y t)) → B.Plot m (fun t => R t (y t)))
    (hx : ∀ t : ℋ ℝ, K.PlotDom m t → B.Solves q p (R t) (x t)) :
    B.Plot m x := /-impl-/ by
  have h := hh _ .one
  let u (n : ℕ) : ℋ (ℝ → A) := fun t => (henselStep (R t) N)^[n] p
  have hu (n : ℕ) : B.Plot m (u n) := by
    induction n with
    | zero => exact .const_bd h.pilot
    | succ n ih =>
      have hR := hp _ ih (fun t ht => (hh t ht).near_bd ((hh t ht).iterate_near n))
      simp only [u, Function.iterate_succ_apply']
      exact ih.sub ((ih.sub hR).map N (h.noLoss 0))
  refine .of_approx fun b => ?_
  obtain ⟨n, hn⟩ := exists_n h.pos 0 b
  rw [zero_add] at hn
  exact ⟨u n, hu n, fun t ht => ((hh t ht).iterate_bd (hx t ht) n).mono hn⟩

end Hensel
end

/-! ## Pointwise stability -/

section

variable {I : ℋ (Type*)} {D : PowerBall K (I → A)}
  {q a : ℝ} {p x y : ℋ (I → A)}
  {R : ℋ ((I → A) → (I → A))} {N : ℋ ((I → A) →ₗ[ℝ] (I → A))}

/-- Exact preservation of agreement on an internal set of components. -/
@[expose] public def MaskCausal (P : ℋ (I → Prop)) (F : ℋ ((I → A) → (I → A))) : Prop :=
  Ev (∀ x y, (∀ i, P i → x i = y i) → ∀ i, P i → F x i = F y i)

public theorem MaskCausal.neumann {P : ℋ (I → Prop)}
    {L : ℋ ((I → A) →ₗ[ℝ] (I → A))} (h : MaskCausal P L)
    (n : ℋ ℕ) : MaskCausal P (neumann L n) := by
  unfold MaskCausal at *
  evt [h]
  intro x y he
  induction n with
  | zero => intro i _; rfl
  | succ k ih =>
    intro i hi
    exact congrArg₂ (· + ·) (he i hi) (h _ _ ih i hi)

/-- Stability on an internal set of components (e.g. prefix of a history).
The preconditioner must respect the mask exactly; the return only in powers. -/
public theorem Hensel.stable_mask (h : D.Hensel q p R N)
    (B : (ℋ I) → PowerBall K A)
    (hD : ∀ (a : ℝ) (u : ℋ (I → A)), D.Bd a u ↔ ∀ i : ℋ I, (B i).Bd a (u i))
    (P : ℋ (I → Prop))
    (hR : ∀ u v : ℋ (I → A), D.Bd 0 u → D.Bd 0 v →
      (∀ i : ℋ I, Ev (P i) → Ev (u i = v i)) →
      ∀ i : ℋ I, Ev (P i) → (B i).Negl (R u i - R v i))
    (hN : MaskCausal P N)
    (hx : D.Near q p x) (hy : D.Solves q p R y)
    (hr : ∀ i : ℋ I, Ev (P i) → (B i).Bd a (x i - R x i)) :
    ∀ i : ℋ I, Ev (P i) → (B i).Bd a (x i - y i) := by
  classical
  -- Patch so x is unchanged on the mask, but z - y is zero elsewhere.
  let z : ℋ (I → A) := fun i => if P i then x i else y i
  have hxz (i : ℋ I) (hi : Ev (P i)) : Ev (x i = z i) := hi.mono fun hi => (ite_eq_left hi).symm
  have hyz (i : ℋ I) (hi : ¬ Ev (P i)) : Ev (y i = z i) :=
    (Ev.not_iff.mpr hi).mono fun hi => (ite_eq_right hi).symm
  have hz : D.Near q p z := by
    refine (hD _ _).mpr fun i => ?_
    by_cases hi : Ev (P i)
    · exact ((hD _ _).mp hx.bd i).congr ((hxz i hi).mono fun e => congrArg (· - _) e)
    · exact ((hD _ _).mp hy.near.bd i).congr ((hyz i hi).mono fun e => congrArg (· - _) e)
  -- The residual at z, truncated to the mask, still satisfies the bound.
  let r : ℋ (I → A) := fun i => if P i then z i - R z i else 0
  have hrz : D.Bd a r := by
    refine (hD _ _).mpr fun i => ?_
    by_cases hi : Ev (P i)
    · have hn := hR x z (h.near_bd hx) (h.near_bd hz) hxz i hi
      refine ((hr i hi).sub_trans (hn a)).congr ?_
      evt [hi, hxz i hi] with hi e
      rw [e]
      exact (ite_eq_left hi).symm
    · exact Bd.zero.congr ((Ev.not_iff.mpr hi).mono fun hi => (ite_eq_right hi).symm)
  -- Passing through N does not spoil it.
  have hnz (i : ℋ I) (hi : Ev (P i)) : (B i).Bd a (z i - henselStep R N z i) := by
    refine ((hD _ _).mp (h.noLoss _ _ hrz) i).congr ?_
    evt [hi, hN]
    rw [henselStep, Pi.sub_apply, sub_sub_cancel]
    exact hN _ _ (fun _ hj => ite_eq_left hj) i hi
  -- Bootstrap the global bound by contraction.
  have hd : D.Bd a (z - y) := by
    refine (hz.bd.sub_trans hy.near.bd.sub_symm).modt.improve h.pos fun b hb hab => ?_
    have hu := (h.step_contracts hz hy.near hb).sub_trans (h.step_negl hy _).sub_symm
    rw [add_sub_cancel_right] at hu
    refine (hD _ _).mpr fun i => ?_
    by_cases hi : Ev (P i)
    · exact ((hnz i hi).mono hab).sub_trans ((hD _ _).mp hu i)
    · exact Bd.zero.congr ((hyz i hi).mono fun e => (sub_eq_zero.mpr e.symm).symm)
  exact fun i hi => ((hD _ _).mp hd i).congr ((hxz i hi).mono fun e => congrArg (· - _) e.symm)

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PowerBall

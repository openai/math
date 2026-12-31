module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.WaveDef
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Accelerate
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.ShellWave -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Shell.ShellAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.CoordsBounds -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymFamily -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstSym -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPDiff -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance

-- internal

/-!
# The leading wave approximation

A consequence of `WaveInput.approx` (`ShellWave`), the
coefficient approximation on a comoving shell.

The normalized wave operator applied to a field agrees to leading
order with

```
∂z (∂t − R(t))
```

in comoving coordinates (`R` the indicial matrix). Charge the
coefficient error, and absorb even the model angular term as
error — useful when angular derivatives aren't very expensive.

This is a symbol estimate with parameters, charging two derivatives
against the given cap, and gaining `d ^ shellGain`.

See `WaveInput.leading`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Shell

set_option autoImplicit false

noncomputable section
open scoped Accelerate

open scoped PD
open Cyl Source Function
open Gauge Filter Topology -- internal

variable {ι : Type} [Fintype ι]

/-- Longitudinal derivative of transport. -/
@[expose] public def leadingOp (R : ℝ → ι → ι → ℝ) (u : X 4 → ι → ℝ) :=
  pd 1 fun y i => pd 0 u y i - ∑ j, R (y 0) i j * u y j

public theorem leadingOp_eq {x : X 4} {u : X 4 → ι → ℝ} {R : ℝ → ι → ι → ℝ}
    (hu : CAt 2 u x) (hr : CAt 1 R (x 0)) :
    leadingOp R u x = pd 0 (pd 1 u) x - fun i => ∑ j, R (x 0) i j * pd 1 u x j := /-impl-/ by
  rw [pd_comm 0 1 hu]
  unfold leadingOp
  pdiff
  simp

-- begin internal

section

variable {u : X 4 → ι → ℝ} {x : X 4}

theorem op_sub (a b : ShellOp ι) (s : X 4) :
    (a - b).apply s u x = a.apply s u x - b.apply s u x := by
  ext i
  simp only [ShellOp.apply, ShellOp.principal, Prod.fst_sub, Prod.snd_sub,
    Pi.sub_apply, mul_sub, sub_mul, sub_smul, Finset.sum_sub_distrib, Pi.add_apply,
    ← add_sub_add_comm]

def angular (s : X 4) (A : Mat 2) (v : X 4 → ι → ℝ) (x : X 4) :=
  ∑ i : Fin 2, ∑ j : Fin 2,
    (s i.succ.succ * s j.succ.succ * -A i j) • pds [i.succ.succ, j.succ.succ] v x

theorem model_apply {b : Rates} {d : ℝ} {A : Mat 2} {R : ℝ → ι → ι → ℝ}
    (hu : CAt 2 u x) (hr : CAt 1 R (x 0)) :
    (ShellOp.model A (R (x 0))).apply (sVec b d) u x =
      leadingOp R u x + angular (sVec b d) A u x := by
  rw [leadingOp_eq hu hr]
  simp only [ShellOp.apply, ShellOp.principal, ShellOp.model, angular]
  -- Split Fin 4 sums, preserving Fin 2 sums.
  simp only [Fin.sum_univ_succ (n := 3), Fin.sum_univ_succ (n := 2), sVec,
    X.cons_succ, X.cons_zero, Fin.cons_succ, Fin.cons_zero]
  have skip : ∀ i : Fin 2, i.succ.succ ≠ 1 := by decide
  simp only [Fin.succ_zero_eq_one, Option.some.injEq, reduceCtorEq, zero_ne_one, skip,
    ↓reduceIte, Pi.zero_apply, mul_zero, zero_mul, mul_one, one_mul, zero_smul,
    Finset.sum_const_zero, add_zero, zero_add, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]
  have mix : pds [1, 0] u x = pds [0, 1] u x := pd_comm _ _ hu
  rw [mix, ← add_assoc, ← add_smul, add_halves, one_smul, add_right_comm]
  rfl

end

-- end internal

variable {n : ℕ} {T : Shell n}
variable {M : Mask (Fin n)} {pc : ℋ (X n)} {cap : ℋ (X 4)} {speed s : ℋ ℝ}

-- begin internal

section
open scoped Est
local notation "S " f:arg t:arg => T.G.Sym ⊤ f (T.p, T.x) (Sum.elim pc cap) t M.left

open scoped EstAuto in
/-- Propagate an operator error `b`; allow the model angular term as well. -/
theorem error_est {v : ℋ (X n → X 4 → ι → ℝ)}
    {h : ℋ (X n × X 4 → X 4)} {a : ℋ (X n × X 4 → Mat 2)} {b : ℋ (X n × X 4 → ShellOp ι)}
    (hv : S (uncurry v) s) (hh : S h 1)
    (hg : ∀ i : Fin 2, S (fun z => h z i.succ.succ) T.gain)
    (ha : S a 1) (hb : S b T.gain)
    (gain : T.G.Dom T.gain 1) (fast : ∀ i, T.G.Dom (cap i) speed)
    (low : T.G.Dom (1 : ℋ ℝ) speed) :
    S (fun z => (b z).apply (h z) (v z.1) z.2 + angular (h z) (a z) (v z.1) z.2)
      (s * speed ^ 2 * T.gain) := by
  have hp (i) : S (fun z => pd i (v z.1) z.2) (s * speed) :=
    (hv.pd_fiber i le_top).mono (.mul .refl (fast i))
  have hp' (i j) : S (fun z => pds [i, j] (v z.1) z.2) (s * speed * speed) :=
    ((hp j).pd_fiber i le_top).mono (.mul .refl (fast i))
  unfold uncurry at hv
  unfold angular ShellOp.apply ShellOp.principal
  est

end

section
open scoped Dominance
variable (hT : T.Ok)
include hT

def stretch (T : Shell n) : ℋ (X n × X 4 → X 4) :=
  fun z => sVec T.b (depth T.b T.τc (z.2 0))

theorem gain_small : T.G.Dom T.gain 1 := by
  have hp : 0 ≤ shellGain T.b := mul_nonneg (by norm_num) hT.base_pos.le
  unfold gain
  dominance only [T.d_pos, hT.depth, hp]

theorem wing (i : Fin 2) :
    T.G.Sym T.k (fun z => stretch T z i.succ.succ) (T.p, T.x) T.costs T.gain T.M.left := by
  refine (hT.sym_depth (1 / 2 - αs T.b i)).mono ?_
  have : shellGain T.b ≤ 1 / 2 - αs T.b i := by
    unfold shellGain
    linarith only [(hT.rates.weights 0).2, (hT.rates.weights i).2]
  unfold gain
  dominance only [T.d_pos, hT.depth, this]

theorem frame :
    T.G.Sym T.k (stretch T) (T.p, T.x) T.costs 1 T.M.left := by
  apply Sym.pi
  intro i
  induction i using Fin.cases with
  | zero => exact .const Dom.refl
  | succ i =>
    induction i using Fin.cases with
    | zero => exact .const Dom.refl
    | succ i => exact (wing hT i).mono (gain_small hT)

end

-- end internal

public theorem aligned_reg {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {b : Rates} {c : ℝ} {x : X 4} {u : X 4 → E} {k}
    (h : CAt k (u ∘ com focus b c) x) : CAt k u (com focus b c x) := /-impl-/ by
  rw [← uncom_com focus b c x] at h
  have H := h.comp _ ((uncom_reg _ _ _ _).lower le_top)
  simpa only [Function.comp_def, com_uncom] using H

variable [DecidableEq ι]

/-- Indicial approximation (with comoving derivatives).

`u` is in aligned coordinates with parameters. Use comoving coordinates
to charge its cost and measure the result. We allow relaxing the mask
(e.g., to estimate just mixed first derivatives in parameters) and the
derivative caps. Charge a uniform cost `speed` for each of two
derivatives, covering the comoving spacetime cap.
-/
public theorem WaveInput.leading {g g₀ L} {a : ℋ (X n → ℝ → Wave.Coeff ι)}
    (hw : T.WaveInput g g₀ L a) (hT : T.Ok) (hk : T.k = ⊤)
    (hm : (M.left : Mask (Fin n ⊕ Fin 4)) ≤ T.M.left)
    (hc : ∀ i, T.G.Dom (T.costs i) (Sum.elim pc cap i))
    (fast : ∀ i, T.G.Dom (cap i) speed)
    {u : ℋ (X n → X 4 → ι → ℝ)}
    (hu : T.G.Sym ⊤ (uncurry fun p => u p ∘ T.map)
      (T.p, T.x) (Sum.elim pc cap) s M.left) :
    T.G.Sym ⊤ (uncurry fun p x =>
      (depth T.b T.τc (x 0) / crossCoeff (a p (x 0))) •
        (pds [0, 0] (u p) (T.map x) - (L p (T.map x)).acc (u p) (T.map x)) -
      leadingOp (fun t => Source.indicial T.b (a p t)) (u p ∘ T.map) x)
      (T.p, T.x) (Sum.elim pc cap) (s * speed ^ 2 * T.gain) M.left := /-impl-/ by
  have low := (hT.unit_cap 0).trans ((hc (.inr 0)).trans (fast 0))
  have relax {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      {f : ℋ (X n × X 4 → E)} {t : ℋ ℝ}
      (h : T.G.Sym T.k f (T.p, T.x) T.costs t T.M.left) :
      T.G.Sym ⊤ f (T.p, T.x) (Sum.elim pc cap) t M.left :=
    ((h.lower hk.ge).cost hc).mask hm
  -- Coefficient and angular errors ...
  refine (error_est hu (relax (frame hT)) (fun i => relax (wing hT i))
    (relax ((hw.modelA hT).field hT)) (relax (hw.approx hT))
    (gain_small hT) fast low).congr ?_
  -- ... are exactly the errors we want, by change of coordinates.
  evt [ev_slice hu.uc 2 le_top, (hw.indicial hT).uc 1 (by rw [hk]; exact le_top)] with hu hb
  filter_upwards [hu, (continuousAt_fst.prodMk
    ((continuous_apply 0).continuousAt.comp continuousAt_snd)).eventually hb.ev_nat] with z hu hb
  have hr : CAt 1 (fun t => Source.indicial T.b (a z.1 t)) (z.2 0) :=
    hb.chain (f := fun t => (z.1, t)) (contDiffAt_const.prodMk contDiffAt_id)
  dsimp only [uncurry, stretch]
  rw [op_sub, model_apply hu hr, map, shellOp_apply _ _ _ _ (aligned_reg hu),
    ← sub_sub, sub_add_cancel]

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Shell

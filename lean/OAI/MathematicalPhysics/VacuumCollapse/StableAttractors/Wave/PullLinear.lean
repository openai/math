module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.PullFacts
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.QAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseCalc -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections

-- internal

/-!
# Linearization commutes with alignment

`QSym.linear_align`: given a change of variables `φ` as in `Wave.Pull`, the
linearization of the pulled-back quasilinear equation is exactly the
pulled-back linearized equation. Here we hold `φ` fixed in the variation;
no background solution assumption.

First we trace the regularity of the pulled-back coefficients. For commutation,
rather than a long calculation on coefficients we can just differentiate the
residual identity (`QSym.acc_align`) and test against fields prescribing
arbitrary 1-jets.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave

set_option autoImplicit false
noncomputable section

open scoped Accelerate FastAdditive

variable {ι P : Type} [Fintype ι]
variable {φ : X 4 → X 4} {x : X 4} {k : ℕ∞}

public theorem cAt_change_invert {c : Change} (hd : c.1.det ≠ 0) :
    CAt ⊤ Change.invert c := /-impl-/ by
  have hi : CAt ⊤ (fun c => c.1.inv) c := CAt.matInv contDiffAt_id.fst hd
  unfold Change.invert Change.hess Mat.pull Mat.mm Mat.tp CAt
  fun_prop

public theorem cAt_invChange (hφ : CAt (k + 2) φ x) (hd : (jac φ x).det ≠ 0) :
    CAt k (invChange φ) x :=
  ((cAt_change_invert (c := changeJet φ x) hd).lower le_top).comp x (cAt_changeJet hφ)

public theorem QSym.Reg.pull [NormedAddCommGroup P] [NormedSpace ℝ P]
    {Q : QSym ι P} {p : P} {y : ι → ℝ} (h : Q.Reg k p y) (c : Change) :
    Q.pull.Reg k (p, c) y := by
  constructor
  · have z : CAt k id ((p, c), y) := contDiffAt_id
    exact cAt_pull_wp z.fst.snd (flip CAt.chain (z.fst.fst.prodMk z.snd) h.wp)
  · rintro j rfl
    have z : CAt k id ((p, c), j) := contDiffAt_id
    exact cAt_pull_low z.fst.snd z.snd
      (flip CAt.chain (z.fst.fst.prodMk (contDiffAt_pi.mp z.snd none)) h.wp)
      (flip CAt.chain (z.fst.fst.prodMk (Change.cAt_grad z.fst.snd z.snd)) (h.low _ rfl))

/-- Ambient regularity retained at cost of two derivatives on the chart. -/
public theorem QSym.Reg.align {Q : QEq ι} {y : ι → ℝ} (h : Q.Reg k (φ x) y)
    (hφ : CAt (k + 2) φ x) (hd : (jac φ x).det ≠ 0) :
    (Q.align φ).Reg k x y :=
  (h.pull _).rebase (f := fun x => (φ x, invChange φ x))
    ((hφ.lower le_self_add).prodMk (cAt_invChange hφ hd))

variable {u v : X 4 → ι → ℝ} {Q : QEq ι}

section
open Extensions
variable (hu : CAt 2 u x) (hv : CAt 2 v x)
include hu hv

private theorem linear_pds (t : ℝ) (w : List (Fin 4)) (hw : w.length ≤ (2 : ℕ∞)) :
    pds w (u + t • v) x = pds w u x + t • pds w v x := by
  let L := t • (ContinuousLinearMap.id ℝ (ι → ℝ))
  change pds w (fun y => u y + L (v y)) x = _
  rw [pds_add w (hu.lower hw) ((hv.lower hw).clm L), pds_clm L w (hv.lower hw)]
  rfl

public theorem linear_slots (t : ℝ) :
    slots (u + t • v) (pd 0 (u + t • v)) x =
    slots u (pd 0 u) x + t • slots v (pd 0 v) x := by
  ext ⟨k | ⟨i, j⟩, a⟩
  · cases k with
    | none => rfl
    | some k =>
      have e := congrFun (linear_pds hu hv t [k] (by norm_num)) a
      cases k using Fin.cases <;> exact e
  · have e := congrFun (linear_pds hu hv t [i.succ, j] (by norm_num)) a
    cases j using Fin.cases <;> exact e

/-- Linearized residual as actual directional derivative. -/
public theorem QSym.deriv_residual (hq : Q.Reg 1 x (u x)) :
    HasDerivAt (fun t : ℝ => pd 0 (pd 0 (u + t • v)) x - Q.acc (u + t • v) x)
      (pd 0 (pd 0 v) x - (Q.linear u x).acc v x) 0 := /-impl-/ by
  have e (t : ℝ) : pd 0 (pd 0 (u + t • v)) x = _ :=
    linear_pds hu hv t [0, 0] (by norm_num)
  simp_rw [e, QSym.acc, ← QSym.rhs_slots, linear_slots hu hv]
  change Q.Reg 1 x (Slot.lower (slots u (pd 0 u) x) none) at hq
  rw [Coeff.acc, ← Coeff.rhs_slots, QSym.linear, ← hq.fderiv_rhs]
  exact (hasDerivAt_affine ..).sub (hq.rhs_right.diff1.along_line _)

end

private theorem exists_jet (x : X 4) (p : Option (Fin 4) → ι → ℝ) :
    ∃ v : X 4 → ι → ℝ, CAt 2 v x ∧ jet v (pd 0 v) x = p := by
  let L := ∑ i : Fin 4, (ContinuousLinearMap.proj i : X 4 →L[ℝ] ℝ).smulRight (p (some i))
  let v := fun y => L y + (p none - L x)
  refine ⟨v, (L.contDiff.add contDiff_const).contDiffAt, ?_⟩
  apply funext
  rintro (_ | i)
  · change _ + (_ - _) = _
    abel
  · have e : pd i v x = p (some i) := by
      rw [pd, ((L.hasFDerivAt (x := x)).add_const _).fderiv]
      simp [L, ite_smul]
    cases i using Fin.cases <;> exact e

variable [DecidableEq ι]

/-- Exact aligned coefficients on linearization. -/
public theorem QSym.linear_align (hu : CAt 2 u (φ x)) (hq : Q.Reg 1 (φ x) (u (φ x)))
    (hφ : CAt 3 φ x) (hd : (jac φ x).det ≠ 0) (ht : (changeJet φ x).time) :
    (Q.align φ).linear (u ∘ φ) x = (Q.linear u).align φ x := by
  have hφ' : CAt 2 φ x := hφ.lower (by decide)
  let A := (Q.align φ).linear (u ∘ φ) x
  let B := (Q.linear u).align φ x
  have prin : A.p = B.p := rfl
  -- Same residual on all fields v ∘ φ: differentiate the quasilinear
  -- residual identity on the path u + t • v.
  have acc (v : X 4 → ι → ℝ) (hv : CAt 2 v (φ x)) : A.acc (v ∘ φ) x = B.acc (v ∘ φ) x := by
    apply sub_right_inj.mp
    rw [LinearEq.acc_align (Q.linear u) hv hφ' hd ht]
    refine HasDerivAt.unique ?_ (deriv_residual hu hv hq)
    have d := deriv_residual (hu.comp x hφ') (hv.comp x hφ') (hq.align hφ hd)
    exact d.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t =>
      (Q.acc_align (hu.add (contDiffAt_const.smul hv)) hφ' hd ht).symm)
  -- Same lower-order action: v ∘ φ realizes every 1-jet.
  have lower (p : Option (Fin 4) → ι → ℝ) : A.lower p = B.lower p := by
    obtain ⟨v, hv, hj⟩ := exists_jet (φ x) ((invChange φ x).grad p)
    have j : jet (v ∘ φ) (pd 0 (v ∘ φ)) x = p := by
      rw [jet_comp (hv.diff (by decide)) (hφ'.diff (by decide)), hj]
      apply Change.grad_cancel
      simpa only [invChange, Change.invert, changeJet] using Mat.inv_mm_self hd
    have e := acc v hv
    rw [Coeff.acc, Coeff.acc, Coeff.vel, Coeff.vel, prin, j] at e
    exact add_left_cancel e
  -- Read off coefficients on basis vectors.
  refine Prod.ext prin ?_
  funext k i j
  change A.low k i j = B.low k i j
  simpa [Coeff.lower, -Fintype.sum_option] using congrFun (lower
    (fun z a => if z = k then if a = j then 1 else 0 else 0)) i

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave

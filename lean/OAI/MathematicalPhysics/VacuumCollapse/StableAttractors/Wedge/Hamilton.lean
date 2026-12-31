module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Accelerate
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Heart
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.CoordsCot

import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Algebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPDiff
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Entries
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstSym
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance

/-!
# Switching between contact and homogeneous phase coordinates (implementation)

Exact formulas then their estimates. The final statements are
`Shell.Check.ham` and `rhs`: respectively the comoving Hamiltonian
and Hamilton field (Duo estimates, so including difference bounds).
Apply the profile in Heart using a phase-space view; the gains
come directly from value and stage derivatives of the residual.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge

set_option autoImplicit false

public section

open scoped Accelerate

noncomputable section

open scoped Est

open Source Cyl Chord Gauge Meter Ray Filter Topology

/-! ## Change of coordinates -/
section
variable {b : Rates} (c : ℝ)

theorem pd_com (hb : b.κ ≠ 0) (x : X 4) :
    pd 0 (com focus b c) x =
      X.cons 1 (dilator b (X.tail (com focus b c x))) := by
  rw [pd_com_time, dilator_eq hb]
end

namespace Chord

/-- At depth d, the comoving phase z corresponds to this stage. -/
@[expose] def stage (b : Rates) (d : ℝ) (z : Phase 3) : Stage :=
  (focus + dil b d z.1, fun i => d ^ (1 - αs b i) * (z.2 0)⁻¹ * z.2 i.succ)

variable {b : Rates} {d : ℝ} {z : Phase 3}

theorem dil_neg_stage (hd : 0 < d) (hz : z.2 0 ≠ 0) :
    dil b d⁻¹ z.2 =
      (-(d⁻¹ * z.2 0)) • (-X.cons 1 (stage b d z).2) := by
  funext i
  induction i using Fin.cases with
  | zero => simp
  | succ i =>
    simp only [dil, wt_succ, Real.inv_rpow hd.le, stage, Real.rpow_sub hd,
      Real.rpow_one, Pi.smul_apply, Pi.neg_apply, X.cons_succ, smul_eq_mul]
    field_simp

/-- Hamiltonian in comoving coordinates = residual times scalar. -/
theorem ham_res (hb : b.κ ≠ 0) (c t : ℝ) (g : GField) (hz : z.2 0 < 0)
    (hg : Temporal (g (com focus b c (event t z)))) :
    Ray.H (pullMetric (com focus b c) g) 0 t z =
      let d := depth b c t
      d⁻¹ * z.2 0 * res b (g ∘ X.cons t) (stage b d z) := by
  have hc := chart_com (k := ⊤) focus b c (event t z)
  refine (hc.H_pull hg 0).trans ?_
  rw [pd_com c hb, Ray.H, cot_com_at, tail_com]
  simp only [event, X.tail_cons, X.cons_zero, Pi.zero_apply]
  let d := depth b c t
  let u := stage b d z
  let a := d⁻¹ * z.2 0
  let m := g (X.cons t u.1)
  have hd : 0 < d := depth_pos ..
  have ha : 0 < -a := neg_pos.mpr (mul_neg_of_pos_of_neg (inv_pos.mpr hd) hz)
  change ham m 0 (dil b d⁻¹ z.2) - dil b d⁻¹ z.2 ⬝ᵥ dilator b u.1 =
    a * (-ham m 0 (-X.cons 1 u.2) - X.cons 1 u.2 ⬝ᵥ dilator b u.1)
  have e : dil b d⁻¹ z.2 = (-a) • (-X.cons 1 u.2) := dil_neg_stage hd hz.ne
  have ham := ham_dil m 0 ha.le (-X.cons 1 u.2)
  rw [mul_zero] at ham
  rw [e, ham, smul_dotProduct, neg_dotProduct, smul_eq_mul]
  ring

section Phase
open scoped Entries PD
variable (b d) (hz : z.2 0 ≠ 0)
include hz

theorem stage_reg : CAt ⊤ (stage b d) z := by
  unfold stage dil
  est

private theorem pd_stage (i : Fin 3 ⊕ Fin 3) :
    pd i (stage b d) z = Sum.elim
      (fun j => d ^ wt b j • axis Stage (.inl j))
      (Fin.cons
        (∑ j, (-(z.2 0)⁻¹ * (stage b d z).2 j) • axis Stage (P j))
        (fun j => (d ^ (1 - αs b j) * (z.2 0)⁻¹) • axis Stage (P j))) i := by
  unfold stage dil
  pdiff
  cases i with
  | inl j =>
    simp only [Sum.elim_inl, axis_inl, axis_pi, Prod.smul_mk, Prod.mk.injEq]
    revert j; entries
  | inr j =>
    simp only [Sum.elim_inr, P, axis_inr, axis_pi]
    induction j using Fin.cases with
    | zero =>
      simp only [Fin.cons_zero, Fin.sum_univ_two, Prod.smul_mk, Prod.mk_add_mk, Prod.mk.injEq]
      entries
    | succ j =>
      simp only [Fin.cons_succ, Prod.smul_mk, Prod.mk.injEq]
      revert j; entries

/-- First derivative expression for the comoving vector field. -/
@[expose] def resField (b : Rates) (d : ℝ) (f : Stage → ℝ) (z : Phase 3) : Phase 3 :=
  let u := stage b d z
  (X.cons
    (d⁻¹ * (f u - ∑ i, u.2 i * pd (P i) f u))
    (fun i => d⁻¹ * d ^ (1 - αs b i) * pd (P i) f u),
   fun j => -(d⁻¹ * d ^ wt b j * z.2 0 * pd (.inl j) f u))

variable {b d}

private theorem field_eq {H : Phase 3 → ℝ} {f : Stage → ℝ}
    (hf : CAt 1 f (stage b d z))
    (e : H =ᶠ[𝓝 z] fun y => d⁻¹ * y.2 0 * f (stage b d y)) :
    hamil H z = resField b d f z := by
  have reg := ((stage_reg b d hz).lower le_top).diff1
  have pdH (i : Fin 3 ⊕ Fin 3) :
      pd i H z =
        d⁻¹ * (axis (Phase 3) i).2 0 * f (stage b d z) +
        d⁻¹ * z.2 0 * fderiv ℝ f (stage b d z) (pd i (stage b d) z) := by
    have hf' : DifferentiableAt ℝ (fun y => f (stage b d y)) z := hf.diff1.comp _ reg
    rw [pd_congr i e, pd_mul _ (by fun_prop) hf', pd_chain _ hf.diff1 reg]
    congr 2
    pdiff
    rfl
  dsimp only [hamil, resField]
  apply Prod.ext
  · funext j
    dsimp only
    rw [pdH, pd_stage b d hz, Sum.elim_inr, axis_inr, axis_pi]
    induction j using Fin.cases with
    | zero =>
      rw [Fin.cons_zero, map_sum]
      simp only [map_smul, pd, X.cons_zero]
      entries [hz]
    | succ i =>
      rw [Fin.cons_succ, map_smul, X.cons_succ, pd]
      entries [hz]
  · funext j
    dsimp only
    rw [pdH, pd_stage b d hz, Sum.elim_inl, map_smul, pd, axis_inl]
    entries

end Phase

theorem rhs_res (hb : b.κ ≠ 0) (c t : ℝ) (g : GField) (hz : z.2 0 < 0)
    (hg : ∀ᶠ y in 𝓝 z, Temporal (g (com focus b c (event t y))))
    (hf : CAt 1 (res b (g ∘ X.cons t)) (stage b (depth b c t) z)) :
    Ray.rhs (pullMetric (com focus b c) g) 0 t z =
      resField b (depth b c t) (res b (g ∘ X.cons t)) z := by
  refine field_eq hz.ne hf ?_
  have neg := (show ContinuousAt (fun y => y.2 0) z by fun_prop).eventually (gt_mem_nhds hz)
  filter_upwards [hg, neg] with y hy h
  exact ham_res hb c t g h hy

end Chord

/-! ## Shell estimates -/

namespace Shell
open scoped Dominance

abbrev Args (n : ℕ) := X n × X 4 × X 3

variable {n : ℕ} (T : Shell n)

abbrev time (z : Args n) := z.2.1 0
abbrev data (z : Args n) : Phase 3 := (X.tail z.2.1, z.2.2)

@[expose] def D : ℋ (Args n → ℝ) := fun z => depth T.b T.τc (time z)

@[expose] def stage : ℋ (Args n → Stage) :=
  fun z => Chord.stage T.b (T.D z) (data z)

variable {T} {ξ : ℋ (X 3)}

local notation "L" => (T.phase ξ)
local notation "Mtr" => (View.meter L)

namespace Momentum
variable (hξ : T.Momentum ξ)
include hξ

theorem neg_ev : Ev (∀ᶠ z in 𝓝 (Mtr).x, z.2.2 0 < 0) := by
  evt [hξ.neg] with h
  exact (show ContinuousAt (fun z => z.2.2 0) (Mtr).x by fun_prop).eventually (gt_mem_nhds h)

theorem opens : (L).Opens T.map T.stage := by
  constructor
  · apply UCAt.of_ev
    evt [hξ.neg] with h
    have ne : (Mtr).x.2.2 0 ≠ 0 := h.ne
    unfold stage Chord.stage D Wedge.dil
    dsimp only [data, time]
    simp only [depth_rpow]
    est
  · intro _ z
    rfl

open scoped EstAuto in
theorem coord : (Mtr).S (fun z => z.2.2) 1 := by
  have id : T.G.Sym T.k (fun p => p) ξ (fun _ => 1) 1 := by est [hξ.upper]
  exact sym_lift (id.comp (f := Prod.snd) (x := (T.x, ξ)) fits_snd)

omit hξ in
theorem power (hT : T.Ok) (a : ℝ) :
    (Mtr).S (fun z => T.D z ^ a) (T.d ^ a) :=
  (L).lift (hT.sym_depth a)

theorem range (hT : T.Ok) : phaseRange Mtr T.c T.b T.d T.stage := by
  refine Band.phase hT.band (hξ.opens.spatial hT) (fun i => ?_)
  have inv := (hξ.coord.apply 0).inv (by
    change T.G.Dom _ ‖ξ 0‖; dominance only [hξ.lower]) (by
    change Ev (ξ 0 ≠ 0); evt [hξ.neg] with h; exact h.ne)
  simpa using! ((power (ξ := ξ) hT (1 - αs T.b i)).mul inv).mul (hξ.coord.apply i.succ)

end Momentum

namespace Check

variable {g : ℋ (Two n)} {s : ℋ ℝ}

private theorem Dinv (hT : T.Ok) :
    (Mtr).Duo s (fun _ z => (T.D z)⁻¹) T.d⁻¹ := by
  apply Duo.refl
  simpa [D, d, Real.rpow_neg (depth_pos _ _ _).le] using Momentum.power (ξ := ξ) hT (-1)

private theorem sliceTemporal {l : ℕ} (hg : T.Check l g s) (i : Bool) :
    Ev (∀ᶠ z in 𝓝 (Mtr).x, ∀ᶠ y in 𝓝 (data z),
      Temporal (g i z.1 (T.map (event (time z) y)))) := by
  evt [(hg.pass i).tame.temporal, T.map_lim] with h lim
  have near := (lim.eventually h).eventually_nhds
  have fst : Tendsto (fun z => (z.1, z.2.1)) (𝓝 (Mtr).x) (𝓝 (T.p, T.x)) :=
    continuousAt_fst.prodMk (continuousAt_fst.comp continuousAt_snd)
  filter_upwards [fst.eventually near] with z hz
  have map : Tendsto (fun y => (z.1, event (time z) y)) (𝓝 (data z)) (𝓝 (z.1, z.2.1)) := by
    have : ContinuousAt (fun y => (z.1, event (time z) y)) (data z) := by unfold event; fun_prop
    simpa [ContinuousAt, event, time, data] using this
  exact map.eventually hz

variable (hT : T.Ok) (hξ : T.Momentum ξ)
include hT hξ

theorem ham (hg : T.Check 0 g s) :
    (Mtr).Duo s (fun i => Function.uncurry (T.ham (g i))) T.gain := by
  have hp := hξ.opens.profile hT (hξ.range hT) hg
  refine ((((Dinv hT).mul (Duo.refl (hξ.coord.apply 0))).mul hp.val).mono ?_).congr ?_
  · change T.G.Dom _ _
    dominance! only [T.d_pos]
  intro i
  evt [hξ.neg_ev, sliceTemporal (ξ := ξ) hg i] with n t
  filter_upwards [n, t] with z hz ht
  have e := ham_res hT.rates.pos.ne' T.τc (time z) (g i z.1) (z := data z)
    hz ht.self_of_nhds
  simpa only [Ray.H, event, data, time, X.cons_tail] using! e

variable (hg : T.Check 1 g s)
include hg

/-- Full gain and the larger gain on angular velocity. -/
theorem rhs :
    (Mtr).Duo s (fun i => Function.uncurry (T.rhs (g i))) T.gain ∧
      (Mtr).Duo s (fun i z => X.tail (T.rhs (g i) z.1 z.2).1) (T.d ^ (0.9 : ℝ)) := by
  have hw := hξ.range hT
  have hp := hξ.opens.profile hT hw hg
  have hr := hξ.opens.ready hw.bounded hg
  -- Represent the rhs in terms of the residual f by the explicit formula.
  let f : ℋ (Bool → Args n → Stage → ℝ) :=
    fun i z => res T.b ((L).slices g i z)
  let F : ℋ (Bool → Args n → Phase 3) :=
    fun i z => resField T.b (T.D z) (f i z) (data z)
  have eq (i : Bool) : Ev (Function.uncurry (T.rhs (g i)) =ᶠ[𝓝 (Mtr).x] F i) := by
    evt [hξ.neg_ev, sliceTemporal (ξ := ξ) hg i, hr.slices T.b 1 le_rfl i] with n t c
    filter_upwards [n, t, c] with z hz ht hc
    exact rhs_res hT.rates.pos.ne' T.τc (time z) (g i z.1) (z := data z) hz ht hc
  -- Now estimate the terms of F directly.
  have dp (a : ℝ) := Duo.refl (s := s) (M := Mtr) (Momentum.power hT a)
  have di := Dinv (s := s) (ξ := ξ) hT
  have pCost (j) : (Mtr).Duo s (fun i z => pd (P j) (f i z) (T.stage z))
      (T.d ^ (1 - 1.01 * αs T.b 0)) :=
    hp.deriv le_rfl _
  have p2 (j) : (Mtr).Duo s (fun i z => (T.stage z).2 j * pd (P j) (f i z) (T.stage z))
      (T.d*T.gain) :=
    ((Duo.refl (hw.mom.apply j)).mul (pCost j)).mono hw.bb
  -- Angular velocity (large gain).
  have tail : (Mtr).Duo s (fun i z => X.tail (F i z).1) (T.d ^ (0.9 : ℝ)) := by
    apply Duo.pi
    intro j
    simp only [F, resField, X.tail_cons]
    refine ((di.mul (dp _)).mul (pCost j)).mono ?_
    change T.G.Dom _ _
    dominance! only [hT.band.more j, hT.sizes]
  constructor
  · apply Duo.congr _ eq
    apply Duo.pair
    · simp only [F, resField, X.tail_cons] at tail
      refine ((di.mul (hp.val.sub (Duo.sum _ (fun j _ => p2 j)))).cons tail).mono ?_
      change T.G.Dom _ _
      dominance! only [hT.sizes]
    · apply Duo.pi
      intro j
      refine (((di.mul (dp (wt T.b j))).mul (Duo.refl (hξ.coord.apply 0))).mul
        (hp.deriv le_rfl (.inl j))).neg.mono ?_
      change T.G.Dom _ _
      induction j using Fin.cases with
      | zero =>
        simp only [wt_zero, cost, Chord.size, Sum.elim_inl, Fin.cons_zero]
        dominance! only [hT.sizes]
      | succ j =>
        simp only [wt_succ, cost, Chord.size, Sum.elim_inl, Fin.cons_succ]
        dominance! only [hT.sizes, hT.band.more j]
  · apply tail.congr
    intro i; evt [eq i] with e
    filter_upwards [e] with z hz
    exact congrArg (fun x => X.tail x.1) hz

end Check
end Shell

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge

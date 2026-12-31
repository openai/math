module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Bracket
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcParts -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Rows -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Angular -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcTapeFacts -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPDiff -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.JEq

-- internal

/-!
# Action closure and triangularity for [V] F1

`hamil_lift`: relation with full phase space.

`ad_apply`: really the bracket action on polynomial representatives.
Route: factor through tapes, where it's smooth and additive.

`Aligned.ad_extract`: at alignment, works for arbitrary generators.
`Aligned.matrix`: precise triangular structure. Both consequences
of calculations in Orders.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source

set_option autoImplicit false
open scoped Accelerate FastAdditive

public section
noncomputable section

open scoped EO Est

open Cyl

/-! ### Full phase-space relations -/

section
open Extensions
variable {H : Ray.Phase 3 → ℝ} {u : Stage}

theorem lift_reg (u : Stage) : CAt ⊤ lift u := /-impl-/ by
  unfold lift; est

theorem lift_fderiv (u y : Stage) :
    fderiv ℝ lift u y = (y.1, -X.cons 0 y.2) := /-impl-/ by
  apply (((lift_reg u).diff (by simp)).along_line y).unique
  exact (hasDerivAt_affine u.1 y.1 0).prodMk
    (((hasDerivAt_const 0 (1 : ℝ)).xcons (hasDerivAt_affine u.2 y.2 0)).neg)

/-- Hamiltonian vector field formula at the ratio section.
It suffices that H satisfy Euler homogeneity at this point. -/
theorem hamil_lift (hH : DifferentiableAt ℝ H (lift u))
    (he : fderiv ℝ H (lift u) (0, (lift u).2) = H (lift u)) :
    let h v := -H (lift v)
    Ray.hamil H (lift u) =
      fderiv ℝ lift u (drift h u) - (0, pd (.inl 0) h u • (lift u).2) := /-impl-/ by
  intro h
  have hd := (lift_reg u).diff (by simp)
  have hf : ∀ i, pd (.inl i) h u = -pd (.inl i) H (lift u) := by
    intro i
    unfold h pd
    rw [fderiv_fun_neg, fderiv_fun_comp u hH hd]
    simp [lift_fderiv]
  have hg : ∀ i, pd (.inr i) h u = pd (.inr i.succ) H (lift u) := by
    intro i
    have hz : X.cons 0 (axis (X 2) i) = axis (X 3) i.succ := by
      funext j; cases j using Fin.cases <;> simp [Ne.symm (Fin.succ_ne_zero i)]
    unfold h pd
    rw [fderiv_fun_neg, fderiv_fun_comp u hH hd, neg_apply,
      ContinuousLinearMap.comp_apply, lift_fderiv, axis_inr, ← map_neg]
    simp [hz]
  rw [lift_fderiv]
  unfold drift Ray.hamil
  simp only [hf, hg]
  apply Prod.ext
  · funext i; cases i using Fin.cases
    · have e : h u = -fderiv ℝ H (lift u) (0, (lift u).2) := congrArg Neg.neg he.symm
      rw [fderiv_eq_sum] at e
      rw [e]
      simp [Fintype.sum_sum_type, lift, Fin.sum_univ_succ]
    · simp
  · funext i; cases i using Fin.cases <;> simp [lift]

-- begin internal

private theorem radial {F : Ray.Phase 3 → ℝ} (hH : DifferentiableAt ℝ H (lift u))
    (he : fderiv ℝ H (lift u) (0, (lift u).2) = H (lift u))
    (hF : DifferentiableAt ℝ F (lift u)) :
    fderiv ℝ F (lift u) (Ray.hamil H (lift u)) =
      fderiv ℝ (F ∘ lift) u (drift (fun v => -H (lift v)) u) -
      pd (.inl 0) (fun v => -H (lift v)) u * fderiv ℝ F (lift u) (0, (lift u).2) := by
  rw [fderiv_comp u hF ((lift_reg u).diff (by simp)), hamil_lift hH he, map_sub,
    ← smul_eq_mul, ← map_smul]
  simp

-- end internal

theorem bracket_lift {F : Ray.Phase 3 → ℝ}
    (hH : DifferentiableAt ℝ H (lift u))
    (he : fderiv ℝ H (lift u) (0, (lift u).2) = H (lift u))
    (hF : DifferentiableAt ℝ F (lift u))
    (hf : fderiv ℝ F (lift u) (0, (lift u).2) = F (lift u)) :
    bracket (fun v => -H (lift v)) (fun v => -F (lift v)) u =
      fderiv ℝ F (lift u) (Ray.hamil H (lift u)) := /-impl-/ by
  unfold bracket
  rw [radial hH he hF, hf, fderiv_fun_neg, neg_apply, mul_neg]
  exact neg_sub_neg _ _

theorem drift_lift {η : Ray.Phase 3 → ℝ}
    (hH : DifferentiableAt ℝ H (lift u))
    (he : fderiv ℝ H (lift u) (0, (lift u).2) = H (lift u))
    (hη : DifferentiableAt ℝ η (lift u))
    (hf : fderiv ℝ η (lift u) (0, (lift u).2) = 0) :
    fderiv ℝ (η ∘ lift) u (drift (fun v => -H (lift v)) u) =
      fderiv ℝ η (lift u) (Ray.hamil H (lift u)) := /-impl-/ by
  rw [radial hH he hη, hf, mul_zero, sub_zero]

end

/-! ### Action -/

variable {c : Config} {v : Rates} {h σ R η : Stage → ℝ}

theorem project_inject (x : Low c) : project (injectLow x) = x := /-impl-/ by
  refine Prod.ext (funext fun i => ?_) rfl
  simp [project, injectLow, i.property]

theorem projectL_apply (x : Frame c) : projectL x = project x := rfl

theorem injectLowL_apply (x : Low c) : injectLowL x = injectLow x := rfl

theorem FrameMatrix.low_factor {P : Mat 2} {A : Frame c →L[ℝ] Frame c}
    (hm : FrameMatrix v P A) (x : Frame c) :
    project (A x) = project (A (injectLow (project x))) := /-impl-/ by
  have e : project (x - injectLow (project x)) = 0 := by
    rw [← projectL_apply, map_sub, projectL_apply, projectL_apply, project_inject, sub_self]
  have h := hm.low _ e
  rw [← projectL_apply, map_sub, map_sub] at h
  exact sub_eq_zero.mp h

theorem adLow_apply (c : Config) (h σ : Stage → ℝ) (x : Low c) :
    adLow c h σ x = project (ad c h σ (injectLow x)) := rfl

-- begin internal

open Filter Topology Angular

-- Bracket reading with zero input spin.

private def hit (c : Config) (h σ R : Stage → ℝ) : Frame c :=
  (read c (bracket h R), fderiv ℝ σ pole (drift R pole))

private theorem bracket_jeq {S : Stage → ℝ}
    (hh : JEq pole ((c.N : ℕ∞)+2) h S)
    (hr : CAt ((c.N : ℕ∞)+2) R pole) :
    JEq pole ((c.N : ℕ∞)+1) (bracket h R) (bracket S R) := by
  let k : ℕ∞ := c.N + 1
  let D (h : Stage → ℝ) (u : Stage) := (u, h u, fun i => pd i h u)
  have he : JEq pole k (D h) (D S) := JEq.prodMk (JEq.refl contDiffAt_id)
    ((hh.lower (by unfold k; enat_omega)).prodMk
      (JEq.pi (fun i => hh.pd i (by unfold k; enat_omega))))
  let B (p : Stage × ℝ × ((Fin 3 ⊕ Fin 2) → ℝ)) :=
    p.2.2 (.inl 0) * R p.1 - fderiv ℝ R p.1
      (X.cons (p.2.1 - p.1.2 ⬝ᵥ (fun i => p.2.2 (.inr i))) (fun i => p.2.2 (.inr i)),
       fun i => p.2.2 (.inl 0) * p.1.2 i - p.2.2 (.inl i.succ))
  have hb : CAt k B (D h pole) := by unfold k B D; est
  exact he.post hb

private theorem hit_sub {S : Stage → ℝ} (hh : CAt ((c.N : ℕ∞)+2) h pole)
    (hR : CAt ((c.N : ℕ∞)+2) R pole) (hS : CAt ((c.N : ℕ∞)+2) S pole) :
    hit c h σ (R - S) = hit c h σ R - hit c h σ S := by
  have hd := hR.lower (l := 1) (by enat_omega)
  have he := hS.lower (l := 1) (by enat_omega)
  unfold hit; rw [Prod.mk_sub_mk]
  congr 1
  · rw [← read_sub _ (bracket_jeq (.refl hh) hR).left (bracket_jeq (.refl hh) hS).left]
    apply read_congr
    filter_upwards [hd.ev (by simp), he.ev (by simp)] with x dx ex
    rw [Pi.sub_apply]; unfold bracket
    rw [fderiv_sub dx.diff1 ex.diff1, Pi.sub_apply, sub_apply]
    ring
  · rw [← map_sub]
    congr 1
    have hp : pole.2 = 0 := rfl
    simp [drift, pd, fderiv_sub hd.diff1 he.diff1, hp, X.cons_sub,
      ← Pi.sub_def, ← Pi.neg_def, neg_add_eq_sub]

private theorem smooth_hit
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {h σ R : E → Stage → ℝ} {p : E}
    (hh : CAt ⊤ (Function.uncurry h) (p, pole))
    (hs : CAt ⊤ (Function.uncurry σ) (p, pole))
    (hr : CAt ⊤ (Function.uncurry R) (p, pole)) :
    CAt ⊤ (fun p => hit c (h p) (σ p) (R p)) p := by
  have dr {f : E → Stage → ℝ} (hf : CAt ⊤ (Function.uncurry f) (p, pole)) :
      CAt ⊤ (fun q => drift (f q.1) q.2) (p, pole) := by
    have := hf.fderiv_snd (l := ⊤) le_top
    unfold Function.uncurry at *
    dsimp only [drift, pd]; est
  have hb : CAt ⊤ (Function.uncurry (fun p => bracket (h p) (R p))) (p, pole) :=
    ((hh.pd_snd _ le_top).mul hr).sub ((hr.fderiv_snd le_top).clm_apply (dr hh))
  exact (read_reg _ (hb.lower le_top)).prodMk <|
    CAt.left ((hs.fderiv_snd le_top).clm_apply (dr hr))

private abbrev Pair (c : Config) :=
  Tape (Fin 3 ⊕ Fin 2) ℝ (c.N + 2) × Tape (Fin 3 ⊕ Fin 2) ℝ 1

private def joint (p : Pair c) (x : Frame c) : Frame c :=
  hit c (p.1.evalAt pole) (p.2.evalAt pole) (write x.1)

private theorem smooth_joint (p : Pair c) (x : Frame c) :
    CAt ⊤ (Function.uncurry joint) (p, x) := by
  refine smooth_hit (Tape.cAt_evalAt_family contDiffAt_fst.fst contDiffAt_const _)
    (Tape.cAt_evalAt_family contDiffAt_fst.snd contDiffAt_const _) ?_
  have e : CAt ⊤ (fun y => (y.1.2.1, y.2)) ((p, x), pole) := by est
  exact e.thenPost (smooth_write _ _)

-- Linearity from subtraction identity and continuity.

private theorem fjoint (p : Pair c) (x : Frame c) :
    fderiv ℝ (joint p) 0 x = joint p x := by
  let F := AddMonoidHom.ofMapSub (joint p) (by
    intro y z
    have e : write (y - z).1 = write y.1 - write z.1 := by
      rw [eq_sub_iff_add_eq, ← write_add, Prod.fst_sub, sub_add_cancel]
    unfold joint
    rw [e]
    exact hit_sub (Tape.cAt_evalAt _ _ _)
      ((write_reg _ _).lower le_top) ((write_reg _ _).lower le_top))
  let L := F.toRealLinearMap (continuous_iff_continuousAt.mpr fun y =>
    (smooth_joint p y).right.continuousAt)
  change fderiv ℝ L 0 x = L x
  rw [L.fderiv]

private theorem joint_eq (hh : CAt ((c.N : ℕ∞) + 2) h pole) (hs : CAt 1 σ pole) (x : Frame c) :
    extract c (bracket h (write x.1)) (bracketSpin h σ (write x.1) (fun _ => x.2)) =
      joint (tape _ h pole, tape _ σ pole) x := by
  have hg := JEq.taylor (k := c.N+2) (f := h) (x := pole) (by simpa using hh)
  have hu := JEq.taylor (k := 1) (f := σ) (x := pole) (by simpa using hs)
  simp only [Nat.cast_add, Nat.cast_ofNat, Nat.cast_one] at hg hu
  unfold joint hit extract
  dsimp only
  congr 1
  · have e := bracket_jeq hg ((write_reg x.1 pole).lower le_top)
    funext i
    rw [read_pds _ e.left, read_pds _ e.right]
    exact e.jets _ (by exact_mod_cast i.word_len)
  · simp only [bracketSpin, fderiv_fun_const, Pi.zero_apply, zero_apply, sub_zero]
    rw [fderiv_eq_sum, fderiv_eq_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [(hu.pd (m := 0) i (by simp)).value]

-- end internal

/-- Action from tapes. -/
def adTape (c : Config) :
    Tape (Fin 3 ⊕ Fin 2) ℝ (c.N + 2) × Tape (Fin 3 ⊕ Fin 2) ℝ 1 → Frame c →L[ℝ] Frame c := /-impl-/
  fun p => fderiv ℝ (joint p) 0

theorem smooth_adTape (c : Config) (x) : CAt ⊤ (adTape c) x := /-impl-/ by
  exact (smooth_joint x 0).fderiv contDiffAt_const (by simp)

theorem ad_eq (c : Config) (hh : CAt ((c.N : ℕ∞) + 2) h pole) (hs : CAt 1 σ pole) :
    ad c h σ = adTape c (tape _ h pole, tape _ σ pole) := /-impl-/ by
  unfold ad adTape
  rw [funext (joint_eq hh hs)]

theorem ad_apply (hh : CAt ((c.N : ℕ∞) + 2) h pole) (hs : CAt 1 σ pole) (x : Frame c) :
    ad c h σ x = extract c (bracket h (write x.1))
      (bracketSpin h σ (write x.1) (fun _ => x.2)) := /-impl-/ by
  rw [ad_eq _ hh hs, joint_eq hh hs]
  exact fjoint _ _

/-! ### At alignment -/

namespace Aligned
open scoped PD

-- begin internal

private theorem align (ha : Aligned c v h σ) : Source.read c h = (target c v).1 :=
  congrArg Prod.fst ha.read

private theorem nice (ha : Aligned c v h σ) : CAt ((c.N : ℕ∞)+1) h pole :=
  ha.reg.lower (by enat_omega)

-- end internal

theorem vert (ha : Aligned c v h σ) :
    pd (.inl 0) h pole = v.κ := /-impl-/ by
  exact (congrFun ha.align .vert).trans (target_vert c v)

theorem pure (ha : Aligned c v h σ) :
    tape (c.N+1) (fun θ => h (here 0 θ, 0)) 0 = 0 := /-impl-/ by
  rw [read_pure _ ha.nice, ha.align]
  exact funext (fun w => target_pure _ _ _)

theorem angular (ha : Aligned c v h σ) (i : Fin 2) :
    tape c.N (fun θ => pd (.inr i) h (here 0 θ, 0)) 0 =
    tape c.N (fun θ : X 2 => v.b i * θ i) 0 := /-impl-/ by
  rw [read_angular _ ha.nice, ha.align]
  unfold target; dsimp only
  have hd (x) : CAt ⊤ (dilator v) x := by unfold dilator; est
  have hf := fiber_reg (u := pole) (hd _)
  rw [← read_angular c (hf.lower le_top)]
  congr 1
  funext θ
  rw [fiber_pd _ ((hd _).lower le_top)]
  simp [dilator, here]

-- begin internal

private theorem van (ha : Aligned c v h σ) : Van (c.N+2) (T h) := by
  refine vanish_T ha.nice (fun a _ => ?_) (by omega)
  rw [ha.align, target_pure]

private theorem p_eq (ha : Aligned c v h σ) (i : Fin 2) :
    JEq 0 c.N (P i h) (fun θ => v.b i * θ i) :=
  ⟨Angular.reg (ha.reg.pd _ (by enat_omega)), by est,
    fun w hw => tape_eq_iff.mp (ha.angular i) w (Nat.cast_le.mp hw)⟩

-- end internal

theorem drift_zero (ha : Aligned c v h σ) : drift h pole = 0 := /-impl-/ by
  apply Angular.Quiet.drift
  apply quiet (ha.reg.lower (by enat_omega)) (ha.van.lower (by omega))
  intro i; simp [(ha.p_eq i).value]

theorem drift_slow (ha : Aligned c v h σ) (hn : 1 ≤ c.N) (i : Fin 2) :
    pd (.inl i.succ) (drift h) pole = v.b i • axis Stage (.inl i.succ) := /-impl-/ by
  have hh := ha.reg
  have hc : CAt 1 (drift h) (angleSlice 0) := by
    rw [angleSlice_zero]
    unfold drift; dsimp only; est
  have e : drift h ∘ angleSlice =ᶠ[𝓝 0] fun θ =>
      (X.cons (T h θ) (fun j => P j h θ), fun j => -pd j (T h) θ) := by
    have hs := (hh.lower (l := 1) (by enat_omega)).ev (by simp)
    filter_upwards [angle_tend.eventually hs] with θ hθ
    simp_rw [pd_T hθ]
    simp [drift, P, T, angleSlice]
  have ee := pd_chain i hc.diff1 ((angleSlice_reg _).diff (by simp))
  rw [pd_angleSlice, angleSlice_zero] at ee
  have th := Angular.reg hh
  have ph := fun j => (ha.p_eq j).left
  rw [pd, ← ee, ← Function.comp_def, pd_congr _ e]; pdiff
  have dt : pd i (T h) 0 = 0 := ha.van [i] (by simp)
  have dtt (j) : pd i (pd j (T h)) 0 = 0 := ha.van [i, j] (by change 2 < _; omega)
  have dp (j) : pd i (P j h) 0 = v.b j * axis (X 2) i j := by
    rw [((ha.p_eq j).pd i (m := 0) (by enat_omega)).value]; pdiff; rfl
  apply Prod.ext
  · funext k; cases k using Fin.cases with
    | zero => simp [dt, Ne.symm (Fin.succ_ne_zero i)]
    | succ j => by_cases h : j = i <;> simp [dp, h]
  · funext k; simp [dtt]

-- begin internal

private theorem rate_target (w : Rates) (r : Row c) :
    r.rate v * r.get (target c w) = 0 := by
  match r with
  | none | some .vert => exact zero_mul _
  | some (.pure b) => simp only [Row.get, target_pure, mul_zero]
  | some (.angular j b) =>
    simp only [Row.get, target_angular]
    split_ifs with hi
    · simp [Row.rate, Key.rate, dot_eq_sum, hi, List.count_cons, -Fin.sum_univ_two]
    · exact mul_zero _

private theorem matched (ha : Aligned c v h σ) (hn : 1 ≤ c.N) : Match c c.N v h := by
  refine ⟨hn, ha.reg, ha.vert, ha.van, fun i w hw => ?_⟩
  have hp := ha.p_eq i
  have he := hp.lower (m := w.length) (by enat_omega)
  exact (pds_sub w he.left he.right).trans (by rw [he.jets w le_rfl, sub_self])

private theorem as_hit (ha : Aligned c v h σ) (R η : Stage → ℝ) :
    extract c (bracket h R) (bracketSpin h σ R η) = hit c h σ R := by
  simp [extract, hit, bracketSpin, ha.drift_zero]

private theorem kernel (ha : Aligned c v h σ) (hn : 1 ≤ c.N)
    (hr : CAt ((c.N : ℕ∞)+2) R pole) (e : Source.read c R = 0) : hit c h σ R = 0 := by
  refine Row.ext fun r => ?_
  have ez : extract c R 0 = 0 := Prod.ext e rfl
  rw [← ha.as_hit R 0, (ha.matched hn).diag hr (.inl rfl), ez, Row.zero, mul_zero] <;> simp [e]

-- end internal

theorem matrix (ha : Aligned c v h σ) (hn : 2 ≤ c.N) :
    FrameMatrix v (pp h pole) (ad c h σ) := /-impl-/ by
  have hM := ha.matched (by omega)
  have hw (z : Pose c) := (write_reg z pole).lower (l := (c.N : ℕ∞)+2) le_top
  -- Triangularity with sparse angular dependencies (only degree zero
  -- aside from any diagonal). Thus diag also applies to neutral inputs.
  -- And in low output rows, all dependencies are on low inputs.
  have diag (x : Frame c) (r : Row c)
      (hp : ∀ b : AM (c.N+1), 2*b.deg < r.height → x.1 (.pure b) = 0)
      (hq : ∀ j (b : AM c.N), 2*b.deg+3 < r.height → b.deg = 0 → x.1 (.angular j b) = 0) :
      r.get (ad c h σ x) = r.rate v * r.get x := by
    rw [ad_apply ha.reg ha.spin, hM.diag (hw x.1) (.inl rfl)]
    · rw [extract, read_write]
    · rwa [read_write]
    · simpa using hq
  constructor
  · intro r x hx
    exact diag x r (fun b => hx (some (.pure b)))
      (fun j b hb _ => hx (some (.angular j b)) hb)
  · intro w
    refine Row.ext fun r => ?_
    rw [diag, Row.zero, rate_target]
    · exact fun _ _ => target_pure ..
    · intro j b _ hb
      have hl : b.list = [] := List.length_eq_zero_iff.mp (by simpa)
      simp [target_angular, hl]
  · intro x hx
    have hv (r : Row c) (hl : r.low) : r.get (ad c h σ x) = 0 := by
      have hd : r.height ≤ 2*c.N+1 := by
        rcases r with _ | (_ | _ | _) <;>
          simp only [Row.low, Key.low, decide_eq_true_eq, Row.height] at hl ⊢ <;> omega
      rw [diag, Row.zero_low hx _ hl, mul_zero]
      · exact fun b hb => Row.zero_low hx (some (.pure b)) (by
          simp only [Row.low, Key.low, decide_eq_true_eq]; omega)
      · exact fun j b _ hb => Row.zero_low hx (some (.angular j b)) (by simp [Row.low, Key.low, hb])
    exact Prod.ext (funext fun k => hv (some k.val) k.property) (hv none rfl)
  · intro a hd x hx
    rw [ad_apply ha.reg ha.spin]
    simpa only [extract, read_write] using
      hM.pure (hw x.1) a (by rwa [read_write]) (by intros; omega) (.inl rfl)
  · intro i a hd x hx
    rw [ad_apply ha.reg ha.spin]
    simpa only [extract, read_write] using
      hM.angular (hw x.1) i a (by simpa [Nat.lt_succ_iff]) (by intros; omega) (.inl rfl)

-- η should be regular for a classical bracket, but formally its derivative
-- could be anything here since multiplied by zero.

set_option linter.unusedVariables false in
/-- Closure on matching derivatives, even for unrestricted generators. -/
theorem ad_extract (ha : Aligned c v h σ) (hn : 2 ≤ c.N)
    (hR : CAt ((c.N : ℕ∞) + 2) R pole) (he : CAt 1 η pole) :
    ad c h σ (extract c R η) =
      extract c (bracket h R) (bracketSpin h σ R η) := /-impl-/ by
  -- Replace R by the polynomial with the same readings:
  -- their difference hits zero (special case of triangularity).
  let z := Source.read c R
  have hg : CAt ((c.N : ℕ∞)+2) (write z) pole := (write_reg z pole).lower le_top
  rw [ad_apply ha.reg ha.spin, ha.as_hit, ha.as_hit]
  change hit c h σ (write z) = _
  rw [← sub_eq_zero, ← hit_sub ha.reg hg hR]
  apply ha.kernel (R := write z - R) (by omega) (hg.sub hR)
  rw [read_sub c (hg.lower (by enat_omega)) (hR.lower (by enat_omega)), read_write, sub_self]

theorem project_ad (ha : Aligned c v h σ) (hn : 2 ≤ c.N) (x : Frame c) :
    project (ad c h σ x) = adLow c h σ (project x) := /-impl-/
  (ha.matrix hn).low_factor x

end Aligned

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source

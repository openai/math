module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cusp.SlotDesk.Lathe
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPULowWComp
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cusp.CPUShellSymbolAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cusp.ExecAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPUShellExec
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Frame.ExecScreen
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EAlg.Reduced.Comp

/-!
# Executing alignment formulas

These computations are for V; like elsewhere, the exact formula
is paired with a Comp judgment rather than a finite-error
implementation. For high precision (cook field) this allows us
to differentiate lens formulas, at YY-regular inputs, simply by
finite differences; the higher derivative budgets are inherited from
standard parts.

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cusp.SlotDesk.Ledger

open scoped VacuumCollapse.Extensions.Matrix

set_option autoImplicit false
sb_fix_matrix

@[expose] public section
noncomputable section

open SmoothBranching.Frame Set Filter Weyl WJ EAlg
open Ground (Span)
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed Cusp.Fast

open SlotDesk.Extensions SmoothBranching.Extensions
open scoped FilterAll Ultra.Grow Ultra.LocalTactic

open Ultra Feas CPU
open Ultra.Budget (level)
open Param (YY)
local notation "Hi" => plan Precision.high
variable {W : Work} {p : Precision}

section
variable {E F : Hy Type}
variable [∀ [UIdx], NormedAddCommGroup E] [∀ [UIdx], NormedSpace ℝ E]
variable [∀ [UIdx], NormedAddCommGroup F] [∀ [UIdx], NormedSpace ℝ F]

-- We take all derivatives at YY standard shadows regular for the formula.

structure Warm (W : Work) (P : Family (E → Prop)) (x : Vars E) : Prop where
  atPt : ∀ [Point], Active W → VWarm YY P x

variable {P : Family (E → Prop)} {Q : Family (F → Prop)}
  {x : Vars E} {y : Vars F}

theorem Warm.map (hx : Warm W P x) {f : Family (E → F)}
    (s : VStdFun YY f) (h : Ev (∀ x, P x → Q (f x) ∧ ContinuousAt f x)) : Warm W Q (f x) :=
  ⟨fun a => (hx.atPt a).image s h⟩

theorem Warm.prod (hx : Warm W P x) (hy : Warm W Q y) :
    Warm W (fun z => P z.1 ∧ Q z.2) (x,y) :=
  ⟨fun a => (hx.atPt a).prodMk (hy.atPt a)⟩

end

theorem budget [Session] [Point] (p : Precision) : level YY ≤ (plan p).poly :=
  (Budget.level_mono (plan Precision.high).early.le).trans (plan p).stage_le_poly

theorem Warm.sep [Session] {x : Var ℝ} (hx : Warm W (· ≠ 0) x) (p : Precision) :
    ∀ [Point], Active W → 1 ≲[(plan p).poly] x :=
  fun a => (hx.atPt a).lower.mono (budget p)

theorem Warm.shadow {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : E → Prop} {x : Var E} (hx : Warm W P x) :
    ∀ [Point], Active W → Reduced.NearWhere P x := by
  intro _ a
  obtain ⟨y,hy,hp,d⟩ := hx.atPt a
  exact ⟨y,hp,(NearStd.refl hy.std).of_close (by simpa only [dist_eq_norm])⟩

open EAlg.Reduced

theorem safe_body {u : Hy (Ten ℝ)} (h : NearGood u) :
    Bichar.SafeSlice (EAlg.mat (body u)) :=
  ⟨h.ev_good, h.map (fun u => EAlg.mat (body u)) (fun _ _ =>
    (EAlg.mat.contDiff.comp_contDiffAt _ (body_cd (contDiffAt_id (n := ∞)))).continuousAt) (fun _ h => h)⟩

section
variable {θ : Hy Turf} {w : Vars (View θ)} (s : GoodTurf θ) (h : Warm W View.Fine w)
include s h

theorem vwU : Warm W Good w.u :=
  h.map (s.std.vMap_fun (fun θ => View.u (θ := θ)))
    (.of_forall (fun _ h => ⟨h.good,continuous_snd.snd.continuousAt⟩))

theorem vwFrame : Warm W Slot.OK w.frame :=
  h.map (s.std.vMap_fun (fun θ => View.frame (θ := θ)))
    (.of_forall (fun _ h => ⟨h.ok,continuous_snd.fst.fst.continuousAt⟩))

variable [TransportAPI]

theorem vwMixed : Warm W (· ≠ 0) w.mixed :=
  h.map (s.std.vMap_fun (fun θ => View.mixed (θ := θ))) (filter_all _ => fun _ hw =>
    ⟨(TransportAPI.facts ¡s.valid hw).mixed.ne,
     (TransportAPI.smooth ¡s.valid hw).cd_mixed.continuousAt⟩)

private theorem vwRho : Warm W (· ≠ 0) w.ρ :=
  h.map (s.std.vMap_fun (fun θ => View.ρ (θ := θ))) (filter_all _ => fun _ hw =>
    ⟨(TransportAPI.facts ¡s.valid hw).rho.ne',
     (TransportAPI.smooth ¡s.valid hw).cd_ρ.continuousAt⟩)

private theorem vwPhase : Warm W (· ≠ 0) w.ζ :=
  h.map (s.std.vMap_fun (fun θ => View.ζ (θ := θ))) (filter_all _ => fun _ hw =>
    ⟨fun e => by
       have d := (TransportAPI.facts ¡s.valid hw).mixed
       simp [View.mixed,e] at d,
     (TransportAPI.smooth ¡s.valid hw).cd_ζ.continuousAt⟩)

end

section
variable {d : Hy ℕ} {q : Vars (Slot d)} (s : Std YY d) (h : Warm W Slot.OK q)
include s h

private theorem slotC : Warm W (· ≠ 0) q.c :=
  h.map (s.vMap_fun (fun d => Slot.c (a := d)))
    (.of_forall fun _ h => ⟨h.c_pos.ne', (Slot.contDiff_c (k := 0)).continuous.continuousAt⟩)

theorem slotDet : Warm W (· ≠ 0) q.A.det :=
  h.map (s.vMap_fun (fun d (q : Slot d) => q.A.det))
    (.of_forall fun _ h => ⟨h.det_ne, (Slot.contDiff_A (k := 0)).contDiffAt.matrix_det.continuousAt⟩)

private theorem slotRad : Warm W (· ≠ 0) (rad q.ray.2) :=
  h.map (s.vMap_fun (fun d (q : Slot d) => rad q.ray.2))
    (.of_forall fun _ h => ⟨fun e => h.normal_ne 0 (rad_eq_zero.mp e),
      continuous_rad.continuousAt.comp (Slot.cd_ray (k:=0) contDiffAt_id h).snd.continuousAt⟩)

private theorem slotSlope : Warm W (fun _ => True) q.slope :=
  h.map (s.vMap_fun (fun d => Slot.slope (a := d)))
    (.of_forall fun _ h => ⟨trivial, (Slot.cd_slope (k := 0) contDiffAt_id h).continuousAt⟩)

private theorem slotSpin : Warm W (fun _ => True) q.spin :=
  h.map (s.vMap_fun (fun d => Slot.spin (a := d)))
    (.of_forall fun _ _ => ⟨trivial, (Slot.contDiff_spin (k := 0)).continuous.continuousAt⟩)

end

private theorem lim {x : Hy ℝ} {P : ℝ → Prop} (h : VWarm YY P x) : x ≲[level YY] 1 := by
  have hd : |x| ≲[level YY] 1 := h.lim
  ugrow [hd]

/- Execution of the lift and screen #'s (at either precision). -/

theorem viewExec [TransportAPI] [Frame.SlotExecAPI]
    [Frame.ExecScreen] [Bichar.ExecRayAPI] : ViewExec where
  view {_ p W θ} s {w} hw h := by
    have hu : Comp (plan p) W w.u := hw.snd.snd
    have hf : Comp (plan p) W w.frame := hw.snd.fst.fst
    have fr := comp_slot s.head hf
    have sf := s.std.map Turf.a
    have h : Warm W View.Fine w := ⟨h⟩
    have ofr := vwFrame s h
    have ha [Point] := (slotDet sf ofr).sep p
    have good [Point] := (vwU s h).shadow
    have z [Point] := (vwPhase s h).shadow
    have ray := fr.ray ((slotC sf ofr).sep p) ha
    have g := comp_body hu
    have mat := comp_mat g
    have ζ : Comp (plan p) W w.ζ := (Bichar.comp_slice mat ray.snd (fun a => safe_body (good a))
      (fun a => let r := (slotRad sf ofr).atPt a; ⟨lim r,r.lower⟩)).wav
    have scr : Comp (plan p) W w.screen := Frame.comp_screen mat (fr.q .zero ha) (hf.app .spin)
      (fun a => ⟨(safe_body (good a)).shadow,((slotSlope sf ofr).atPt a).lim,lim ((slotSpin sf ofr).atPt a)⟩)
    have jac := (hf.app .scale).mul fr.A.det
    have m := ((comp_psym hu good).mulVec ζ).app 0
    have t := (jac.mul m.neg).sqrt
    have e : Comp (plan p) W (Real.exp (Reduced.size w.u)) :=
      (comp_exp_size hu good).sqrt.congr (here_all by
        dsimp only
        rw [two_mul,Real.exp_add,Real.sqrt_mul_self (Real.exp_pos _).le])
    have rho : Comp (plan p) W w.ρ :=
      (t.mul e).mul ((comp_dvol g).mul (comp_den hu good)).sqrt
    have pi := rho.smul ((Reduced.comp_screen scr).mat_mul (comp_lift hu))
    have bare := (rho.inv ((vwRho s h).sep p)).smul
      (((comp_proj1 hu ζ good z).mat_mul (comp_lift_inv hu good)).mat_mul (comp_polar g scr))
    have gauge := comp_sJ hu ζ good
    have Z : Comp (plan p) W w.Z := hw.snd.fst.snd.fst
    exact ⟨g,ζ,scr,comp_sC hu ζ good,gauge,comp_backJ hu ζ good z,jac,m,t,rho,pi,
           bare,Z,bare.add (gauge.mat_mul Z)⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Cusp.SlotDesk.Ledger.viewExec

/-! ### YY differences -/

variable [Session]

section Diff

variable {E F : Hy Type}
variable [∀ [UIdx], NormedAddCommGroup E] [∀ [UIdx], NormedSpace ℝ E]
variable [∀ [UIdx], NormedAddCommGroup F] [∀ [UIdx], NormedSpace ℝ F]

private theorem large : level YY ≤ level (Hi).stage := Budget.level_mono (Hi).early.le

omit [Session] in
theorem vjet {P : Family (E → Prop)} {x : Family E} (h : VWarm YY P x)
    {f : Family (E → F)} (s : VStdFun YY f)
    (hf : Ev (∀ z, P z → ContDiffAt ℝ ∞ f z)) {k : Hy ℕ} (sk : Std YY k) :
    VJet (level YY) k 1 f x :=
  h.vJet s sk (filter_all _ => fun z h => ((¡hf) z h).of_le (WithTop.coe_le_coe.mpr le_top))

variable [∀ [UIdx], Coords E] [∀ [UIdx], CoordSpace E]
variable [∀ [UIdx], Coords F] [∀ [UIdx], CoordSpace F]
variable {P : Family (E → Prop)} {f : Family (E → F)}
    (s : VStdFun YY f) (hf : Ev (∀ z, P z → ContDiffAt ℝ ∞ f z))
    (sample : ∀ y : Vars E, Comp Hi W y → Warm W P y → Comp Hi W (f y))

include s hf sample

private theorem diff_small {x v : Vars E} (cx : Comp Hi W x) (hx : Warm W P x)
    (cv : Comp Hi W v) (limv : ∀ [Point], Active W → ‖v‖ ≲[level YY] 1) :
    Comp Hi W (fderiv ℝ f x v) := by
  have w [Point] (a : Active W) (t : Hy ℝ) (ht : t ≺[level (Hi).stage] 1) :
      VWarm YY P (x + t • v) := (hx.atPt a).perturb (by
        simp only [add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
        ugrow [ht, large, limv a])
  refine (Comp.iteratedDeriv_gap (x:=0) (fun t => f (x + t • v))
    (.const 1) (.const 1) ⟨1,.const _, .of_forall le_rfl⟩ ?_ ?_).congr ?_
  · intro _ a t ht _
    simp only [zero_add, ← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    have il : VJet (level YY) 2 1 (fun y : ℝ => x + y • v) t := by
      refine .add (.const (hx.atPt a).lim) ?_
      have q := (VJet.id (x:=t) (by
        simp only [Real.norm_eq_abs]
        ugrow [ht, large])).smul (.const (limv a)) (.const 2)
      simpa only [one_mul] using q
    have j := il.comp_left (vjet (w a t ht) s hf (.const 2)) (.const _)
    exact ⟨j.cd, (j.iter (.of_forall le_rfl)).mono (budget _)⟩
  · intro t ct ht
    simp only [zero_add]
    exact sample _ (cx.add (ct.smul cv)) ⟨fun a => w a t (ht a).1⟩
  · refine .of fun a => ?_
    have d := (vjet (hx.atPt a) s hf (.const 1)).cd
    exact filter_all _ => by
      -- Restrict the differential to the test line.
      have u : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
        simpa using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add x
      have d := (¡d).differentiableAt (by simp)
      dsimp only
      rw [iteratedDeriv_one]
      exact ((show HasFDerivAt f (fderiv ℝ f x) (x + (0:ℝ) • v) by
        simpa using d.hasFDerivAt).comp_hasDerivAt _ u).deriv

theorem diff {x v : Vars E} (cx : Comp Hi W x) (hx : Warm W P x)
    (cv : Comp Hi W v) : Comp Hi W (fderiv ℝ f x v) := by
  obtain ⟨m,sm,e⟩ := (modest_iff (P:=Hi) (W:=W) (x:=‖v‖)).mpr cv.bound_norm
  have t := Comp.step (W:=W) (P:=Hi) sm
  have pos := (Hi).step_pos m
  refine ((t.inv fun _ => ((Hi).same_step sm).2).smul
    (diff_small s hf sample cx hx (t.smul cv) ?_)).congr ?_
  · intro _ a
    simp only [norm_smul, Real.norm_eq_abs]
    unfold Plan.step
    ugrow [e.ev a]
  · exact here_all by
      dsimp only
      rw [map_smul,inv_smul_smul₀ (¡pos).ne']

end Diff

local instance tlNE {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ} :
    Nonempty (Taylor.through ι n) := ⟨⟨0, by simp⟩⟩

section Lists

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {E : Hy Type}
variable [∀ [UIdx], NormedAddCommGroup E] [∀ [UIdx], NormedSpace ℝ E]
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [Coords F] [CoordSpace F]
variable {n : Hy ℕ}

open SmoothBranching.Taylor CPU.Taylor

private theorem mon_paid {x : Var (ι → ℝ)} (hx : Comp Hi W x)
    {m : Hy (Multiset ι)} (sm : Std YY m) : Comp Hi W (mon m x) := by
  have u := sm.map Taylor.fact
  have g : Comp Hi W (E:=ℝ) (Taylor.fact m) := Comp.nat_std (u.mono (Hi).early.le)
  simp only [mon,powMon_eq_prod]
  refine (g.inv ?_).mul (.product _ _ fun i _ => (hx.app i).pow_std (sm.map _))
  exact fun _ => .of_le (.of_forall zero_le_one)
    (filter_all _ => by exact_mod_cast Taylor.fact_pos m)

omit [Session] in
private theorem std_member (sn : Std YY n) (m : Family (through ι n)) : Std YY m.val :=
  (sn.map (fun n => (through ι n : Set (Multiset ι)))).of_mem_finite
    (.of_forall (Finset.finite_toSet _)) (.of_forall m.property)

theorem model_paid (sn : Std YY n) {a : Vars (Jar ι n F)} (ca : Comp Hi W a)
    {x y : Var (ι → ℝ)} (cx : Comp Hi W x) (cy : Comp Hi W y) :
    Comp Hi W (a.model x y) :=
  Comp.sum_std _ ((sn.map (fun n => (Finset.univ (α:=through ι n)).card)).mono (Hi).early.le)
    _ (fun m _ => (mon_paid (cy.sub cx) (std_member sn m)).smul (ca.app m))

variable {P : Family (E × (ι → ℝ) → Prop)}
  (f : Family (E → (ι → ℝ) → F))
  (s : VStdFun YY (Function.uncurry f))
  (hf : Ev (∀ z, P z → ContDiffAt ℝ ∞ (Function.uncurry f) z))
  {a : Vars E} {x : Var (ι → ℝ)}
  (hx : Warm W P (a,x)) (cx : Comp Hi W x)
  (sample : ∀ y : Var (ι → ℝ), Comp Hi W y → Warm W P (a,y) → Comp Hi W (f a y))

include s hf hx cx sample

theorem pds_paid {l : Hy (List ι)} (sl : Std YY l) :
    Comp Hi W (pds l (f a) x) := by
  have warm [Point] (h : Active W) (y : Hy (ι → ℝ))
      (hy : ‖y‖ ≺[level (Hi).stage] 1) : VWarm YY P (a,x+y) := by
    refine (hx.atPt h).perturb ?_
    simp
    ugrow [large, hy]
  refine Comp.pds_std (f a) sl ?_ (fun y cy hy =>
    sample _ (cx.add cy) ⟨fun h => warm h y (hy h)⟩)
  intro _ h y hy
  have sk := sl.map (fun l => l.length+1)
  have w := warm h y hy
  have j := vjet w s hf sk
  have ij := VJet.id (k:=List.length l+1) w.lim
  have m : VJet (level YY) (List.length l+1) 1 (fun z => (a,z)) (x+y) :=
    (VJet.const ij.fst.val).prodMk (.id ij.snd.val)
  exact ((m.mono_budget (budget .high)).comp_left (j.mono_budget (budget .high))
    (Budget.poly_powers _ _ sk)).jetAt

theorem jar_paid (sn : Std YY n) : Comp Hi W (jar n (f a) x) :=
  .pi (fun m => pds_paid f s hf hx cx sample ((std_member sn m).map _))

end Lists

set_option synthInstance.maxSize 256

/-! ### Linearized coefficient formulas -/

omit [Session] in
private theorem Warm.fixed {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {x : Var E} {P : E → Prop} {Q : F → Prop}
    (hx : Warm W P x) (f : E → F) (hq : ∀ z, P z → Q (f z)) (hc : Continuous f) :
    Warm W Q (f x) :=
  hx.map (Std.const f).vStdFun (.of_forall fun z h => ⟨hq z h,hc.continuousAt⟩)

private theorem comp_rhs {z : Var (Reduced.Param × Jet1 (Ten ℝ))}
    (cz : Comp Hi W z) (hz : Warm W (fun z => Reduced.Good z.2.1) z) :
    Comp Hi W (form.rhs z) :=
  comp_form_rhs cz (hz.fixed (fun z => z.2.1) (fun _ h => h) continuous_snd.fst).shadow

private theorem comp_a {z : Var (Reduced.Param × Ten ℝ)}
    (cz : Comp Hi W z) (hz : Warm W (fun z => Reduced.Good z.2) z) :
    Comp Hi W (form.a z) :=
  comp_psym cz.snd (hz.fixed Prod.snd (fun _ h => h) continuous_snd).shadow

theorem lin_paid {z : Var (Reduced.Param × Jet2 (Ten ℝ))}
    (cz : Comp Hi W z) (hz : Warm W (fun z => Reduced.Good z.2.1.1) z) :
    Comp Hi W (form.lin z) := by
  have c₁ := cz.fst.pair cz.snd.fst
  have c₀ := cz.fst.pair cz.snd.fst.fst
  have h₁ := hz.fixed (Q := fun z => Reduced.Good z.2.1) (fun z => (z.1,z.2.1))
    (fun _ h => h) (continuous_fst.prodMk continuous_snd.fst)
  have h₀ := hz.fixed (Q := fun z => Reduced.Good z.2) (fun z => (z.1,z.2.1.1))
    (fun _ h => h) (continuous_fst.prodMk continuous_snd.fst.fst)
  have D (v : Var (Reduced.Param × Jet1 (Ten ℝ))) (cv : Comp Hi W v) :=
    diff (Std.const form.rhs).vStdFun
      (.of_forall fun z h => (form_smoothAt (w := (z.1,z.2.1)) h).2 z.2.2)
      (fun _ => comp_rhs) c₁ h₁ cv
  let : DecidableEq SymIx := fun _ _ => Classical.propDecidable _
  have G (s : SymIx) : Comp Hi W (fderiv ℝ form.a (z.1,z.2.1.1) (0,Pi.single s 1)) :=
    diff (Std.const form.a).vStdFun (.of_forall fun _ h => (form_smoothAt h).1)
      (fun _ => comp_a) c₀ h₀ (.prod .zero (comp_single _))
  refine .prod (comp_a c₀ h₀) (.prod (.pi_fixed fun i => .matrix_fixed fun r s => ?_)
    (.matrix_fixed fun r s => ?_))
  · have e : Comp Hi W (Pi.single i (Pi.single s 1) : Var (Fin 4 → Ten ℝ)) := by
      refine .pi_fixed fun j => ?_
      by_cases h : j = i
      · simpa [h] using comp_single s
      · simp only [Pi.single_eq_of_ne h]
        exact .zero
    have u := ((D _ (.pair .zero (.pair .zero e))).app r).neg
    exact u
  · have u := ((comp_boxJet (G s) cz.snd.snd).app r).sub
      ((D _ (.pair .zero (.pair (comp_single s) .zero))).app r)
    exact u
/-! ### Paid reads & lens projections -/

variable {θ : Hy Turf} {n m : Hy ℕ}

/-- High execution conditions at a lens, including all
parameters for ease of downward projections. -/
structure Paid (W : Work) {θ : Hy Turf} {n : Hy ℕ} (a : Vars (Lens θ n)) : Prop where
  turf : GoodTurf θ
  std : Std YY n
  warm : Warm W Lens.Fine a
  comp : Comp Hi W a

-- Generic resizing: truncate or pad with zeros.

def resize {θ : Turf} {n : ℕ} (m : ℕ) (a : Lens θ n) : Lens θ m :=
  (a.r,a.q,fun j => if hj : j.val ∈ Taylor.through (Fin 4) n then a.g ⟨j.val,hj⟩ else 0)

section
variable {θ : Turf} {m n : ℕ} (a : Lens θ n)
omit [Session]

@[simp]
theorem view_resize : (resize m a).view = a.view := by
  have f : (resize m a).g ⟨0,by simp⟩ = a.g ⟨0,by simp⟩ := by
    simp only [resize,Lens.g,dite_eq_left (show 0 ∈ Taylor.through (Fin 4) n by simp)]
  have f := congrArg Prod.snd f
  exact Prod.ext rfl (Prod.ext rfl f)

theorem resize_low (h : m ≤ n) : resize m a = a.low h := by
  refine Prod.ext rfl (Prod.ext rfl (funext fun j => ?_))
  have hj := Taylor.through_mono h j.property
  dsimp only [resize]
  rw [dite_eq_left hj]
  rfl

theorem low_resize (h : n ≤ m) : (resize m a).low h = a := by
  refine Prod.ext rfl (Prod.ext rfl (funext fun j => ?_))
  change (if hj : j.val ∈ _ then _ else _) = _
  rw [dite_eq_left j.property]

private theorem continuous_resize :
    Continuous (resize (θ:=θ) (n:=n) m) := by
  refine continuous_fst.prodMk (continuous_snd.fst.prodMk (continuous_pi fun j => ?_))
  by_cases h : j.val ∈ Taylor.through (Fin 4) n
  · simp only [dite_eq_left h]
    exact (continuous_apply _).comp continuous_snd.snd
  · simp only [dite_eq_right h]
    exact continuous_const

end

namespace Paid
variable {a : Vars (Lens θ n)} (ha : Paid W a)
include ha

theorem both : Std YY (θ,n) :=
  ha.turf.std.map₂ ha.std Prod.mk

theorem here : Here W a.Fine := .of fun w =>
  (ha.warm.atPt w).ev (ha.both.vMap_pred (fun p (a : Lens p.1 p.2) => a.Fine))
    (.of_forall fun _ ha => (Lens.cd_view (k:=0)).continuous.continuousAt.eventually ha.eventually)

theorem headStd : Std YY θ.a := ha.turf.std.map _

theorem resized (sm : Std YY m) : Paid W (resize m a) := by
  refine ⟨ha.turf, sm, ha.warm.map
    ((ha.both.map₂ sm Prod.mk).vMap_fun (fun p => resize (θ:=p.1.1) (n:=p.1.2) p.2))
    (.of_forall fun _ ha => ⟨by rwa [Lens.Fine, view_resize], continuous_resize.continuousAt⟩),
    ha.comp.fst.pair (ha.comp.snd.fst.pair (Comp.pi fun j => ?_))⟩
  by_cases h : Ev (j.val ∈ Taylor.through (Fin 4) n)
  · let j' : Family (Taylor.through (Fin 4) n) :=
      if h : j.val ∈ Taylor.through (Fin 4) n then ⟨j.val,h⟩ else ⟨0,by simp⟩
    exact (ha.comp.snd.snd.app j').congr (here_all by simp only [j',dite_eq_left ¡h])
  · have d := ev_not.mpr h
    exact Comp.zero.congr (here_all by simp only [dite_eq_right ¡d])

theorem low (sm : Std YY m) (h : ∀ [UIdx], m ≤ n) : Paid W (a.low h) := by
  have v := ha.resized sm
  convert v using 1
  funext i j
  exact (resize_low _ h).symm

theorem frame : Comp Hi W a.frame := ha.comp.snd.fst.fst

omit ha in
theorem compView (h : Comp Hi W a) : Comp Hi W a.view :=
  h.fst.pair (h.snd.fst.pair (h.snd.snd.app ⟨0, by simp⟩).snd)

theorem warmView : Warm W View.Fine a.view :=
  ha.warm.map (ha.both.vMap_fun (fun p (a : Lens p.1 p.2) => a.view))
    (.of_forall fun _ h => ⟨h,Lens.viewL.continuous.continuousAt⟩)

theorem view [ViewExec] : ViewComp .high W a.view :=
  ViewExec.view ha.turf (compView ha.comp) ha.warmView.atPt

variable [SlotExecAPI]

theorem xpaid {x : Var (V 3)} (cx : Comp Hi W x) : Comp Hi W (a.frame.X x) :=
  (comp_slot ha.turf.head ha.frame).X cx

theorem pt : Comp Hi W (a.frame.pt 0) := Comp.zero.tx_chart (ha.xpaid .zero)

omit ha in
theorem step {a : Vars (Lens θ (n+1))} (ha : Paid W a) {v : Vars (Slots θ)}
    (cv : Comp Hi W v) : Comp Hi W (a.step v) := by
  have r : Comp Hi W (v.frame.pt 1) :=
    Comp.one.tx_chart ((comp_slot ha.turf.head cv.fst).X .zero)
  refine .prod .zero (.prod cv (Comp.sum_univ
    (fun i => v.frame.pt 1 i • Jar.up i a.g) fun i => (r.app i).smul (.pi fun j => ?_)))
  exact ha.comp.snd.snd.app _

theorem model {x : Var (V 4)} (cx : Comp Hi W x) : Comp Hi W ((a.model 0).g x) :=
  (model_paid ha.std ha.comp.snd.snd ha.pt cx).congr (here_all by simp only [Lens.g_model])

/-- Coordinate anchored at the lens center. -/
def Dock {θ : Turf} {n : ℕ} (z : Lens θ n × V 4) := z.1.Fine ∧ z.2 = z.1.frame.pt 0

omit [SlotExecAPI] in
theorem dock : Warm W Dock (a,a.frame.pt 0) :=
  ha.warm.map (ha.both.vMap_fun (fun p (a : Lens p.1 p.2) => (a,a.frame.pt 0)))
    (.of_forall fun _ h => ⟨⟨h,rfl⟩, continuousAt_id.prodMk
      (Slot.cd_pt (k:=0) contDiffAt_snd.fst.fst contDiffAt_const).continuousAt⟩)

section
variable {x : Var (V 4)} (cx : Comp Hi W x) (hx : Warm W Dock (a,x))
include cx hx

omit ha hx cx [SlotExecAPI] in
private theorem j2_of {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [Coords F]
    {f : Var (V 4 → F)} (h : ∀ l, Comp Hi W (pds l f x)) : Comp Hi W (j2 f x) :=
  .prod (.prod (h []) (.pi_fixed fun i => h [i]))
    (.pi_fixed fun i => .pi_fixed fun j => h [i,j])

private theorem projected {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [Coords F] [CoordSpace F]
    (f : Aux → F) (df : ContDiff ℝ ∞ f) (pf : ∀ z : Var Aux, Comp Hi W z → Comp Hi W (f z)) :
    Comp Hi W (j2 (fun y => f ((a.model 0).g y)) x) := by
  refine j2_of fun l => ?_
  have s := ha.both.vMap_fun (fun p (z : Lens p.1 p.2 × V 4) => f ((z.1.model 0).g z.2))
  have h := pds_paid (fun (a : Lens θ n) (y : V 4) => f ((a.model 0).g y)) s
    (.of_forall fun z _ => by
      have g := df.comp_contDiffAt _ (cd_model (t:=0) (a:=z.1) (x:=z.2))
      exact g)
    hx cx (fun _ cy _ => pf _ (ha.model cy)) (.const l)
  exact h

theorem setting_paid : Comp Hi W (setting (a.model 0) x) := by
  have cs := projected ha cx hx Prod.fst contDiff_fst (fun _ => Comp.fst)
  have cu := projected ha cx hx Prod.snd contDiff_snd (fun _ => Comp.snd)
  refine .prod (.prod cs.fst (.prod (.prod ?_ .zero) (.prod .zero .zero))) cu
  change Comp Hi W (Pi.single 0 (-2) : Var (V 4))
  refine .pi_fixed fun i => ?_
  by_cases e : i = 0
  · simp only [e,Pi.single_eq_same]
    exact .neg .ofNat
  · simp only [Pi.single_eq_of_ne e]
    exact .zero

theorem lc : Comp Hi W ((a.model 0).lc x) := by
  change Comp Hi W (form.lin (setting (a.model 0) x))
  refine lin_paid (ha.setting_paid cx hx) (hx.map
    (ha.both.vMap_fun (fun p (z : Lens p.1 p.2 × V 4) => setting (z.1.model 0) z.2))
    (.of_forall ?_))
  rintro _ ⟨a,x⟩ ⟨h,e⟩
  dsimp only at e h ⊢
  subst x
  have d := cd_setting (k:=∞) (f:=fun b : Lens θ n => b.model 0) (cd_model (a:=a) (x:=a.frame.pt 0) (t:=0))
  exact ⟨(model_at (t:=0) h).good,d.continuousAt⟩

end

end Paid

private def flat {θ : Turf} {n : ℕ} (a : Lens θ n) := (a.model 0).bodyMet

private def wing {θ : Turf} {n : ℕ} (a : Lens θ n) (x : V 3) :=
  flat a (a.frame.pt 0 + tx 0 x)

private def record {θ : Turf} {n : ℕ} (a : Lens θ n) : Tape θ.a :=
  (jar θ.a (wing a) 0, pd 0 (flat a) (a.frame.pt 0))

section
variable {θ : Turf} {n : ℕ} (a : Lens θ n)
omit [Session]

private theorem flat_d (k : ℕ∞ω) (z) :
    ContDiffAt ℝ k (Function.uncurry flat) (a,z) := by
  have d := EAlg.mat.contDiff.comp_contDiffAt _ (body_cd (cd_model (a:=a) (x:=z) (t:=0) (k:=k)).snd)
  exact d

private theorem wing_d (k : ℕ∞ω) (z) :
    ContDiffAt ℝ k (Function.uncurry wing) (a,z) := by
  have p : ContDiffAt ℝ k (fun b : Lens θ n × V 3 => b.1.frame.pt 0 + tx 0 b.2) (a,z) :=
    (Slot.cd_pt contDiffAt_fst.snd.fst.fst contDiffAt_const).add
      (contDiffAt_const.tx contDiffAt_snd)
  have d := (flat_d a k _).slotComp (contDiffAt_fst.prodMk p) rfl
  exact d

private theorem record_eq : record a = Frame.tape θ.a (flat a) (a.frame.pt 0) := by
  unfold record
  rw [Jar.jar_zero_eq_pack]
  rfl

private theorem record_d : ContinuousAt record a := by
  have da := Jar.cd_param (n:=θ.a) (k:=0) (wing_d a _ 0)
  have db := Jar.cd_pds (l:=[0]) (k:=0) (flat_d a _ (a.frame.pt 0))
  have d : ContDiffAt ℝ 0 (fun a : Lens θ n => a.frame.pt 0) a :=
    Slot.cd_pt contDiffAt_snd.fst.fst contDiffAt_const
  have d := ((da.slotComp (contDiffAt_id.prodMk contDiffAt_const) rfl).prodMk
    (db.slotComp (contDiffAt_id.prodMk d) rfl)).continuousAt
  exact d

private theorem fake_eq [InstantAPI] :
    fake (record a) 0 = EAlg.mat (body a.view.u) := by
  rw [record_eq,fake_tape]
  have e := congrArg View.u (a.view_model 0)
  exact congrArg (fun u => EAlg.mat (body u)) e

private theorem vel_eq [InstantAPI] (hθ : θ.Valid) (a : Lens θ θ.a) (h : a.Fine) :
    Frame.factory (record a, a.r, a.frame) = a.vel := by
  have hi := model_at (t:=0) h
  have b := hi.body hθ
  rw [record_eq]
  have e := factory_tape (room hθ).1 h.ok b.reg.sliced (b.cd.of_le (by simp)) a.r
  exact e.trans (hi.met_eq hθ).symm

end

omit [Session] in
theorem warm_zero (d : ℕ) : Warm W (· = 0) (0 : Var (V d)) := by
  refine ⟨fun _ => ⟨0,(Std.const _).vStd,.of_forall rfl, ?_⟩⟩
  simp
  ugrow []

namespace Paid

variable [SlotExecAPI]

private theorem recPaid {a : Vars (Lens θ n)} (ha : Paid W a) : Comp Hi W (record a) := by
  have c (x : Var (V 4)) (cx : Comp Hi W x) : Comp Hi W (flat a x) := by
    have d := comp_mat (comp_body (ha.model cx).snd)
    exact d
  have s := ha.both.vMap_fun (fun p => Function.uncurry (flat (θ:=p.1) (n:=p.2)))
  have t := ha.both.vMap_fun (fun p => Function.uncurry (wing (θ:=p.1) (n:=p.2)))
  have b := pds_paid flat s (.of_forall fun _ _ => flat_d ..) ha.dock ha.pt
    (fun _ cy _ => c _ cy) (.const [0])
  have g := jar_paid wing t (.of_forall fun _ _ => wing_d ..)
    (ha.warm.prod (warm_zero _)) .zero
    (fun y cy _ => c _ (ha.pt.add (Comp.zero.tx_chart cy))) ha.headStd
  exact g.pair b

variable [InstantAPI]

theorem vel {a : Vars (Lens θ θ.a)} (ha : Paid W a) : Comp Hi W a.vel := by
  have wr : Warm W (fun _ => True) a.r :=
    ha.warm.map (ha.both.vMap_fun (fun p (a : Lens p.1 p.2) => a.r))
      (.of_forall fun _ _ => ⟨trivial,continuous_fst.continuousAt⟩)
  have wf := vwFrame ha.turf ha.warmView
  have wt : Warm W (fun _ => True) (record a) :=
    ha.warm.map (ha.both.vMap_fun (fun p => record (θ:=p.1) (n:=p.2)))
      (.of_forall fun _ _ => ⟨trivial,record_d _⟩)
  have wu := vwU ha.turf ha.warmView
  refine (comp_factory ha.turf.head (ha.turf.valid.mono (fun h => (room h).1))
    ha.recPaid ha.comp.fst ha.frame ?_).congr (here_all vel_eq ¡ha.turf.valid a ¿ha.here)
  intro _ h
  simp only [fake_eq]
  exact ⟨safe_body (wu.shadow h), (wt.atPt h).lim, (wr.atPt h).lim, (wf.atPt h).lim,
    ((slotDet ha.headStd wf).atPt h).lower⟩

variable [AlignAPI]

theorem shot {a : Vars (Lens θ (θ.a+1))} (ha : Paid W a) : Comp Hi W a.shot := by
  have b := ha.low ha.headStd (Nat.le_succ _)
  have d := diff (ha.turf.std.vMap_fun (fun θ => Lens.vel (θ:=θ)))
    (filter_all _ => fun _ h => AlignAPI.cd_vel ¡ha.turf.valid h)
    (fun _ cy hy => vel ⟨ha.turf, ha.headStd,hy,cy⟩)
    b.comp b.warm (ha.step (b.vel.pair .zero))
  exact ha.frame.pair (b.vel.pair d)

theorem alc {a : Vars (Lens θ n)} (ha : Paid W a) (hn : ∀ [UIdx], θ.a+1 ≤ n)
    {x : Var (V 3)} (cx : Comp Hi W x) (hx : Warm W (· = 0) x) :
    Comp Hi W (a.alc hn x) := by
  have b := ha.low (ha.headStd.map Nat.succ) hn
  have hs := b.warm.map (Q := fun F => F.1.OK)
    (ha.turf.std.vMap_fun (fun θ => Lens.shot (θ:=θ)))
    (filter_all _ => fun _ h => ⟨h.ok,(AlignAPI.cd_shot ¡ha.turf.valid h).continuousAt⟩)
  have hp := Comp.shot_pull ha.turf.head b.shot cx hs.atPt (fun w => (hx.atPt w).lim)
  have y : Warm W Dock (a,tx 0 (a.frame.X x)) := by
    refine (ha.warm.prod hx).map (ha.both.vMap_fun (fun p (z : Lens p.1 p.2 × V 3) =>
      (z.1, tx 0 (z.1.frame.X z.2)))) (.of_forall ?_)
    rintro _ ⟨a,x⟩ ⟨h,e⟩
    dsimp only at e h ⊢
    subst x
    refine ⟨⟨h,rfl⟩,?_⟩
    exact (contDiffAt_fst.prodMk (contDiffAt_const.tx
      (Slot.cd_X (k:=0) contDiffAt_fst.snd.fst.fst contDiffAt_snd))).continuousAt
  have c := (ha.lc (Comp.zero.tx_chart (ha.xpaid cx)) y).lc_push hp
  exact c

theorem rate {a : Vars (Lens θ (θ.a+1))} (ha : Paid W a) :
    Comp Hi W a.R := by
  have w : Warm W (· ≠ 0) (a.alc le_rfl 0).w := by
    refine ha.warm.map (ha.turf.std.vMap_fun (fun θ (a : Lens θ (θ.a+1)) =>
      (a.alc le_rfl 0).w)) (filter_all _ => fun b h => by
        have d := (AlignAPI.cd_alc ¡ha.turf.valid le_rfl h).slotComp
          ((contDiffAt_id (x:=b)).prodMk (contDiffAt_const (c:=0))) rfl
        exact ⟨(AlignAPI.lens_mixed ¡ha.turf.valid le_rfl h).ne,
          (d.fst.matrix_elem 0 1).continuousAt⟩)
  have g := (ha.alc le_rfl .zero (warm_zero _)).lc_R ha.comp.fst (w.sep _)
  exact g

end Paid

/-! ## Computation of the lathe field -/

open Lathe Indicial
open scoped Weyl.Fast

open CPU.Low (CompW)
variable {k : Hy ℕ}

private theorem spin {r : Var Rates} (cr : Comp Hi W r) : Comp Hi W r.spin :=
  (Comp.ofNat.mul cr.snd.snd).smul .rotateJ

private theorem mill {r : Var Rates} (cr : Comp Hi W r) {f : Var Word} (cf : CompW Hi W f) :
    CompW Hi W (col r f) :=
  (cf.grading cr.speed).add (cf.mul (.C (spin cr)))

namespace Paid

theorem blank {a : Vars (Lens θ n)} (ha : Paid W a) : Paid W (rest a) :=
  ⟨ha.turf,ha.std,ha.warm.map
    (ha.both.vMap_fun (fun p => rest (θ:=p.1) (n:=p.2)))
    (.of_forall fun _ h => ⟨fineRest h,
      continuousAt_fst.prodMk ((continuousAt_snd.fst.fst.prodMk continuousAt_const).prodMk
        continuousAt_snd.snd)⟩),
    .prod ha.comp.fst (.prod (.prod ha.frame .zero) ha.comp.snd.snd)⟩

variable [SlotExecAPI] [InstantAPI]

theorem frameV {a : Vars (LensK θ k)} (ha : Paid W a) : Comp Hi W (frameVel a) :=
  (ha.blank.low ha.headStd frame_le).vel

variable [AlignAPI]

theorem rateK {a : Vars (LensK θ k)} (ha : Paid W a) : Comp Hi W (Lathe.rate a) :=
  (ha.blank.low (ha.headStd.map Nat.succ) head_le).rate

variable [TransportAPI] [ViewExec]

omit [AlignAPI] in
theorem dbK {a : Vars (LensK θ 0)} (ha : Paid W a) : Comp Hi W (db a) := by
  have b := ha.blank.low (ha.headStd.map Nat.succ) head_le
  have d := diff (ha.turf.std.vMap_fun (fun θ => View.back (θ:=θ)))
    (filter_all _ => fun _ h => (TransportAPI.smooth ¡ha.turf.valid h).cd_back)
    (fun _ cy hy => (ViewExec.view ha.turf cy hy.atPt).back)
    (compView b.comp) b.warmView (compView (b.step (ha.frameV.pair .zero)))
  exact d

theorem velocityZero {a : Vars (LensK θ 0)} (ha : Paid W a) :
    Comp Hi W (velocity 0 a) := by
  have d := (((ha.dbK.add (ha.view.back.mat_mul ha.rateK)).mat_mul ha.view.J).sub
    (ha.view.Z.mat_mul (spin ha.comp.fst)))
  simp only [velocity]
  exact .prod ha.frameV (.prod d .zero)

variable (sk : Std YY k) {a : Vars (LensK θ k)} (ha : Paid W a)
include sk ha

omit [TransportAPI] [ViewExec] in
theorem cutPaid : Comp Hi W (jar (N θ) (slice a) 0) := by
  have sk' := ha.turf.std.map₂ sk Prod.mk
  refine jar_paid slice (sk'.vMap_fun (fun p => Function.uncurry (slice (θ:=p.1) (k:=p.2))))
    ?_ (ha.warm.prod (warm_zero _)) .zero ?_ (ha.turf.std.map N)
  · exact filter_all _ => fun ⟨a,z⟩ ⟨h,e⟩ => by
      dsimp only at e
      subst z
      exact cd_slice ¡ha.turf.valid h
  · intro x cx hx
    refine ha.blank.alc head_le cx (hx.map
      (sk'.vMap_fun (fun p (z : LensK p.1 p.2 × V 3) => z.2)) (.of_forall fun _ h => ⟨h.2,continuousAt_snd⟩))

theorem symbolPaid [SymbolPaid] (j : Fin 3) : CompW Hi W (symbol a j) := by
  have i : Comp Hi W (-2 * a.view.mixed)⁻¹ := by
    refine ((Comp.ofNat.neg).mul ha.view.mixed).inv ?_
    intro _ w
    ugrow [(vwMixed ha.turf ha.warmView).sep .high w]
  have b : CompW Hi W (base (Lathe.rate a) j) := by
    fin_cases j
    · exact .neg (.C ha.rateK)
    · exact .one
    · exact .zero
  have d := (SymbolPaid.code (ha.turf.std.map N) ha.comp.fst i (ha.cutPaid sk) j).sub b
  exact d

end Paid

section

private def patch {θ : Turf} (q : WaveSlots θ) (k : ℕ) : Word :=
  if h : k < N θ then q.correction ⟨k,h⟩ else 0

omit [Session] in
private theorem uses {θ : Turf} (q : WaveSlots θ) (k) :
    (patch q k).On (Used θ (k+1)) := by
  unfold patch
  split
  · rename_i h; exact q.used_correction ⟨k,h⟩
  · exact WOp.on_zero

private theorem patch_paid (s : Std YY θ) (sk : Std YY k)
    {q : Vars (WaveSlots θ)} (cq : Comp Hi W q) : CompW Hi W (patch q k) := by
  classical
  have d {θ} (q : WaveSlots θ) (k) : (patch q k).depth ≤ widthK θ (k+1) :=
    WOp.depth_le.mpr ((uses q k).mono (fun _ h => h.1.1))
  refine ⟨fun _ => (s.map₂ sk (fun θ k => widthK θ (k+1))).of_le (.of_forall (d ..)),fun m _ => ?_⟩
  let i : Family (Option (CorrKey θ)) :=
    if h : k < N θ ∧ Used θ (k+1) m then some ⟨⟨k,h.1⟩,m,(mem_allowed ..).mpr h.2.1⟩ else none
  have c : Comp Hi W (Matrix.of (i.elim 0 q.2)) :=
    cq.snd.app_option i .zero
  exact c.congr (here_all by
    dsimp only [i]
    split
    · rename_i h
      rw [patch,dite_eq_left h.1]
      exact (q.coeff_correction ⟨k,h.1⟩ ⟨m,_⟩ h.2).symm
    · rename_i h
      change 0 = _
      by_cases hk : k < N θ
      · exact ((uses q k).eq_zero (fun hu => h ⟨hk,hu⟩)).symm
      · simp [patch,hk])

omit [Session] in
private theorem dash_pos {θ : Turf} {k : ℕ} (h : k ≠ 0) (a : LensK θ k) (v : Slots θ) :
    dash k a v = patch v.wave k.pred + col a.r (a.view.row k) := by
  cases k with
  | zero => exact (h rfl).elim
  | succ k =>
    by_cases hk : k < N θ
    · simp only [dash,patch,dite_eq_left hk,Nat.pred_succ]
    · simp [dash,patch,View.row,hk,col]

omit [Session] in
private theorem dash_zero {θ : Turf} {k : ℕ} (h : k = 0) (a : LensK θ k) (v : Slots θ) :
    dash k a v = WOp.C (Lathe.rate a * a.view.J) := by
  subst k; rfl

omit [Session] in
private theorem row_pos {θ : Turf} {k : ℕ} (h : k ≠ 0) (w : View θ) :
    w.row k = patch w.q.wave k.pred := by
  cases k with
  | zero => exact (h rfl).elim
  | succ _ => rfl

variable [ViewExec] {a : Vars (LensK θ k)}

theorem Paid.row (sk : Std YY k) (ha : Paid W a) : CompW Hi W (a.view.row k) := by
  by_cases h : Ev (k = 0)
  · exact (CPU.Low.CompW.C ha.view.J).congr (here_all by
      have e {θ : Turf} (w : View θ) {k : ℕ} (h : k = 0) : WOp.C w.J = w.row k := by
        subst k; rfl
      exact e _ ¡h)
  · exact (patch_paid ha.turf.std (sk.map Nat.pred) ha.comp.snd.fst.snd).congr
      (here_all (row_pos ¡(ev_not.mpr h) a.view).symm)

theorem Paid.dashed [SlotExecAPI] [InstantAPI] [AlignAPI]
    (sk : Std YY k) (ha : Paid W a) {v : Vars (Slots θ)} (cv : Comp Hi W v) :
    CompW Hi W (dash k a v) := by
  by_cases h : Ev (k = 0)
  · exact (CPU.Low.CompW.C (ha.rateK.mat_mul ha.view.J)).congr
      (here_all (dash_zero ¡h _ _).symm)
  · exact ((patch_paid ha.turf.std (sk.map Nat.pred) cv.snd).add
      (mill ha.comp.fst (ha.row sk))).congr
      (here_all (dash_pos ¡(ev_not.mpr h) _ _).symm)

end

omit [Session] in
private theorem fd_coeff {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → Word} {x : E} (d : ContDiffAt ℝ ∞ f x) (v : E) (m : Mono) :
    fderiv ℝ (fun a => (f a).coeff m) x v = (fderiv ℝ f x v).coeff m := by
  have h := ((WOp.coeffL m).hasFDerivAt.comp x
    (d.differentiableAt (by simp)).hasFDerivAt).fderiv
  exact DFunLike.congr_fun h v

/-- Inductive step on paid rows. -/
def RowPaid (W : Work) (θ : Hy Turf) (k : Hy ℕ) : Prop :=
  ∀ a : Vars (LensK θ k), Paid W a → Comp Hi W (velocity k a)

namespace Paid

variable [ViewExec] [SlotExecAPI] [InstantAPI] [AlignAPI] [TransportAPI]
    (sk : Std YY k) (ih : RowPaid W θ k)

include sk ih

private theorem fd_dash {a : Vars (LensK θ k)} (ha : Paid W a) {v : Vars (LensK θ k)}
    (cv : Comp Hi W v) :
    CompW Hi W (fderiv ℝ (fun b => dash k b (velocity k b)) a v) := by
  let f : Family (LensK θ k → Word) := fun b => dash k b (velocity k b)
  have d : Ev (∀ x, x.Fine → ContDiffAt ℝ ∞ f x) :=
    filter_all _ => fun _ h => cd_dash ¡ha.turf.valid h (Lathe.cd_vel ¡ha.turf.valid h)
  constructor
  · intro _ w
    exact (ha.turf.std.map₂ sk widthK).of_le
      (.of_forall (depth_fd (fun _ => depth_dash ..) _))
  · intro m sm
    let g : Family (LensK θ k → Mat 10 2) := fun x => (f x).coeff m
    have s : VStdFun YY g := ((ha.turf.std.map₂ sk Prod.mk).map₂ sm Prod.mk).vMap_fun
      (fun p (x : LensK p.1.1 p.1.2) => (dash p.1.2 x (velocity p.1.2 x)).coeff p.2)
    have cg := diff s
      (filter_all _ => fun _ h => WOp.contDiffAt_coeff ((¡d) _ h) m)
      (fun y cy hy =>
        let p : Paid W y := ⟨ha.turf,ha.std,hy,cy⟩
        (p.dashed sk (ih _ p)).coeff m)
      ha.comp ha.warm cv
    exact cg.congr (here_all fd_coeff ((¡d) _ ¿ha.here) _ _)

variable {a : Vars (LensK θ (k+1))} (ha : Paid W a)
include ha

omit ih [ViewExec] [SlotExecAPI] [InstantAPI] [AlignAPI] [TransportAPI] in
theorem previous : Paid W (prev a) :=
  ha.low (ha.turf.std.map₂ sk D) (Nat.le_succ _)

private theorem twice : CompW Hi W (second (velocity k) a) := by
  have b := ha.previous sk
  have v := ih _ b
  have t := ha.step (n:=D θ k) v
  have q := (b.fd_dash sk ih t).add (mill ha.comp.fst (b.dashed sk v))
  exact q

variable [SymbolPaid]

theorem payDebt : CompW Hi W (debt (velocity k) a) := by
  have b := ha.previous sk
  have s := b.symbolPaid sk
  have d := (((s 0).mul (b.row sk)).add ((s 1).mul (b.dashed sk (ih _ b)))).add
    ((s 2).mul (ha.twice sk ih))
  exact d

end Paid

private def symb {θ : Turf} (i : Option (CorrKey θ)) : Mono :=
  i.elim 0 fun m => m.2

omit [Session] in
private theorem symb_std {i : Family (Option (CorrKey θ))} (s : Std YY θ) :
    Std YY (symb i) :=
  (s.map (fun θ => Set.range (symb (θ:=θ)))).of_mem_finite
    (.of_forall (Set.finite_range _)) (.of_forall (Set.mem_range_self i))

section
variable [ViewExec] [SlotExecAPI] [InstantAPI] [AlignAPI] [TransportAPI] [SymbolPaid]

set_option backward.isDefEq.respectTransparency.types false in
theorem successor (sk : Std YY k) (ih : RowPaid W θ k) : RowPaid W θ (k+1) := by
  intro a ha
  have v := ih _ (ha.previous sk)
  simp only [velocity]
  refine .prod v.fst (.prod v.snd.fst (.pi_option (d:=0) fun i => ?_))
  let r : Var Rates := a.r
  let m : Hy Mono := symb i
  have X : Comp Hi W (Matrix.of (i.elim 0 a.q.wave.2)) :=
    ha.comp.snd.fst.snd.snd.app_option i .zero
  have Y := v.snd.snd.app_option i .zero
  by_cases h : Ev (i.elim False (fun i => i.1.val = k))
  · have sm : Std YY m := symb_std ha.turf.std
    have cr : Comp Hi W r := ha.comp.fst
    have g := cr.speed.gain (sm.mono (Hi).early.le)
    have Z : Comp Hi W
        (diag (rate a) a.r m (Matrix.of (i.elim 0 a.q.wave.2)) - (debt (velocity k) a).coeff m) :=
      ((ha.rateK.mat_mul X).sub ((g.smul X).add (X.mat_mul (spin cr)))).sub
        ((ha.payDebt sk ih).coeff m)
    have Z' : Comp Hi W (E:=Fin 10 → Fin 2 → ℝ)
        (diag (rate a) a.r m (Matrix.of (i.elim 0 a.q.wave.2)) - (debt (velocity k) a).coeff m) := Z
    exact Z'.congr (here_all by
      dsimp only [advance, m]
      have hi := (¡h)
      generalize i = o at hi ⊢
      cases o with
      | none => contradiction
      | some j =>
        change j.1.val = _ at hi
        simp only [Option.elim, ite_eq_left hi]
        rfl)
  · exact Y.congr (here_all by
      dsimp only [advance]
      have hi := (¡(ev_not.mpr h))
      generalize i = o at hi ⊢
      cases o with
      | none => rfl
      | some j =>
        change ¬ j.1.val = _ at hi
        simp only [Option.elim, ite_eq_right hi]
        rfl)

end

/-! ### External induction on row

Keep a fixed ambient `Readout` to use the `Local` machinery without
dependent binders under the induction index. This read can be truncated
at D θ k when k ≤ N θ, and conversely any LensK at such a k can
be padded into a full read.
-/

private def FloorPaid (W : Work) (θ : Hy Turf) (k : Hy ℕ) : Prop :=
  Ev (k ≤ N θ) → ∀ a : Vars (Readout θ), Comp Hi W a →
    (∀ [Point], Active W → VWarm YY Lens.Fine a) →
    Comp Hi W (velocity k (resize (D θ k) a))

private theorem floor_local : Local YY (FloorPaid W θ) := by
  unfold FloorPaid
  show_local

private theorem raised (h : FloorPaid W θ k) (hk : Ev (k ≤ N θ)) : RowPaid W θ k := by
  intro a ha
  have r := ha.resized (ha.turf.std.map depth)
  exact (h hk _ r.comp r.warm.atPt).congr (here_all by
    have d := depth_le ¡ha.turf.valid ¡hk
    dsimp only
    rw [resize_low _ d,low_resize])

private theorem lowered (s : GoodTurf θ) (sk : Std YY k)
    (h : Ev (k ≤ N θ) → RowPaid W θ k) : FloorPaid W θ k := by
  intro hk a ca wa
  have r : Paid W a := ⟨s,s.std.map depth,⟨wa⟩,ca⟩
  exact h hk _ (r.resized (s.std.map₂ sk D))

variable [ViewExec] [SlotExecAPI] [InstantAPI] [AlignAPI] [TransportAPI] [SymbolPaid]

private theorem all_paid (s : GoodTurf θ) (sk : Std YY k) : FloorPaid W θ k :=
  floor_local.induction
    (lowered s (.const _) (fun _ _ ha => ha.velocityZero))
    (fun _ sn ih => lowered s (sn.map _) (fun hn =>
      successor sn (raised ih (hn.mono fun h => (Nat.le_succ _).trans h)))) _ sk

omit [Session] in
theorem cookExec [Engine] [Built] : CookExec where
  field {_ W θ} s {a} ca wa :=
    (all_paid s (s.std.map N) (.of_forall le_rfl) a ca wa).congr (here_all by
      have d := depth_le ¡s.valid le_rfl
      dsimp only
      rw [resize_low _ d, Built.cook, Lathe.full, dite_eq_left d])

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Cusp.SlotDesk.Ledger.cookExec

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cusp.SlotDesk.Ledger

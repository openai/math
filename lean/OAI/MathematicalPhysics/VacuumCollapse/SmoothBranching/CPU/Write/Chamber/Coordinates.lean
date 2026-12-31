module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Write.Chamber.Arena
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Write.TonesAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Feas.ExecPoly
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix

/-!
# Writing coordinates

Cr–Cs. Inverting the interaction coordinate map to polynomial accuracy
with a Picard iteration on a patch. Angular adjustment and its
linearization, using the regular map of the first three socket phases
and V.

Implementation part of `ArenaAPI`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Write.Chamber

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped VacuumCollapse.Extensions.Matrix Ultra.Grow Ultra.UPar

open Ultra Code Stab Param Cal Feas EAlg WJ Low Bridge
open Ultra.Budget (level)
open scoped Matrix Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise

sb_fix_matrix

open Quad

variable [Built] [Device] [WriterMap] [Cal.Program] [Ribbons] [Bench] [Stock] [Colors] [Annual]
variable [Playback] [RedRead]

/-! ## Coordinate data -/

/-- Change to mark-scale variables. The ray's dilation varies with time. -/
def flight : Hy (ℤ → V 4 → V 4) :=
  fun k x => tx (x 0) ((rates (cal.labelStack k)).dil (x 0) * sp x)

/-- In short range, from the ray coordinates to interaction coordinates. -/
def scope : Hy (ℤ → Lane → V 4 → V 4) :=
  fun k l x => tvy k l (slot k l (flight k x))

/-- Fixed scaling from the destination stack variables to mark-scale variables. -/
def shrink : Hy (ℤ → Lane → V 4 → V 4) :=
  fun k l x => tx (x 0) ((stackDil k l)⁻¹ * sp x)

/-- Picard inverse for `back`; Taylor polynomial after the linear scaling
for `zoom`. -/
@[instance_reducible] def arenaData : Arena where
  back k l := PB.back (tvy k l) (dx (tvy k l)) quadOrder
  zoom k l := Taylor.cut quadOrder (scope k l) ∘ shrink k l

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.CPU.Write.Chamber.arenaData
attribute [local instance] arenaData

/-- Socket phase pair read in interaction coordinates through the inverse,
multiplied by the shear. -/
def glance : Hy (ℤ → Lane → V 4 → V 2) :=
  fun k l p => inject k l (socket (uv k l (back k l p)))

@[instance_reducible] def angularData : Angular where
  shear k l := cl.symm (inject k l)
  offset k l t := glance k l (tx t 0)

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.CPU.Write.Chamber.angularData
attribute [local instance] angularData

-- Common contexts as in Arena.

set_option linter.unusedSectionVars false

lemma shear_apply [UIdx] (k : ℤ) (l : Lane) (y : V 2) :
    shear k l *ᵥ y = inject k l y :=
  DFunLike.congr_fun (cl.apply_symm_apply (inject k l)) y

lemma pair [UIdx] (k : ℤ) (l : Lane) (p : V 4) :
    socket (uv k l (back k l p)) = ![sendU k l 1 p, sendU k l 2 p] := by
  funext i
  fin_cases i <;> rfl

lemma glance_eq [UIdx] (k : ℤ) (l : Lane) (p : V 4) :
    glance k l p = shear k l *ᵥ ![sendU k l 1 p, sendU k l 2 p] := by
  rw [glance, shear_apply, pair]

lemma ray_eq [UIdx] (k : ℤ) (l : Lane) (p : V 4) :
    rayOffset k l p = glance k l p - glance k l (tx (p 0) 0) := by
  rw [rayOffset, ← glance_eq]; rfl

local notation "YB" => level YY

lemma det_lim {n : ℕ} {M : Hy (Mat n n)} (h : ‖M‖ ≲[YB] 1) :
    M.det ≲[YB] 1 := by
  have d : ‖M.det‖ ≲[YB] 1 := limited_map h continuous_id.matrix_det
  simp only [Real.norm_eq_abs] at d
  ugrow [d]

lemma poly_sub [Scale] {ι E : Type} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : Hy ((ι → ℝ) → E)} {A : Hy ℝ}
    (hf : PolyBound 1241 YB f A) : PolyBound 1241 sub f A :=
  hf.mono_budget level_le_sub sub_power

lemma patch_tiny [Scale] [Fact Scale.Ok] {p : Hy (V 4)} (hp : Patch p) :
    ‖p‖ ≺[sub] 1 :=
  hp.strict (.const zero_lt_one) (by upar) (by upar) (.const _)

variable [WriterOK] [AnnualOK] [ColorsOK] [MarkReady] [CanvasOK]

section
variable [Scale] [Fact Scale.Ok] {k : Hy ℤ} {l : Hy Lane} (j : Job k l)
include j

/-! ## Picard -/

lemma back_poly : PolyBound 1241 YB (back k l) 1 :=
  (regular j).invY.bound qstd

lemma back_zero : Ev (back k l 0 = 0) :=
  (tvy_zero j).mono fun h => PB.back_zero _ h _

lemma left {x : Hy (V 4)} (hx : Patch x) : Cost (200 * A) (back k l (tvy k l x) - x) :=
  ((regular j).inv.err_left qstd (patch_lim hx) .rfl).trans (plenty hx).real

lemma right {p : Hy (V 4)} (hp : Patch p) : Cost (200 * A) (tvy k l (back k l p) - p) :=
  ((regular j).inv.err_right qstd (patch_lim hp) .rfl).trans (plenty hp).real

lemma send_poly (i : Fin 4) : PolyBound 1241 YB (sendU k l i) 1 :=
  (U_poly j i).comp (back_poly j)

/-! ## Shear -/

lemma shear_lim : ‖shear k l‖ ≲[YB] 1 :=
  limited_map (inject_lim j) cl.symm.continuous

lemma shear_det : (shear k l).det ≐[YB] 1 := by
  have h := det_lim (shear_lim j)
  have g := det_lim (limited_map (readout_lim j) cl.symm.continuous)
  have e : Ev ((shear k l).det * (cl.symm (readout k l)).det = 1) := by
    filter_upwards [launch j] with _ d
    have m : shear k l * cl.symm (readout k l) = 1 := by
      apply Matrix.ext_of_mulVec_single; intro i
      rw [← Matrix.mulVec_mulVec, shear_apply, ← cl_apply, cl.apply_symm_apply, d,
        Matrix.one_mulVec]
    rw [← Matrix.det_mul, m, Matrix.det_one]
  ugrow [h, g, e]

lemma glance_poly : PolyBound 1241 YB (glance k l) 1 :=
  (((uv_poly j).comp (back_poly j)).map socket).clm_one (inject_lim j)

lemma glance_zero : Ev (glance k l 0 = 0) := by
  filter_upwards [back_zero j, uv_zero j] with _ b u
  rw [glance, b, u, map_zero, map_zero]

lemma offset_poly : PolyBound 1241 YB (fun t : Unit → ℝ => offset k l (t ())) 1 :=
  (glance_poly j).comp ((((PolyBound.id power).apply ()).prodMk (.zero power)).map
    (txCLE 3).toContinuousLinearMap)

lemma d_back : Ev (fderiv ℝ (back k l) 0 = dx (tvy k l)) :=
  (regular j).inv.deriv qpos

lemma d_glance : Ev (∀ y, fderiv ℝ (glance k l) 0 (aim y) = y) := by
  filter_upwards [poly_diff (back_poly j), poly_diff (uv_poly j), back_zero j, d_back j,
    launch j] with _ db du z d ok y
  have h : HasFDerivAt (uv k l) (fderiv ℝ (uv k l) 0) (back k l 0) := z.symm ▸ du.hasFDerivAt
  have b : HasFDerivAt (back k l) (dx (tvy k l)) 0 := d ▸ db.hasFDerivAt
  exact (DFunLike.congr_fun ((inject k l).hasFDerivAt.comp _
    (socket.hasFDerivAt.comp _ (h.comp _ b))).fderiv _).trans (ok y)

lemma d_glance_lim : ‖fderiv ℝ (glance k l) 0‖ ≲[sub] 1 :=
  (JetAt.fderiv (k := 0) ((poly_sub (glance_poly j)).jet (PB.zero _) _)).val

omit j in
lemma radius (p : Hy (V 4)) :
    ‖p‖ ≐[sub] |p 0| + |p 1| + ‖sp (sp p)‖ := by
  constructor
  · have e : Ev (‖p‖ = max |p 0| (max |p 1| ‖sp (sp p)‖)) := by
      apply Filter.Eventually.of_forall
      intro
      conv => lhs; rw [← tx_sp p, ← tx_sp (sp p), norm_tx, norm_tx]
      rfl
    refine (Budget.Bound.of_ev_eq e).trans (.max ?_ (.max ?_ ?_)) <;> ugrow []
  · exact .add (.add (project .rfl 0).abs (project .rfl 1).abs)
      (PB.map_one (L := angle) (.const _) .rfl)

omit j in
lemma center_size (p : Hy (V 4)) :
    ‖tx (n := 3) (p 0) 0‖ ≲[sub] |p 0| := by
  simp only [norm_tx, Real.norm_eq_abs, norm_zero]
  exact Budget.Bound.rfl.max .zero

lemma ray {p : Hy (V 4)} (hp : Patch p) :
    ‖rayOffset k l p - sp (sp p)‖ ≲[sub]
      |p 1| + ‖sp (sp p)‖^2 + |p 0| * ‖sp (sp p)‖ := by
  have h := (poly_sub (glance_poly j)).increment_zero (patch_lim hp) .rfl
    ((center_size p).trans ((project (x := p) .rfl 0).abs))
  have e (p : V 4) : p - tx (p 0) 0 = tx 0 (tx (p 1) (sp (sp p))) := by
    change _ = tx 0 (tx (sp p 0) _)
    rw [tx_sp, sub_eq_iff_eq_add, ← tx_add, zero_add, add_zero, tx_sp]
  simp only [e, one_mul, norm_tx, norm_zero, Real.norm_eq_abs] at h
  have v : ‖tx 0 (tx (p 1) (0 : V 2))‖ ≲[sub] |p 1| := by
    simp only [norm_tx, norm_zero, Real.norm_eq_abs]
    exact Budget.Bound.zero.max (.max .rfl .zero)
  have b := PB.map_one (d_glance_lim j) v
  refine PB.congr (PB.add (h.trans ?_) (b.trans ?_)) ?_
  · have b : max 0 (max |p 1| ‖sp (sp p)‖) ≲[sub] |p 1| + ‖sp (sp p)‖ := by
      refine .max .zero (.max ?_ ?_) <;> ugrow []
    ugrow [b, radius p, patch_lim hp]
  · ugrow []
  · filter_upwards [d_glance j] with _ d
    have e : tx 0 (tx (p 1) (sp (sp p))) =
        aim (sp (sp p)) + tx 0 (tx (p 1) 0) := by
      change _ = tx 0 (tx 0 (sp (sp p))) + _
      rw [← tx_add, ← tx_add, zero_add, zero_add, add_zero]
    rw [ray_eq, e, map_add, d, ← sub_sub, sub_add_cancel]

lemma by_sockets {p : Hy (V 4)} (hp : Patch p) :
    ‖p‖ ≲[sub] |sendU k l 1 p| + |sendU k l 2 p| + |p 0| + |p 1| := by
  have g : ‖glance k l p‖ ≲[sub] |sendU k l 1 p| + |sendU k l 2 p| := by
    apply PB.map_one ((inject_lim j).mono level_le_sub)
    simp only [pair]
    refine PB.le .rfl (.of_forall ?_)
    intro
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro i; fin_cases i
    · exact le_add_of_nonneg_right (abs_nonneg _)
    · exact le_add_of_nonneg_left (abs_nonneg _)
  have b : ‖glance k l (tx (p 0) 0)‖ ≲[sub] |p 0| :=
    ((poly_sub (glance_poly j)).lip_zero (glance_zero j)
      ((center_size p).trans (project (patch_lim hp) 0).abs)).trans (center_size p)
  have e : Ev (‖sp (sp p)‖ ≤ ‖glance k l p‖ + ‖glance k l (tx (p 0) 0)‖ +
      ‖rayOffset k l p - sp (sp p)‖) := by
    apply Filter.Eventually.of_forall
    intro
    conv => lhs; rw [← sub_sub_cancel (rayOffset k l p) (sp (sp p))]
    rw [ray_eq]
    exact (norm_sub_le ..).trans (add_le_add_left (norm_sub_le ..) _)
  ugrow [g, b, e, ray j hp, radius p, patch_tiny hp]

end

theorem angular_ok : AngularOK where
  shear_lim j :=
    letI : Fact Scale.Ok := ⟨j.year.ok⟩
    shear_lim j
  shear_det j :=
    letI : Fact Scale.Ok := ⟨j.year.ok⟩
    shear_det j
  offset_poly j := by
    have : Fact Scale.Ok := ⟨j.year.ok⟩
    obtain ⟨_, hd, h⟩ := (offset_poly j).degree
    filter_upwards [hd.lt_giant (Nat.lt_succ_self _), h] with _ d p using p.mono d.le
  offset_bound j t ht := by
    have : Fact Scale.Ok := ⟨j.year.ok⟩
    apply (poly_sub (glance_poly j)).val
    simp only [norm_tx, Real.norm_eq_abs, norm_zero]
    exact ht.abs.max .zero

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.CPU.Write.Chamber.angular_ok
/-! ## Execution -/

section
variable [Session] {W : Work}

local notation "run" => Comp (plan Precision.low) W

lemma tx_comp {n : ℕ} {t : Var ℝ} {x : Var (V n)} (ht : run t) (hx : run x) :
    run (tx t x) :=
  Comp.pi_fixed (Fin.cases ht (fun i => hx.app i))

lemma sp_comp {n : ℕ} {x : Var (V (n+1))} (hx : run x) : run (sp x) :=
  Comp.pi_fixed fun i => hx.app i.succ

variable {x : Var (V 4)} {f : Var (V 4 → V 4)}

lemma pd_comp (hp : ∀ [Point], Active W → PolyBound 1241 sub f 1)
    (hf : ∀ {y : Var (V 4)}, run y → run (f y)) (hx : run x) (i : Fin 4) :
    run (pd i f x) := by
  have hn : Std TicketLvl (giant 1242) := (std_giant (by decide)).mono (by decide)
  refine (Comp.coeff (p := fun y => f (x + y)) hn ?_ ?_ {i}).congr ?_
  · refine Here.of fun a => ?_
    obtain ⟨_, hd, he⟩ := (hp a).degree
    filter_upwards [hd.lt_giant (Nat.lt_succ_self _), he] with _ d p
    exact (p.mono d.le).translate _
  · intro m h
    refine hf (hx.add (Comp.pi_fixed fun j => Comp.nat_std (hn.of_le ?_)))
    exact h.mono fun hh => (Multiset.count_le_card ..).trans hh
  · exact here_all by dsimp only; rw [Taylor.coeff_translate, Multiset.toList_singleton]; rfl

structure Runs (W : Work) (f : Var (V 4 → V 4)) : Prop where
  reg : ∀ [Point], Active W → RegularMap f
  eval {x : Var (V 4)} : Comp (plan .low) W x → Comp (plan .low) W (f x)

namespace Runs
open scoped Ultra.LocalTactic
variable (h : Runs W f)
include h

lemma matrix : run (jacmat f 0) :=
  .matrix_fixed fun i j =>
    (pd_comp (fun a => poly_sub (h.reg a).polynomial) h.eval .zero j).app i

lemma apply (hx : run x) : run (fderiv ℝ f 0 x) :=
  (h.matrix.mulVec hx).congr (here_all jacmat_mulVec ..)

lemma dx_comp (hx : run x) : run (dx f x) :=
  (h.matrix.mat_inv fun a => by
    simp only [Real.norm_eq_abs]
    ugrow [(h.reg a).det, level_le_sub, Precision.low.sub_le]).mulVec hx

lemma picard (hx : run x) : run (PB.back f (dx f) quadOrder x) := by
  have loc : Local (plan .low).k (fun n : Hy ℕ => run (PB.back f (dx f) n x)) := by
    show_local
  have s : Std ReaderLvl quadOrder := qstd.mono (by decide)
  exact loc.induction .zero (fun _ _ ih => ih.add (h.dx_comp (hx.sub (h.eval ih)))) _ s

end Runs

variable [AnnualExec]
variable {k : Var ℤ} {b : Hy Bool} {s : Hy ℕ} (j : WriteHere W k b s)
variable {l : Hy Lane} (hl : Ev (l ∈ active))
include j hl

lemma canvas_comp (hx : run x) :
    Canvas.CompAt (plan .low) W (jobCanvas k l) x := by
  have h : Trial.Feasible .low W (actual (cal.label (cal.write k))) := by
    simp only [label]; exact feasible j
  have c := CanvasOK.comp ((work_gate j hl).mono fun g => (circuit.mem_writes.mp g).1) h hx
  have e : Here W (scene (writeGate b (s,l)) (cal.write k) = jobCanvas k l) :=
    (j.gate (l := l)).map (by intro _ _ g; rw [scene, label, ← g]; rfl)
  exact
    { U := fun i => (c.U i).congr (e.map (congrArg fun w : Canvas => w.U i x))
      T := c.T.congr (e.map (congrArg fun w : Canvas => w.T x))
      V := c.V.congr (e.map (congrArg fun w : Canvas => w.V x))
      Y := c.Y.congr (e.map (congrArg fun w : Canvas => w.Y x))
      B := c.B.congr (e.map (congrArg fun w : Canvas => w.B x)) }

lemma tvy_comp : Runs W (tvy k l) where
  reg a :=
    letI : Fact Scale.Ok := ⟨session_ok⟩
    regular (j.job hl a)
  eval hx :=
    let c := canvas_comp j hl hx
    tx_comp c.T (tx_comp c.V c.Y)

lemma back_comp (hx : run x) : run (back k l x) :=
  (tvy_comp j hl).picard hx

lemma send_comp (i : Fin 4) (hx : run x) : run (sendU k l i x) :=
  (canvas_comp j hl (back_comp j hl hx)).U i

lemma uv_comp : Runs W (uv k l) where
  reg a :=
    letI : Fact Scale.Ok := ⟨session_ok⟩
    regular_uv (j.job hl a)
  eval hx := by
    have c := canvas_comp j hl hx
    refine Comp.pi_fixed fun i => ?_
    dsimp only [uv]
    by_cases e : i = 3
    · simp only [e, Function.update_self]
      exact c.V
    · simp only [Function.update_of_ne e]
      exact c.U i

lemma inject_comp {y : Var (V 2)} (hy : run y) : run (inject k l y) := by
  have s : run (send y) := by
    refine Comp.pi_fixed fun i => ?_
    fin_cases i
    · exact Comp.zero
    · exact hy.app 0
    · exact hy.app 1
    · exact Comp.zero
  exact sp_comp (sp_comp ((tvy_comp j hl).apply ((uv_comp j hl).dx_comp s)))

lemma shear_comp : run (shear k l) := by
  refine Comp.matrix_fixed fun i r => ?_
  have c : run (Pi.single r 1 : Var (V 2)) := by
    refine Comp.pi_fixed fun z => ?_
    by_cases e : z = r
    · simp only [e, Pi.single_eq_same]; exact Comp.one
    · simp only [Pi.single_eq_of_ne e]; exact Comp.zero
  refine ((inject_comp j hl c).app i).congr ?_
  simp only [← shear_apply, Matrix.mulVec_single_one]
  exact here_all rfl

lemma offset_comp {t : Var ℝ} (ht : run t) : run (offset k l t) := by
  have u := (uv_comp j hl).eval (back_comp j hl (tx_comp ht .zero))
  apply inject_comp j hl
  exact Comp.pi_fixed fun i => u.app (i.castSucc.succ)

end

theorem angular_exec [AnnualExec] : AngularExec where
  shear_comp j hl := shear_comp j hl
  offset_comp j hl := offset_comp j hl

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.CPU.Write.Chamber.angular_exec

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Write.Chamber

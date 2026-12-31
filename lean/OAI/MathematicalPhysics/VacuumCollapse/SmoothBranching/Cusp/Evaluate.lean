module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cusp.ExecAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Frame.ExecAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPULowWComp
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Feas.ExecFD
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Taylor.DualRat
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Feas.ExecElementary
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Param.CalTurfArith

/-!
# Finite execution of playback

Word coefficients are accessible even at low precision: correction slots,
lift (and derivative), commutator. At high precision we can also differentiate
the messages, run dilation and rotation and sum over pages.

Truncation here is at precision-standard multiples of the plan index:
long enough for closure to give exact Comp, short enough that every
dilation used in the computation has moderate entries.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cusp.Evaluate

set_option autoImplicit false
@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix FilterAll Ultra.Grow Ultra.UPar

open SmoothBranching.Frame Weyl EAlg Ultra Feas CPU
open Param (YY ReaderLvl)
open Ultra.Budget (level)
open scoped ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise
open scoped FastInstances.Normed Cusp.Fast Weyl.Fast Weyl.Fast
sb_fix_matrix

variable {W : Work}

local notation "hi" => plan Precision.high

/-! ## Act on a profile -/

section
variable {n : Type} [Fintype n]

lemma spell (u : Multi) :
    ∃ l : List (Fin 3), l.length = u.size ∧ ∀ f : Profile n, pds l f = (Dp u f : V 3 → _) := by
  induction u using Multi.induction with
  | zero => exact ⟨[], by simp, by intro f; rw [Dp_zero]; rfl⟩
  | step u i ih =>
    obtain ⟨l, len, h⟩ := ih
    refine ⟨i :: l, by simp [len], fun f => ?_⟩
    change pd i (pds l f) = _
    rw [add_comm, Dp_add, Dp_unit, h]
    exact funext fun _ => (D1_apply ..).symm

lemma read_Dp [Session] {u : Hy Multi} (hu : Std YY u)
    {f : Var (Profile n)}
    (hf : ∀ x : Var (V 3), Comp hi W x → Comp hi W (f x))
    {k : Hy ℕ} (hk : Ev (u.size + 1 ≤ k))
    (hb : ∀ [Point], Active W → size k f ≲[(hi).poly] 1)
    {x : Var (V 3)} (hx : Comp hi W x) : Comp hi W (Dp u f x) := by
  choose list len H using spell (n := n)
  refine (Comp.pds_std (x := x) (fun y => f y) (hu.map list) ?_
    (fun _ hy _ => hf _ (hx.add hy))).congr (here_all congrFun (H ..) _)
  intro _ a y _
  refine JetAt.of_iter (.of_forall (f.smooth'.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top))) ?_
  intro j hj
  refine .trans (.of_le (.of_forall (norm_nonneg _)) ?_) (hb a)
  exact filter_all _ => by
    simpa using le_size k.zero_le ((¡hj).trans (by rw [len]; exact (¡hk))) f (x + y)

end

lemma room {r : Mono} {d : ℕ} (h : r.depth ≤ d) : (r.shift d).size + 1 ≤ 4 * d + 10 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (r.need_depth.trans h)
  rw [Mono.shift_more le_rfl]
  simp
  have := r.shift_depth
  omega

theorem make_act : ActExec where
  act {_ W m n _ _ d} sd {A} ha hac {f} hf hb {x} hx := by
    refine (Comp.sum_fixed_type (Mono.box d)
      ((sd.map (fun d => (Mono.box d).card)).mono (hi).early.le)
      (fun r => A.coeff r *ᵥ r.act (Dv d f) x) ?_).congr (here_all by
        dsimp only; rw [A.act_eq_sum_box _ ¿ha]; simp)
    intro r hr
    have b := hr.mono fun h => Mono.mem_box.mp h
    have sr := sd.of_mono_depth b
    have c : Comp hi W (Multi.eval r.p x) :=
      .product _ _ (fun i _ => (hx.app i).pow_std (sr.map (fun r => r.p i)))
    have j := read_Dp (sr.map₂ sd Mono.shift) (hf .rfl) (b.mono room) hb hx
    refine (hac r).mulVec ((c.smul j).congr ?_)
    exact here_all by dsimp only; rw [r.act_Dv (r.need_depth.trans ¡b), Xp_apply]

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Cusp.Evaluate.make_act

/-! ## Headers -/

def patch {θ : Turf} (q : WaveSlots θ) (j : ℕ) :=
  if h : j < N θ then q.correction ⟨j, h⟩ else 0

lemma paid_patch {P : Plan} {θ : Hy Turf} {q : Vars (WaveSlots θ)}
    (h : Comp P W q) (j : Hy ℕ) (m : Hy Mono) : Comp P W ((patch q j).coeff m) := by
  classical
  let i : Family (Option (CorrKey θ)) :=
    if h : j < N θ ∧ Used θ (j + 1) m then
      some ⟨⟨j, h.1⟩, ⟨m, (mem_allowed ..).mpr h.2.1⟩⟩
    else none
  have c : Comp P W (Matrix.of (i.elim 0 q.2)) := h.snd.app_option i .zero
  refine c.congr ?_
  exact here_all by
    dsimp only [i, patch]
    by_cases a : j < N θ
    · rw [dite_eq_left a]; split
      next u => exact (q.coeff_correction ⟨j, a⟩ ⟨m, (mem_allowed ..).mpr u.2.1⟩ u.2).symm
      next u => exact ((q.used_correction ⟨j, a⟩).eq_zero (r := m) (fun d => u ⟨a, d⟩)).symm
    · rw [dite_eq_right (mt And.left a), dite_eq_right a]; rfl

lemma paid_amend {P : Plan} {θ : Hy Turf} (s : Std P.stage θ)
    {q : Vars (WaveSlots θ)}
    (h : Comp P W q) (m : Hy Mono) : Comp P W (q.amend.coeff m) :=
  (Comp.sum_range_std (s.map N) (f := fun j => (patch q j).coeff m)
    (fun j _ => paid_patch h j m)).congr (here_all by
      simp only [WaveSlots.amend, WOp.coeff_sum,
        ← Fin.sum_univ_eq_sum_range, patch, dite_eq_left (Fin.isLt _)])

lemma paid_C {l n : Type} [Fintype l] [Fintype n] {P : Plan}
    {A : Var (Matrix l n ℝ)} (h : Comp P W A) (m : Hy Mono) :
    Comp P W ((WOp.C A).coeff m) :=
  (Low.CompW.single (.const 0) h).coeff m

variable [Session] {θ : Hy Turf}
section
variable {p : Precision} {w : Vars (View θ)}

structure Head (p : Precision) (W : Work) {θ : Hy Turf} (w : Vars (View θ)) : Prop where
  turf : GoodTurf θ
  warm : ∀ [Point], Active W → VWarm YY View.Fine w
  comp : Comp (plan p) W w

lemma stage (p : Precision) : YY ≤ (plan p).stage := (hi).early.le
lemma big [Point] (p : Precision) : level YY ≤ (plan p).poly :=
  (Budget.level_mono (stage p)).trans (plan p).stage_le_poly

namespace Head
variable (h : Head p W w)
include h

lemma std : Std (plan p).stage θ := h.turf.std.mono (stage p)

lemma wave : Comp (plan p) W w.q.wave := h.comp.snd.fst.snd

lemma j [ViewExec] : Comp (plan p) W w.J :=
  (ViewExec.view h.turf h.comp h.warm).J

lemma row [ViewExec] (k : Hy ℕ) (m : Hy Mono) :
    Comp (plan p) W ((w.row k).coeff m) := by
  by_cases hk : Ev (k = 0)
  · exact (paid_C h.j m).congr (here_all by dsimp only; rw [¡hk]; rfl)
  have e : Ev (k = k - 1 + 1) := (ev_not.mpr hk).mono fun h => by omega
  exact (paid_patch h.wave (k - 1) m).congr
    (here_all by dsimp only; nth_rw 2 [¡e]; rfl)

lemma center [ViewExec] (m : Hy Mono) :
    Comp (plan p) W (w.center.coeff m) :=
  (paid_C h.j m).add (paid_amend h.std h.wave m)

lemma fine : Here W w.Fine :=
  .of fun a => (h.warm a).ev (h.turf.std.vMap_pred (fun θ => View.Fine (θ := θ)))
    (.of_forall fun _ hf => hf.eventually)

-- Similar to the high precision argument of Ledger.diff (fixed target here).

lemma fd_small [TransportAPI] [ViewExec] {v : Vars (View θ)}
    (cv : Comp (plan p) W v) (sv : ∀ [Point], Active W → ‖v‖ ≲[level YY] 1) :
    Comp (plan p) W (fderiv ℝ View.J w v) := by
  have le := Budget.level_mono (stage p)
  have f [Point] (a : Active W) (y : Hy ℝ) (s : y ≺[level (plan p).stage] 1) :
      VWarm YY View.Fine (w + y • v) :=
    (h.warm a).perturb (by
      simp only [add_sub_cancel_left, norm_smul, Real.norm_eq_abs]; ugrow [s, le, (sv a)])
  refine (Comp.deriv (x := 0) (fun t => (w + t • v).J) ?_ ?_).congr ?_
  · intro _ a y sy
    simp only [zero_add]
    have i : VJet (level YY) 2 1 (fun t => w + t • v) y := by
      refine .add (.const (h.warm a).lim) ?_
      have id := (VJet.id (x := y) (by simp only [Real.norm_eq_abs]; ugrow [sy, le])).smul
        (.const (sv a)) (.const 2)
      simpa only [one_mul] using id
    refine ((i.comp_left ((f a y sy).vJet
      (h.turf.std.vMap_fun (fun θ => View.J (θ := θ))) (.const _) ?_)
      (.const _)).mono_budget (big p)).jetAt
    exact filter_all _ => fun _ hw =>
      ((TransportAPI.smooth ¡h.turf.valid hw).cd_J.of_le (WithTop.coe_le_coe.mpr le_top))
  · intro y cy sy
    simp only [zero_add]
    exact (ViewExec.view h.turf (h.comp.add (cy.smul cv)) (fun a => f a _ (sy a))).J
  · exact here_all ((TransportAPI.smooth ¡h.turf.valid ¿h.fine).cd_J.differentiableAt
      (by simp)).lineDeriv_eq_fderiv

lemma fd_J [TransportAPI] [ViewExec] {v : Vars (View θ)}
    (cv : Comp (plan p) W v) : Comp (plan p) W (fderiv ℝ View.J w v) := by
  obtain ⟨n, s, l⟩ := (modest_iff (P := plan p) (W := W) (x := ‖v‖)).mpr cv.bound_norm
  have t := Comp.step (P := plan p) (W := W) s
  refine ((t.inv fun _ => ((plan p).same_step s).2).smul
    (h.fd_small (t.smul cv) ?_)).congr ?_
  · intro _ a
    simp only [norm_smul, Real.norm_eq_abs]
    unfold Plan.step
    ugrow [l.ev a]
  · exact here_all by
      dsimp only
      rw [map_smul, inv_smul_smul₀ (¡((plan p).step_pos n)).ne']

end Head

omit [Session] in
lemma rat_opWeight {d : ℕ} (i : Mode d) : ∃ q : ℚ, (q : ℝ) = opWeight i := by
  cases i
  case ang m => exact ⟨(Taylor.fact m.val : ℚ)⁻¹, by simp [opWeight]⟩
  case spin => exact ⟨0, by simp [opWeight]⟩
  all_goals exact ⟨1, by simp [opWeight]⟩

lemma paid_weight {a : Hy ℕ} (s : Std (plan p).stage a) (i : Family (Mode a)) :
    Comp (plan p) W (opWeight i) := by
  choose q h using @rat_opWeight
  refine (Comp.rat_std (show Std (plan p).stage (q i) from ?_)).congr (here_all h i)
  exact (s.map (fun a => Set.range (@q a))).of_mem_finite
    (.of_forall (Set.finite_range _)) (.of_forall ⟨i, rfl⟩)

lemma paid_slot {n : Type} [Fintype n] [DecidableEq n] {a : Hy ℕ} (s : Std (plan p).stage a)
    {u : Vars (Slot a)} (cu : Comp (plan p) W u) (m : Hy Mono) :
    Comp (plan p) W ((opSlot n u).coeff m) := by
  let : ∀ [UIdx], Nonempty (Mode a) := ⟨.spin⟩
  simp only [opSlot, WOp.coeff_sum, WOp.coeff_smul, WOp.letter, WOp.coeff_single]
  refine Comp.sum_std _ (s.map (fun a => (Finset.univ (α := Mode a)).card)) _
    fun i _ => ((cu.app i).mul (paid_weight s i)).smul ?_
  by_cases h : Ev (opMode i = m)
  · exact Comp.mat_one.congr (here_all (ite_eq_left ¡h).symm)
  · exact Comp.zero.congr (here_all (ite_eq_right ¡(ev_not.mpr h)).symm)

namespace Head
open SmoothBranching.Extensions
variable (h : Head p W w)
include h

lemma frame : Comp (plan p) W w.frame := h.comp.snd.fst.fst
lemma rates : Comp (plan p) W w.r := h.comp.fst

lemma sep (f : ∀ t : Turf, View t → ℝ)
    (hf : ∀ (t : Turf) (x : View t), x.Fine → 0 < f t x ∧ ContinuousAt (f t) x)
    [Point] (a : Active W) : 1 ≲[(plan p).poly] f θ w := by
  have g := (h.warm a).limited (h.turf.std.vMap_fun (fun t x => (f t x)⁻¹))
    (.of_forall fun x hx => (hf _ x hx).2.inv₀ (hf _ x hx).1.ne')
  simp only [Real.norm_eq_abs] at g
  ugrow [g, (h.fine.ev a).mono (fun d => (hf _ _ d).1), big p]

lemma sep_c [Point] (a : Active W) : 1 ≲[(plan p).poly] w.frame.c :=
  h.sep (fun _ v => v.frame.c) (fun _ _ d => ⟨d.ok.c_pos,
    ((Slot.contDiff_c (k := 0)).comp contDiff_snd.fst.fst).continuous.continuousAt⟩) a

lemma sep_det [Point] (a : Active W) : 1 ≲[(plan p).poly] w.frame.A.det :=
  h.sep (fun _ v => v.frame.A.det) (fun _ _ d => ⟨d.ok.positive.det,
    ((Slot.contDiff_A (k := 0)).comp contDiff_snd.fst.fst).contDiffAt.matrix_det.continuousAt⟩) a

lemma sep_κ [Point] (a : Active W) : 1 ≲[(plan p).poly] w.r.κ :=
  h.sep (fun _ v => v.r.κ) (fun _ _ d => ⟨d.bright.valid.κ_pos,
    continuous_fst.fst.continuousAt⟩) a

lemma heat [Point] (a : Active W) :
    ‖w.r.speed‖ ≲[level YY] 1 ∧ w.r.m ≲[level YY] 1 := by
  refine ⟨(h.warm a).limited
    (h.turf.std.vMap_fun (fun t (v : View t) => v.r.speed))
    (.of_forall fun _ _ => ((Rates.contDiff_speed (k := 0)).comp
      contDiff_fst).continuous.continuousAt), ?_⟩
  have d := (h.warm a).limited (h.turf.std.vMap_fun (fun t (v : View t) => v.r.m))
    (.of_forall fun _ hv => ((Rates.contDiffAt_m (k := 0)
      hv.bright.valid.κ_pos.ne').comp _ contDiffAt_fst).continuousAt)
  simp only [Real.norm_eq_abs] at d
  ugrow [d]
end Head

open SmoothBranching.Taylor (node through dual)

omit [Session] in
lemma slot_span {P : Plan} {d : Hy ℕ} (sd : Std P.stage d) {f : Vars (Slot d)}
    (ang : ∀ x : Var (V 2), Comp P W x → Comp P W (f.P x))
    (c : Comp P W f.c) (b : Comp P W f.B) (a : Comp P W f.A) (spn : Comp P W f.spin) :
    Comp P W f := by
  let : ∀ [UIdx], Nonempty (Mode d) := ⟨.spin⟩
  refine Comp.pi fun i => ?_
  have through_std {m : Hy (Multiset (Fin 2))} (h : Ev (m ∈ through (Fin 2) d)) :
      Std P.stage m :=
    (sd.map (fun d => (through (Fin 2) d : Set (Multiset (Fin 2))))).of_mem_finite
      (.of_forall (Finset.finite_toSet _)) h
  have k : Ev ((∃ m, i = .ang m) ∨ i = .scale ∨ (∃ j, i = .move j) ∨
      (∃ j k, i = .mat j k) ∨ i = .spin) := by
    exact .of_forall (by intro; cases i <;> simp)
  rw [ev_or, ev_or, ev_or, ev_or] at k
  rcases k with e | e | e | e | e
  · let : ∀ [UIdx], Nonempty (through (Fin 2) d) := ⟨⟨0, by simp⟩⟩
    obtain ⟨m, e⟩ := ev_exists'.mp e
    have sm := through_std (.of_forall m.property)
    refine (Comp.sum_fixed_type _ (sd.map (fun d => (through (Fin 2) d).card))
      (fun t => dual d m t • f.P (node t)) ?_).congr ?_
    · intro t ht
      have st := through_std ht
      exact (Comp.rational_std
        ((sd.map₂ sm Prod.mk).map₂ st (fun z t => dual z.1 z.2 t))
        (filter_all _ => Taylor.dual_rat (Taylor.mem_through.mp ¡ht) m)).smul
        (ang _ (.pi_fixed fun j => .nat_std (st.map (·.count j))))
    · exact here_all by dsimp only; rw [¡e, ← f.poly_P.coeff_eq_sum, f.coeff_P]
  · exact c.congr (here_all by dsimp only; rw [¡e]; rfl)
  · obtain ⟨j, e⟩ := ev_exists'.mp e
    exact (b.app j).congr (here_all by dsimp only; rw [¡e]; rfl)
  · obtain ⟨j, e⟩ := ev_exists'.mp e
    obtain ⟨k, e⟩ := ev_exists'.mp e
    exact (a.entry j k).congr (here_all by dsimp only; rw [¡e]; rfl)
  · exact spn.congr (here_all by dsimp only; rw [¡e]; rfl)

namespace Head

variable [SlotExecAPI] (h : Head p W w)
include h

lemma pre {v : Vars (View θ)} (cv : Comp (plan p) W v) :
    Comp (plan p) W (w.pre v) := by
  have f : Comp (plan p) W v.frame := cv.snd.fst.fst
  have q := comp_slot h.turf.head h.frame
  have u := comp_slot h.turf.head f
  have inv := q.A.mat_inv (fun a => by simp only [Real.norm_eq_abs]; ugrow [h.sep_det a])
  have c : Comp (plan p) W w.frame.c := h.frame.app .scale
  refine slot_span (h.std.map Turf.a) ?_ ((f.app .scale).div c h.sep_c)
    (inv.mulVec u.B) (inv.mat_mul u.A) (f.app .spin)
  intro x cx
  have y : Comp (plan p) W (v.frame.y x) := u.B.add (u.A.mulVec cx)
  have d : Comp (plan p) W (w.frame.q x ⬝ᵥ v.frame.y x) :=
    .sum_univ _ fun i => ((q.q cx h.sep_det).app i).mul (y.app i)
  refine (((u.P cx).add d).div c h.sep_c).congr ?_
  exact here_all by
    have hθ := ¡h.turf.valid
    dsimp only
    rw [View.pre, w.frame.pre_P _ (by upar at hθ.tower)]

lemma dcenter [TransportAPI] [ViewExec]
    {v : Vars (View θ)} (cv : Comp (plan p) W v) (m : Hy Mono) :
    Comp (plan p) W ((w.dcenter v).coeff m) := by
  by_cases hm : Ev (m.depth ≤ width θ + θ.a + 2)
  · have sm := (h.std.map (fun θ => width θ + θ.a + 2)).of_mono_depth hm
    exact ((paid_C (h.fd_J cv) m).add
      (paid_amend h.std cv.snd.fst.snd m)).sub
      (Low.CompW.mul_coeff (h.std.map (fun θ => θ.a + 2)) (h.std.map width)
        (.of_all (depth_opSlot ..)) (.of_all w.depth_center)
        (fun j _ => paid_slot (h.std.map Turf.a) (h.pre cv) j)
        (fun j _ => h.center j) m sm)
  · exact Comp.zero.congr (here_all
      ((WOp.depth_le.mp (w.depth_dcenter v)).eq_zero ¡(ev_not.mpr hm)).symm)
end Head

omit [Session] in
theorem make_center [TransportAPI] [ViewExec] [SlotExecAPI] : CenterExec where
  row {_ _ _ _} s {_} cw hw := (Head.mk s hw cw).row
  center {_ _ _ _} s {_} cw hw := (Head.mk s hw cw).center
  dcenter {_ _ _ _} s {_} cw hw := (Head.mk s hw cw).dcenter

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Cusp.Evaluate.make_center

end

/-! ## Matching the tape truncation scale -/

section
variable [Point]

lemma log_base_idx : Ev (Real.log (hi).base = (hi).index * Real.log 2) :=
  .of_forall (by intro; simp [Model.base, Real.log_pow])

lemma amplify {x : Hy ℝ} (h : x ≲[level YY] (hi).index) :
    Real.exp x ≲[(hi).poly] 1 := by
  obtain ⟨C, s, _, b⟩ := Budget.bound_level_iff.mp h
  refine (Budget.bound_one _).mpr ((hi).huge.poly_ok_iff.mpr
    ⟨_, s.map (· / Real.log 2), ?_⟩)
  exact filter_all _ => by
    rw [Real.rpow_def_of_pos ¡(hi).huge.pos, abs_of_pos (Real.exp_pos _),
      Real.exp_le_exp, ¡log_base_idx, mul_assoc, mul_div_cancel₀ _ (Real.log_pos (by norm_num)).ne', mul_comm]
    exact le_trans (le_abs_self _) (by simpa using ¡b)

lemma past {P : Hy ℝ} (s : Std YY P) (hp : Ev (0 < P)) {m : Hy ℕ} (hm : ¬Std YY m) :
    Real.exp (- (0.001 * (↑(m * (hi).index) * P))) ≺[(hi).poly] 1 := by
  refine (hi).huge.strict_poly_iff.mpr (fun d sd => ?_)
  have e : Ev (Real.log 2 * d / (0.001 * P) < m) :=
    huge_natCast_iff.mpr hm _ (sd.map₂ s (fun d P => Real.log 2 * d / (0.001 * P)))
  exact filter_all _ => by
    rw [Real.rpow_def_of_pos ¡(hi).huge.pos, abs_of_pos (Real.exp_pos _),
      ← Real.exp_add, abs_one, Real.exp_lt_one_iff, ¡log_base_idx, add_neg_lt_iff_lt_add, zero_add]
    push_cast
    rw [mul_assoc]
    refine lt_of_lt_of_eq (mul_lt_mul_of_pos_left
      ((div_lt_iff₀ (by have := ¡hp; positivity)).mp ¡e) ¡(hi).huge_index.pos) ?_
    ring
end

open scoped Topology
section Tail
variable [Engine] [EmitAPI]
omit [Session]

def clipPlay (θ : Turf) (cut P : ℝ) (p : ℤ → Page) (z : V 4) (w : View θ) (n : ℕ) :=
  ∑ j ∈ Finset.Icc (-(n : ℤ)) n, flash θ cut (j * P) (p j) (z, w)

def Slop (θ : Turf) (cut P R C : ℝ) (w : View θ) :=
  ∀ p c, tape θ P 0 R p c → ∀ z : V 4, |z 0| ≤ P → ‖sp z‖ ≤ 0.6 → ∀ n : ℕ,
    ‖emit θ cut P p (z, w) - clipPlay θ cut P p z w n‖ ≤
     C * (c * Real.exp (- (0.001 * ((n : ℝ) * P))))

lemma near_slop (θ : Turf) (cut P R : ℝ) (v : View θ) :
    θ.Valid → 0 < P → 0 < R → v.Well cut → ∃ C, ∀ᶠ w in 𝓝 v, Slop θ cut P R C w := by
  intro h hp hr hv
  obtain ⟨K, n, well, comp⟩ := LocallyCompactSpace.local_compact_nhds v {w | w.Well cut} hv.eventually
  have reach : Reach θ 0 0.001 := ⟨by norm_num, le_rfl, by push_cast; upar at h.tower⟩
  obtain ⟨D, b⟩ := EmitAPI.bound h hp hr comp (fun _ hv => well hv) reach
  refine ⟨|D| * Real.exp (0.001 * P), ?_⟩
  filter_upwards [n] with w hw
  intro p c ht z hz hs n
  let I := Finset.Icc (-(n : ℤ)) n
  have nn := (tape_valid ..).nonneg ht
  let tail : ℤ → Page := p - ∑ j ∈ I, Pi.single j (p j)
  let q := c * Real.exp (- (0.001 * (n * P)))
  have qn : 0 ≤ q := by unfold q; positivity
  have ht' : tape θ P 0.001 R tail q := by
    intro j
    simp only [tail, Pi.sub_apply, Finset.sum_apply, Pi.single_apply, Finset.sum_ite_eq]
    by_cases hj : j ∈ I
    · simp only [hj, ↓reduceIte, sub_self]
      exact (Page.ink_valid ..).mono (Page.ink_valid ..).zero (by positivity)
    rw [ite_eq_right hj, sub_zero]
    refine (Page.ink_valid ..).mono (ht j) ?_
    rw [show q = c * _ from rfl, mul_assoc, ← Real.exp_add]
    have a : n ≤ |(j : ℝ)| := by
      rw [show I = Finset.Icc _ _ from rfl, Finset.mem_Icc] at hj
      exact_mod_cast (show (n : ℤ) ≤ |j| by rw [abs_eq_max_neg]; omega)
    rw [zero_mul]
    apply mul_le_mul_of_nonneg_left _ nn
    rw [Real.exp_le_exp, add_comm (-_), ← sub_eq_add_neg, sub_nonneg, abs_mul, abs_of_pos hp]
    gcongr
  have e : emit θ cut P tail (z, w) = emit θ cut P p (z, w) - clipPlay θ cut P p z w n := by
    simp only [tail, map_sub, map_sum, Pi.sub_apply, Finset.sum_apply]
    exact congrArg (_ - ·) (Finset.sum_congr rfl fun j _ =>
      emit_single h hp hr (ht j).1 hs (well hw) j)
  have g := b w hw z tail q ht' 0 le_rfl
  rw [norm_iteratedFDeriv_zero, e] at g
  refine le_trans g (mul_le_mul_of_nonneg_right
    (mul_le_mul (le_abs_self D) (by gcongr) (by positivity) (abs_nonneg _)) qn)

lemma slop (h : GoodTurf θ)
    {cut P R : Hy ℝ} (s : Std YY (cut, P, R)) (hp : Ev (0 < P)) (hr : Ev (0 < R))
    {w : Family (View θ)} (hw : VWarm YY (fun v => v.Well cut) w) :
    ∃ C : Hy ℝ, Std YY C ∧ Ev (Slop θ cut P R C w) := by
  choose! cost ok using near_slop
  obtain ⟨y, v, hy, d⟩ := hw
  have st := h.std.map₂ s Prod.mk
  have c := ((st.vMap_fun (fun b => cost b.1 b.2.1 b.2.2.1 b.2.2.2)).app v).std
  exact ⟨_, c, v.test d
    ((st.map₂ c Prod.mk).vMap_pred (fun b => Slop b.1.1 b.1.2.1 b.1.2.2.1 b.1.2.2.2 b.2))
    (filter_all _ => ok _ _ _ _ _ ¡h.valid ¡hp ¡hr ¡hy)⟩
end Tail

section
variable {cut P R : Hy ℝ}
/-! ## Emission -/

/-- A call with an accessible tape. -/
structure Visit {θ : Hy Turf} (cut P R : Hy ℝ) (W : Work) (w : Vars (View θ))
    (p : Var (ℤ → Page)) : Prop where
  turf : GoodTurf θ
  std : Std YY (cut, P, R)
  pos : Ev (0 < P)
  rad : Ev (0 < R)
  cutPaid : Comp hi W cut
  period : Comp hi W P
  paid : Comp hi W w
  warm : ∀ [Point], Active W → VWarm YY (fun v => v.Well cut) w
  tape : TapeAccess θ P R W p

namespace Visit
variable {w : Vars (View θ)} {p : Var (ℤ → Page)} (vst : Visit cut P R W w p)
include vst

lemma mono {U} (e : U ⊒[model] W) : Visit cut P R U w p :=
  {vst with
    cutPaid := vst.cutPaid.mono e, period := vst.period.mono e, paid := vst.paid.mono e
    warm := fun a => vst.warm (a.up e), tape := vst.tape.mono e}

lemma stdP : Std YY P := vst.std.map (fun z => z.2.1)

lemma head : Head .high W w :=
  ⟨vst.turf, fun a => (vst.warm a).mono (.of_forall fun _ h => h.toFine), vst.paid⟩

lemma well : Here W (w.Well cut) := .of fun a =>
    (vst.warm a).ev ((vst.turf.std.map₂ vst.std Prod.mk).vMap_pred
      (fun z (w : View z.1) => w.Well z.2.1))
      (.of_forall fun _ h => h.eventually)

lemma full : Here W (Fed θ P p) := .of fun a =>
    let ⟨_, ht, _⟩ := vst.tape.size a
    filter_all _ => fed ¡ht ¡vst.rad (by norm_num)

lemma shift {i : Var ℤ} (ci : Comp hi W (E := ℝ) i) :
    Visit cut P R W w (fun j => p (j + i)) := by
  refine {vst with tape := ⟨?_, ?_⟩}
  · intro U e j x cj
    exact vst.tape.access e (j + i) x ((cj.add (ci.mono e)).congr (here_all (Int.cast_add ..).symm))
  · intro _ a
    obtain ⟨c, h, g⟩ := vst.tape.size a
    exact ⟨c, filter_all _ => by simpa using tape_shift ¡h i, g⟩

lemma bound (j : Var ℤ) [Point] (a : Active W) :
    size (θ.S ^ 4) (p j) ≲[(hi).poly] 1 :=
  let ⟨_, h, g⟩ := vst.tape.size a
  .trans (.of_le (.of_forall (size_nonneg ..))
    (filter_all _ => by simpa using ((¡h) j).2)) g

lemma fits : Ev (width θ ≤ θ.L - θ.L / 2 ∧ 4 * (θ.L - θ.L / 2) + 10 + θ.L / 2 ≤ θ.S ^ 4) :=
  filter_all _ => by
    have h := ¡vst.turf.valid
    constructor
    · unfold width N
      have : 2 * (θ.B ^ 2 * (θ.B ^ 2 + 20)) ≤ θ.L := by upar at h.tower
      omega
    · have : 5 * θ.L + 10 ≤ θ.S ^ 4 := by upar at h.tower
      omega

lemma act [ActExec] {j : Var ℤ} (cj : Comp hi W (E := ℝ) j)
    {A : Var Word} (dep : Here W (A.depth ≤ width θ))
    (coeff : ∀ m : Hy Mono, Comp hi W (A.coeff m))
    {x : Var (V 3)} (cx : Comp hi W x) :
    Comp hi W (A.act (Dv θ.L (p j)) x) := by
  let f : Var Page := Dv (θ.L / 2) (p j)
  refine (ActExec.act (vst.turf.std.map (fun θ => θ.L - θ.L / 2))
    (here_all (¿dep).trans (¡vst.fits).1) coeff (f := f)
    (fun _ e y => vst.tape.access e j y (cj.mono e)) ?_ cx).congr ?_
  · intro _ a
    exact .trans (.of_le (.of_forall (size_nonneg ..)) (filter_all _ =>
      (size_Dv ..).trans (size_mono (¡vst.fits).2 _))) (vst.bound j a)
  · exact here_all by dsimp only [f]; rw [← Dv_add, Nat.sub_add_cancel (by omega)]

omit vst in
lemma sep {s : Hy ℝ} (hs : Std YY s) (hp : Here W (0 < s)) [Point] (a : Active W) :
    1 ≲[(hi).poly] s := by
  ugrow [(hs.map Inv.inv).level_bound, big .high, hp.ev a]

lemma paid_mask {x : Var (V 3)} (cx : Comp hi W x) : Comp hi W (mask cut x) :=
  .product _ _ (fun i _ =>
    (.smoothTransition (.sub .ofNat (.mul .ofNat
      (((cx.app i).div vst.cutPaid (sep (vst.std.map Prod.fst) (here_all (¿vst.well).pos))).pow 2)))))

omit vst in
lemma space {z : Var (V 4)} (cz : Comp hi W z) : Comp hi W (sp z) :=
  .pi_fixed (fun _ => cz.app _)

lemma dot [SlotExecAPI] [ActExec] [CenterExec]
    {j : Var ℤ} (cj : Comp hi W (E := ℝ) j) {z : Var (V 4)} (cz : Comp hi W z)
    (h : ∀ [Point], Active W → j * P - z 0 ≲[level YY] (hi).index) :
    Comp hi W (flash θ cut (j * P) (p j) (z, w)) := by
  have g := vst.head
  have hr := g.rates
  have cm := hr.m_rate g.sep_κ
  have cw : Low.CompW hi W w.center := .intro (vst.turf.std.map width)
    (.of_all w.depth_center)
    (fun m _ => CenterExec.center vst.turf vst.paid g.warm m)
  let t : Var ℝ := j * P - z 0
  have ct : Comp hi W t := (cj.mul vst.period).sub (cz.app 0)
  have e [Point] (a : Active W) (i : Fin 3) :
      t * w.r.speed i ≲[level YY] (hi).index := by
    have l : Ev (|w.r.speed i| ≤ ‖w.r.speed‖) := .of_forall (norm_le_pi_norm w.r.speed i)
    ugrow [l, (g.heat a).1, show t ≲[level YY] (hi).index from h a]
  have cv : Comp hi W (w.r.vol t) := by
    refine ((ct.mul (hr.speed.app 0)).mul cm.neg).exp ?_ |>.congr ?_
    · exact fun a => amplify (by ugrow [e a 0, (g.heat a).2])
    · exact here_all by
        simp only [Rates.vol, Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]; rfl
  have d := cw.moveIn hr ct (fun a => amplify (by
    simp only [norm_smul, Real.norm_eq_abs]
    ugrow [show t ≲[level YY] (hi).index from h a, (g.heat a).1]))
  have cy := (comp_slot vst.turf.head g.frame).inv (space cz) g.sep_c g.sep_det
  refine ((vst.paid_mask cy).mul cv).smul (vst.act cj
    (.of_all ((w.r.depth_moveIn ..).le.trans w.depth_center)) d.coeff ?_)
  exact .pi_fixed fun i =>
    (((ct.mul (hr.speed.app i)).exp fun a => amplify (e a i))).mul (cy.app i)

variable [Engine] [EmitAPI] [SlotExecAPI] [ActExec] [CenterExec]

lemma read {z : Var (V 4)} (cz : Comp hi W z)
    (hz : Here W (|z 0| ≤ P ∧ ‖sp z‖ ≤ 0.6)) :
    Comp hi W (emit θ cut P p (z, w)) := by
  refine Comp.lim (fun m => clipPlay θ cut P p z w (m * (hi).index)) ?_ ?_
  · intro m sm
    have n : Comp hi W (E := ℝ) ↑((m * (hi).index : ℕ) : ℤ) :=
      ((Comp.nat_std (sm.mono (hi).early.le)).mul Comp.index).congr
        (here_all by dsimp only; push_cast; rfl)
    refine Comp.sum_int_Icc (n.neg.congr (here_all (Int.cast_neg _).symm)) n _
      (fun _ e j cj b => (vst.mono e).dot cj (cz.mono e) ?_)
    intro _ a
    have q : Ev (|(j : ℝ)| ≤ m * (hi).index) :=
      filter_all _ => by exact_mod_cast abs_le.mpr (Finset.mem_Icc.mp ¡(b.ev a))
    ugrow [q, (hz.ev (a.up e)).left, (sm.map (fun n => (n : ℝ))).level_bound,
      vst.stdP.level_bound, (hi).huge_index.one_lt]
  · intro m _ hm _ a
    obtain ⟨C, s, sl⟩ := slop vst.turf vst.std vst.pos vst.rad (vst.warm a)
    obtain ⟨c, tp, b⟩ := vst.tape.size a
    have e : Ev (‖emit θ cut P p (z, w) - clipPlay θ cut P p z w (m * (hi).index)‖ ≤
        C * (c * Real.exp (-(0.001 * (((m * (hi).index : ℕ) : ℝ) * P))))) :=
      filter_all _ => (¡sl) _ _ ¡tp z (¡(hz.ev a)).1 (¡(hz.ev a)).2 _
    ugrow [e, past vst.stdP vst.pos hm, b, s.level_bound, big .high]

omit vst [Engine] [EmitAPI] [SlotExecAPI] [ActExec] [CenterExec] in
lemma grid_step {x : Var (V 3)} (cx : Comp hi W x) :
    ∃ n : Var (Micro.Λ 3), Comp hi W (Micro.grid n) ∧ Here W (‖x - Micro.grid n‖ ≤ 0.6) := by
  choose n c h using (fun i : Fin 3 => (cx.app i).round_int 0.6 (by norm_num))
  refine ⟨(fun i => n i), .pi_fixed c, ?_⟩
  exact here_all (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 0.6)).mpr (by
    intro i
    fin_cases i
    · exact (¿(h 0)).le
    · exact (¿(h 1)).le
    · exact (¿(h 2)).le)

omit vst [Session] [SlotExecAPI] [ActExec] [CenterExec] in
lemma step_eq {θ : Turf} (hθ : θ.Valid) {cut P : ℝ} (hp : 0 < P)
    {w : View θ} (hw : w.Well cut) {p} (hf : Fed θ P p)
    (z : V 4) (n : Micro.Λ 3) (i : ℤ) :
    emit θ cut P (fun j => p (j + i))
        (tx (z 0 - i * P) (sp z - Micro.grid n), w) =
      emit θ cut P p (z, w) := by
  have g := EmitAPI.shift hθ hp hf i (i := w.static) (t := z 0 - i * P) hw
  have hs : w.static.Well cut Set.univ :=
    ⟨⟨hw.bright, fun _ _ => hw.ok, fun _ _ => hw.good⟩, hw.pos, fun _ _ => hw.small⟩
  have l := (EmitAPI.foot hθ hp hs 0 p 0).1.per _ (Set.mem_univ (z 0))
    (sp z - Micro.grid n) n
  rw [sub_add_cancel] at g l
  exact (congrFun g _).trans l.symm

lemma compute {z : Var (V 4)} (cz : Comp hi W z) :
    Comp hi W (emit θ cut P p (z, w)) := by
  obtain ⟨i, ci, d⟩ := ((cz.app 0).div vst.period (sep vst.stdP (here_all ¡vst.pos))).round_int
    1 (by norm_num)
  obtain ⟨n, cn, e⟩ := grid_step (space cz)
  let y : Var (V 4) := tx (z 0 - i * P) (sp z - Micro.grid n)
  have cy : Comp hi W y := by
    apply Comp.pi_fixed
    intro k
    refine Fin.cases ?_ (fun l => ?_) k
    · exact (cz.app 0).sub (ci.mul vst.period)
    · exact ((space cz).sub cn).app l
  refine ((vst.shift ci).read cy ?_).congr
    (here_all step_eq ¡vst.turf.valid ¡vst.pos ¿vst.well ¿vst.full z n i)
  exact here_all by
    simp only [y, sp_tx, tx_zero]
    refine ⟨?_, ¿e⟩
    rw [← div_le_one ¡vst.pos]
    nth_rw 2 [← abs_of_pos ¡vst.pos]
    rw [← abs_div, sub_div, mul_div_cancel_right₀ _ (¡vst.pos).ne']
    exact (¿d).le

end Visit

omit [Session] in
theorem make_emit [Engine] [EmitAPI] [SlotExecAPI] [ActExec] [CenterExec] :
    EmitExec where
  play {_ _ _} hθ {_ _ R} hs hp hr hc hcp {_} hw h {_} ha {_} hz :=
    Visit.compute (R := R) ⟨hθ, hs, hp, hr, hc, hcp, hw, h, ha⟩ hz

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Cusp.Evaluate.make_emit

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cusp.Evaluate

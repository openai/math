module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Quad.MixClosure
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Quad.KernelAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.RibbonCcKick
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.RibbonGloss
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.RibbonExec
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.DrumExec
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EAlg.Reduced.ReducedAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EAlg.Reduced.Comp
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Feas.ExecFD
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorBilinearSmooth

/-!
# Proof of KernelOK

Small gate data near generic, and their twist control. Algebraic
bounds for kernel. Execution.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Quad

set_option autoImplicit false
@[expose] public section

noncomputable section
section
namespace Kine
open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix Ultra.Grow

open Ultra Stab Code EAlg Param Feas Cc
open scoped _root_.Matrix _root_.ContDiff Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
sb_fix_matrix

local notation "yl" => Budget.level YY

structure Coupled [Scale] {E : Type} [NormedAddCommGroup E] (P : E → Prop)
    (b : Budget) (r : Hy ℝ) (x y : Hy E) : Prop where
  le : yl ≤ b
  warm : Warm P y
  mic : Mic 0 y x
  rate : ‖x - y‖ ≲[b] r

lemma Coupled.push [Scale] {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {P : E → Prop}
    {b : Budget} {r : Hy ℝ} {x y : Hy E}
    (h : Coupled P b r x y) {f : Hy (E → F)} (s : Std YY f)
    (c : Ev (∀ z, P z → ContDiffAt ℝ ∞ f z)) : PairBound b r 1 (f x) (f y) := by
  have w (z : Hy E) (hz : Mic 0 y z) : JetAt b (0 + 1) 1 f z :=
    ((h.warm.perturb hz.tiny).jetAt s (.const _) (c.mono fun H z p =>
      (H z p).of_le (WithTop.coe_le_coe.mpr le_top))).mono_budget h.le
  refine .of_unit (w x h.mic).val (w y (.refl _)).val ?_
  have v := h.mic.mean_value (fun z hz =>
    ⟨(w z hz).cd.mono fun j => j.differentiableAt (by decide), (w z hz).fderiv.val⟩)
  simp only [one_mul] at v
  exact v.trans h.rate

lemma inv_pair {b : Budget} {r x y : Hy ℝ} (hx : 1 ≲[b] x) (hy : 1 ≲[b] y)
    (h : PairBound b r 1 x y) :
    PairBound b r 1 x⁻¹ y⁻¹ := by
  have e : Ev (x⁻¹ - y⁻¹ = -(x - y) * x⁻¹ * y⁻¹) := by
    have vx : Ev (x ≠ 0) := by ugrow [hx]
    have vy : Ev (y ≠ 0) := by ugrow [hy]
    filter_upwards [vx, vy] with i a b
    field_simp
    ring
  exact .of_unit (by ugrow [hx]) (by ugrow [hy]) (by ugrow [e, hx, hy, h.diff_unit])

/-! ## Phase data in frame -/

abbrev Pose := Mat 4 4 × Ten ℝ

def Normal (p : Pose) : Prop := p.1.det ≠ 0 ∧ Reduced.Good p.2

def beam (v : V 4) (p : Pose) : V 4 := (p.1ᵀ)⁻¹ *ᵥ v

lemma beam_cd {p : Pose} (h : Normal p) (v : V 4) :
    ContDiffAt ℝ ∞ (beam v) p := by
  have e : p.1ᵀ.det ≠ 0 := by simpa using h.1
  unfold beam
  exact (contDiffAt_fst.matrix_transpose.matrix_inv e).matrix_mulVec contDiffAt_const

lemma eq_beam {p : Pose} (h : p.1.det ≠ 0) {u v : V 4} (e : p.1ᵀ *ᵥ u = v) :
    u = beam v p := by
  rw [beam, ← e, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul, Matrix.one_mulVec]
  simpa [isUnit_iff_ne_zero] using h

def divisor (v : Fin 4 → V 4) (l : V 4) (w : Bool) (S : Slots) (p : Pose) :=
  denom (Reduced.psym p.2) (fun i => beam (v i) p) w (beam l p) S

lemma divisor_cd {p : Pose} (h : Normal p) (v : Fin 4 → V 4) (l : V 4) (w : Bool) (S : Slots) :
    ContDiffAt ℝ ∞ (divisor v l w S) p := by
  have a : ContDiffAt ℝ ∞ (fun p : Pose => Reduced.psym p.2) p := Reduced.psym_cd contDiffAt_snd h.2
  have k : ContDiffAt ℝ ∞ (fun p => freq (fun i => beam (v i) p) S) p :=
    .sum fun i _ => beam_cd h (v i)
  unfold divisor denom
  by_cases e : w = true ∧ S.card = 3
  · simp only [ite_eq_left e]
    exact contDiffAt_const.mul (a.bil k (beam_cd h l))
  · simp only [ite_eq_right e]
    exact a.bil k k

def smallBook (u : Ten ℝ) := taylor Reduced.form (vac u)

lemma smallBook_cd {u : Ten ℝ} (h : Reduced.Good u) (n : ℕ) :
    ContDiffAt ℝ ∞ (fun u => smallBook u n) u :=
  (taylor_cd Reduced.form (vac u) (Reduced.form_smoothAt h) n).comp u
    (contDiffAt_const.prodMk ((contDiffAt_id.prodMk contDiffAt_const).prodMk contDiffAt_const))

def arm (g : Gate) (i : Fin 4) : Hb.Arm := .into ⟨g, i⟩

lemma mem_arm [Built] [UIdx] {g : Gate} (h : g ∈ circuit.gates) (i : Fin 4) :
    arm g i ∈ circuit.arms :=
  circuit.into_mem_arms.mpr (circuit.mem_terms.mpr h)

def fan [Cal.BootPlan] [UIdx] (g : Gate) (i : Fin 4) : V 4 :=
  Hb.sign i • Cal.BootPlan.plan.design.normal (arm g i)

def ray (g : Gate) : V 4 := if g.kind = .write then Hb.red else 0

lemma std_fan [Cal.BootPlan] [Cal.BootPlanOK] {g : Hy Gate} (s : Std YY g) :
    Std YY (fan g) :=
  Cal.BootPlanOK.std.map₂ s (fun p g i => Hb.sign i • p.design.normal (arm g i))

lemma std_gate [Built] [BuiltOK] {g : Hy Gate} (hg : Ev (g ∈ circuit.gates)) :
    Std YY g :=
  (BuiltOK.std_layout.map (fun c => (c.gates : Set Gate))).of_mem_finite
    (.of_forall (Finset.finite_toSet _)) hg

def pose [Bench] [Scope] [Colors] [UIdx] (s : Station) (g : Gate) (c : ℤ) : Pose :=
  (Colors.frame s g, bg s g c)

/-! ## Facts at any clean mark -/

section

variable [Cal.Device] [Cal.Program] [Built] [Bench] [Stock] [Scope] [Colors]

structure Mark (q : Hy Req) (g : Hy Gate) : Prop where
  tiny : IsTiny q
  mem : Ev (g ∈ circuit.gates)

variable {q : Hy Req} {g : Hy Gate} (h : Mark q g)

namespace Mark
include h

omit [Bench] [Stock] [Scope] [Colors] in
lemma std [BuiltOK] : Std YY g := std_gate h.mem

omit [Scope] in
lemma rad_mark [ColorsOK] (c : Hy ℤ) :
    Ev (rad (sp (Colors.mark (factory q) g c)) < 0.130) := by
  filter_upwards [(ColorsOK.good h.tiny).timing.rad_mark, h.mem] with i e m using e _ m _

omit [Scope] in
lemma clean [ColorsOK] (c : Hy ℤ) : CleanAt (factory q) (Colors.mark (factory q) g c) :=
  (cleanTicket h.tiny).atPoint ((h.rad_mark c).mono fun l => l.le.trans (by norm_num))

variable [Cal.BootPlan] [ColorsGloss]

lemma det : (Colors.frame (factory q) g).det ≐[yl] 1 :=
  (ColorsGloss.gloss h.tiny).det h.mem

lemma invertible : Ev ((Colors.frame (factory q) g).det ≠ 0) := by ugrow [h.det]

lemma warm [ColorsOK] [StockOK] [BuiltOK] [DrumClean] (c : Hy ℤ) :
    Warm Normal (pose (factory q) g c) := by
  have f : Warm (fun F => F.det ≠ 0) (Colors.frame generic g) := .of_std
    (by ustd [ColorsOK.std_frame, StockOK.std_generic, h.std])
    (by ugrow [ColorsGloss.gloss_generic.det h.mem])
  exact (f.perturb ((ColorsOK.good h.tiny).near_frame h.mem)).prodMk (h.clean c).good

lemma slope_eq (c : Hy ℤ) :
    Ev (slope (factory q) g c = beam (ray g) (pose (factory q) g c)) := by
  filter_upwards [h.invertible, (ColorsGloss.gloss h.tiny).red_phase, h.mem] with i e f m
  refine eq_beam (p := pose (factory q) g c) e ?_
  unfold slope ray
  split_ifs with w
  · exact f g (circuit.mem_writes.mpr ⟨m, w⟩) c
  · rw [Matrix.mulVec_zero]

variable [ColorsOK]

lemma zeta_eq (c : Hy ℤ) :
    Ev (zeta (factory q) g c = fun i => beam (fan g i) (pose (factory q) g c)) := by
  filter_upwards [h.invertible, (ColorsGloss.gloss h.tiny).phase,
    (ColorsOK.good h.tiny).timing.center_arm, h.mem] with j e f z m
  ext1 i
  refine eq_beam (p := pose (factory q) g c) e ?_
  unfold zeta fan
  rw [Matrix.mulVec_smul, ← f _ (mem_arm m i) c]
  unfold Face.normal
  rw [z _ (mem_arm m i)]
  rfl

lemma den_eq (c : Hy ℤ) (S : Slots) :
    Ev (den (factory q) g c S =
      divisor (fan g) (ray g) (g.kind = .write) S (pose (factory q) g c)) := by
  filter_upwards [h.slope_eq c, h.zeta_eq c] with j e f
  rw [den, e, f]
  rfl

end Mark

/-! ## Kernel estimates -/

variable [Cal.BootPlan] [ColorsGloss] [ColorsOK] [BuiltOK] [Cal.BootPlanOK]

section
variable [Flags] [KickOK] [Scale]

include h in
lemma kick_pair {q' : Hy Req} (h' : Mark q' g) {b : Budget} {r : Hy ℝ}
    (e : Coupled Normal b r (pose (factory q) g 0) (pose (factory q') g 0))
    (v : Hy (Fin 4 → Ten ℂ)) :
    PairBound b r (∏ i, ‖v i‖) (kick (factory q) g v) (kick (factory q') g v) := by
  apply PairBound.kernel
  · intro n i j
    exact ((e.push (.const (fun p : Pose => smallBook p.2 n)) (.of_forall (fun p hp =>
      (smallBook_cd hp.2 n).comp p contDiffAt_snd))).apply i).apply j
  · intro i j
    have z := e.push ((std_fan h.std).map (fun v => beam (v i)))
      (.of_forall (fun p hp => beam_cd hp _))
    exact (z.congr
      ((h.zeta_eq 0).mono fun f => congrFun f.symm i)
      ((h'.zeta_eq 0).mono fun f => congrFun f.symm i)).apply j
  · intro S hs ls
    have sz : Ev (2 ≤ S.card ∧ S.card ≤ 3) := .of_forall (by omega)
    refine inv_pair ((KickOK.den h.tiny h.mem sz).2.mono e.le)
      ((KickOK.den h'.tiny h'.mem sz).2.mono e.le) ?_
    have z := e.push ((std_fan h.std).map₂ h.std
      (fun v g => divisor v (ray g) (g.kind = .write) S))
      (.of_forall (fun p hp => divisor_cd hp _ _ _ _))
    exact z.congr ((h.den_eq 0 S).mono Eq.symm) ((h'.den_eq 0 S).mono Eq.symm)

variable [StockOK] [DrumClean]

include h in
lemma kick_bound (v : Hy (Fin 4 → Ten ℂ)) :
    ‖kick (factory q) g v‖ ≲[yl] ∏ i, ‖v i‖ :=
  (kick_pair h h (r := 1) ⟨le_rfl, h.warm 0, Mic.refl _, by
    simp only [sub_self, norm_zero]; exact .zero⟩ v).left

lemma kick_twist {t u : Hy Trial} (ht : Trial.Live t) (hu : Trial.Live u)
    (e : Ev (t.Twist u (hh ^ (0.98 : ℝ)))) (hg : Ev (g ∈ circuit.gates))
    (v : Hy (Fin 4 → Ten ℂ)) :
    ‖kick (factory t.req) g v - kick (factory u.req) g v‖ ≲[sub]
      hh ^ (0.8 : ℝ) * ∏ i, ‖v i‖ := by
  let := ht.ok.fact
  have pos : Ev ((0 : ℝ) < 0.8) := .of_forall (by norm_num)
  have hc : Mic 0.8 (pose (factory u.req) g 0) (pose (factory t.req) g 0) :=
    (Mic.of_pos (.const _) pos ((ColorsOK.twist ht hu e).frame hg)).prodMk
      (Mic.of_pos (.const _) pos ((ColorsGloss.twist ht hu e).mark hg 0))
  have m : Mark u.req g := ⟨hu.tiny, hg⟩
  exact (kick_pair ⟨ht.tiny, hg⟩ m ⟨level_le_sub, m.warm 0, hc.zero, hc.bound⟩ v).diff

end

end

/-! ## Computability -/

variable [Session] {p : Precision} {W : Work}

section

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Coords E] [CoordSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Coords F] [CoordSpace F]

def OnWarm (p : Precision) (W : Work) (P : E → Prop) (f : E → F) :=
  ∀ ⦃x : Var E⦄, Comp (plan p) W x → (∀ [Point], Active W → Warm P x) →
    Comp (plan p) W (f x)

lemma OnWarm.deriv {P : E → Prop} {f : E → F}
    (h : OnWarm p W P f) (hf : ∀ z, P z → ContDiffAt ℝ ∞ f z)
    {x v : Var E} (cx : Comp (plan p) W x) (hx : ∀ [Point], Active W → Warm P x)
    (cv : Comp (plan p) W v) :
    Comp (plan p) W (fderiv ℝ f x v) := by
  have hw [Point] (a : Active W) (y : Hy E)
      (hy : ‖y‖ ≺[Budget.level (plan p).stage] 1) : Warm P (x + y) :=
    (hx a).perturb (by
      simp only [add_sub_cancel_left]
      exact fun g => hy (g.mono (Budget.level_mono YY_le_TicketLvl)))
  apply Comp.fderiv f cv (fun a y hy => ?_) (fun y cy hy =>
    h (cx.add cy) (fun a => hw a _ (hy a)))
  exact ((hw a y hy).jetAt (.const f) (.const 2)
    (.of_forall fun z hz => (hf z hz).of_le (by decide))).mono_budget
    (level_le_sub.trans p.sub_le)

lemma OnWarm.iter {P : E → Prop} {f : E → F}
    (h : OnWarm p W P f) (hf : ∀ z, P z → ContDiffAt ℝ ∞ f z)
    {n : ℕ} (v : Fin n → E) (cv : ∀ i, Comp (plan p) W (v i)) :
    OnWarm p W P (fun x => iteratedFDeriv ℝ n f x v) := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    intro x cx hx
    refine ((ih (Fin.tail v) (fun _ => cv _)).deriv
      (fun z hz => iterated_eval_cd (hf z hz) _) cx hx (cv 0)).congr (.of fun a => ?_)
    let f' := iteratedFDeriv ℝ n f
    let L := ContinuousMultilinearMap.apply ℝ _ F (Fin.tail v)
    have c := (hx a).jetAt (.const f') (.const 1)
      (.of_forall fun z hz => (hf z hz).iteratedFDeriv_right (i := n)
        (by exact_mod_cast le_top (α := ℕ∞)))
    refine c.cd.mono fun d => ?_
    have e := (L.hasFDerivAt.comp x (d.differentiableAt (by decide)).hasFDerivAt).fderiv
    change fderiv ℝ (L ∘ f') x (v 0) = _
    rw [e]
    exact (iteratedFDeriv_succ_apply_left v).symm

end

set_option synthInstance.maxSize 192

lemma resid : OnWarm p W State.Good Reduced.form.resid := by
  intro x cx hx
  refine Reduced.comp_resid cx fun a => ?_
  obtain ⟨y, sy, gy, d⟩ := hx a
  exact ⟨y.2.1.1, gy, ((NearStd.iff_dist sy).mpr d).snd.fst.fst⟩

lemma symbol : OnWarm p W Reduced.Good Reduced.psym := by
  intro x cx hx
  refine Reduced.comp_psym cx fun a => ?_
  obtain ⟨y, sy, gy, d⟩ := hx a
  exact ⟨y, gy, (NearStd.iff_dist sy).mpr d⟩

lemma comp_jetBasis (i : JetIx SymIx) :
    Comp (plan p) W (jetBasis ℝ i) := by
  have v (j : JetIx SymIx) : Comp (plan p) W (Cc.coords (jetBasis ℝ i) j) := by
    simp only [coords_jetBasis]
    obtain rfl | h := eq_or_ne j i
    · simp only [Pi.single_eq_same]; exact .one
    · simp only [Pi.single_eq_of_ne h]; exact .zero
  exact .prod (.prod (.pi_fixed (fun j => v (.val, j)))
    (.pi_fixed (fun c => .pi_fixed (fun j => v (.d c, j)))))
    (.pi_fixed (fun c => .pi_fixed (fun d => .pi_fixed (fun j => v (.dd c d, j)))))

lemma book (n : ℕ) :
    OnWarm p W State.Good (fun x => taylor Reduced.form x n) := by
  intro x cx hx
  have f : Comp (plan p) W (-(n.factorial : ℝ)⁻¹) := by
    simpa using Comp.rat (P := plan p) (W := W) (-(n.factorial : ℚ)⁻¹)
  refine .pi_fixed fun i => f.smul ((resid (p := p) (W := W)).iter
    (fun _ hz => WJ.Form.smoothAt.resid (Reduced.form_smoothAt hz))
    (fun j => (0, jetBasis ℝ (i j))) (fun j => .prod .zero (comp_jetBasis (i j))) cx hx)

lemma vacuum (n : ℕ) :
    OnWarm p W Reduced.Good (fun u => smallBook u n) := by
  intro x cx hx
  exact book n (.pair .zero (.pair (.pair cx .zero) .zero)) (fun a =>
    (hx a).image (.const Quad.vac) (.of_forall fun z hz => ⟨hz, by unfold Quad.vac; fun_prop⟩))

abbrev Row := Sigma Query

def atRow {E : Type} (x : Var E) (r : Row) := @x r.1 r.2

lemma comp_kernel {I : Type} [Fintype I] {t : Var (Table (JetIx I) I ℝ)}
    {k : Var (Fin 4 → V 4)} {d : Var (Slots → ℝ)} {u : Var (Fin 4 → I → ℂ)}
    (w : Hy Bool)
    (ct : ∀ n, Comp (plan p) W (t n))
    (ck : Comp (plan p) W k)
    (cd : ∀ S, 2 ≤ S.card → S.card < 4 → Comp (plan p) W (d S)⁻¹)
    (cu : Comp (plan p) W u) :
    Comp (plan p) W (kernel t k d w u) := by
  let R (_ : Slots) (x _ : Row → ℂ) := Comp (plan p) W (x ⟨inferInstance, inferInstance⟩)
  have h : MixClosure R :=
    ⟨Comp.zero, Comp.one_complex, fun a b => Comp.add a b, fun _ a b => Comp.mul_complex a b⟩
  exact .pi_fixed (h.kernel (T := atRow t) (T' := atRow t)
    (k := atRow k) (k' := atRow k) (d := atRow d) (d' := atRow d)
    (u := atRow u) (v := atRow u) (b := atRow w)
    Comp.I (Comp.ite (P := plan p) (.fixed (w = true)) .zero .one_complex)
    (fun n i j => (((ct n).app i).app j).ofReal)
    (fun i j => ((ck.app i).app j).ofReal)
    (fun S a b => (cd S a (by simpa using b)).ofReal)
    (fun i j => (cu.app i).app j))

variable [Cal.Device] [Cal.Program] [Built] [Bench] [Stock] [Scope] [Colors]

structure ReadMark (p : Precision) (W : Work) (q : Var Req) (g : Hy Gate) : Prop where
  req : Req.Feasible p W q
  mem : Ev (g ∈ circuit.gates)

namespace ReadMark

variable {q : Var Req} {g : Hy Gate} (h : ReadMark p W q g) (c : Var ℤ)
include h

omit [Bench] [Stock] [Scope] [Colors] in
lemma mark [Point] (a : Active W) : Mark q g := ⟨h.req.tiny a, h.mem⟩

variable [ColorsExec]

omit [Scope] in
lemma visit [ColorsOK] : DrumVisit p W (Colors.mark (factory q) g c) :=
  ⟨.of (fun a => ((h.mark a).rad_mark c).mono fun e => e.le.trans (by norm_num)),
   c, ColorsExec.mark h.req h.mem c⟩

lemma value [ColorsOK] [DrumExec] : Comp (plan p) W (bg (factory q) g c) :=
  (h.visit c).field h.req

omit [Scope] in
lemma zeta_eval [ColorsOK] : Comp (plan p) W (zeta (factory q) g c) := by
  refine .pi_fixed fun i => ?_
  have ha : Ev (arm g i ∈ circuit.arms) := h.mem.mono fun m => mem_arm m i
  have hs : Ev (Hb.Socket.arm (arm g i) ∈ circuit.sockets) :=
    ha.mono fun e => by simpa using e
  have s : Comp (plan p) W (Hb.sign i) := .ite (.fixed _) .one (.neg .one)
  refine s.smul ((ColorsExec.socket h.req hs c).normal.congr (.of fun a => ?_))
  filter_upwards [(ColorsOK.good (h.mark a).tiny).timing.center_arm, ha] with j f e
  unfold Face.normal
  rw [f _ e]
  rfl

variable [Cal.BootPlan] [ColorsGloss]

lemma slope_eval : Comp (plan p) W (slope (factory q) g c) := by
  have m : Comp (plan p) W (Colors.frame (factory q) g)ᵀ :=
    .matrix_fixed (fun i j => (ColorsExec.frame h.req h.mem).entry j i)
  have r : Comp (plan p) W Hb.red := by
    refine .pi_fixed fun i => ?_
    fin_cases i
    · exact Comp.one
    · exact Comp.zero
    · exact Comp.zero
    · exact Comp.one.neg
  have y : Comp (plan p) W (ray g) := .ite (.fixed _) r .zero
  refine ((m.mat_inv (fun a => ?_)).mulVec y).congr (.of fun a =>
    ((h.mark a).slope_eq c).mono Eq.symm)
  simp only [Matrix.det_transpose]
  have d := (h.mark a).det.2.mono (level_le_sub.trans p.sub_le)
  ugrow [d]

variable [ColorsOK] [DrumClean] [DrumExec]

lemma den_eval (S : Slots) :
    Comp (plan p) W (den (factory q) g c S) := by
  have k : Comp (plan p) W (freq (zeta (factory q) g c) S) :=
    Comp.sum _ _ (fun i _ => (h.zeta_eval c).app i)
  have σ := symbol (h.value c) (fun a => ((h.mark a).clean c).good)
  exact .ite (.fixed _) (Comp.mul (.ofNat (n := 2)) (k.dot (σ.mulVec (h.slope_eval c))))
    (k.dot (σ.mulVec k))

lemma kick_eval [Flags] [KickOK] {u : Var (Fin 4 → Ten ℂ)}
    (cu : Comp (plan p) W u) :
    Comp (plan p) W (kick (factory q) g u) :=
  comp_kernel _ (fun n => vacuum n (h.value 0) (fun a => ((h.mark a).clean 0).good)) (h.zeta_eval 0)
    (fun S s l => (h.den_eval 0 S).inv (fun a =>
      (KickOK.den (S := S) (h.mark a).tiny h.mem (.of_forall (by omega))).2.mono
        (level_le_sub.trans p.sub_le)))
    cu

end ReadMark

end Kine

open Stab in
lemma kernelOK [Cal.Device] [Cal.Program] [Cal.BootPlan] [Built] [Bench] [Stock] [Scope]
    [Colors] [Flags] [Cal.BootPlanOK] [BuiltOK] [StockOK]
    [ColorsOK] [ColorsGloss] [ColorsExec] [KickOK] [DrumClean] [DrumExec] :
    KernelOK where
  bound ht hg v := Kine.kick_bound ⟨ht.tiny, hg⟩ v
  twist ht hu := Kine.kick_twist ht hu
  comp ht hg := Kine.ReadMark.kick_eval ⟨ht.req, hg⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.CPU.Quad.kernelOK

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Quad

module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.DrumStageAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPUDrumStateAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha.WiringGauge
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Feas.Comp
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Feas.ExecFD
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EAlg.Reduced.Comp
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.StabRegAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EAlg.Reduced.ReducedAPI

/-!
# Ha computation

`StageTheory` proof. For each reading, the sample is of a dot product
passing through the sensor profile. We needn't decide membership in
its support: given a computable scalar we can compute its product
with any scalar computable where the first is nonzero. This
is `gated`: for precision-indexed steps we include rows where our
approximation is larger than the step (there the scalar isn't zero),
and on the missed rows the error tends to zero across precision steps.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.DrumProof

set_option autoImplicit false

-- Products in the state coefficient package.

set_option synthInstance.maxSize 192

@[expose] public section
noncomputable section
section
open scoped VacuumCollapse.Extensions.Matrix FilterAll RealArith Ultra.Grow

open Ultra Param Ha EAlg WJ Feas Filter Set
open scoped Topology ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

sb_fix_matrix

local notation "G" => Ten ℝ

/-! ## Sample box -/

open MeasureTheory

def lower (r : ℝ) (n : ℤ) : V 4 := tx (n * r) (fun _ => -(1/2))
def upper (r : ℝ) (n : ℤ) : V 4 := tx (n * r + r/2) (fun _ => 1/2)

lemma window_box (r : ℝ) (n : ℤ) : window r n = Icc (lower r n) (upper r n) := by
  ext x
  rw [window, mem_ofPred_eq, cube, Metric.mem_closedBall, dist_zero_right,
    pi_norm_le_iff_of_nonneg (by norm_num)]
  constructor
  · rintro ⟨⟨hl, hu⟩, h⟩
    constructor <;> intro i <;> cases i using Fin.cases
    · exact hl
    · exact (abs_le.mp (h _)).1
    · exact hu
    · exact (abs_le.mp (h _)).2
  · rintro ⟨hl, hu⟩
    exact ⟨⟨hl 0, hu 0⟩, fun i => abs_le.mpr ⟨hl i.succ, hu i.succ⟩⟩

lemma sample_box {r : ℝ} {n : ℤ} {f : Ground ℝ} (hf : sampleCont r n f) :
    sample r n f = ∫ x in Icc (lower r n) (upper r n), f.uncurry x := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (3+1) => ℝ) 0
  have ee : (e : V 4 → ℝ × V 3) = fun x => (x 0, sp x) := by
    change (fun x : V 4 => (x 0, fun j => x (Fin.succAbove 0 j))) = _
    rw [Fin.succAbove_zero]
    rfl
  have mp : MeasurePreserving e volume (volume.prod volume) :=
    volume_preserving_piFinSuccAbove _ _
  rw [sample_prod hf, ← mp.setIntegral_preimage_emb e.measurableEmbedding, ee, ← window_box]
  rfl

variable {P : Plan} {W : Work}

lemma sample_eval {r : Var ℝ} {n : Var ℤ} (hr : Comp P W r) (pr : Here W (0 < r))
    (hn : Comp P W (n : Var ℝ))
    (f : Var (Ground ℝ))
    (hj : ∀ [Point], Active W → ∀ x : Hy (V 4), Ev (x ∈ window r n) →
      JetAt P.poly 1 1 f.uncurry x)
    (hc : ∀ ⦃U⦄, U ⊒[P] W → ∀ x : Var (V 4), Comp P U x → Here U (x ∈ window r n) →
      Comp P U (f.uncurry x)) :
    Comp P W (sample r n f) := by
  have lo : Comp P W (lower r n) := by
    refine .pi_fixed fun i => ?_
    cases i using Fin.cases
    · exact hn.mul hr
    · exact (Reduced.comp_half .one).neg
  have hi : Comp P W (upper r n) := by
    refine .pi_fixed fun i => ?_
    cases i using Fin.cases
    · exact (hn.mul hr).add (Reduced.comp_half hr)
    · exact Reduced.comp_half .one
  have le : Here W (lower r n ≤ upper r n) := here_all by
    intro i
    cases i using Fin.cases
    · exact le_add_of_nonneg_right (half_pos ¿pr).le
    · norm_num [lower, upper]
  refine (lo.integral_box_jet hi le f.uncurry (by simpa only [← window_box] using @hj)
    (by simpa only [← window_box] using hc)).congr (.of fun a => ?_)
  have e : Ev (sampleCont r n f) := ev_forall.mpr fun x => ev_imp.mpr fun hx =>
    filter_all _ => (¡(hj a x hx).cd).continuousAt.continuousWithinAt
  exact filter_all _ => (sample_box ¡e).symm

lemma gated {x y : Var ℝ} (h : Comp P W x) (g : Comp P (cut W (x ≠ 0)) y) :
    Comp P W (x * y) := by
  obtain ⟨u, c, e⟩ := h.approx
  refine Comp.lim (fun m => if ((P.base : ℝ) ^ m)⁻¹ < |u| then x * y else 0) ?_ ?_
  · intro m sm
    have nz : Here W (P.step m < |u| → x ≠ 0) := .of fun a =>
      ev_imp.mpr fun hp => by ugrow [e.strict a, hp, P.same_step sm, (P.step_pos m).ev]
    apply Comp.branch ((ExactRat.step (sm.mono P.early.le)).lt c.abs)
    · exact ((h.mono (.cut _)).mul (g.mono (.cut_mono nz))).congr
        (here_all (ite_eq_left ¿(here_cut _)).symm)
    · exact Comp.zero.congr (here_all (ite_eq_right ¿(here_cut _)).symm)
  · intro m _ nm _ a
    let err : Hy ℝ := x * y - if P.step m < |u| then x * y else 0
    change ‖err‖ ≺[P.poly] 1
    by_cases h : Ev (x ≠ 0 ∧ ¬ P.step m < |u|)
    · have he : Ev (err = x * y) := filter_all _ => by simp [err, (¡h).2]
      ugrow [g.bound (Active.cut_iff.mpr ⟨a, h.left⟩), e.strict a,
        P.neglig_step nm, h.right, he]
    · have he : Ev (err = 0) := filter_all _ => by
        by_cases hx : x = 0
        · simp [err, hx]
        · simp [err, not_not.mp (mt (And.intro hx) ¡(ev_not.mpr h))]
      ugrow [he]

/-! ## Board wires -/

local notation "lim" => Budget.level YY

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma jet_periodic {f : Hy (Ground E)} {k : Hy ℕ}
    (sf : Std YY f) (sk : Std YY k)
    (h : Ev (Profile k f))
    (hp : Ev (∃ T > 0, Function.Periodic f T))
    (x : Hy (V 4)) :
    JetAt lim k 1 f.uncurry x := by
  obtain ⟨C, sC, he⟩ := (sf.map₂ sk fun f k C => Ground.Iso k univ f C).ev_exists.mp
    (filter_all _ =>
      let ⟨_, p, e⟩ := (¡hp)
      (¡h).iso e p)
  apply JetAt.of_bound (B := C)
  · exact sC.level_bound
  · exact filter_all _ => ⟨(¡h).cd.contDiffAt,
      ((Ground.Iso_jnorm_iff .univ (¡h).class).mp ¡he).2 x trivial⟩

lemma eval_j1 [Coords E] [CoordSpace E] (f : Var (V 4 → E)) (x : Var (V 4))
    (hj : ∀ [Point], Active W → ∀ y : Hy (V 4), ‖y‖ ≺[Budget.level P.stage] 1 →
      JetAt P.poly 2 1 f (x + y))
    (hc : ∀ y : Var (V 4), Comp P W y →
      (∀ [Point], Active W → ‖y‖ ≺[Budget.level P.stage] 1) → Comp P W (f (x + y))) :
    Comp P W (j1 f x) := by
  have h := hc 0 .zero fun _ => by simp only [norm_zero]; ugrow []
  simp only [add_zero] at h
  exact h.prod (.pi_fixed fun i => Comp.fderiv f (.spike i) hj hc)

end

variable [Session] {p : Precision} {s : Var Scene}

local notation "Eval" => Comp (plan p)
local notation "bud" => Plan.poly (plan p)

lemma year_le : YY ≤ (plan p).stage := show YY ≤ TicketLvl by decide
lemma year_poly [Point] : lim ≤ bud :=
  (Budget.level_mono year_le).trans (plan p).stage_le_poly

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Coords E]

structure Line (p : Precision) (W : Work) (f : Var (Ground E)) : Prop where
  jet [Point] : Active W → ∀ x : Hy (V 4), JetAt lim 2 1 f.uncurry x
  eval {U} : U ⊒[model] W → ∀ x : Var (V 4), Comp (plan p) U x → Comp (plan p) U (f.uncurry x)

lemma Line.eval_j [CoordSpace E] {f : Var (Ground E)} (h : Line p W f)
    {U} (e : U ⊒[model] W) (x : Var (V 4)) (hx : Eval U x) :
    Eval U (f.j1.uncurry x) := by
  simp only [Ground.uncurry_j1]
  exact eval_j1 _ _ (fun a y _ => (h.jet (a.up e) _).mono_budget year_poly)
    fun y hy _ => h.eval e _ (hx.add hy)

end

/-- Reuse standard panel to get both analytic bounds and feasibility. -/
lemma line {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Coords E]
    (h : ReadyBoard p W s) (f : Hy (Scene → Ground E))
    (sf : ∀ c : Hy Scene, FixedPanel c → Std YY (f c))
    (sm : Ev (∀ c : Scene, c.Smooth ⊤ → Profile ⊤ (f c)))
    (per : Ev (∀ (c : Scene) T, c.Periodic T → Function.Periodic (f c) T))
    (eval : ∀ c : Hy Scene, EvalSetup (plan p) W c.setup → EvalPaint (plan p) W c.paint →
      ∀ ⦃U⦄, U ⊒[model] W → ∀ t : Var ℝ, Eval U t → ∀ x : Var (V 3), Eval U x → Eval U (f c t x)) :
    Line p W (f (panel s)) := by
  obtain ⟨c, hc, eq, es, ep⟩ := h.fixed
  constructor
  · intro _ a x
    have he := eq.ev a
    refine (jet_periodic (sf _ hc) (.const 2)
      (filter_all _ => ((¡sm) c ¡hc.smooth).of_le le_top) ?_ x).congr ?_
    · exact filter_all _ =>
        let ⟨T, h⟩ := (¡hc.periodic)
        ⟨T, h.setup.pos, (¡per) _ _ h⟩
    · exact filter_all _ => by rw [¡he]
  · intro U e x hx
    exact (eval c es ep e _ (hx.app 0) (sp x) (.pi_fixed fun i => hx.app i.succ)).congr
      (here_all by dsimp only; rw [¿(eq.mono e)]; rfl)

omit [Session] in
lemma std_channel {E : Type} [Zero E] (f : Scene → ℕ → E) (count : Scene → ℕ)
    (h : ∀ {c : Scene} {r}, c.Timed r → ∀ i, count c ≤ i → f c i = 0)
    {i : Hy ℕ} (c : Hy Scene) (hc : FixedPanel c) : Std YY (f c i) := by
  by_cases hi : Std YY i
  · exact hc.standard.map₂ hi _
  · refine (Std.const (0 : E)).congr ?_
    have hi := not_std_iff.mp hi _ (hc.standard.map count)
    exact filter_all _ =>
      let ⟨_, _, t⟩ := (¡hc.timed)
      (h t i (¡hi).le).symm

section
variable (h : ReadyBoard p W s)
include h

lemma localS : Line p W s.setup.localS :=
  line h (·.setup.localS) (fun _ hc => hc.standard.map (·.setup.localS))
    (filter_all _ => fun _ h => h.setup.localS)
    (filter_all _ => fun _ _ h => h.setup.localS)
    (fun _ hs _ => hs.localS)

lemma recvX (i : Hy ℕ) : Line p W (s.setup.recvX i) :=
  line h (fun c => c.setup.recvX i)
    (std_channel (·.setup.recvX) (·.setup.nx) fun h i hi => (h.setup.zeroX i hi).1)
    (filter_all _ => fun _ h => h.setup.recvX i)
    (filter_all _ => fun _ _ h => h.setup.recvX i)
    (fun _ hs _ _ e => hs.recvX e i)

lemma dell : Line p W s.paint.dell :=
  line h (·.paint.dell) (fun _ hc => hc.standard.map (·.paint.dell))
    (filter_all _ => fun _ h => h.paint.dell)
    (filter_all _ => fun _ _ h => h.dell)
    (fun _ _ hp => hp.dell)

lemma lam : Line p W s.paint.lam :=
  line h (·.paint.lam) (fun _ hc => hc.standard.map (·.paint.lam))
    (filter_all _ => fun _ h => h.paint.lam)
    (filter_all _ => fun _ _ h => h.lam)
    (fun _ _ hp => hp.lam)

lemma send : Line p W s.paint.send :=
  line h (·.paint.send) (fun _ hc => hc.standard.map (·.paint.send))
    (filter_all _ => fun _ h => h.paint.send)
    (filter_all _ => fun _ _ h => h.send)
    (fun _ _ hp => hp.send)

lemma recv : Line p W s.paint.recv :=
  line h (·.paint.recv) (fun _ hc => hc.standard.map (·.paint.recv))
    (filter_all _ => fun _ h => h.paint.recv)
    (filter_all _ => fun _ _ h => h.recv)
    (fun _ _ hp => hp.recv)

lemma recvC (i : Hy ℕ) : Line p W (s.setup.recvC i) :=
  line h (fun c => c.setup.recvC i)
    (std_channel (·.setup.recvC) (·.setup.nc) fun h i hi => (h.setup.zeroC i hi).1)
    (filter_all _ => fun _ h => h.setup.recvC i)
    (filter_all _ => fun _ _ h => h.setup.recvC i)
    (fun _ hs _ _ e => hs.recvC e i)

lemma recvA (i : Hy ℕ) : Line p W (s.setup.recvA i) :=
  line h (fun c => c.setup.recvA i)
    (std_channel (·.setup.recvA) (·.setup.na) fun h i hi => (h.setup.zeroA i hi).1)
    (filter_all _ => fun _ h => h.setup.recvA i)
    (filter_all _ => fun _ _ h => h.setup.recvA i)
    (fun _ hs _ _ e => hs.recvA e i)

lemma sendX (i : Hy ℕ) : Line p W (s.setup.sendX i) :=
  line h (fun c => c.setup.sendX i)
    (std_channel (·.setup.sendX) (·.setup.nx) fun h i hi => (h.setup.zeroX i hi).2)
    (filter_all _ => fun _ h => h.setup.sendX i)
    (filter_all _ => fun _ _ h => h.setup.sendX i)
    (fun _ hs _ _ e => hs.sendX e i)

lemma sendC (i : Hy ℕ) : Line p W (s.setup.sendC i) :=
  line h (fun c => c.setup.sendC i)
    (std_channel (·.setup.sendC) (·.setup.nc) fun h i hi => (h.setup.zeroC i hi).2)
    (filter_all _ => fun _ h => h.setup.sendC i)
    (filter_all _ => fun _ _ h => h.setup.sendC i)
    (fun _ hs _ _ e => hs.sendC e i)

lemma sendA (i : Hy ℕ) : Line p W (s.setup.sendA i) :=
  line h (fun c => c.setup.sendA i)
    (std_channel (·.setup.sendA) (·.setup.na) fun h i hi => (h.setup.zeroA i hi).2)
    (filter_all _ => fun _ h => h.setup.sendA i)
    (filter_all _ => fun _ _ h => h.setup.sendA i)
    (fun _ hs _ _ e => hs.sendA e i)

lemma base_eval (x : Var (V 4)) (hx : Eval W x) : Eval W (s.envBase.uncurry x) :=
  ((localS h).eval_j .rfl x hx).pair <| ((dell h).eval_j .rfl x hx).pair <|
    Comp.zero.pair ((lam h).eval .rfl x hx)

lemma base_jet [Point] (a : Active W) (x : Hy (V 4)) :
    JetAt lim 1 1 s.envBase.uncurry x := by
  have hj {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Coords E]
      {f : Var (Ground E)} (hf : Line p W f) :
      JetAt lim 1 1 f.j1.uncurry x := by
    simp only [Ground.uncurry_j1]
    exact (hf.jet a x).j1
  exact (hj (localS h)).prodMk <| (hj (dell h)).prodMk <|
    JetAt.zero.prodMk (((lam h).jet a x).of_le (.of_forall (by intro; decide)))

lemma span_eval : Eval W s.setup.span := by
  obtain ⟨c, _, eq, es, _⟩ := h.fixed
  exact es.span.congr (here_all congrArg (·.setup.span) (¿eq).symm)

lemma span_std [Point] (a : Active W) : Std YY s.setup.span := by
  obtain ⟨c, hc, eq, _⟩ := h.fixed
  exact (hc.standard.map (·.setup.span)).congr
    (filter_all _ => congrArg (·.setup.span) (¡(eq.ev a)).symm)

lemma span_pos : Here W (0 < s.setup.span) := by
  obtain ⟨c, hc, eq, _⟩ := h.fixed
  exact here_all by
    change 0 < (panel s).setup.span
    rw [¿eq]
    exact (¡hc.periodic).choose_spec.setup.span_pos

end

/-! ## Sampling the trial -/

variable {t : Var ℝ} {n : Var ℤ}

structure Slot (p : Precision) (W : Work) (t : Var ℝ) (s : Var Scene) (n : Var ℤ) : Prop where
  eval : Comp (plan p) W (n : Var ℝ)
  close [Point] : Active W → Lim (n * s.setup.span - t)

lemma Slot.window_lim (hn : Slot p W t s n) (h : ReadyBoard p W s) [Point]
    (a : Active W) {x : Hy (V 4)} (hx : Ev (x ∈ window s.setup.span n)) :
    Lim (x 0 - t) := by
  have he : Ev (x 0 - t ∈ Icc (n * s.setup.span - t)
      (n * s.setup.span - t + s.setup.span / 2)) := filter_all _ => by
    have hg := (¡hx).1
    exact ⟨by rarith [hg.1], by rarith [hg.2]⟩
  have hc := hn.close a
  unfold Lim at hc ⊢
  ugrow [hc, he.left, he.right, (span_std h a).level_bound]

structure Sounding (p : Precision) (W : Work) (t : Var ℝ) (s : Var Scene)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Coords E]
    (f : Var (Ground E)) : Prop where
  jet [Point] : Active W → ∀ x : Hy (V 4), Lim (x 0 - t) → Ev (x ∈ receiver s) →
    JetAt (plan p).poly 1 1 f.uncurry x
  eval : ∀ ⦃U⦄, U ⊒[model] W → ∀ x : Var (V 4), Comp (plan p) U x →
    (∀ [Point], Active U → Lim (x 0 - t)) → Here U (x ∈ receiver s) →
      Comp (plan p) U (f.uncurry x)

lemma Sounding.sample_dot {I : Type} [Fintype I] {f v : Var (Ground (I → ℝ))}
    (hf : Sounding p W t s f) (h : ReadyBoard p W s) (hn : Slot p W t s n)
    (hv : Line p W v) (he : Here W (footprint v ⊆ receiver s)) :
    Eval W (sample s.setup.span n fun r x => v r x ⬝ᵥ f r x) := by
  refine sample_eval (span_eval h) (span_pos h) hn.eval _ ?_ ?_
  · intro _ a x hx
    change JetAt bud 1 1 (fun y => v.uncurry y ⬝ᵥ f.uncurry y) x
    by_cases hz : Ev (x ∈ footprint v)
    · have jf := hf.jet a x (hn.window_lim h a hx)
        (filter_all _ => (¡(he.ev a)) ¡hz)
      have jv : JetAt bud 1 1 v.uncurry x :=
        ((hv.jet a x).mono_budget year_poly).of_le (.of_forall (by intro; decide))
      apply JetAt.sum (f := fun i y => v.uncurry y i * f.uncurry y i)
      intro i _
      simpa only [one_mul] using! (jv.apply i).mul (jf.apply i) (.const 1)
    · apply JetAt.zero.congr
      exact filter_all _ => by
        filter_upwards [eventually_zero_of_notMem_footprint (¡hx).2 ¡(ev_not.mpr hz)]
          with y hy
        rw [hy, Pi.zero_apply, zero_dotProduct]
  · intro U e x cx hx
    apply Comp.sum_univ (fun i => v.uncurry x i * f.uncurry x i)
    intro i
    apply gated ((hv.eval e x cx).app i)
    have e' := Ref.cut (W := U) (M := model) (v.uncurry x i ≠ 0)
    refine (hf.eval (e'.trans e) x (cx.mono e')
      (fun a => hn.window_lim h (a.up (e'.trans e)) (hx.ev (a.up e'))) ?_).app i
    exact here_all (¿(he.mono (e'.trans e))) ⟨subset_closure
      (fun h0 => (¿(here_cut _)) (congrFun h0 i)), (¿(hx.mono e')).2⟩

omit [Session] in
lemma of_j2 {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {b : Budget} {u : Hy (V 4 → E)} {x : Hy (V 4)}
    (hc : Ev (ContDiffAt ℝ 2 u x)) (hj : ‖j2 u x‖ ≲[b] 1) :
    JetAt b 2 1 u x := by
  refine JetAt.of_pds (by simpa using hc) (fun l hl => ?_) (.const 2)
  refine .trans (.of_le (.of_forall (norm_nonneg _)) ?_) hj
  exact filter_all _ => by
    generalize hl' : l = L
    have h : L.length ≤ 2 := hl' ▸ ¡hl
    let a := j2 u x
    match L with
    | [] => exact (norm_fst_le a.1).trans (norm_fst_le a)
    | [i] =>
      exact (norm_le_pi_norm a.1.2 i).trans ((norm_snd_le a.1).trans (norm_fst_le a))
    | [i,j] =>
      exact (norm_le_pi_norm (a.2 i) j).trans ((norm_le_pi_norm a.2 i).trans (norm_snd_le a))
    | _::_::_::_ => simp at h

/-- Use smoothness and feasibility to compute directional variations pointwise. -/
lemma warm_derivative {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Coords E] [CoordSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Coords F] [CoordSpace F]
    {A : E → Prop} {z v : Var E} (f : E → F)
    (hf : ∀ x, A x → ContDiffAt ℝ 2 f x)
    (eval : ∀ x : Var E, Eval W x → (∀ [Point], Active W → Warm A x) → Eval W (f x))
    (cz : Eval W z) (hz : ∀ [Point], Active W → Warm A z) (cv : Eval W v) :
    Eval W (fderiv ℝ f z v) := by
  have h [Point] (a : Active W) (y : Hy E) (hy : ‖y‖ ≺[Budget.level (plan p).stage] 1) :
      Warm A (z + y) := (hz a).perturb (by
    simp only [add_sub_cancel_left]
    ugrow [Budget.level_mono (year_le (p := p)), hy])
  refine Comp.fderiv f cv
    (fun a y hy => ((h a y hy).jetAt (.const _) (.const 2) ?_).mono_budget year_poly)
    fun y cy hy => eval _ (cz.add cy) (fun a => h a y (hy a))
  exact filter_all _ => by simpa using hf

omit [Session] in
lemma near_where {E : Type} [NormedAddCommGroup E]
    {A : E → Prop} {x : Hy E} (hx : Warm A x) : Reduced.NearWhere A x :=
  let ⟨_, s, h, c⟩ := hx
  ⟨_, h, (NearStd.iff_dist s).mpr c⟩

variable {u v : Var (Ground G)}

lemma feed_dir (hu : Feed p W t s u) : DirFeed p W t s u where
  bound a x tl hx :=
    let ⟨c, j, _⟩ := hu.bound a x tl hx
    ⟨c, j.mono year_poly⟩
  eval := hu.eval

lemma sounds (hu : DirFeed p W t s u) : Sounding p W t s u where
  jet a x tl hx :=
    let ⟨c, j⟩ := hu.bound a x tl hx
    (of_j2 c j).of_le (.of_forall (by intro; decide))
  eval _ e x cx tl hx := (hu.eval e x cx tl hx).fst

local notation "AJ" => Ambient × Jet1 G

def Suitable (z : AJ) : Prop := Reduced.Good z.2.1

lemma c_eval (z : Var AJ) (cz : Eval W z) (hz : ∀ [Point], Active W → Warm Suitable z) :
    Eval W (Reduced.C z) :=
  Reduced.comp_C cz fun a =>
    (near_where (hz a)).map (·.2.1)
      (fun _ _ => continuous_snd.fst.continuousAt) fun _ h => h

def strip (s : Scene) (u : Ground G) (x : V 4) : AJ :=
  (s.envBase.uncurry x, u.j1.uncurry x)

section
variable (h : ReadyBoard p W s) (hu : Feed p W t s u)
include h hu

lemma strip_eval (x : Var (V 4)) (cx : Eval W x)
    (tl : ∀ [Point], Active W → Lim (x 0 - t)) (hx : Here W (x ∈ receiver s)) :
    Eval W (strip s u x) :=
  (base_eval h x cx).pair (show Eval W (u.j1.uncurry x) by
    simp only [Ground.uncurry_j1]
    exact hu.eval .rfl x cx tl hx)

lemma strip_props [Point] (a : Active W) (x : Hy (V 4))
    (tl : Lim (x 0 - t)) (hx : Ev (x ∈ receiver s)) :
    JetAt lim 1 1 (strip s u) x ∧ Warm Suitable (strip s u x) ∧
      JetAt lim 2 1 Reduced.C (strip s u x) := by
  obtain ⟨c, j, w⟩ := hu.bound a x tl hx
  have j' : JetAt lim 1 1 u.j1.uncurry x := by
    simp only [Ground.uncurry_j1]
    exact (of_j2 c j).j1
  have js := (base_jet h a x).prodMk j'
  have ws : Warm Suitable (strip s u x) :=
    warm_preimage (f := fun z : AJ => z.2.1) (.const _)
      (.of_forall continuous_snd.fst) js.val w
  exact ⟨js, ws, ws.jetAt (.const _) (.const _)
    (filter_all _ => fun _ hz => Reduced.C_cd contDiffAt_id hz)⟩

lemma sounds_C : Sounding p W t s (s.localC u) where
  jet a x tl hx :=
    let ⟨j, _, c⟩ := strip_props h hu a x tl hx
    (j.comp_left (c.of_le (.of_forall (by intro; decide))) (.const 1)).mono_budget year_poly
  eval _ e x cx tl hx :=
    c_eval _ (strip_eval (h.mono e) (hu.mono e) x cx tl hx) fun a =>
      (strip_props h hu (a.up e) x (tl a) (hx.ev a)).2.1

lemma sounds_dC (hv : DirFeed p W t s v) : Sounding p W t s (s.dlocalC u v) where
  jet a x tl hx := by
    obtain ⟨j, _, c⟩ := strip_props h hu a x tl hx
    obtain ⟨cv, jv⟩ := hv.bound a x tl hx
    have d : JetAt bud 1 1 (fun y => ((0 : Ambient), v.j1.uncurry y)) x := by
      simp only [Ground.uncurry_j1]
      exact JetAt.zero.prodMk (of_j2 cv jv).j1
    have l := (j.comp_left c.fderiv (.const 1)).mono_budget (year_poly (p := p))
    exact (l.clm_apply d (.const 1)).mono (by simp only [one_mul]; exact .rfl)
  eval _ e x cx tl hx :=
    warm_derivative (A := Suitable) Reduced.C (fun _ hz => Reduced.C_cd contDiffAt_id hz) c_eval
      (strip_eval (h.mono e) (hu.mono e) x cx tl hx)
      (fun a => (strip_props h hu (a.up e) x (tl a) (hx.ev a)).2.1)
      (v := (0, v.j1.uncurry x)) (.pair .zero (by
        simp only [Ground.uncurry_j1]
        exact hv.eval e x cx tl hx))

end

/-! ## Messages -/

section
variable (h : ReadyBoard p W s) (hn : Slot p W t s n)
include h hn

lemma readX (hu : DirFeed p W t s u) (i : Hy ℕ) : Eval W (s.setup.readX u n i) :=
  (sounds hu).sample_dot h hn (recvX h i) <| here_all fun _ hm =>
    .inl (mem_iUnion.mpr ⟨i, .inl (.inl hm)⟩)

lemma readA (hu : DirFeed p W t s u) (i : Hy ℕ) : Eval W (s.setup.readA u n i) :=
  (sounds hu).sample_dot h hn (recvA h i) <| here_all fun _ hm =>
    .inl (mem_iUnion.mpr ⟨i, .inr hm⟩)

lemma readC {f : Var (Ground (Vec ℝ))} (hf : Sounding p W t s f) (i : Hy ℕ) :
    Eval W (s.setup.readC f n i) :=
  hf.sample_dot h hn (recvC h i) <| here_all fun _ hm =>
    .inl (mem_iUnion.mpr ⟨i, .inl (.inr hm)⟩)

lemma readScale (hu : DirFeed p W t s u) : Eval W (s.readScale u n) :=
  (sounds hu).sample_dot h hn (recv h) <| here_all fun _ hm => .inr hm

lemma output (hu : Feed p W t s u) (i : Hy ℕ) : Eval W (s.output u n i) :=
  (readA h hn (feed_dir hu) i).add (h.xi .rfl n hn.eval i)

structure Messages (p : Precision) (W : Work) (n : Var ℤ) (m : Var (Signals ℝ)) : Prop where
  x (i : Hy ℕ) : Comp (plan p) W (m.x n i)
  c (i : Hy ℕ) : Comp (plan p) W (m.c n i)
  a (i : Hy ℕ) : Comp (plan p) W (m.a n i)
  scale : Comp (plan p) W (m.scale n)

lemma signals (hu : Feed p W t s u) : Messages p W n (s.signals u) where
  x := readX h hn (feed_dir hu)
  c := readC h hn (sounds_C h hu)
  a := output h hn hu
  scale := (readScale h hn (feed_dir hu)).sub (h.bias .rfl n hn.eval)

lemma dsignals (hu : Feed p W t s u) (hv : DirFeed p W t s v) :
    Messages p W n (s.dsignals u v) where
  x := readX h hn hv
  c := readC h hn (sounds_dC h hu hv)
  a i := (readA h hn hv i).add .zero
  scale := readScale h hn hv

end

/-! ## Actuation

Slots are separated for actuation even without use of a precise margin:
the range of active fractional parts is contained in the second half.
-/

def repeatAt (m : Signals ℝ) (n : ℤ) : Signals ℝ :=
  (fun _ => m.x n, fun _ => m.c n, fun _ => m.a n, fun _ => m.scale n)

omit [Session] in
lemma repeat_ok {s : Scene} (h : ∃ pad > 0, s.Timed pad) (hs : 0 < s.setup.span)
    (m : Signals ℝ) (x : V 4) (n : ℤ)
    (hx : x 0 - n * s.setup.span ∈ Ioo 0 (3/2 * s.setup.span)) :
    (s.act (repeatAt m n)).uncurry x = (s.act m).uncurry x := by
  let k := slabNo s.setup.span (x 0)
  have hk : n ≤ k := Int.le_floor.mpr ((le_div_iff₀ hs).mpr (sub_pos.mp hx.1).le)
  rcases hk.eq_or_lt with e | e
  · exact congrFun (s.act_congr (e ▸ rfl)) _
  have he : (n : ℝ) + 1 ≤ k := by exact_mod_cast e
  obtain ⟨pad, hp, ht⟩ := h
  have off (m : Signals ℝ) : (s.act m).uncurry x = 0 := by
    by_contra ne
    have hl : s.setup.span / 2 + pad ≤ x 0 - k * s.setup.span :=
      (ht.act hs hp m _ _ ne).1
    rarith [hl, hx.2, hp, mul_le_mul_of_nonneg_right he hs.le]
  exact (off _).trans (off _).symm

section
variable (h : ReadyBoard p W s)
include h

lemma select (x : Var (V 4)) (cx : Eval W x) (tl : ∀ [Point], Active W → Lim (x 0 - t)) :
    ∃ n : Var ℤ, Slot p W t s n ∧
      Here W (x 0 - n * s.setup.span ∈ Ioo 0 (3/2 * s.setup.span)) := by
  have z : Eval W (x 0 / s.setup.span - 3/2/2) :=
    ((cx.app 0).div (span_eval h) fun a => by
      ugrow [year_poly (p := p), ((span_std h a).map Inv.inv).level_bound,
        (span_pos h).ev a]).sub (Reduced.comp_half (Reduced.comp_half .ofNat))
  obtain ⟨n, cn, e⟩ := z.half_roll (.const (3/4)) (filter_all _ => by norm_num)
  have he : Here W (x 0 - n * s.setup.span ∈ Ioo 0 (3/2 * s.setup.span)) := here_all by
    have hh := abs_lt.mp (¿e)
    have hp := (¿(span_pos h))
    have lo : n < x 0 / s.setup.span := by rarith [hh.1]
    have hi : x 0 / s.setup.span < n + (3/2:ℝ) := by rarith [hh.2]
    exact ⟨sub_pos.mpr ((lt_div_iff₀ hp).mp lo),
      by rarith [(div_lt_iff₀ hp).mp hi]⟩
  refine ⟨n, ⟨cn, fun a => ?_⟩, he⟩
  have ht := tl a
  unfold Lim at ht ⊢
  rw [show (fun [UIdx] => n * s.setup.span - t) =
      (fun [UIdx] => (x 0 - t) - (x 0 - n * s.setup.span)) from funext fun _ => by abel]
  ugrow [ht, (he.ev a).left, (he.ev a).right, (span_std h a).level_bound]

lemma sum_board (N : Setup → ℕ) (f : Var (ℕ → Ambient))
    (cf : ∀ i : Hy ℕ, Eval W (f i)) :
    Eval W (∑ i ∈ Finset.range (N s.setup), f i) := by
  obtain ⟨_, hc, eq, _⟩ := h.fixed
  refine (Comp.sum_range_std
    ((hc.standard.map fun c => N c.setup).mono year_le) (f := f) fun i _ => cf i).congr ?_
  exact here_all by dsimp only; rw [← ¿eq]; rfl

omit h in
lemma eval_target_jet (z : Var (Jet1 (Vec ℝ))) (cz : Eval W z) :
    Eval W (PDE.Ein.target z.1, fun i => PDE.Ein.target (z.2 i)) := by
  have target (b : Var (Vec ℝ)) (cb : Eval W b) :
      Eval W (PDE.Ein.target b) := cb.pair (.pair .zero .zero)
  exact (target _ cz.fst).pair (.pi_fixed fun j => target _ (cz.snd.app j))

lemma act_repeated {m : Var (Signals ℝ)} (cm : Messages p W n m)
    (x : Var (V 4)) (cx : Eval W x) :
    Eval W ((s.act (repeatAt m n)).uncurry x) := by
  have w (i : Hy ℕ) : Eval W ((s.XWire i).uncurry x) :=
    (eval_target_jet _ ((sendX h i).eval_j .rfl x cx)).pair .zero
  have v (i : Hy ℕ) : Eval W ((s.CWire i).uncurry x) :=
    .pair .zero (.pair .zero (((sendC h i).eval .rfl x cx).neg.pair .zero))
  have a (i : Hy ℕ) : Eval W ((s.AWire i).uncurry x) :=
    .pair .zero (.pair .zero (((sendA h i).eval .rfl x cx).pair .zero))
  have r : Eval W (s.scaleWire.uncurry x) :=
    .pair .zero (((send h).eval_j .rfl x cx).pair .zero)
  have xsum := sum_board h Setup.nx (fun i => m.x n i • (s.XWire i).uncurry x)
    (fun i => (cm.x i).smul (w i))
  have csum := sum_board h Setup.nc (fun i => m.c n i • (s.CWire i).uncurry x)
    (fun i => (cm.c i).smul (v i))
  have asum := sum_board h Setup.na (fun i => m.a n i • (s.AWire i).uncurry x)
    (fun i => (cm.a i).smul (a i))
  have out := ((xsum.add csum).add asum).add (cm.scale.smul r)
  exact out

lemma act_eval {m : Var (Signals ℝ)}
    (cm : ∀ n : Var ℤ, Slot p W t s n → Messages p W n m)
    (x : Var (V 4)) (cx : Eval W x) (tl : ∀ [Point], Active W → Lim (x 0 - t)) :
    Eval W ((s.act m).uncurry x) := by
  obtain ⟨n, hn, hx⟩ := select h x cx tl
  obtain ⟨c, hc, eq, _⟩ := h.fixed
  refine (act_repeated h (cm n hn) x cx).congr ?_
  exact here_all
    have tm : ∃ pad > 0, (panel s).Timed pad := by rw [¿eq]; exact ¡hc.timed
    let ⟨pad, hp, hu⟩ := tm
    repeat_ok (s := s) ⟨pad, hp, hu.setup, hu.recv, hu.send⟩ ¿(span_pos h) m x n ¿hx

lemma env_eval (hu : Feed p W t s u)
    (x : Var (V 4)) (cx : Eval W x) (tl : ∀ [Point], Active W → Lim (x 0 - t)) :
    Eval W ((s.env u).uncurry x) :=
  (base_eval h x cx).add (act_eval h (fun _ hn => signals h hn hu) x cx tl)

lemma denv_eval (hu : Feed p W t s u) (hv : DirFeed p W t s v)
    (x : Var (V 4)) (cx : Eval W x) (tl : ∀ [Point], Active W → Lim (x 0 - t)) :
    Eval W ((s.denv u v).uncurry x) :=
  act_eval h (fun _ hn => dsignals h hn hu hv) x cx tl

end

/-! ## Simple paint boards -/

omit [Session] in
lemma xi_expand {c : Hy Setup} {T : Hy ℝ} {ξ : Var (Slots ℝ)}
    (sr : Std P.stage (c.reps T)) (hr : Ev (0 < c.reps T)) (hv : Here W (c.Valid T ξ))
    (eval : ∀ (n : Hy ℤ) (i : Hy ℕ), Ev ((n, i) ∈ c.cells T) → Comp P W (ξ n i))
    (n : Var ℤ) (cn : Comp P W (n : Var ℝ)) (i : Hy ℕ) : Comp P W (ξ n i) := by
  by_cases hi : Ev (i < c.na)
  · let r : Hy ℕ := c.reps T
    let j : Var ℤ := n % (r : ℤ)
    have cr : ExactRat P W (r : Var ℝ) := .nat (.std sr)
    have cj : ExactRat P W (j : Var ℝ) :=
      (cn.int_exact.sub (cr.mul (cn.int_exact.div cr).floor_int)).congr
        (here_all by simp [j, Int.emod_def, Int.floor_div_natCast])
    have hj : Here W (0 ≤ j ∧ j < (r : ℤ)) := here_all
      let pos : 0 < (r : ℤ) := Int.natCast_pos.mpr ¡hr
      ⟨Int.emod_nonneg _ pos.ne', Int.emod_lt_of_pos _ pos⟩
    refine (Comp.select_nat P (fun k => ξ k i) cj.toNat.run sr
      (here_all (Int.toNat_lt (¿hj).1).mpr (¿hj).2) (fun k hk => eval _ _ (filter_all _ =>
        Setup.mem_cells.mpr ⟨⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr ¡hk⟩, ¡hi⟩))).congr ?_
    exact here_all by
      dsimp only
      rw [Int.toNat_of_nonneg (¿hj).1]
      exact congrFun ((¿hv).emod n) i
  · exact Comp.zero.congr (here_all ((¿hv).2 n i (not_lt.mp ¡(ev_not.mpr hi))).symm)

omit [Session] in
lemma basic {r : ℝ} (hr : Comp P W r) : EvalPaint P W (Paint.basic r) where
  dell _ e _ _ _ _ := by
    refine .pi_fixed fun i => ?_
    change Comp _ _ ((Pi.single 0 (2 * r) : Vec ℝ) i)
    simp only [Pi.single_apply]
    split
    · exact .mul .ofNat (hr.mono e)
    · exact .zero
  lam _ _ _ _ _ _ := .zero
  send _ _ _ _ _ _ := .zero
  recv _ _ _ _ _ _ := .zero

omit [Session] in
theorem stage : StageTheory where
  ready_shrink ss _ sm ti pe es := {
    fixed := ⟨_, {
      standard := ss.map Setup.shrink
      smooth := filter_all _ => (¡sm).shrink
      timed := filter_all _ =>
        let ⟨pad, hp, h⟩ := (¡ti)
        ⟨pad, hp, h.shrink⟩
      periodic := filter_all _ => ⟨_, (¡pe).shrink⟩
    }, here_all rfl, es, basic (.neg .one)⟩
    xi _ _ _ _ _ := .zero
    bias _ _ _ _ := .zero }
  ready_expand ss st sm ti pe es hv eval := {
    fixed := ⟨_, {
      standard := ss.map fun s => s.expand 0
      smooth := filter_all _ => (¡sm).expand
      timed := filter_all _ =>
        let ⟨pad, hp, h⟩ := (¡ti)
        ⟨pad, hp, h.expand⟩
      periodic := filter_all _ => ⟨_, (¡pe).expand Setup.valid_zero⟩
    }, here_all rfl, es, basic .one⟩
    xi _ e :=
      xi_expand ((ss.map₂ st Setup.reps).mono year_le)
        (filter_all _ => (¡pe).reps_pos) (hv.mono e) fun n i hn => (eval n i hn).mono e
    bias _ _ _ _ := .zero }
  env := env_eval
  denv := denv_eval
  output h hu _ cn hn := output h ⟨cn, hn⟩ hu
  readScale h hu _ cn hn := readScale h ⟨cn, hn⟩ (feed_dir hu)

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.CPU.DrumProof.stage

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.DrumProof

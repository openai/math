module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LaunchDepth.OnePicardStep

/-!
# Tape solver

Convergence, parameter dependence, and Taylor law.

## Picard convergence

We apply the raw-panel fixed point conclusions.
-/

open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.Hyperfinite
open OAI.Analysis.NormEstimates OAI.Analysis.PotentialTheory.BiotSavart

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace VorticityPreparation.LaunchDepth

open Analysis.AsymptoticField Set Filter
open scoped FastCol FastMatrix FastNormed Topology Matrix Matrix.Norms.Elementwise

variable [Scale]

namespace Tape

section Picard

variable {e : EvalParams} {big : Bool} {T : Tape} {F : Force} {w w' : State} {u : 𝓡}

lemma iter_zero : T.iter e F w u 0 = 0 := rfl

lemma iter_succ (n) : T.iter e F w u (n + 1) = T.step e F w u (T.iter e F w u n) :=
  Function.iterate_succ_apply' ..

namespace Run

variable [NearlyInternal.ColKernelTheory]

section

variable (hr : Run e big T F w u)
include hr

lemma iter_valid (n) : T.ValidPath e big (T.iter e F w u n) :=
  hr.strict.iterate_mem ValidPath.box.zero n

lemma valid : T.ValidPath e big (T.solve e F w u) :=
  hr.strict.fp_mem

lemma fixed : EqOn (T.solve e F w u) (T.step e F w u (T.solve e F w u)) T.times :=
  panel_same.mp hr.strict.fp_eq

lemma unique {z} (hz : T.ValidPath e big z) (ht : T.Trace w z (T.slope e F u z)) :
    EqOn z (T.solve e F w u) T.times :=
  panel_same.mp (hr.strict.unique hz (panel_same.mpr ((hr.trace_iff hz).mp ht))
    hr.valid hr.strict.fp_eq)

lemma trace : T.Trace w (T.solve e F w u) (T.slope e F u (T.solve e F w u)) :=
  (hr.trace_iff hr.valid).mpr hr.fixed

lemma finish_good : (T.finish e F w u).Good e big := hr.valid.good T.end_mem

lemma conv {f} (hf : T.ValidPath e big f) {q} (hq : q ∈ T.times) (b p) :
    Tendsto (fun n => (T.step e F w u)^[n] f q b p) atTop (𝓝 (T.solve e F w u q b p)) :=
  (hr.strict.unif_of_mem hf).tendsto (⟨_, hq⟩, b, p)

lemma error (n : ℕ) {q} (hq : q ∈ T.times) (b p) :
    ‖T.iter e F w u n q b p - T.solve e F w u q b p‖ ≤ e.L⁻¹ ^ n * e.R :=
  ((hr.strict.estimate ValidPath.box.zero n).symm ValidPath.box).small
    ValidPath.bound (⟨_, hq⟩, b, p)

lemma iter_tendsto {q} (hq : q ∈ T.times) (b p) :
    Tendsto (fun n => T.iter e F w u n q b p) atTop (𝓝 (T.solve e F w u q b p)) :=
  hr.conv ValidPath.box.zero hq b p

end

lemma lip (hr : Run e false T F w u) (hw : w'.OK e)
    {M} (h : ∀ b p, ‖w b p - w' b p‖ ≤ M) {q} (hq : q ∈ T.times) (b p) :
    ‖T.solve e F w u q b p - T.solve e F w' u q b p‖ ≤ M := by
  have hr' := hr.withInit hw.good
  refine le_of_tendsto ((hr.iter_tendsto hq b p).sub (hr'.iter_tendsto hq b p)).norm
    (.of_forall (fun n => ?_))
  induction n generalizing q b p with
  | zero =>
    rw [iter_zero, iter_zero, sub_self, norm_zero]
    exact (norm_nonneg _).trans (h b p)
  | succ n ih =>
    rw [iter_succ, iter_succ]
    exact hr.step_lip (hr.iter_valid n) (hr'.iter_valid n) (fun _ => ih) h hq b p

/-! ### Refined bounds on the physical solution -/

variable (hr : Run e true T F w u)
include hr

private lemma increment {q} (hq : q ∈ T.times) :
    T.solve e F w u q - w = T.advance e F u (T.solve e F w u) q :=
  sub_eq_iff_eq_add'.mpr (hr.fixed hq)

lemma change_N {q} (hq : q ∈ T.times) (b p) :
    ‖(T.solve e F w u q).N b p - w.N b p‖ ≤ e.L ^ 3 * e.R * ‖F.a b p‖ := by
  change ‖State.N (T.solve e F w u q - w) b p‖ ≤ _
  rw [hr.increment hq]
  exact hr.advance_N hr.valid hq b p

lemma change_curl {K} (ha : ∀ b p, e.L ^ 3 * e.R ^ 2 * ‖F.a b p‖ ≤ K)
    {q} (hq : q ∈ T.times) (b p) :
    ‖ccurl univ ((T.solve e F w u q).N b) p - ccurl univ (w.N b) p‖ ≤ K := by
  have hv := (hr.valid.good hq).ok
  have hd := ((hv.sub hr.init.ok).bN b).rebind (B := K / e.R)
    (fun p => (hr.change_N hq b p).trans (by eval_bound e (ha b p)))
  rw [← hv.curl_sub hr.init.ok]
  exact (hd.ccurl.bound p).trans (by rw [inv_inv, mul_div_cancel₀ _ e.R_pos.ne'])

lemma change_x {q} (hq : q ∈ T.times) {M}
    (ha : ∀ b p, e.L ^ 3 * e.R * ‖F.a b p‖ ≤ M)
    (hM : ∀ b p, ‖w.N b p‖ ≤ M) (b p) :
    ‖(T.solve e F w u q).x b p - w.x b p‖ ≤ e.L ^ 4 * M := by
  change ‖State.x (T.solve e F w u q - w) b p‖ ≤ _
  rw [hr.increment hq]
  exact hr.advance_x hr.valid hq
    (fun _ hy b p => um_pass ((hr.change_N hy b p).trans (ha b p)) (hM b p)) b p

lemma change_dx {q} (hq : q ∈ T.times) {K}
    (ha : ∀ b p, e.L ^ 3 * e.R ^ 2 * ‖F.a b p‖ ≤ K)
    (hK : ∀ b p, ‖ccurl univ (w.N b) p‖ ≤ K) (b p) :
    ‖jacobianWithin univ ((T.solve e F w u q).x b) p -
      jacobianWithin univ (w.x b) p‖ ≤ e.L ^ 8 * K := by
  have hv := (hr.valid.good hq).ok
  rw [← jacobianWithin_sub (hv.bx b).reg.atPoint.diff
    (hr.init.ok.bx b).reg.atPoint.diff]
  have hl := hr.advance_lip hr.valid hq
    (fun _ hy b p => um_pass (hr.change_curl ha hy b p) (hK b p)) b
  rw [← hr.increment hq] at hl
  exact jacobianWithin_of_lip ((norm_nonneg _).trans (hl.bound p)) hl.lip p

end Run
end Picard

/-!
## Dependence on parameters

Near-internality and analytic disc properties of the solver.
We include analyticity *along time slots*, using locally analytic primitives.
-/

section Parameters

variable {e : EvalParams} {big : Bool}

/-! ### Near-internality -/

variable {ι : Type} {ι₀ : ℕ → Type} [Model ι ι₀] {s : Set ι}

/-- Parameter families (even tape length may vary). -/
structure RunNI (e : EvalParams) (big : Bool) (T : ι → Tape)
    (F : ι → Force) (w : ι → State) (u : ι → 𝓡) (s : Set ι) : Prop where
  run {j} : j ∈ s → Run e big (T j) (F j) (w j) (u j)
  tape : Tape.NIFam e T s
  force : Force.NIFam F s
  init : State.NIFam w s
  clock : NearlyInternalOn u s

def bundle (T : ι → Tape) (s : Set ι) :=
  {p : ι × Slot | p.1 ∈ s ∧ p.2 ∈ (T p.1).times}

def slotBundle (T : ι → Tape) (s : Set ι) :=
  {p : ι × Slot | p.1 ∈ s ∧ p.2 ∈ (T p.1).slots}

lemma ni_rise {T : ι → Tape} {v : ι → Slot → State}
    (h : ∀ i ∈ s, (T i).n.Small) (hn : NearlyInternalOn (fun i => (T i).n) s)
    (hv : State.NIFam (fun p => v p.1 p.2) (slotBundle T s)) :
    State.NIFam (fun p => (T p.1).rise (v p.1) p.2) (bundle T s) := fun b =>
  ni_integral (T := fun p => T p.1.1) (f := fun p y => v p.1.1 y b p.2)
    (fun _ hp => h _ hp.1.1)
    (hn.comp (f := fun p : (ι × Slot) × AsymptoticVector3 => p.1.1)
      NearlyInternalOn.id.fst.fst (fun _ hp => hp.1.1))
    ((hv b).comp ((NearlyInternalOn.id.fst.fst.fst.prod NearlyInternalOn.id.snd).prod
      NearlyInternalOn.id.fst.snd)
      (fun _ hp => ⟨⟨hp.1.1.1, hp.2⟩, hp.1.2⟩))
    NearlyInternalOn.id.fst.snd (fun _ hp => hp.1.2)

namespace RunNI

variable {T : ι → Tape} {F : ι → Force} {w : ι → State} {u : ι → 𝓡}
variable (hr : RunNI e big T F w u s)
include hr

section

variable {f : ι → Slot → State} (hv : ∀ i ∈ s, (T i).ValidPath e big (f i))
    (hn : State.NIFam (fun p => f p.1 p.2) (bundle T s))
include hv hn

lemma slope_ni : State.NIFam
    (fun p => (T p.1).slope e (F p.1) (u p.1) (f p.1) p.2) (slotBundle T s) := by
  have hfst : MapsTo Prod.fst (slotBundle T s) s := fun _ hp => hp.1
  have hs : slotBundle T s ⊆ bundle T s :=
    fun _ hp => ⟨hp.1, slots_subset_times _ hp.2⟩
  exact (hr.tape.scene.ni_rhs (State.NIFam.mono hn hs)
    (hr.force.comp NearlyInternalOn.id.fst hfst) (fun p hp =>
      ⟨(hr.run hp.1).tape.scene hp.2, ((hv _ hp.1).slot hp.2).ok, (hr.run hp.1).force⟩)).smul
    ((hr.clock.comp NearlyInternalOn.id.fst hfst).mul
      (hr.tape.gain.comp (NearlyInternalOn.id.fst.prod NearlyInternalOn.id.snd.fst)
        (fun _ hp => ⟨hp.1, hp.2.1⟩)))

lemma ni_step :
    State.NIFam (fun p => (T p.1).step e (F p.1) (w p.1) (u p.1) (f p.1) p.2)
      (bundle T s) := by
  unfold step
  exact (hr.init.comp NearlyInternalOn.id.fst (fun _ hp => hp.1)).add
    (ni_rise (v := fun i => (T i).slope e (F i) (u i) (f i))
      (fun _ hi => (hr.run hi).tape.small) hr.tape.n (hr.slope_ni hv hn))

end

variable [NearlyInternal.ColKernelTheory]

lemma ni_iter (n) :
    State.NIFam (fun p => (T p.1).iter e (F p.1) (w p.1) (u p.1) n p.2) (bundle T s) := by
  induction n with
  | zero => exact fun _ => .const _
  | succ n ih =>
    simp only [iter_succ]
    exact hr.ni_step (f := fun i => (T i).iter e (F i) (w i) (u i) n)
      (fun _ hi => (hr.run hi).iter_valid n) ih

lemma ni_solve :
    State.NIFam (fun p => (T p.1).solve e (F p.1) (w p.1) (u p.1) p.2) (bundle T s) :=
  fun b => niOn_of_tendstoUniformlyOn (fun n => hr.ni_iter n b) (squeeze_uniformlyOn (e.decay _)
    (fun n _ hp => um_symm ((hr.run hp.1.1).error n hp.1.2 b _)))

theorem ni_finish :
    State.NIFam (fun j => (T j).finish e (F j) (w j) (u j)) s :=
  hr.ni_solve.comp (g := fun j => (j, (T j).n, 0))
    (NearlyInternalOn.id.prod (hr.tape.n.prod (NearlyInternalOn.const 0)))
    (fun _ hi => ⟨hi, end_mem _⟩)

end RunNI

/-! ### Discs -/

private lemma plot_limit {T : 𝓡 → Tape} {F : 𝓡 → Force} {w : 𝓡 → State} {u : 𝓡 → 𝓡}
    [NearlyInternal.ColKernelTheory]
    (hr : ∀ z, ‖z‖ < 1 → Run e big (T z) (F z) (w z) (u z))
    {q : 𝓡 → Slot} (hq : ∀ z, ‖z‖ < 1 → q z ∈ (T z).times)
    (h : ∀ n, State.Plot (fun z => (T z).iter e (F z) (w z) (u z) n (q z))) :
    State.Plot (fun z => (T z).solve e (F z) (w z) (u z) (q z)) :=
  fun b p => (BDisc.of_pointwise_limit (.of_forall fun n => (h n b p).bdisc
    (fun z hz => (((hr z hz).iter_valid n).good (hq z hz)).ok.bound b p))
    (fun z hz => (hr z hz).iter_tendsto (hq z hz) b p)).disc

namespace RunPlot

variable [NearlyInternal.ColKernelTheory]
variable {T : 𝓡 → Tape} {F : 𝓡 → Force} {w : 𝓡 → State} {u : 𝓡 → 𝓡}
variable (hr : RunPlot e big T F w u)
include hr

lemma plot_solve {q} (hq : q ∈ (T 0).times) :
    State.Plot (fun z => (T z).solve e (F z) (w z) (u z) q) := by
  refine plot_limit (fun _ => hr.run) (fun _ hz => hr.times_in hz hq) (fun n => ?_)
  induction n generalizing q with
  | zero => exact .const _
  | succ n ih =>
    simp only [iter_succ]
    exact hr.step_plot (fun _ hz => (hr.run hz).iter_valid n) (fun _ => ih) hq

end RunPlot

/-! ### Time discs -/

variable {T : Tape} {i : Hyper ℕ} {t d : 𝓡}

private lemma inside_collar (ht : t ∈ collar) (hd : ‖d‖ ≤ 1)
    {z : 𝓡} (hz : ‖z‖ < 1) : t + z * d ∈ collar :=
  collar_add ht (by rw [norm_mul]; exact (mul_le_of_le_one_right (norm_nonneg _) hd).trans_lt hz)

private lemma time_disc {Y : Type} {Y₀ : ℕ → Type} [Model Y Y₀]
    [NormedAddCommGroup Y] [NormedSpace 𝓡 Y] [ModelVectorSpace Y Y₀] {f : Slot → Y}
    (hn : NearlyInternalOn f T.slots) (hi : i < T.n) (ht : t ∈ collar) (hd : ‖d‖ ≤ 1)
    (hf : Disc (fun z => f (i, t + z * d))) :
    Disc (fun z => T.integral f (i, t + z * d)) := by
  simp only [integral_def, sumAt, ite_eq_left hi]
  exact (Disc.const _).add (hf.primitive collar_ord (hn.holdLeft hi) zero_collar
    (fun _ => inside_collar ht hd))

namespace Run

variable {F : Force} {w : State} {u : 𝓡} (hr : Run e big T F w u)
    (hi : i < T.n) (ht : t ∈ collar) (hd : ‖d‖ ≤ 1)
    (hs : Scene.Plot e (fun z => T.scene (i, t + z * d)))
include hr hi ht hd hs

lemma step_time {f} (hv : T.ValidPath e big f)
    (hf : State.Plot (fun z => f (i, t + z * d))) :
    State.Plot (fun z => T.step e F w u f (i, t + z * d)) := by
  have hx z (hz : ‖z‖ < 1) : (i, t + z * d) ∈ T.slots := ⟨hi, inside_collar ht hd hz⟩
  intro b p
  have hslope := (RunPlot.slope_bdisc (fun _ _ => hr) (fun _ _ => hv) hx hs (.const F) hf
    (Disc.const (u * T.gain i)) b p).disc
  exact (Disc.const (w b p)).add (time_disc ((hr.slope_ni hv).at_point b p) hi ht hd hslope)

variable [NearlyInternal.ColKernelTheory]

lemma time_plot : State.Plot (fun z => T.solve e F w u (i, t + z * d)) := by
  refine plot_limit (fun _ _ => hr)
    (q := fun z => (i, t + z * d)) (fun _ hz => ⟨hi.le, inside_collar ht hd hz⟩) (fun n => ?_)
  induction n with
  | zero => exact .const _
  | succ n ih =>
    simp only [iter_succ]
    exact hr.step_time hi ht hd hs (hr.iter_valid n) ih

end Run

variable [NearlyInternal.ColKernelTheory]

lemma RunPlot.disk {t f w u} (h : RunPlot e big t f w u)
    {q} (hq : q ∈ (t 0).times) :
    State.Disk e (fun z => (t z).solve e (f z) (w z) (u z) q) :=
  ⟨fun hz => ((h.run hz).valid.good (h.times_in hz hq)).ok, h.plot_solve hq⟩

lemma disk {F : 𝓡 → Force} {w : 𝓡 → State} {u : 𝓡 → 𝓡}
    (h : ∀ z, ‖z‖ < 1 → T.Run e big (F z) (w z) (u z))
    (hf : Force.Plot F) (hw : State.Plot w) (hu : Disc u)
    {q} (hq : q ∈ T.times) :
    State.Disk e (fun z => T.solve e (F z) (w z) (u z) q) :=
  RunPlot.disk (t := fun _ => T) ⟨fun {z} => h z, .const _, hf, hw, hu⟩ hq

end Parameters

/-!
## Triangular computation in the clock parameter

Replace the solver trajectory in the right side by its Taylor
truncation. For the next degree the result is still exact: use
the sup estimate on a change of the right side at a tiny clock
(which in particular charges an extra power of the clock parameter),
then the disc remainder criterion for equality of coefficients.
-/

variable {e : EvalParams} {T : Tape} {F : Force} {w : State}

/-- Taylor approximation through degree n, in the tiny-clock parameter. -/
def taylor (T : Tape) (e : EvalParams) (F : Force) (w : State)
    (n : ℕ) (u : 𝓡) (q : Slot) : State :=
  fun b p => ∑ k ∈ Finset.range (n + 1),
    u ^ k • dcoeff (fun z => T.solve e F w (e.clock * z) q b p) k

structure Tiny (e : EvalParams) (T : Tape) (F : Force) (w : State) : Prop where
  tape : T.OK e
  force : F.OK e
  init : w.OK e

namespace Tiny

variable (h : Tiny e T F w)
include h

lemma run {z} (hz : ‖z‖ < 1) : T.Run e false F w (e.clock * z) :=
  h.tape.tiny h.force h.init hz.le

lemma plot :
    RunPlot e false (fun _ => T) (fun _ => F) (fun _ => w) (fun z => e.clock * z) :=
  ⟨h.run, .const _, .const _, .const _, (Disc.const _).mul Disc.id⟩

variable [NearlyInternal.ColKernelTheory]

lemma disk {q} (hq : q ∈ T.times) :
    State.Disk e (fun z => T.solve e F w (e.clock * z) q) :=
  h.plot.disk hq

variable (n : ℕ)

lemma valid {u} (hu : ‖u‖ < 1) : T.ValidPath e false (T.taylor e F w n u) where
  good {q} hq := by
    let v z := T.solve e F w (e.clock * z) q
    have : T.taylor e F w n u q = ∑ k ∈ Finset.range (n + 1), u ^ k • State.coeff v k := by
      funext b p; rw [Finset.sum_apply, Finset.sum_apply]; rfl
    rw [this]
    exact (State.OK.sum (fun k _ => ((h.disk hq).ok_coeff k).smul
      (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hu.le))).good
  ni b := NearlyInternalOn.sum fun k _ => (NearlyInternalOn.const _).smul
    (BDisc.ni_dcoeff (fun _ hp => (h.disk hp.1).bdisc b _)
      (fun _ hz => (h.run hz).valid.ni b) k)

lemma disk_step {q} (hq : q ∈ T.times) :
    State.Disk e (fun z => T.step e F w (e.clock * z) (T.taylor e F w n z) q) where
  ok hz := (((h.run hz).valid_step (h.valid n hz)).good hq).ok
  plot := h.plot.step_plot (fun _ => h.valid n)
    (fun _ hy b p => (((h.disk hy).bdisc b p).dtrunc (n + 1)).disc) hq

lemma error_step {z} (hz : ‖z‖ < 1) {q} (hq : q ∈ T.times) (b p) :
    ‖T.solve e F w (e.clock * z) q b p -
      T.step e F w (e.clock * z) (T.taylor e F w n z) q b p‖ ≤
      ‖z‖ ^ (n + 2) * (‖e.clock‖ * (e.R ^ 6 * e.R)) := by
  have hr := h.run hz
  have hl := hr.change_diff hr.valid (h.valid n hz)
    (fun _ hy b p => ((h.disk hy).bdisc b p).remainder_le (n + 1) hz) hq b p
  rw [norm_mul, ← hr.fixed hq] at hl
  exact hl.trans_eq (by rw [pow_succ _ (n + 1)]; ac_rfl)

lemma eval {q} (hq : q ∈ T.times) (u : 𝓡) (j : Reader.Test) :
    j.eval (T.taylor e F w n u q) =
      ∑ k ∈ Finset.range (n + 1),
        u ^ k * dcoeff (fun z => j.eval (T.solve e F w (e.clock * z) q)) k := by
  simp only [j.eval_eq, taylor, map_sum, map_smul,
    ((h.disk hq).bdisc j.room j.point).dcoeff_map j.proj, smul_eq_mul]

lemma coeff_step {q} (hq : q ∈ T.times) (j : Reader.Test) :
    dcoeff (fun z => j.eval (T.step e F w (e.clock * z) (T.taylor e F w n z) q)) (n + 1) =
    dcoeff (fun z => j.eval (T.solve e F w (e.clock * z) q)) (n + 1) := by
  symm
  refine ((h.disk hq).test j).dcoeff_eq_of_le ((h.disk_step n hq).test j)
    (C := ‖e.clock‖ * (e.R ^ 6 * e.R)) (fun _ hz => ?_) _ (Nat.lt_succ_self _)
  rw [← j.eval_sub]
  exact (j.norm_eval_le _).trans (h.error_step n hz hq _ _)

end Tiny

variable [NearlyInternal.ColKernelTheory]

theorem NIFam.ni_taylor {ι : Type} {ι₀ : ℕ → Type} [Model ι ι₀] {s : Set ι} {e T F w}
    (ht : NIFam e T s) (hF : Force.NIFam F s) (hw : State.NIFam w s)
    (h : ∀ i ∈ s, (T i).OK e ∧ (F i).OK e ∧ (w i).OK e)
    (n : ℕ) (u : 𝓡) :
    State.NIFam (fun p : ι × Slot => (T p.1).taylor e (F p.1) (w p.1) n u p.2)
      {p | p.1 ∈ s ∧ p.2 ∈ (T p.1).times} := by
  have hr (i) (hi : i ∈ s) : Tiny e (T i) (F i) (w i) :=
    ⟨(h i hi).1, (h i hi).2.1, (h i hi).2.2⟩
  have hn {z} (hz : ‖z‖ < 1) : RunNI e false T F w (fun _ => e.clock * z) s :=
    ⟨fun hi => (hr _ hi).run hz, ht, hF, hw, .const _⟩
  exact fun b => NearlyInternalOn.sum fun k _ => (NearlyInternalOn.const _).smul
    (BDisc.ni_dcoeff (fun _ hp => ((hr _ hp.1.1).disk hp.1.2).bdisc b _)
      (fun _ hz => (hn hz).ni_solve b) k)

end Tape
end VorticityPreparation.LaunchDepth

end

end OAI.MathematicalPhysics.NavierStokes

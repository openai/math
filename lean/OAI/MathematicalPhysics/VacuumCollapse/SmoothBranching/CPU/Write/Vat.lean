module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Low.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Write.Quill
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Write.ArenaAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.WriteGlowAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Write.TonesAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Bridge.PayloadAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.CbFocus
import Mathlib.Analysis.Real.Pi.Bounds
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.AnalysisCompactIntegral
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.PacketJets
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Feas.ExecIntegral
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Feas.ExecElementary
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierFrequency

/-!
# The palette

Cr3 angular waveform tags. We use ordinary Fourier synthesis in the
two angular variables of a longitudinal Fourier transform.

We also prove the spectral sending lemma in preparation for the
payloads. Both these components include feasibility from quadrature.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Write.Vat

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped Ultra.UPar

section
open Ultra Param Cal Feas Bridge Stab Low MeasureTheory
open Micro (cis)
open scoped ContDiff

section

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

lemma typed_integral [Scale] [MeasureSpace F] [OpensMeasurableSpace F]
    [IsFiniteMeasureOnCompacts (volume : Measure F)]
    {p a : Hy ℝ} {x : Hy E} {s : Set F} (hs : IsCompact s)
    {f : Hy (E → F → G)} (hc : Ev (ContDiff ℝ ∞ (fun z : E × F => f z.1 z.2)))
    (ht : ∀ y : Hy F, Ev (y ∈ s) → Typed p a (fun z => f z y) x) :
    Typed p a (fun z => ∫ y in s, f z y) x := by
  intro k sk
  constructor
  · exact hc.mono fun h => contDiffAt_setIntegral_compact hs
      (fun _ _ => h.contDiffAt.of_le (by exact_mod_cast (le_top : (_ : ℕ∞) ≤ ⊤))) (by simp)
  intro j hj
  have v : Cost (a - j*p)
      (∫ y in s, ‖iteratedFDeriv ℝ j (fun z => f z y) x‖) :=
    .setIntegral (.of_forall hs.measure_lt_top) fun y hy =>
      (Cost.const _).mul_left (Cost.of_real (((ht y hy) k sk).2 j hj)).norm
  refine .trans (.of_le (.of_forall (norm_nonneg _)) ?_) v.real
  exact hc.mono fun h => by
    rw [iteratedFDeriv_setIntegral_compact hs
      (fun _ _ => h.contDiffAt.of_le (by exact_mod_cast (le_top : (_ : ℕ∞) ≤ ⊤)))]
    exact norm_integral_le_integral_norm _

lemma integral_smooth [MeasureSpace F] [OpensMeasurableSpace F]
    [IsFiniteMeasureOnCompacts (volume : Measure F)]
    {s : Set F} (hs : IsCompact s)
    {f : E → F → G} (hc : ContDiff ℝ ∞ (fun z : E × F => f z.1 z.2)) :
    ContDiff ℝ ∞ (fun z => ∫ y in s, f z y) :=
  contDiff_iff_contDiffAt.mpr fun _ =>
    contDiffAt_setIntegral_compact hs (fun _ _ => hc.contDiffAt) (by simp)

lemma jetAt_plan [Session] [Point] {r : Precision} {p a : Hy ℝ} {x : Hy E}
    {f : Hy (E → F)} (h : Typed p a f x)
    (sp : Std r.level p) (sa : Std r.level a) :
    JetAt (plan r).poly 1 1 f x := by
  have g := h 1 (.const _)
  refine .of_iter g.1 fun i hi => ((g.2 i hi).mono r.sub_le).trans (r.hh_rpow ?_).1
  have si : Std r.level i := (.const 1 : Std _ _).of_le hi
  exact sa.map₂ (si.map₂ sp (fun n x => (n:ℝ)*x)) _

end

variable [Device] [WriterMap] [Ribbons] [Playback]

/-! ## Page pitch bounds at gate -/

structure Sheet [Scale] (k : Hy ℤ) (l : Hy Lane) (p : Hy ℤ) (q : Hy ℝ) : Prop where
  job : Job k l
  mem : Ev (p ∈ pages (dest k))
  pitch : PageExp k p q
  exact : ExactCost (-q) (K k l p)
  bounds : Ev (0.97 * δ ≤ 1-q ∧ 1-q ≤ 1.03 * δ)

def gap : Hy (ℤ → Lane → ℤ → ℝ) := fun k l p => h k * K k l p

def slopeY : Hy (ℤ → Lane → ℤ → V 2) := fun k l p i =>
  (rates (cal.labelStack k)).dil (cal.time p - gateTime k l) i.succ

namespace Sheet

variable [Scale] {k : Hy ℤ} {l : Hy Lane} {p : Hy ℤ} {q : Hy ℝ}

lemma find [Bench] [Stock] [Annual] [Colors] [MarkReady] [Pitch]
    (J : Job k l) (m : Ev (p ∈ pages (dest k))) :
    ∃ q : Hy ℝ, Sheet k l p q := by
  obtain ⟨q,h⟩ := Pitch.exp J.year m
  have ksize := Pitch.page J.year h (MarkReady.known J).time_lim
  have b := Pitch.window J.year m h
  simp only [Set.mem_Icc] at b
  exact ⟨q,J,m,h,.mk' (.of_forall (K_pos ..)) ksize, by upar [b]⟩

variable [Fact Scale.Ok] (sh : Sheet k l p q)
include sh

lemma gap_cost : ExactCost (1-q) (gap k l p) :=
  (ExactCost.scale.of_same (.of_forall (h_pos k))
    ⟨(h_same sh.job.year).1.mono level_le_sub,(h_same sh.job.year).2.mono level_le_sub⟩).mul sh.exact

lemma large : Ev (1 ≤ K k l p) :=
  ((Cost.const 1).lt sh.exact (by upar [sh.bounds]) (.const _) (sh.pitch.1.map _)).mono le_of_lt

lemma angle [RatesOk] (i : Fin 2) :
    Ev (0 < slopeY k l p i) ∧ Cost (-(1.005*α)) (slopeY k l p i) ∧
    Cost (0.4*α) (slopeY k l p i)⁻¹ := by
  have hp : Ev (0 < slopeY k l p i) := .of_forall (Real.exp_pos _)
  have valid := RatesOk.valid (AliveStack.plate sh.job.year)
  have range : Ev (K k l p ^ (0.999*α) ≤ slopeY k l p i ∧
      slopeY k l p i ≤ K k l p ^ (1.001*α)) := by
    filter_upwards [sh.large, valid] with _ g h
    let r := rates (cal.labelStack k)
    have eq : slopeY k l p i = K k l p ^ r.weight i.succ := by
      rw [K,pageK,lam,← Real.exp_mul,mul_assoc,h.κ_mul_weight]
      rfl
    rw [eq]
    exact ⟨Real.rpow_le_rpow_of_exponent_le g (h.α_lower' i).le,
      Real.rpow_le_rpow_of_exponent_le g (h.α_upper' i).le⟩
  refine ⟨hp,?_,?_⟩
  · have u := sh.exact.rpow (b := 1.001*α) (by upar)
    refine (u.cost.mono ?_).of_le ?_
    · upar [sh.bounds]
    · exact (hp.and range.right).mono fun h => by simpa [abs_of_pos h.1] using h.2
  · have u := sh.exact.rpow (b := 0.999*α) (by upar)
    refine (u.inv.cost.mono ?_).of_le ?_
    · upar [sh.bounds]
    · filter_upwards [hp, range.left,u.pos] with _ g h f
      simpa [abs_of_pos g] using one_div_le_one_div_of_le f h

end Sheet

variable [Bench] [Stock] [Annual] [Colors]

/-! ## Page density -/

local notation "ω₀" => 2 * Real.pi
def axisA : Hy (ℤ → Lane → ℝ) := fun k l => (jobCanvas k l).a
def place : Hy (ℤ → Lane → ℤ → ℝ → V 2 → V 3) := fun k l p t x =>
  tx (axisA k l * t / gap k l p) (fun i => slopeY k l p i * (ω₀*x i))
def factor : Hy (ℤ → Lane → ℤ → ℝ) :=
  fun k l p => |axisA k l| / (ω₀ * gap k l p)

omit [Playback] in
lemma exactA [MarkReady] [Scale] {k : Hy ℤ} {l : Hy Lane}
    (J : Job k l) : ExactCost 0 (axisA k l) := by
  have m := MarkReady.known J
  refine .mk' m.a_pos ?_
  simpa only [Real.rpow_zero] using (show axisA k l ≐[sub] 1 from
    ⟨m.a.1.mono level_le_sub,m.a.2.mono level_le_sub⟩)

variable [Low.Program]

/-- Page density at rescaled angular argument, for synthesis in unit periods. -/
def grid : Hy (ℤ → Lane → ℤ → ℝ → V 2 → ℂ) := fun k l p t x =>
  (factor k l p : ℂ) * Weyl.vertHat (scalar k l p) (place k l p t x) ()

lemma grid_eq [UIdx] (k : ℤ) (l : Lane) (p : ℤ) (t : ℝ) (x : V 2) :
    grid k l p t x = density k l p t ((ω₀) • x) := rfl

lemma grid_smooth [UIdx] (k : ℤ) (l : Lane) (p : ℤ) :
    ContDiff ℝ ∞ (fun z : ℝ × V 2 => grid k l p z.1 z.2) := by
  have s : ContDiff ℝ ∞ (fun z : ℝ × V 2 => place k l p z.1 z.2) := by
    rw [contDiff_pi]
    intro i; induction i using Fin.cases <;> simp only [place,tx_zero,tx_succ] <;> fun_prop
  have w := (Weyl.vertHat (scalar k l p)).smooth'.comp s
  exact contDiff_const.mul (contDiff_pi.mp w ())

local notation "r₁" => 1.005 * α
local notation "r₂" => 1.02 * α

namespace Sheet
open scoped Ultra.Grow

variable [MarkReady] [RatesOk] [PayloadOk]
  [Scale] [Fact Scale.Ok] {k : Hy ℤ} {l : Hy Lane} {p : Hy ℤ} {q : Hy ℝ}
  (sh : Sheet k l p q)
include sh

lemma grid_typed {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {z : Hy E} {t : Hy (E → ℝ)} {x : Hy (E → V 2)}
    (ht : Typed r₁ r₁ (fun y => t y - t z) z)
    (hx : Typed r₁ r₁ (fun y => x y - x z) z) :
    Typed r₁ (-18) (fun y => grid k l p (t y) (x y)) z := by
  have a := exactA sh.job
  have v : Typed r₁ 0 (fun y => place k l p (t y) (x y) - place k l p (t z) (x z)) z := by
    refine .pi fun i => ?_
    induction i using Fin.cases with
    | zero =>
      refine (((Typed.const (a.cost.div sh.gap_cost)).mul ht).mono
        (.of_forall le_rfl) (by upar [sh.bounds])).congr ?_
      exact .of_forall (Filter.Eventually.of_forall fun y => by simp only [Pi.sub_apply,place,tx_zero]; ring)
    | succ i =>
      refine (((Typed.const ((sh.angle i).2.1.mul_right (Cost.const (ω₀)))).mul (hx.apply i)).mono
        (.of_forall le_rfl) (by upar)).congr ?_
      exact .of_forall (Filter.Eventually.of_forall fun y => by simp only [Pi.sub_apply,place,tx_succ]; ring)
  have m : Cost (-1) (factor k l p) :=
    (a.cost.abs.div ((ExactCost.const (by positivity : 0 < ω₀)).mul sh.gap_cost)).mono (by upar [sh.bounds])
  exact ((Typed.const m.ofReal).mul ((((PayloadOk.good sh.job sh.mem).vert.typed _).comp_centered
    (f := fun y => place k l p (t y) (x y)) v).apply ())).mono (.of_forall le_rfl) (by upar)

lemma grid_ang (t : Hy ℝ) (x : Hy (V 2)) : Typed r₁ (-18) (grid k l p t) x :=
  sh.grid_typed (by simpa only [sub_self] using Typed.zero) .id_sub

lemma grid_time (t : Hy ℝ) (x : Hy (V 2)) :
    Typed r₁ (-18) (fun u => grid k l p u x) t :=
  sh.grid_typed .id_sub (by simpa only [sub_self] using Typed.zero)

lemma range {t : Hy ℝ} {x : Hy (V 2)} (nz : Ev (grid k l p t x ≠ 0)) :
    t ≐[sub] gap k l p ∧ Ev (x ∈ Metric.closedBall 0 (1/4)) := by
  obtain ⟨t₁,x₁⟩ := (PayloadOk.good sh.job sh.mem).band (place k l p t x)
    (nz.mono fun h e => h (by rw [grid,e]; exact mul_zero _))
  constructor
  · simp only [place,tx_zero] at t₁
    have a : axisA k l ≐[sub] 1 := by simpa only [Real.rpow_zero] using (exactA sh.job).same
    ugrow [t₁, a, sh.gap_cost.pos]
  · have bound (i : Fin 2) : Ev (‖x i‖ ≤ 1 / 4) := by
      have lim := Cost.of_one x₁.1
      have c : Cost 0 (slopeY k l p i * (ω₀*x i)) :=
        lim.of_norm_le (.of_forall (by
          intro
          simpa only [angt,place,tx_succ] using norm_le_pi_norm (angt (place k l p t x)) i))
      have v : Cost (0.4*α) (x i) := by
        refine (((sh.angle i).2.2.mul_right c).mul_right (Cost.const (ω₀)⁻¹)).congr ?_
        exact (sh.angle i).1.mono fun h => by field_simp
      exact (v.norm_lt (.const (by positivity)) (by upar) (by upar) (by upar)).mono le_of_lt
    filter_upwards [bound 0,bound 1] with _ b c
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (pi_norm_le_iff_of_nonneg (by positivity)).mpr (by intro i; fin_cases i <;> assumption)

end Sheet

/-! ## Both angular phases -/

section
omit [Device] [WriterMap] [Ribbons] [Bench] [Stock] [Annual] [Colors]
  [Playback] [Low.Program]

lemma phase_typed [Scale] [Fact Scale.Ok] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : Hy E} {g : Hy (E → V 2)} {v : Hy (V 2)}
    (c : Typed 0 0 g x) (m : Cost (-(1.01*α)) v) :
    Typed r₂ 0 (fun y => cis (-(v ⬝ᵥ g y))) x := by
  have h : Typed 0 (-(1.01*α)+0) (fun y => v ⬝ᵥ g y) x := by
    have t := Typed.const (p := 0) (x := x) m
    simp only [dotProduct,Fin.sum_univ_two]
    exact ((t.apply 0).mul (c.apply 0)).add ((t.apply 1).mul (c.apply 1))
  exact h.neg.cis_finer (by upar) (by upar)

lemma phase_smooth (v : V 2) :
    ContDiff ℝ ∞ (fun y => cis (-(v ⬝ᵥ y))) := by
  simp only [cis,dotProduct,Fin.sum_univ_two]
  exact (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp
    (show ContDiff ℝ ∞ (fun y : V 2 => -(v 0*y 0+v 1*y 1)) by fun_prop))).cexp
end

section
omit [WriterMap] [Ribbons] [Bench] [Stock] [Annual] [Colors] [Playback] [Low.Program]
variable [Angular] [AngularOK] [Scale] {k : Hy ℤ} {l : Hy Lane}

lemma offset_known (J : Job k l) :
    PolyBound YY sub (fun x : Unit → ℝ => offset k l (x ())) 1 where
  powers := sub_powers
  degree := ⟨_,by upar,AngularOK.offset_poly J⟩
  val hx := AngularOK.offset_bound J _
    (((Cost.of_one hx).of_norm_le (.of_forall (norm_le_pi_norm _ ()))).real_one)

lemma offset_smooth (J : Job k l) : Ev (ContDiff ℝ ∞ (offset k l)) :=
  ((offset_known J).contDiff (id ∞)).mono fun h => h.comp
    (show ContDiff ℝ ∞ (fun x : ℝ => fun _ : Unit => x) by fun_prop)

lemma offset_typed [Fact Scale.Ok] (J : Job k l) {t : Hy ℝ} (ht : Cost 0 t) :
    Typed 0 0 (offset k l) t := by
  have arg : Typed 0 0 (fun t : ℝ => fun _ : Unit => t) t := .pi fun _ => .id ht
  apply Typed.comp (g := fun x : Unit → ℝ => offset k l (x ())) _ arg
  intro j _
  rw [Jet.zero_iff]; simp only [Real.rpow_zero]
  exact (offset_known J).jet (Cost.of_bound arg.val).bound_one j
end

/-! ## Angular analysis -/

def square : Set (V 2) := Set.Icc (-1) 1

def basis : Hy (ℤ → Lane → ℤ → Harm → ℝ → V 2 → ℂ) :=
  fun k l p n t x => cis (-(Micro.freq n ⬝ᵥ x)) * grid k l p t x

def raw : Hy (ℤ → Lane → ℤ → Harm → ℝ → ℂ) :=
  fun k l p n t => ∫ x in square, basis k l p n t x

lemma basis_smooth [UIdx] (k : ℤ) (l : Lane) (p : ℤ) (n : Harm) :
    ContDiff ℝ ∞ (fun z : ℝ × V 2 => basis k l p n z.1 z.2) :=
  ((phase_smooth _).comp contDiff_snd).mul (grid_smooth ..)

lemma raw_smooth [UIdx] (k : ℤ) (l : Lane) (p : ℤ) (n : Harm) :
    ContDiff ℝ ∞ (raw k l p n) :=
  integral_smooth isCompact_Icc (basis_smooth ..)

omit [Device] [WriterMap] [Ribbons] [Bench] [Stock] [Annual] [Colors] [Playback] [Low.Program] in
lemma square_mem (x : V 2) : x ∈ square ↔ ‖x‖ ≤ 1 := by
  simp only [square,Set.mem_Icc,Pi.le_def,Pi.neg_apply,Pi.one_apply,
    pi_norm_le_iff_of_nonneg zero_le_one,Real.norm_eq_abs,abs_le,forall_and]

namespace Sheet

variable [MarkReady] [RatesOk] [PayloadOk]
  [Scale] [Fact Scale.Ok] {k : Hy ℤ} {l : Hy Lane} {p : Hy ℤ} {q : Hy ℝ}
  (sh : Sheet k l p q)
include sh

lemma basis_angle {n : Hy Harm} (mn : Ev (n ∈ harmonics k)) (t : Hy ℝ)
    {x : Hy (V 2)} (mx : Ev (x ∈ square)) :
    Typed r₂ (-18) (basis k l p n t) x := by
  have c : Cost 0 x := (Cost.const 1).of_le (mx.mono (square_mem x).mp)
  have b : Cost (-(1.01*α)) (Micro.freq n) :=
    (Cost.const (ω₀)).smul_left (Cost.of_bound ((freq_bound sh.job.year mn).mono level_le_sub))
  exact ((phase_typed (.id c) b).mul ((sh.grid_ang t x).mono_p (by upar))).congr_cost
    (.of_forall (zero_add _))

lemma raw_typed (n : Hy Harm) (t : Hy ℝ) :
    Typed r₁ (-18) (raw k l p n) t := by
  refine typed_integral isCompact_Icc (.of_forall (basis_smooth ..)) fun x _ => ?_
  have c : Cost 0 (cis (-(Micro.freq n ⬝ᵥ x))) :=
    (Cost.const 1).of_le (.of_forall (Micro.norm_cis _).le)
  exact ((Typed.const c).mul (sh.grid_time t x)).congr_cost (.of_forall (zero_add _))

lemma grid_support (t : Hy ℝ) :
    Ev (Function.support (grid k l p t) ⊆ Metric.closedBall 0 (1/4)) :=
  ev_forall.mpr fun _ => ev_imp.mpr fun hx => (sh.range hx).2

lemma raw_range (n : Hy Harm) {t : Hy ℝ} (nz : Ev (raw k l p n t ≠ 0)) :
    t ≐[sub] gap k l p := by
  have : Ev (∃ x, grid k l p t x ≠ 0) := nz.mono fun h => by
    by_contra! hz
    exact h (by simp only [raw,basis,hz,mul_zero,integral_zero])
  obtain ⟨x,hx⟩ := ev_exists.mp this
  exact (sh.range hx).1

lemma raw_eq (t : Hy ℝ) :
    Ev (∀ n, raw k l p n t = Micro.ft (grid k l p t) (Micro.freq n)) := by
  filter_upwards [sh.grid_support t] with _ h n
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro x hx
  have hx' : grid k l p t x = 0 := by
    by_contra nz
    have m := h (show x ∈ Function.support _ from nz)
    rw [Metric.mem_closedBall,dist_zero_right] at m
    exact hx ((square_mem x).mpr (m.trans (by norm_num)))
  rw [basis,hx',mul_zero]

lemma synthesis [FocusTheory] (t : Hy ℝ) {Y : Hy (V 2)} (hy : Ev (‖Y‖ ≤ 2)) :
    ‖(∑ n ∈ harmonics k, cis (freq n ⬝ᵥ Y) * raw k l p n t) - density k l p t Y‖ ≺[powb] 1 := by
  have pos : 0 < ω₀ := by positivity
  let x : Hy (V 2) := (ω₀)⁻¹ • Y
  have hx : Ev (‖x - 0‖ ≤ 1 / 3) := hy.mono fun h => by
    rw [sub_zero,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr pos),inv_mul_le_iff₀ pos]
    linarith only [h,Real.pi_gt_three]
  have cut (j : Hy Harm) (b : ‖Micro.freq j‖ ≲[sub] hh ^ (-r₁)) : Ev (j ∈ harmonics k) := by
    have c : Cost (-r₁) (freq j) :=
      ((Cost.const (ω₀)⁻¹).smul_left (Cost.of_bound b)).congr
        (.of_forall (inv_smul_smul₀ pos.ne' (freq j)))
    have d := radius_size sh.job.year
    have e : ExactCost (-(1.01*α)) (radius k) :=
      ⟨.of_forall (Nat.cast_pos.mpr (radius_pos k)),d.1.mono level_le_sub,d.2.mono level_le_sub⟩
    exact (c.norm_lt e (by upar) (by upar) (by upar)).mono fun h => mem_harmonics.mpr h.le
  have b := synthesis_global sh.job.year.ok (by upar) (by upar) (by upar)
    (sh.grid_ang t) (sh.grid_support t) cut hx

  refine fun w => b (w.trans (.of_ev_eq ?_))
  filter_upwards [sh.raw_eq t] with _ h
  have osc (n : Harm) : Micro.osc n x = cis (freq n ⬝ᵥ Y) := by
    change cis (((ω₀) • freq n) ⬝ᵥ ((ω₀)⁻¹ • Y)) = _
    rw [smul_dotProduct,dotProduct_smul,smul_inv_smul₀ pos.ne']
  conv_lhs => rw [norm_sub_rev]
  rw [grid_eq,show (ω₀) • x = Y from smul_inv_smul₀ pos.ne' Y]
  simp only [osc,h,mul_comm]

end Sheet

/-! ## Offset and final tag -/

variable [Angular]

def soak : Hy (ℤ → Lane → ℤ → Harm → ℝ → ℂ) := fun k l p n t =>
  cis (-(freq n ⬝ᵥ offset k l t)) * raw k l p n t

@[instance_reducible]
def makePalette : Palette := ⟨soak⟩
attribute [local instance] makePalette

variable [MarkReady] [RatesOk] [PayloadOk] [Pitch]

theorem makePaletteOK [AngularOK] [FocusTheory] : PaletteOK where
  tag := by
    intro _ k l J p hp n hn
    have : Fact Scale.Ok := ⟨J.year.ok⟩
    obtain ⟨q,sh⟩ := Sheet.find J hp
    have ran {t : Hy ℝ} (nz : Ev (soak k l p n t ≠ 0)) : t ≐[sub] gap k l p :=
      sh.raw_range n (nz.mono fun h g => h (by rw [soak,g,mul_zero]))
    refine ⟨(offset_smooth J).mono (fun h => ((phase_smooth _).comp h).mul (raw_smooth ..)),ran,?_⟩
    intro t
    by_cases c : Cost 0 t
    · exact ((phase_typed (offset_typed J c) (.of_bound ((freq_bound J.year hn).mono
        level_le_sub))).mul ((sh.raw_typed n t).mono_p (by upar))).congr_cost (.of_forall (zero_add _))
    · refine Typed.zero.congr ?_
      apply Mic.eventuallyEq (p := 0)
      intro v g
      by_contra w
      have m := ran (ev_not.mpr w)
      exact c ((Cost.of_real (m.1.trans sh.gap_cost.upper)).mono (by upar [sh.bounds])
        |>.of_diff (Cost.of_bound g.2).symm)

  synthesis := by
    intro _ k l J p hp t Y hy
    have : Fact Scale.Ok := ⟨J.year.ok⟩
    obtain ⟨q,sh⟩ := Sheet.find J hp
    refine fun w => sh.synthesis t hy (w.trans (.of_ev_eq (.of_forall ?_)))
    intro
    congr 2
    refine Finset.sum_congr rfl fun n _ => ?_
    change _ * soak k l p n t = _
    rw [soak, ← mul_assoc, ← Micro.cis_add, dotProduct_add, add_neg_cancel_right]

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.CPU.Write.Vat.makePalette
  SmoothBranching.CPU.Write.Vat.makePaletteOK

end

/-! ## Feasible analysis -/

section
open Ultra Param Cal Feas Bridge Stab Low
open Micro (cis)

lemma pi_comp {P : Plan} {W : Work} : Comp P W (2*Real.pi) := .mul .ofNat .real_pi

lemma cis_comp {P : Plan} {W : Work} {x : Var ℝ} (h : Comp P W x) :
    Comp P W (cis x) :=
  h.exp_I.congr (here_all congrArg Complex.exp (mul_comm _ _))

lemma dot_comp {P : Plan} {W : Work} {x y : Var (V 2)} (hx : Comp P W x) (hy : Comp P W y) :
    Comp P W (x ⬝ᵥ y) :=
  .sum_univ _ fun i => (hx.app i).mul (hy.app i)

variable [Device] [Session]

structure OpenPage (W : Work) (k : Var ℤ) (l : Hy Lane) (p : Var ℤ)
    (b : Hy Bool) (s : Hy ℕ) : Prop where
  ready : WriteHere W k b s
  mem : Ev (l ∈ active)
  page : Here W (p ∈ pages (dest k))
  index : Comp (plan .low) W (E := ℝ) ((p : ℝ) - cal.write k)

namespace OpenPage

variable {W : Work} {k p : Var ℤ} {l : Hy Lane} {b : Hy Bool} {s : Hy ℕ}
    (o : OpenPage W k l p b s)
include o

lemma mono {V : Work} (e : V ⊒[model] W) : OpenPage V k l p b s :=
  ⟨o.ready.mono e,o.mem,o.page.mono e,o.index.mono e⟩

lemma job [Point] (a : Active W) : Job k l := o.ready.job o.mem a

variable [WriterMap] [Ribbons] [Playback] [Bench] [Stock] [Annual] [Colors] [MarkReady]

lemma sheet [Pitch] [Point] (a : Active W) : ∃ q : Hy ℝ, Sheet k l p q :=
  Sheet.find (o.job a) (o.page.ev a)

variable [PitchExec]

lemma pitch :
    RunPitch W (cal.labelStack k) (cal.time p - gateTime k l) :=
  PitchExec.page o.ready.toPrintHere o.page o.index
    (fun a => (MarkReady.known (o.job a)).time_lim)
    (MarkReady.comp o.ready o.mem).time

protected lemma K : Comp (plan .low) W (K k l p) := o.pitch.pitch

variable [DeviceOK] [Low.Program] [PayloadExec]

protected lemma grid {t : Var ℝ} {x : Var (V 2)} (ht : Comp (plan .low) W t)
    (hx : Comp (plan .low) W x) :
    Comp (plan .low) W (grid k l p t x) := by
  have a : Comp (plan .low) W (axisA k l) := (MarkReady.comp o.ready o.mem).a
  have g : Comp (plan .low) W (gap k l p)⁻¹ := by
    simp only [gap,mul_inv_rev]
    exact o.pitch.inverse.mul ((h_comp o.ready.toPrintHere).inv fun e =>
      Precision.low.hh_same.2.trans
        ((h_same (o.job e).year).2.mono (level_le_sub.trans Precision.low.sub_le)))
  have pl : Comp (plan .low) W (place k l p t x) := by
    refine Comp.pi_fixed fun i => ?_
    induction i using Fin.cases with
    | zero =>
      simp only [place,tx_zero,div_eq_mul_inv]
      exact (a.mul ht).mul g
    | succ i =>
      simp only [place,tx_succ]
      exact (o.pitch.dil.app _).mul (pi_comp.mul (hx.app _))

  have f : Comp (plan .low) W (factor k l p) := by
    unfold factor
    simp only [div_eq_mul_inv]
    refine (a.abs.mul (g.mul (pi_comp.inv (fun _ => ?_)))).congr
      (here_all congrArg _ (mul_inv_rev _ _).symm)
    exact .of_le (.of_forall zero_le_one) (.of_forall (by intro; linarith only [Real.pi_gt_three]))
  exact f.ofReal.mul_complex ((PayloadExec.hat o.ready o.mem o.page o.index pl).app ())

variable [RatesOk] [PayloadOk] [Pitch] [Angular] [AngularExec]

lemma tint_comp {n : Var Harm} {t : Var ℝ} (hn : Comp (plan .low) W (freq n))
    (mn : Here W (n ∈ harmonics k)) (ht : Comp (plan .low) W t) :
    Comp (plan .low) W (soak k l p n t) := by
  refine (cis_comp (dot_comp hn (AngularExec.offset_comp o.ready o.mem ht)).neg).mul_complex ?_
  have one : Comp (plan .low) W (E := V 2) 1 := Comp.pi_fixed fun _ => .one
  refine one.neg.integral_box_jet one (.of_all (fun _ => by simp)) (basis k l p n t) ?_ ?_
  · intro _ a x hx
    have : Fact Scale.Ok := ⟨(o.job a).year.ok⟩
    obtain ⟨q,sh⟩ := o.sheet a
    exact jetAt_plan (sh.basis_angle (mn.ev a) t hx) (by upar) (.const _)
  · intro U e x hx _
    exact (cis_comp (dot_comp (pi_comp.smul (hn.mono e)) hx).neg).mul_complex
      ((o.mono e).grid (ht.mono e) hx)

end OpenPage
end

/-!
# Spectral packing

Turn a suitable temporal waveform into the four payloads for
a writing terminal. We fit the aperture and recoding requirements
and prove feasibility.
-/

open scoped FilterAll

open Ultra Param Cal Feas MeasureTheory
open Spec Stroke Quill
open Micro (cis)
open scoped ContDiff Topology

section

variable [Device]

/-- Demodulate at center frequency 1, enough even though
each harmonic has a different frequency. -/
def back : Hy (ℤ → Spec1 → Spec1) :=
  fun k T u => cis (-(u / h k)) * T u

variable [Scale]

/-- Sufficient waveform conditions for payload synthesis. -/
structure Fan (k : Hy ℤ) (a : Hy ℝ) (T : Hy Spec1) : Prop where
  smooth : Ev (ContDiff ℝ ∞ T)
  loc {u : Hy ℝ} : Ev (T u ≠ 0) → Cost (0.86*δ) u
  typed (u : Hy ℝ) : Typed 0.99 a (back k T) u

namespace Fan

variable [Fact Scale.Ok] {k : Hy ℤ} {a b : Hy ℝ} {T : Hy Spec1}

lemma mono (h : Fan k a T) (e : Ev (b ≤ a)) : Fan k b T :=
  ⟨h.smooth,h.loc, fun u => (h.typed u).mono (.of_forall le_rfl) e⟩

lemma sum {I : Type} [Nonempty I] {S : Hy (Finset I)} {f : Hy (I → Spec1)}
    (g : ∀ i : Hy I, Ev (i ∈ S) → Fan k a (f i)) (c : Cost (E := ℝ) b S.card) :
    Fan k (a+b) (fun u => ∑ i ∈ S, f i u) where
  smooth := (ev_forall.mpr fun i => ev_imp.mpr fun m => (g i m).smooth).mono ContDiff.sum
  loc nz := by
    obtain ⟨i,m⟩ := ev_exists.mp (nz.mono Finset.exists_ne_zero_of_sum_ne_zero)
    exact (g i m.left).loc m.right
  typed u := (Typed.sum (f := fun i => back k (f i)) (fun i hi => (g i hi).typed u) c.real).congr
    (.of_forall (Filter.Eventually.of_forall fun _ => Finset.mul_sum ..))

variable (h' : Fan k a T)
include h'

lemma support : Ev (Function.support T ⊆ Set.Icc (-1) 1) := by
  refine ev_forall.mpr fun u => ev_imp.mpr fun nz => ?_
  exact ((h'.loc nz).norm_lt (.const one_pos) (by upar) (by upar) (by upar)).mono fun g => abs_le.mp g.le

lemma compact : Ev (HasCompactSupport T) :=
  h'.support.mono (.of_support_subset_isCompact isCompact_Icc)

lemma int : Ev (Integrable T) :=
  (h'.smooth.and h'.compact).mono fun g => (Rapid.compact g.1.continuous g.2).integrable

omit [Fact Scale.Ok] in
lemma val (u : Hy ℝ) : Cost a (T u) :=
  (Cost.of_bound (h'.typed u).val).of_norm_eq (.of_forall (by intro; simp [back]))

lemma rapid : Ev (Rapid (Spec.proj (h k) T)) := by
  filter_upwards [h'.smooth,h'.compact] with _ s c
  rw [proj_eq]
  exact (rapid_syn_compact (neg_ne_zero.mpr (h_pos _).ne') s c).smul _

lemma inverse : Ev (syn (h k) (Spec.proj (h k) T) = T) := by
  filter_upwards [h'.smooth,h'.int,h'.rapid] with _ s i r
  exact syn_proj (h_pos _) s.continuous i r.integrable

end Fan

end

lemma typed_D [Scale] [Fact Scale.Ok] {p a : Hy ℝ} {f : Hy Spec1} {x G : Hy ℝ}
    (h : Typed p a f x) (c : Cost p G) {n : Hy ℕ} (sn : Std YY n) :
    Cost a (Stroke.D G n f x) := by
  have u := (h n sn).2 n (.of_forall le_rfl)
  simp only [norm_iteratedFDeriv_eq_norm_iteratedDeriv] at u
  exact ((c.ofReal.pow sn).mul (.of_bound u)).mono (.of_forall (by intro; linarith))

/-! ## Existing window as a tag and spectral cutoff -/

lemma win_comp {P : Plan} {W : Work} {x : Var ℝ} (c : Comp P W x) : Comp P W (win x) :=
  (Comp.ofNat.sub (c.pow 2)).smoothTransition.ofReal

lemma win_typed [Scale] [Fact Scale.Ok] (x : Hy ℝ) : Typed 0 0 win x := by
  by_cases e : Ev (2 < |x|)
  · exact Typed.zero.congr (e.mono fun h =>
      (continuous_abs.continuousAt.eventually (lt_mem_nhds h)).mono fun y hy => win_zero hy.le)
  · have h : Lim ‖x‖ :=
      .trans (.of_le (.of_forall (norm_nonneg _))
        ((ev_not.mpr e).mono fun h => le_of_not_gt h)) (.const 2)
    exact (Warm.of_lim h).typed (.const _) (.of_forall (fun _ _ => win_smooth.contDiffAt))

variable [Device]

def flap : Hy (ℤ → ℝ → Spec1) :=
  fun k c q => win (c * ((q-1) / z k))

lemma z_pos [UIdx] (k : ℤ) : 0 < z k :=
  Real.rpow_pos_of_pos (h_pos k) _

lemma flap_inside [UIdx] (k : ℤ) {c : ℝ} (e : 2 ≤ c) :
    Inside (z k) (flap k c) := by
  intro q h
  apply win_zero
  rw [abs_mul,abs_of_pos (by linarith only [e]),abs_div,abs_of_pos (z_pos k)]
  exact e.trans (le_mul_of_one_le_right (by linarith only [e]) ((le_div_iff₀ (z_pos k)).mpr
    (by simpa using h.le)))

lemma flap_smooth [UIdx] (k : ℤ) (c : ℝ) : ContDiff ℝ ∞ (flap k c) :=
  win_smooth.comp (by fun_prop)

local notation "freqCost" => 1 - 0.82 * δ

lemma flap_typed [Scale] [Fact Scale.Ok] {k : Hy ℤ} {l : Hy Lane} (J : Job k l)
    (c : ℝ) (q : Hy ℝ) :
    Typed freqCost 0 (flap k c) q := by
  apply (win_typed _).comp_centered (f := fun x => c * ((x-1)/z k))
  refine (((Typed.const ((Cost.const c).div (width J))).mul
    (Typed.id_sub (p := freqCost))).mono (.of_forall le_rfl) (by upar)).congr ?_
  exact .of_forall (Filter.Eventually.of_forall fun x => by ring)

/-- First payload: narrowly filtered projection of the waveform. -/
def letter : Hy (ℤ → Spec1 → Spec1) :=
  fun k T q => flap k 8 q * Spec.proj (h k) T q

def paper : Hy (ℤ → Spec1 → Fin 4 → Spec1) :=
  fun k T j => if j = 0 then letter k T else flap k 2

lemma plateau [UIdx] (k : ℤ) (T : Spec1) : Plateau (paper k T) := by
  intro q
  let w : ℝ → ℝ := fun x => |(x-1)/z k|
  have c : ContinuousAt w q := by unfold w; fun_prop
  by_cases e : 1 / 4 < w q
  · refine .inl ((c.eventually (lt_mem_nhds e)).mono fun x h => ?_)
    change letter k T x = 0
    rw [letter,flap,win_zero,zero_mul]
    rw [abs_mul,abs_of_pos (by norm_num)]
    change 2 ≤ 8 * w x
    linarith only [show _ < w x from h]

  · have e' : w q < 1 / 2 := by linarith only [e]
    refine .inr fun j hj => (c.eventually (gt_mem_nhds e')).mono fun x h => ?_
    rw [paper,ite_eq_right hj]
    apply win_one
    rw [abs_mul,abs_of_pos (by norm_num)]
    change 2 * w x ≤ 1
    linarith only [show w x < _ from h]

def leafScale : Hy (ℤ → ℂ) := fun k => (2 * Real.pi * (h k : ℂ))⁻¹

lemma leafScale_cost [Scale] [Fact Scale.Ok] {k : Hy ℤ} {l : Hy Lane} (J : Job k l) :
    Cost (-1) (leafScale k) := by
  simp only [leafScale,mul_inv,← Complex.ofReal_inv]
  exact (Cost.const _).mul_left (wave J).inv.cost.ofReal

def litho : Hy (ℤ → Spec1 → ℝ → Spec1) :=
  fun k T q u =>
    flap k 8 q * (leafScale k * (cis (-((q-1)*u/h k)) * back k T u))

namespace Fan
variable [Scale] [Fact Scale.Ok] {k : Hy ℤ} {T : Hy Spec1} (f : Fan k 2 T)
include f

omit [Fact Scale.Ok] in
lemma back_smooth : Ev (ContDiff ℝ ∞ (back k T)) :=
  f.smooth.mono fun c => (Micro.contDiff_cis.comp (by fun_prop)).mul c

omit [Fact Scale.Ok] in
lemma litho_smooth : Ev (ContDiff ℝ ∞ (fun x : ℝ × ℝ => litho k T x.1 x.2)) :=
  f.back_smooth.mono fun c =>
    ((flap_smooth ..).comp contDiff_fst).mul (contDiff_const.mul
      ((Micro.contDiff_cis.comp (by fun_prop)).mul (c.comp contDiff_snd)))

lemma back_support : Ev (tsupport (back k T) ⊆ Set.Icc (-1) 1) :=
  f.support.mono fun h => closure_minimal (fun u hu =>
    h (show T u ≠ 0 from fun e => hu (by rw [back,e,mul_zero]))) isClosed_Icc

lemma back_compact : Ev (HasCompactSupport (back k T)) :=
  f.back_support.mono fun h => isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) h

lemma back_int : Ev (Integrable (back k T)) :=
  (f.back_smooth.and f.back_compact).mono fun g =>
    g.1.continuous.integrable_of_hasCompactSupport g.2

lemma back_proj :
    Ev (∀ q, Spec.proj (h k) T q = leafScale k * syn (h k) (back k T) (1-q)) := by
  filter_upwards [f.int,f.back_int] with _ i j q
  rw [proj_apply _ i,syn_apply _ j]
  congr 2
  funext u
  rw [back, ← mul_assoc, ← Micro.cis_add]
  congr 2
  ring

lemma letter_eq :
    Ev (letter k T = fun q => ∫ u in Set.Icc (-1) 1, litho k T q u) := by
  filter_upwards [f.int,f.support] with _ i s
  funext q
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero, letter, proj_apply _ i,
    ← integral_const_mul, ← integral_const_mul]
  · congr 1
    funext u
    rw [litho,back,← mul_assoc (cis _) _ (T u),← Micro.cis_add]
    congr 4
    ring
  · intro u hu
    rw [litho,back,show T u = 0 from not_not.mp fun e => hu (s e)]
    simp

lemma letter_smooth : Ev (ContDiff ℝ ∞ (letter k T)) := by
  filter_upwards [f.letter_eq,f.litho_smooth] with _ e s
  rw [e]
  exact integral_smooth isCompact_Icc s

variable {l : Hy Lane} (J : Job k l)
include J

lemma letter_typed (q : Hy ℝ) : Typed freqCost 1 (letter k T) q := by
  refine (typed_integral isCompact_Icc f.litho_smooth ?_).congr
    (f.letter_eq.mono fun e => Filter.Eventually.of_forall (congrFun e))
  intro u _
  by_cases nz : Ev (T u ≠ 0)
  · have p : Typed freqCost 0 (fun x => cis (-((x-1)*u/h k))) q := by
      apply Typed.cis
      refine (((Typed.id_sub (p := freqCost)).mul
        (.const ((f.loc nz).div (wave J)).neg)).mono (.of_forall le_rfl) (by upar)).congr
          (.of_forall (Filter.Eventually.of_forall fun x => by ring))
    exact ((flap_typed J 8 q).mul ((Typed.const (leafScale_cost J)).mul
      (p.mul (.const (f.typed u).val)))).congr_cost (by upar)
  · refine Typed.zero.congr ?_
    exact (ev_not.mpr nz).mono fun h => Filter.Eventually.of_forall fun x => by
      simp [litho,back,not_not.mp h]

lemma tight (j : Hy (Fin 4)) : Tight (z k) (g k) (paper k T j) where
  smooth := f.letter_smooth.mono fun h => by
    rw [paper]; split; exact h; exact flap_smooth ..
  inside := .of_forall (by
    intro
    rw [paper]; split
    · intro q h
      rw [letter,flap_inside k (by norm_num) q h,zero_mul]
    · exact flap_inside _ le_rfl)
  jet sn q := by
    refine typed_D ?_ (pitch J).cost sn
    by_cases e : Ev (j = 0)
    · exact ((f.letter_typed J q).mono (.of_forall le_rfl) (.of_forall zero_le_one)).congr
        (e.mono fun h => by rw [h]; rfl)
    · exact (flap_typed J 2 q).congr ((ev_not.mpr e).mono fun h => by rw [paper,ite_eq_right h])

lemma request (j : Hy (Fin 4)) : RequestOK (cal.yearOfStack k) (paper k T j) := by
  have t := f.tight J j
  refine ⟨t.smooth.mono (fun h => h.of_le (WithTop.coe_le_coe.mpr le_top)),
    ev_forall.mpr fun q => ev_and.mpr ⟨?_,t.inside.mono (fun h => h q)⟩, ?_⟩
  · have c : Cost 1 (letter k T q) := (f.letter_typed J q).val
    filter_upwards [c.norm_lt (.const one_pos) (by upar) (.const _) (.const _)] with _ h
    rw [paper]; split
    · exact h.le
    · exact norm_win _
  · intro n hn q
    refine .trans (.of_ev_eq ?_) (t.jet ((cpStd.mono (by decide)).of_le hn) q).bound_one
    filter_upwards [(pitch J).pos] with _ hp
    rw [Stroke.D,norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg hp.le]
    rfl

/-! ## Spectral spill -/

omit J in
lemma back_moment (q : Hy ℝ) {n : Hy ℕ} (sn : Std YY n) {w : Hy ℝ} (hw : Cost 0.99 w) :
    Cost 2 (lag (h k) w q ^ n * syn (h k) (back k T) q) := by
  have i : Cost 2 (∫ u, cis (u*q/h k) * Stroke.D w n (back k T) u) := by
    refine Cost.integral (s := Set.Icc (-1) 1) (.of_forall isCompact_Icc.measure_lt_top)
      ?_ fun u _ => ?_
    · exact f.back_support.mono fun s u hu => by
        have z : back k T =ᶠ[𝓝 u] fun _ => 0 :=
          notMem_tsupport_iff_eventuallyEq.mp fun e => hu (s e)
        rw [D_const_of_germ _ _ z,ite_self,mul_zero]
    · simp only [norm_mul,Micro.norm_cis,one_mul]
      exact (Cost.const _).mul_left (typed_D (f.typed u) hw sn).norm
  refine i.of_eq ?_
  filter_upwards [f.back_smooth,f.back_compact] with _ s c
  rw [← syn_D _ _ _ s c, syn_apply _
    ((D_smooth _ _ s).continuous.integrable_of_hasCompactSupport (D_compact _ _ c))]

lemma spill {a : Hy ℝ} (sa : Std YY a) :
    Band a (letter k T - Spec.proj (h k) T) := by
  refine band_flat ?_ ?_ sa
  · filter_upwards [f.letter_smooth,f.rapid] with _ s r
    refine r.mono (s.continuous.measurable.sub r.meas) 0 (C := 2) (by norm_num) fun q => ?_
    rw [pow_zero,mul_one,two_mul,Pi.sub_apply,letter]
    exact (norm_sub_le ..).trans (add_le_add_left
      ((norm_mul_le ..).trans (mul_le_of_le_one_left (norm_nonneg _) (norm_win _))) _)
  intro q b j sb sj
  by_cases hq : Ev (z k / 8 ≤ |1-q|)
  · suffices v : Cost b (‖(letter k T - Spec.proj (h k) T) q‖ * (1 + |-q|)^j) from
      by simpa only [abs_neg] using v
    have A := ExactCost.base 0.99
    have B := (width J).div (.const (by norm_num : (0 : ℝ) < 8))
    refine suppress_lag (by upar) (by upar) (wave J).pos A.pos B.pos
      (B.cost.mono (by upar)) (((wave J).cost.div A).div B) hq ?_ ?_ sb sj
    · exact (Cost.const (-1 : ℝ)).congr (.of_forall (by intro; ring))
    · intro n sn
      have c : Cost 0 (flap k 8 q - 1) :=
        ((Cost.const 1).of_le (.of_forall (norm_win _))).sub (.const _)
      refine ((c.mul_left ((leafScale_cost J).mul (f.back_moment (1-q) sn A.cost))).mono
        (by upar)).congr ?_
      exact f.back_proj.mono fun e => by rw [Pi.sub_apply,letter,e]; ring

  · refine Cost.of_zero ((ev_not.mpr hq).mono fun h => ?_)
    have w : |8 * ((q-1)/z k)| ≤ 1 := by
      rw [abs_mul,abs_of_pos (by norm_num),abs_div,abs_of_pos (z_pos k),abs_sub_comm,
          ← mul_div_assoc,div_le_one (z_pos k)]
      linarith only [h]
    rw [Pi.sub_apply,letter,flap,win_one w,one_mul,sub_self,norm_zero,zero_mul]

lemma quiet [SpecTheory] (u : Hy ℝ) : Quiet (syn (h k) (letter k T)-T) u := by
  have w : WaveOK (h k) :=
    ⟨(wave J).pos, by simpa only [Real.rpow_one] using (wave J).same⟩
  have t := Quiet.syn w (fun _ sa => f.spill J sa) u
  have e : Ev (syn (h k) (letter k T - Spec.proj (h k) T) = syn (h k) (letter k T)-T) :=
    f.inverse.mono fun g => by rw [map_sub,g]
  exact ⟨(t.smooth.and e).mono (fun h => h.2 ▸ h.1), fun sn sa =>
    (t.jet sn sa).congr (e.mono fun h => by rw [h])⟩

/-! ## Ink computations -/

lemma litho_typed (q u : Hy ℝ) : Typed 1 1 (litho k T q) u := by
  by_cases m : Cost 0 (q-1)
  · have p : Typed 1 0 (fun x => cis (-((q-1)*x/h k))) u := by
      apply Typed.cis
      refine (((Typed.const (m.div (wave J)).neg).mul
        (Typed.id_sub (p := 1))).mono (.of_forall le_rfl) (by upar)).congr
          (.of_forall (Filter.Eventually.of_forall fun x => by ring))
    exact ((Typed.const (flap_typed J 8 q).val).mul ((Typed.const (leafScale_cost J)).mul
      (p.mul ((f.typed u).mono_p (by upar))))).congr_cost (by upar)

  · have g : Ev (z k < |q-1|) := by
      by_contra e
      exact m (((width J).cost.mono (by upar)).of_le ((ev_not.mpr e).mono fun h => le_of_not_gt h))
    exact Typed.zero.congr (g.mono fun h => Filter.Eventually.of_forall fun x => by
      rw [litho,flap_inside k (by norm_num) _ h, zero_mul])

end Fan

variable [Session] [DeviceOK] [RpowAPI] {W : Work} {k : Var ℤ}

lemma divide_wave (hk : PrintHere W k) {x : Var ℝ} (hx : Comp (plan .low) W x) :
    Comp (plan .low) W (x / h k) := by
  simpa only [Real.rpow_one] using Power.one.divide hk hx

lemma flap_comp (hk : PrintHere W k) {c q : Var ℝ} (hc : Comp (plan .low) W c)
    (hq : Comp (plan .low) W q) : Comp (plan .low) W (flap k c q) :=
  win_comp (hc.mul (Power.beta.divide hk (hq.sub .one)))

lemma litho_comp (hk : PrintHere W k) {T : Var Spec1} {q u : Var ℝ}
    (hq : Comp (plan .low) W q) (hu : Comp (plan .low) W u)
    (c : Comp (plan .low) W (T u)) :
    Comp (plan .low) W (litho k T q u) := by
  have m : Comp (plan .low) W (2*Real.pi)⁻¹ := pi_comp.inv fun _ =>
    .of_le (.of_forall zero_le_one) (.of_forall (by intro; linarith only [Real.pi_gt_three]))
  have leaf : Comp (plan .low) W (leafScale k) := by
    simpa only [leafScale,Complex.ofReal_div,Complex.ofReal_inv,Complex.ofReal_mul,
      Complex.ofReal_ofNat,div_eq_mul_inv,mul_inv] using (divide_wave hk m).ofReal
  exact (flap_comp hk .ofNat hq).mul_complex (leaf.mul_complex
    ((cis_comp (divide_wave hk ((hq.sub .one).mul hu)).neg).mul_complex
     ((cis_comp (divide_wave hk hu).neg).mul_complex c)))

lemma paper_comp {b : Hy Bool} {s : Hy ℕ} {l : Hy Lane}
    (hk : WriteHere W k b s) (hl : Ev (l ∈ Low.active))
    {T : Var Spec1}
    (good : ∀ [Point], Active W → Fan k 2 T)
    (temporal : ∀ {U : Work}, U ⊒[model] W → ∀ u : Var ℝ,
      Comp (plan .low) U u → Comp (plan .low) U (T u))
    (j : Hy (Fin 4)) {q : Var ℝ} (hq : Comp (plan .low) W q) :
    Comp (plan .low) W (paper k T j q) := by
  by_cases hz : Ev (j = 0)
  · refine (Comp.one.neg.intervalIntegral_jet .one (litho k T q) ?_ ?_).congr ?_
    · intro _ a x _
      have J := hk.job hl a
      have : Fact Scale.Ok := ⟨J.year.ok⟩
      exact jetAt_plan ((good a).litho_typed J q x) (.const _) (.const _)
    · exact fun _ e u hu _ => litho_comp (hk.mono e).toPrintHere (hq.mono e) hu (temporal e u hu)
    · apply Here.of
      intro _ a
      have : Fact Scale.Ok := ⟨(hk.job hl a).year.ok⟩
      filter_upwards [hz,(good a).letter_eq] with _ h c
      rw [paper,ite_eq_left h,c, intervalIntegral.integral_of_le (by norm_num),
        ← integral_Icc_eq_integral_Ioc]
  · exact (flap_comp hk.toPrintHere (show Comp (plan .low) W (2 : Var ℝ) from .ofNat) hq).congr
      (here_all by dsimp only; rw [paper, ite_eq_right ¡(ev_not.mpr hz)])

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Write.Vat

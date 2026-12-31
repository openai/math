module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.WriteSunStage
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.WriteGlowAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.PacketJets
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Budget.BudgetOps
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.NSP
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierFrequency

/-!
# Physical interpretation of the solar parametrix

Specialize the `Solar` ray and the transport identities for a single
Writer harmonic in a single page.

* `i.beam p n` is the unscaled soft field of the parametrix (before
  switching it off or cropping). It is an emission integral of
  `i.fire` from `Stage` along `i.ray p n`: palette tagged, with its harmonic
  phase factored out there and paid back here.
* `Tone` tracks the page pitch and the harmonic.
* Estimates are local in observation coordinates (`Slit`). See
  `Tone.sample_typed` and `Tone.low_typed` for derivative control and
  `Tone.wet` for support of the integrand on the ray.
* `Tone.res`: the beam residual reduces, through high accuracy, to
  the upper-face term `i.loud`.
* `Tone.com`, `Tone.two`: on the forward side, the two commutator
  terms are exactly full-line integrals of the kicked symbols.
* `Tone.near`: their non-stationary tails are negligible.

All lemmas here are internal; some use a common set of assembly-slot
assumptions for a group (linter option on section variables).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section
open scoped VacuumCollapse.Extensions.Matrix

section
namespace Write.Sun

open Ultra Param Tagged Cal Code Feas Low Bridge Stab
open EAlg (SymIx)
open Ultra.Budget (level)
open scoped Matrix Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise

sb_fix_matrix
open Micro (cis)
open Filter MeasureTheory
open scoped Topology ContDiff

/-! ## Exact rays

We give the actual fast wave and paste in tags, then apply the identities in Solar.
`y : Times` has coordinates `y none` = t (emission), `y (some i)` = i-th coordinate of
the observation (T,V,Y). The emission coordinates (t,V,Y) use indices `addr j`.
-/

def addr (j : Fin 4) : TimeIndex := if j = 0 then none else some j

theorem timeCases (k : TimeIndex) : k = some 0 ∨ ∃ j, k = addr j := by
  cases k with
  | none => exact .inr ⟨0,rfl⟩
  | some j =>
    by_cases h : j = 0
    · exact .inl (by rw [h])
    · exact .inr ⟨j, (ite_eq_right h).symm⟩

theorem addr_inj : Function.Injective addr := by
  intro i j
  unfold addr
  split_ifs <;> simp_all

theorem no_addr (j) : some 0 ≠ addr j := by
  unfold addr
  split
  · simp
  · rename_i h
    simpa using Ne.symm h

def location (y : Times) : V 4 := fun j => y (addr j)

lemma location_atTime (q t) : location (atTime q t) = tx t (sp q) := by
  funext j
  cases j using Fin.cases
  · rfl
  · simp [location, addr, atTime, sp]

lemma location_zero (y : Times) : location y 0 = y none := rfl

lemma location_top (q) : location (move q 0) = q := by
  simp [move, location_atTime]

lemma atTime_cd (z) : ContDiff ℝ ∞ (atTime z) :=
  contDiff_pi.mpr fun
    | none => contDiff_id
    | some _ => contDiff_const

lemma location_cd : ContDiff ℝ ∞ location :=
  contDiff_pi.mpr fun _ => contDiff_apply ℝ ℝ _

lemma location_diff (y) : DifferentiableAt ℝ location y :=
  location_cd.differentiable (by simp) y

lemma location_emit {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : V 4 → E} {y} (hf : DifferentiableAt ℝ f (location y)) (j) :
    pd (addr j) (fun y => f (location y)) y = pd j f (location y) := by
  have : pd (addr j) location y = Pi.single j 1 := by
    funext k
    rw [← pd_apply (location_diff _)]
    simp only [location, pd_proj, addr_inj.eq_iff, Pi.single_apply]
  rw [pd_fun_comp hf (location_diff _), this]
  rfl

lemma location_observe {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : V 4 → E} {y} (hf : DifferentiableAt ℝ f (location y)) :
    pd (some 0) (fun y => f (location y)) y = 0 := by
  have : pd (some 0) location y = 0 := by
    funext k
    rw [← pd_apply (location_diff _)]
    simp [location, pd_proj, Ne.symm (no_addr k)]
  rw [pd_fun_comp hf (location_diff _), this, map_zero]

def tagWidth (j : Fin 4) : Width := if j = 0 then .tag else .cut

section

variable [Device] [WriterMap] [Ribbons] [Bench] [Stock] [Annual] [Colors]
  [Playback] [RedRead] [Arena] [Angular] [Projector] [Palette]

namespace Input
variable [UIdx] (i : Input)

abbrev B := tint i.k i.l

def thread (p : ℤ) (n : Harm) (j : Fin 4) (l : ℕ) : ℝ → ℂ :=
  if j = 0 then fun t => (i.w .tag ^ l : ℝ) • iteratedDeriv l (i.B p n) t
  else fun u => iteratedDeriv l wheel (u / i.w .cut)

def pinArg (j : Fin 4) (e : V 4) := if j = 0 then e 0 else i.send j e

def tags (p : ℤ) (n : Harm) (e : V 4) : Tags :=
  fun j l => i.thread p n j l (i.pinArg j e)

def phase (n : Harm) (e : V 4) : ℝ :=
  (i.a * Q i.k n / h i.k) * (e 0 * e 1) + freq n ⬝ᵥ i.angular e

def ray (p : ℤ) (n : Harm) : Ray where
  arg y := i.node n (y (some 0)) (location y)
  tags y := i.tags p n (location y)
  wave y := cis (i.phase n (location y))
end Input
end

lemma iter_cd {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (n) :
    ContDiff ℝ ∞ (iteratedDeriv n f) := by
  induction n with
  | zero => simpa
  | succ n ih =>
    rw [iteratedDeriv_succ]
    exact ContDiff.deriv' (by simpa)

namespace Input
variable [Device] [Palette] [UIdx] {i : Input} {p : ℤ} {n : Harm}

lemma thread_cd (hb : ContDiff ℝ ∞ (i.B p n)) (j l) :
    ContDiff ℝ ∞ (i.thread p n j l) := by
  unfold thread
  split
  · exact (iter_cd hb _).const_smul (i.w .tag ^ l)
  · exact (iter_cd wheel_smooth _).comp (contDiff_id.div_const _)

lemma deriv_thread (j l u) :
    deriv (i.thread p n j l) u =
      (i.w (tagWidth j))⁻¹ • i.thread p n j (l+1) u := by
  unfold thread tagWidth
  split
  · dsimp only
    rw [iteratedDeriv_succ, smul_smul, pow_succ', inv_mul_cancel_left₀ (i.w_pos _).ne']
    exact deriv_const_smul_field (i.w .tag ^ l) (iteratedDeriv l _)
  · simpa [iteratedDeriv_succ, Function.comp_def] using deriv.scomp u
      (h := fun s => s / i.w .cut)
      ((iter_cd wheel_smooth l).differentiable (by simp) _) (by fun_prop)

lemma pd_thread {κ : Type} [Fintype κ] [DecidableEq κ] {f : (κ → ℝ) → ℝ} {y}
    (hb : ContDiff ℝ ∞ (i.B p n)) (hf : DifferentiableAt ℝ f y) (j l k) :
    pd k (fun y => i.thread p n j l (f y)) y =
      (pd k f y / i.w (tagWidth j)) • i.thread p n j (l+1) (f y) := by
  rw [pd_fun_comp ((thread_cd hb _ _).differentiable (by simp) _) hf,
    fderiv_eq_smul_deriv, deriv_thread, smul_smul, div_eq_mul_inv]
end Input

section Tracks

variable [Device] [WriterMap] [Ribbons] [Bench] [Stock] [Annual] [Colors]
  [Playback] [RedRead] [Arena] [Angular] [Projector] [Palette] [UIdx]

namespace Input

structure Regular (i : Input) (p : ℤ) (n : Harm) : Prop where
  a : i.a ≠ 0
  D : i.frame.D ≠ 0
  sockets (j) : ContDiff ℝ ∞ (i.send j)
  angles (j) : ContDiff ℝ ∞ (fun e => i.angular e j)
  smooth : ContDiff ℝ ∞ (i.B p n)
  silent : i.B p n =ᶠ[𝓝 0] 0

variable (i : Input) (p : ℤ) (n : Harm) {y : Times}

set_option linter.unusedSectionVars false

lemma fixed_lens (q t) :
    i.frame.lens ((i.ray p n).arg (atTime q t)) = focusLens (i.st q) := by
  change focusLens (i.st (i.observeAt (i.node n (q 0) _))) = _
  rw [i.observe_node, location_atTime]
  simp

lemma ray_freq (y : Times) :
    i.frame.freq ((i.ray p n).arg y) = ((y none * (h i.k)⁻¹ : ℝ) : ℂ) := by
  simp only [frame, ray, emit_node, location_zero]

lemma frame_emit (j) : i.frame.dir (addr j) = i.pushing j := by
  by_cases h : j = 0
  · subst j; rfl
  · simp [addr, frame, h]

lemma arg_cd (hy : y none ≠ 0) : ContDiffAt ℝ ∞ (i.ray p n).arg y := by
  apply contDiffAt_pi.mpr
  intro b
  cases b <;>
    simp only [ray, node, coil, location, show addr 0 = none from rfl] <;> fun_prop (disch := assumption)

lemma darg (hy : y none ≠ 0) (k b) :
    pd k (i.ray p n).arg y b = match b with
      | .age =>
        ((if some 0 = k then 1 else 0) - (if addr 0 = k then 1 else 0)) * (i.w .ramp)⁻¹
      | .q j => if addr j = k then (i.w (scaleAt j))⁻¹ else 0
      | .harm _ => 0
      | .recip =>
        if addr 0 = k then -((y none)⁻¹ * (i.w .pole / y none)) else 0 := by
  rw [← pd_apply ((arg_cd i p n hy).differentiableAt (by simp))]
  cases b <;> dsimp only [ray, node, coil, location]
  case age =>
    rw [pd_fun_mul, pd_const, pd_fun_sub, pd_proj, pd_proj, mul_zero, add_zero]
    all_goals fun_prop
  case q =>
    rw [pd_fun_mul (differentiableAt_apply _ _) (differentiableAt_const _), pd_const, pd_proj]
    simp
  case harm => exact pd_const _
  case recip =>
    have hd := (hasDerivAt_const (y none) (i.w .pole)).div (hasDerivAt_id' _) hy
    change HasDerivAt (fun t => i.w .pole / t) _ _ at hd
    rw [show addr 0 = none from rfl,
      pd_fun_comp (g := fun t => i.w .pole / t) hd.differentiableAt (differentiableAt_apply _ _),
      fderiv_eq_smul_deriv, hd.deriv, pd_proj]
    split
    · rw [one_smul]
      ring
    · rw [zero_smul]

lemma arg_grad (hy : y none ≠ 0) (k b) :
    (pd k (i.ray p n).arg y b : ℂ) =
      (i.frame.dir k).grad b ((i.ray p n).arg y) := by
  rw [darg i p n hy]
  rcases timeCases k with rfl | ⟨j,rfl⟩
  · cases b <;> simp [frame, Direction.tick, Ne.symm (no_addr _)]
  · rw [frame_emit]
    apply congrArg Complex.ofReal
    cases b
    · simp [pushGrad, addr_inj.eq_iff, no_addr, eq_comm (a := 0) (b := j)]
      split <;> simp
    · simp [pushGrad, addr_inj.eq_iff, eq_comm]
    · simp [pushGrad, ray, addr_inj.eq_iff, eq_comm (a := 0) (b := j),
        pole_node, location_zero]
      rfl
    · rfl

lemma fast_emit (hy : y none ≠ 0) (j) :
    i.frame.fast ((i.ray p n).arg y) (addr j) =
      Complex.I * ↑((i.a * Q i.k n / h i.k) *
        ((if 0 = j then 1 else 0) * location y 1 +
         location y 0 * (if 1 = j then 1 else 0))) := by
  have hy' : (y none : ℂ) ≠ 0 := by exact_mod_cast hy
  by_cases h0 : j = 0
  · subst j
    simp [addr, Frame.fast, Frame.vert, frame, ray, Q_node, emit_node,
      pole_node, location_zero, ia]
    field_simp
  · by_cases h1 : j = 1
    · subst j
      simp [addr, Frame.fast, Frame.vert, frame, ray, Q_node, emit_node, ia]
      ring
    · simp [addr, Frame.fast, h0, h1, Ne.symm h0, Ne.symm h1]

namespace Regular

variable {i p n} (r : i.Regular p n)
include r

lemma pin (j) : ContDiff ℝ ∞ (i.pinArg j) := by
  unfold pinArg
  by_cases h : j = 0
  · simp only [ite_eq_left h]; exact contDiff_apply _ _ _
  · simp only [ite_eq_right h]; exact r.sockets j

lemma tags_cd (j l) : ContDiff ℝ ∞ (fun e => i.tags p n e j l) :=
  (thread_cd r.smooth _ _).comp (r.pin j)

lemma tags_shift (k j l) :
    pd k (fun y => (i.ray p n).tags y j l) y =
      (i.frame.dir k).tag j ((i.ray p n).arg y) * (i.ray p n).tags y j (l+1) := by
  have hd := (r.tags_cd j l).differentiable (by simp) (location y)
  simp only [ray]
  rcases timeCases k with rfl | ⟨a,rfl⟩
  · rw [location_observe hd]
    exact (zero_mul _).symm
  · rw [location_emit hd, frame_emit]
    have pc : pd a (i.pinArg j) (location y) / i.w (tagWidth j) =
        i.pushTag a j (i.node n (y (some 0)) (location y)) := by
      unfold pushTag tagWidth pinArg
      by_cases h : j = 0
      · simp [h, pd_proj, eq_comm (a := (0 : Fin 4)) (b := a), div_eq_mul_inv]
      · simp [h, emit_node, div_eq_mul_inv]
    unfold tags
    rw [pd_thread r.smooth ((r.pin _).differentiable (by simp) _), pc, Complex.real_smul]
    rfl

lemma slow_cd : ContDiff ℝ ∞ (fun e => freq n ⬝ᵥ i.angular e) := by
  unfold dotProduct
  exact ContDiff.sum fun j _ => contDiff_const.mul (r.angles j)

lemma phase_cd : ContDiff ℝ ∞ (i.phase n) := by
  refine ContDiff.add ?_ r.slow_cd
  fun_prop

lemma phase_pd (hy : y none ≠ 0) (k) :
    Complex.I * Complex.ofReal (pd k (fun y => i.phase n (location y)) y) =
      (i.frame.dir k).phase ((i.ray p n).arg y) +
        i.frame.fast ((i.ray p n).arg y) k := by
  have hd := r.phase_cd.differentiable (by simp) (location y)
  rcases timeCases k with rfl | ⟨j,rfl⟩
  · rw [location_observe hd]
    simp [Frame.fast, frame, Direction.tick]
  rw [location_emit hd, fast_emit i p n hy, frame_emit]
  have slow : pd j (fun e => freq n ⬝ᵥ i.angular e) (location y) =
      i.pushPhase j ((i.ray p n).arg y) := by
    simp only [ray, pushPhase, notes_node, emit_node, dotProduct]
    rw [pd_fun_sum]
    · exact Finset.sum_congr rfl fun _ _ => pd_const_mul _
    · exact fun k _ => ((r.angles k).differentiable (by simp) _).const_mul _
  unfold phase
  rw [pd_fun_add _ (r.slow_cd.differentiable (by simp) _), pd_const_mul,
    pd_fun_mul (differentiableAt_apply _ _) (differentiableAt_apply _ _),
    pd_proj, pd_proj, slow, Complex.ofReal_add, mul_add, add_comm]
  · rfl
  · fun_prop

lemma flash (hy : y none ≠ 0) : (i.ray p n).Flash i.frame y where
  compat := {
    tick := rfl
    H := Complex.ofReal_ne_zero.mpr (i.w_pos _).ne'
    D := r.D
    ia := mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr r.a)
    freq := by
      rw [ray_freq]
      simp only [frame, ray, pole_node, location_zero, ← Complex.ofReal_mul,
        Complex.ofReal_eq_one]
      have := h_pos i.k
      field_simp }
  arg := arg_cd _ _ _ hy
  tags j l := ((r.tags_cd j l).comp location_cd).contDiffAt
  wave := (Micro.contDiff_cis.comp (r.phase_cd.comp location_cd)).contDiffAt
  grad := arg_grad _ _ _ hy
  shift := r.tags_shift
  phase k := by
    have d : DifferentiableAt ℝ (fun y => i.phase n (location y)) y :=
      (r.phase_cd.comp location_cd).differentiable (by simp) y
    rw [← r.phase_pd hy]
    simp only [ray]
    rw [Micro.pd_cis k d, mul_comm]

omit r in
lemma hush {y : Times} (h : i.B p n =ᶠ[𝓝 (y none)] 0) :
    ∀ᶠ z in 𝓝 y, ∀ l, (i.ray p n).tags z 0 l = 0 := by
  filter_upwards [(continuous_apply none).continuousAt.eventually h.eventuallyEq_nhds]
    with z hz l
  simp [ray, tags, pinArg, thread, location_zero, hz.iteratedDeriv_eq l]

theorem tracks : (i.ray p n).Tracks i.frame where
  flash := r.flash
  quiet hy := hush (by rw [hy]; exact r.silent)
  zero hy := by rw [ray_freq, hy, zero_mul, Complex.ofReal_zero]
  vertical := by
    refine ⟨i.ia * Q i.k n * (h i.k : ℂ)⁻¹, fun y => ?_⟩
    rw [Frame.vert, ray_freq]
    simp only [frame, ray, Q_node, Complex.ofReal_mul, Complex.ofReal_inv]
    ring
  face q := by
    simp only [ray, location_top]
    exact i.face_node n q
end Regular
end Input
end Tracks

end Write.Sun
end

/-! ## Some analytic estimates used below -/

section
open Ultra Param
open scoped ContDiff Topology FastInstances FastInstances.Normed

namespace Typed

variable [Scale] {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]
  [NormedSpace ℝ E] [NormedSpace ℝ F] {x : Hy E} {p a : Hy ℝ} {f g : Hy (E → F)}

lemma sunVal (h : Typed p a f x) : Cost a (f x) := h.val

lemma sunEq (h : Typed p a f x) (e : Ev (f = g)) : Typed p a g x :=
  h.congr (e.mono fun e => Filter.EventuallyEq.of_eq e.symm)

lemma sunPoly {l : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ]
    {f : Hy ((κ → ℝ) → F)} {x : Hy (κ → ℝ)}
    (h : PolyBound l CPU.sub f 1) (hx : Cost 0 x) : Typed 0 0 f x := by
  intro k _
  apply Jet.zero_iff.mpr
  simpa only [Real.rpow_zero] using h.jet hx.bound_one k

variable [Fact Scale.Ok]

lemma sunLit {c : Hy F} (hc : Cost a c) : Typed p a (fun _ => c) x :=
  Typed.const hc

lemma sunHeight (h : Typed 0 0 f x) (v : Cost a (f x)) (ha : Ev (0 ≤ p)) (hp : Ev (a ≤ p)) :
    Typed p a f x :=
  h.finer ha (by simpa) v

lemma sunSum {κ : Type} [Fintype κ] {f : Hy (κ → E → F)}
    (h : ∀ j : κ, Typed p a (f j) x) :
    Typed p a (fun y => ∑ j, f j y) x := by
  suffices ∀ s : Finset κ, Typed p a (fun y => ∑ j ∈ s, f j y) x from this _
  classical
  intro s
  induction s using Finset.induction_on with
  | empty => simp; exact .zero
  | insert i s his ih => simp only [Finset.sum_insert his]; exact (h i).add ih

lemma sunMove {r : Hy ℝ} {y : Hy E} (d : Mic r x y)
    (h : ∀ z : Hy E, Mic r x z → Typed p a f z) :
    Cost (a-p+r) (f y-f x) := by
  have b := d.mean_value (f := f) fun z e =>
    ⟨((h z e) 1 (.const _)).cd.mono (fun h => h.differentiableAt (by simp)),
      (h z e).fderiv.val⟩
  exact b.trans ((ExactCost.base _).cost.mul (Cost.norm (a := r) d.bound)).real

lemma sunInv {f : Hy (E → ℝ)} (h : Typed p a f x)
    (hn : Ev (f x ≠ 0)) (hc : Cost (-a) (f x)⁻¹) :
    Typed p (-a) (fun y => (f y)⁻¹) x := by
  have one : Typed 0 0 (fun t : ℝ => t⁻¹) 1 :=
    (Warm.of_std (P := fun t => t ≠ 0) (.const _) (.of_forall one_ne_zero)).typed
      (.const _) (.of_forall fun _ ht => contDiffAt_id.inv ht)
  have hh := ((Typed.sunLit hc).mul h).congr_cost (b := 0) (.of_forall (neg_add_cancel _))
  have pull := Typed.comp (f := fun y => (f x)⁻¹ * f y) (x := x)
    (.congr_point one (hn.mono fun h => (inv_mul_cancel₀ h).symm)) hh
  apply (((Typed.sunLit hc).mul pull).congr_cost (.of_forall (add_zero _))).sunEq
  exact hn.mono fun h => funext fun y => by rw [mul_inv, inv_inv, inv_mul_cancel_left₀ h]

end Typed
end
namespace Write.Sun
open scoped Ultra.Grow Ultra.UPar

open Ultra Param Tagged Cal Code Feas Low Bridge Stab
open EAlg (SymIx)
open Ultra.Budget (level)
open scoped Matrix Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise

sb_fix_matrix
open Micro (cis)
open Filter MeasureTheory
open scoped Topology ContDiff

lemma iter_type [Scale] {b r : Hy ℝ} {f : Hy (ℝ → ℂ)}
    (hc : Ev (ContDiff ℝ ∞ f)) {t : Hy ℝ} (h : Typed b r f t)
    {n : Hy ℕ} (hn : Std YY n) :
    Typed b (r - n*b) (iteratedDeriv n f) t := by
  intro k hk
  refine ⟨hc.mono (fun h => ((iter_cd h _).of_le (by exact_mod_cast le_top (α := ℕ∞))).contDiffAt), ?_⟩
  intro j hj
  have hi := (h (k+n) (hk.map₂ hn (· + ·))).iter (j := j+n) (hj.mono fun h => Nat.add_le_add_right h _)
  simpa only [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_eq_iterate,
    Function.iterate_add_apply, Nat.cast_add, add_mul, sub_sub, add_comm (G := ℝ)] using hi

lemma trail_typed [Scale] [Fact Scale.Ok] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Hy (Times → E)} (hc : Ev (ContDiff ℝ ∞ f)) {q a : Hy ℝ} {x : Hy Point4}
    (hf : ∀ u : Hy ℝ, Ev (u ∈ Set.Icc (-1) 0) → Typed q a (fun z => f (move z u)) x) :
    Typed q a (trail f) x := by
  intro k hk
  apply Jet.of_zoom
  let g : Hy (Point4 → ℝ → E) := fun z u => f (move (x + hh ^ q • z) u)
  have he : Ev (ContDiff ℝ (k : ℕ∞ω) (Function.uncurry g)) := by
    refine hc.mono fun hc => ContDiff.of_le (hc.comp (move_cd.comp
      (f := fun z : Point4 × ℝ => (x + hh ^ q • z.1, z.2)) ?_))
      (by exact_mod_cast le_top (α := ℕ∞))
    fun_prop
  have h := JetAt.setIntegral_compact' (f := g) (μ := volume)
    (K := Set.Icc (-1) 0) (.of_forall (fun [_] => by exact isCompact_Icc))
    (fun _ _ => he.mono fun h => h.contDiffAt) (fun u hu => (hf u hu _ hk).zoom)
  simpa [Real.volume_real_Icc] using! h

/-! ## Emission band

The palette lives where the emission time has exact cost 1-q for the page pitch q.
This band has several properties: its size certifies the reciprocity slot in
the parametrix, derivatives of the palette have a bit of room compared to
our tag weights, and the vertical wave stays within the page pitch. -/

@[upar_def] def blur : Hy ℝ := 1.02 * α

structure Season (q : Hy ℝ) : Prop where
  std : Std YY q
  bounds : Ev (1 - 1.03 * δ ≤ q ∧ q ≤ 1 - 0.97 * δ)

lemma Season.spread {q : Hy ℝ} (s : Season q) : Std YY (fun [_] => 1-q : Hy ℝ) := s.std.map (1-·)

section

variable [Scale]

lemma same_shift [Fact Scale.Ok] {a b x y : Hy ℝ}
    (hx : x ≐[sub] hh ^ a) (hy : Cost b (y-x))
    (ha : Std YY a) (hb : Std YY b) (lt : Ev (a < b)) :
    y ≐[sub] hh ^ a := by
  have hn : ‖x‖ ≐[sub] hh ^ a := (Budget.SameOrder.abs_self x).trans hx
  have p : ‖y - x‖ ≺[sub] ‖x‖ := fun h =>
    hy.strict (.base a) lt hb ha (hn.2.trans h)
  exact (Budget.SameOrder.abs_self y).symm.trans ((Budget.SameOrder.norm_of_close p).trans hn)

def Band (q t : Hy ℝ) : Prop := t ≐[sub] hh ^ (1-q)

namespace Band
variable {q t : Hy ℝ}

lemma same (h : Band q t) : t ≐[sub] hh ^ (1-q) := h

lemma cost (h : Band q t) : Cost (1-q) t := .of_real h.same.1

variable [Fact Scale.Ok]

lemma nz (h : Band q t) : Ev (t ≠ 0) :=
  h.same.2.nz ((ExactCost.base _).pos.mono fun h => h.ne')

lemma inv (h : Band q t) : Cost (-(1-q)) t⁻¹ :=
  .of_real (h.same.inv.1.trans (ExactCost.base _).inv.upper)

lemma shift {u : Hy ℝ} (h : Band q t) (s : Season q) (hu : Cost (1.1*δ) (u-t)) :
    Band q u :=
  same_shift h hu s.spread (by upar) (by upar [s.bounds])

end Band

variable [Device] [Playback]

/-- Single page at a valid Writer input. -/
structure Folio (i : Hy Input) (p : Hy ℤ) (q : Hy ℝ) : Prop extends Valid i where
  page : Ev (p ∈ pages (dest i.k))
  pitch : PageExp i.k p q

/-- Single palette frequency in that page. -/
structure Tone (i : Hy Input) (p : Hy ℤ) (q : Hy ℝ) (n : Hy Harm) : Prop extends Folio i p q where
  harm : Ev (n ∈ harmonics i.k)

variable {i : Hy Input} {p : Hy ℤ} {q : Hy ℝ}

lemma Folio.tone (f : Folio i p q) {n : Hy Harm} (hn : Ev (n ∈ harmonics i.k)) :
    Tone i p q n := ⟨f, hn⟩

variable [Pitch]

lemma Folio.season (f : Folio i p q) : Season q :=
  ⟨f.pitch.1, Pitch.window f.job.year f.page f.pitch⟩

lemma Folio.bounds (f : Folio i p q) :
    Ev (1 - 1.03 * δ ≤ q ∧ q ≤ 1 - 0.97 * δ) := f.season.bounds

end

lemma wheel_out {x : ℝ} (h : 2 < |x|) : wheel =ᶠ[𝓝 x] 0 :=
  (continuous_abs.continuousAt.eventually (lt_mem_nhds h)).mono fun _ hz => wheel_zero hz.le

lemma wheel_center {x : ℝ} (h : |x| < 1) : wheel =ᶠ[𝓝 x] 1 :=
  (continuous_abs.continuousAt.eventually (gt_mem_nhds h)).mono fun _ hz => wheel_one hz.le

lemma wheel_typed [Scale] [Fact Scale.Ok] (x : Hy ℝ) : Typed 0 0 wheel x := by
  by_cases h : Ev (2 < |x|)
  · exact Typed.zero.congr (h.mono wheel_out)
  · have hm : Ev (‖x‖ ≤ 2) := ev_not.mpr h |>.mono not_lt.mp
    have : Lim ‖x‖ := by unfold Lim; ugrow [hm]
    exact (Warm.of_lim this).typed (.const _) (.of_forall fun _ _ => wheel_smooth.contDiffAt)

@[upar_def] def threadPrice : Fin 4 → ℝ := fun j => if j = 0 then -18 else 0

lemma poly_cd {κ E : Type} [Fintype κ] [DecidableEq κ]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {l : ℕ} {b : Budget} {a : Hy ℝ} {f : Hy ((κ → ℝ) → E)}
    (h : PolyBound l b f a) : Ev (ContDiff ℝ ∞ f) := by
  obtain ⟨_, _, g⟩ := h.degree
  exact g.mono fun g => g.contDiff

lemma ev_finite {κ : Type} [Finite κ] {p : Hy (κ → Prop)}
    (h : ∀ j : κ, Ev (p j)) : Ev (∀ j, p j) := by
  apply ev_forall.mpr
  intro j
  obtain ⟨a,e⟩ := finite_eq j
  filter_upwards [e, h a] with _ e h
  rw [e]
  exact h

section
set_option linter.unusedSectionVars false
variable [Device] [WriterMap] [Ribbons] [Bench] [Stock] [Annual] [Colors]
  [Playback] [RedRead] [Arena] [Angular] [Projector]
variable [DeviceOK] [RpowAPI] [MarkReady] [ArenaOK] [StencilOK] [AngularOK] [AngularExec]
variable [Palette] [Low.Program] [Pitch] [PaletteOK]

variable [Scale] [Fact Scale.Ok] {i : Hy Input} {p : Hy ℤ} {q : Hy ℝ} {n : Hy Harm}

lemma Folio.wave (f : Folio i p q) : ExactCost (-q) (K i.k i.l p) :=
  .mk' (.of_forall (K_pos ..)) (Pitch.page f.job.year f.pitch f.mark.time_lim)

lemma Folio.span (f : Folio i p q) : ExactCost (1-q) (h i.k * K i.k i.l p) :=
  (f.hCost.mul f.wave).shift (.of_forall (sub_eq_add_neg _ _).symm)

lemma Valid.count (v : Valid i) : Cost (E := ℝ) (-1) (harmonics i.k).card :=
  (Cost.of_real ((harmonics_size v.job.year).1.mono level_le_sub)).mono (by upar)

namespace Tone

variable (r : Tone i p q n)
include r

lemma smooth : Ev (ContDiff ℝ ∞ (i.B p n)) :=
  (PaletteOK.tag r.job r.page r.harm).1

lemma tint_band {t : Hy ℝ} (ht : Ev (i.B p n t ≠ 0)) : Band q t :=
  ((PaletteOK.tag r.job r.page r.harm).2.1 ht).trans r.span.same

lemma silent {t : Hy ℝ} (ht : ¬ Band q t) : Ev (i.B p n =ᶠ[𝓝 t] 0) := by
  apply Mic.eventually (p := 1.1*δ)
  intro u hu
  by_contra h
  exact ht ((r.tint_band (ev_not.mpr h)).shift r.season hu.symm.bound)

lemma tint_type (t : Hy ℝ) : Typed blur (-18) (i.B p n) t :=
  (PaletteOK.tag r.job r.page r.harm).2.2 t

lemma note : Cost (-(1.01*α)) (freq n) :=
  (freq_bound r.job.year r.harm).mono level_le_sub

lemma octave : Q i.k n ≐[sub] 1 := by
  have e := Cost.of_real ((Q_close r.job.year r.harm).mono level_le_sub)
  have t := (ExactCost.const (show 0 < (1:ℝ) by norm_num))
  exact (same_shift t.same e (by upar) (by upar) (by upar)).trans t.same.symm

lemma thread (u : Hy ℝ) (j : Fin 4) {l : Hy ℕ} (hl : Std YY l) :
    Typed blur (threadPrice j) (i.thread p n j l) u := by
  unfold threadPrice Input.thread
  by_cases h : j = 0
  · simp only [ite_eq_left h]
    exact ((iter_type r.smooth (r.tint_type u) hl).const_smul_cost
      (((r.width .tag).cost.pow hl).real)).mono_cost (by upar)
  · simp only [ite_eq_right h]
    have step := iter_type (.of_forall wheel_smooth) (wheel_typed (u / i.w .cut)) hl
    apply (step.congr_cost (b := 0) (.of_forall (by simp))).comp_centered (f := fun y => y / i.w .cut)
    simp only [div_eq_mul_inv, ← sub_mul]
    exact (Typed.id_sub.mul (Typed.sunLit (r.width .cut).inv.cost)).mono_cost (by upar)

end Tone

lemma Valid.angular_poly (v : Valid i) (j : Fin 2) :
    PolyBound YY sub (fun e => i.angular e j) 1 := by
  have g := v.stage.angular j
  refine ⟨sub_powers, ?_, ?_⟩
  · obtain ⟨d,hd,p⟩ := g.poly
    exact ⟨d, hd.mono (by decide), Ev.mono p fun h => @h ⟨0,0⟩ trivial⟩
  · intro x hx
    have t : Cost 0 (E := ℂ) (i.angular x j) :=
      g.eval (x := x) (fun k => ((Cost.of_one hx).sunAp k).ofReal)
    exact t.re.bound_one

lemma Valid.aPrice (v : Valid i) : ExactCost 0 i.a := by
  refine .mk' v.mark.a_pos ?_
  simpa only [Real.rpow_zero] using v.mark.a.mono level_le_sub

lemma Tone.regular (r : Tone i p q n) : Ev (i.Regular p n) := by
  have ha := r.mark.a_pos
  have hp := (StencilOK.laws r.job).pmark_unit.2.nz (.of_forall one_ne_zero)
  have hs : Ev (∀ j, ContDiff ℝ ∞ (i.send j)) :=
    ev_finite fun j => poly_cd (r.arena.send_poly j)
  have hg : Ev (∀ j, ContDiff ℝ ∞ (fun e => i.angular e j)) :=
    ev_finite fun j => poly_cd (r.angular_poly j)
  have hz := r.silent (t := 0) (fun h => ev_not.mp h.nz (.of_forall rfl))
  filter_upwards [ha, hp, hs, hg, r.smooth, hz] with _ ha hp hs hg hc hz
  exact ⟨ha.ne', mul_ne_zero
    (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr ha.ne'))
    (Complex.ofReal_ne_zero.mpr hp), hs, hg, hc, hz⟩

lemma Tone.tracks (r : Tone i p q n) : Ev ((i.ray p n).Tracks i.frame) :=
  r.regular.mono fun h => h.tracks

end

/-! ## The slit on which we will evaluate -/

section

variable [Scale]

structure Slit (q : Hy Point4) : Prop where
  time : Cost ρ (q 0)
  v : Cost (price .v) (q 1)
  y : Cost (price .emit) (sp (sp q))

structure Pass (q : Hy ℝ) (y : Hy Times) : Prop where
  slit : Slit (fun j => y (some j))
  band : Band q (y none)

/-- Probe a ray by substitution. This will let us treat jointly
* variation of all the times coordinates, obtaining a bound at the page pitch,
* variation of t alone, obtaining, after pulling off the vertical phase,
  a bound at the much lower blur pitch.

The v-component is singled out: our cutoff there is finer than the blur scale.
-/
structure Probe {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (b : Hy ℝ) (f : Hy (E → Times)) (x : Hy E) : Prop where
  rate : Ev (blur ≤ b)
  typed : Typed 0 0 f x
  v : Typed b (price .v) (fun z => f z (some 1)) x

lemma Slit.at_pass {q : Hy ℝ} {z : Hy Point4} {t : Hy ℝ}
    (sz : Slit z) (h : Band q t) : Pass q (atTime z t) := ⟨sz,h⟩

variable [Fact Scale.Ok]

lemma Slit.size {z : Hy Point4} (sz : Slit z) : Cost ρ z := by
  exact (sz.time.sunTx ((sz.v.mono (show Ev (ρ ≤ _) by upar)).sunTx
    (sz.y.mono (by upar)))).congr (.of_forall (fun [_] => by
      rw [show z 1 = sp z 0 from rfl]; simp))

variable {q : Hy ℝ} {y : Hy Times}

lemma Pass.emission (h : Pass q y) (s : Season q) (j : Fin 4) :
    Cost (price (scaleAt j)) (location y j) := by
  cases j using Fin.cases with
  | zero => exact h.band.cost.mono (show Ev (price .emit ≤ _) by upar [s.bounds])
  | succ j =>
    cases j using Fin.cases with
    | zero => exact h.slit.v
    | succ j =>
      have hj : j.succ.succ ≠ (1 : Fin 4) := by fin_cases j <;> decide
      simp only [scaleAt, ite_eq_right hj, location, addr, Fin.succ_ne_zero, ↓reduceIte]
      exact h.slit.y.sunAp j

lemma Pass.unit (h : Pass q y) (s : Season q) : Cost 0 y := by
  refine .sunPi ?_
  rintro (_|j)
  · exact h.band.cost.mono (by upar [s.bounds])
  · exact (h.slit.size.sunAp j).mono (by upar)

lemma Pass.probe (h : Pass q y) (s : Season q) :
    Probe q (fun y => y) y := by
  have d := Typed.id (h.unit s)
  exact ⟨by upar [s.bounds], d,
    (d.apply (some 1)).sunHeight h.slit.v (by upar [s.bounds]) (by upar [s.bounds])⟩

lemma Slit.probe {z : Hy Point4} (sz : Slit z) (s : Season q)
    {t : Hy ℝ} (h : Band q t) : Probe blur (atTime z) t := by
  refine ⟨.of_forall le_rfl, Typed.pi ?_, .sunLit sz.v⟩
  rintro (_|j)
  · exact Typed.id (h.cost.mono (by upar [s.bounds]))
  · exact .sunLit ((sz.size.sunAp j).mono (by upar))

end

section
set_option linter.unusedSectionVars false
variable [Device] [WriterMap] [Ribbons] [Bench] [Stock] [Annual] [Colors]
  [Playback] [RedRead] [Arena] [Angular] [Projector]
variable [DeviceOK] [RpowAPI] [MarkReady] [ArenaOK] [StencilOK] [AngularOK] [AngularExec]
variable [Palette] [Low.Program] [Pitch] [PaletteOK]

variable [Scale] [Fact Scale.Ok] {i : Hy Input} {p : Hy ℤ} {q : Hy ℝ} {n : Hy Harm}

lemma Tone.thread_comp {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Hy (E → ℝ)} {x : Hy E} (r : Tone i p q n) (hf : Typed 0 0 f x)
    (j : Fin 4) {l : Hy ℕ} (hl : Std YY l) :
    Typed blur (threadPrice j) (fun z => i.thread p n j l (f z)) x :=
  (r.thread _ j hl).precomp_zero (f := f) (by upar) hf.center

namespace Probe

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {b : Hy ℝ} {f : Hy (E → Times)} {x : Hy E}
  (h : Probe b f x) (r : Tone i p q n)
include h

lemma loc : Typed 0 0 (fun z => location (f z)) x :=
  .pi fun _ => h.typed.apply _

include r

lemma tag_typed (j : Hy (Fin 4)) {l : Hy ℕ} (hl : Std YY l) :
    Typed b (threadPrice j) (fun z => (i.ray p n).tags (f z) j l) x := by
  have a (j : Fin 4) :
      Typed b (threadPrice j) (fun z => (i.ray p n).tags (f z) j l) x := by
    have m : Typed 0 0 (fun z => i.pinArg j (location (f z))) x := by
      unfold Input.pinArg
      by_cases e : j = 0
      · simp only [ite_eq_left e]
        exact h.loc.apply _
      · simp only [ite_eq_right e]
        exact (Typed.sunPoly (r.arena.send_poly j) h.loc.sunVal).comp
          (f := fun z => location (f z)) h.loc
    exact (r.thread_comp m _ hl).mono_p h.rate
  obtain ⟨k,e⟩ := finite_eq j
  exact ((a k).congr_cost (e.mono fun e => congrArg threadPrice e.symm)).sunEq
    (e.mono fun e => by rw [e])

lemma arg_typed (w : Pass q (f x)) :
    Typed b 0 (fun z => (i.ray p n).arg (f z)) x := by
  have bounds := r.bounds
  have blur := h.rate
  have b0 : Ev (0 ≤ b) := by upar [blur]
  have t : Typed b (1-q) (fun z => location (f z) 0) x :=
    (h.loc.apply 0).sunHeight w.band.cost b0 (by upar [bounds, blur])
  apply Typed.pi
  intro k
  cases k
  case age =>
    have T := (h.typed.apply (some 0)).sunHeight w.slit.time b0 (by upar [blur])
    exact (((T.sub (t.mono_cost (by upar [bounds]))).mul
      (Typed.sunLit (r.width .ramp).inv.cost))).mono_cost (by upar)
  case q j =>
    have e : Typed b (price (scaleAt j)) (fun z => location (f z) j) x := by
      by_cases a : j = 1
      · subst j; exact h.v
      · exact (h.loc.apply j).sunHeight (w.emission r.season j) b0
          (by simp only [scaleAt, ite_eq_right a]; upar [blur])
    exact (e.mul (Typed.sunLit (r.width _).inv.cost)).congr_cost
      (.of_forall (add_neg_cancel _))
  case recip =>
    simp only [Input.ray, Input.node, Input.coil, div_eq_mul_inv]
    exact ((Typed.sunLit (r.width .pole).cost).mul
      (t.sunInv w.band.nz w.band.inv)).mono_cost (by upar [bounds])
  case harm j =>
    exact .sunLit ((((r.width .tag).cost.smul r.note).sunAp j).mono (by upar))

lemma angular_typed :
    Typed b 0 (fun z => cis (freq n ⬝ᵥ i.angular (location (f z)))) x := by
  have g : Typed 0 (-(1.01*α)) (fun z => freq n ⬝ᵥ i.angular (location (f z))) x := by
    refine Typed.sunSum (f := fun j z => freq n j * i.angular (location (f z)) j) ?_
    intro j
    have a := (Typed.sunPoly (r.angular_poly j) h.loc.sunVal).comp
      (f := fun z => location (f z)) h.loc
    exact ((Typed.sunLit (r.note.sunAp j)).mul a).congr_cost (.of_forall (add_zero _))
  exact g.cis_finer (by upar [h.rate]) (by upar [h.rate])

lemma raw_typed (w : Pass q (f x)) {d : Hy ℝ} {u : Hy (Col SymIx)}
    (hu : VG r.test d u) :
    Typed b (d-18)
      (fun z => u ((i.ray p n).arg (f z)) ((i.ray p n).tags (f z))) x := by
  refine Typed.pi fun c => ?_
  apply ((hu c).quality.typed (by decide) (h.arg_typed r w)
    (t := fun z => (i.ray p n).tags (f z)) threadPrice
    (fun j _ _ hl => h.tag_typed r j (hl.mono (by decide)))).congr_cost
  exact .of_forall (by simp [threadPrice, sub_eq_add_neg])
end Probe

namespace Input
variable [UIdx] (i : Input) (p : ℤ) (n : Harm)

def high (e : V 4) := i.a * Q i.k n / h i.k * (e 0 * e 1)

def low (u : Col SymIx) (y : Times) :=
  cis (freq n ⬝ᵥ i.angular (location y)) •
    u ((i.ray p n).arg y) ((i.ray p n).tags y)

lemma both (u : Col SymIx) (y) :
    (i.ray p n).sample u y =
      cis (i.high n (location y)) • i.low p n u y := by
  rw [low, smul_smul, ← Micro.cis_add]
  rfl
end Input

namespace Tone

variable (r : Tone i p q n) {y : Hy Times}
  {d : Hy ℝ} {u : Hy (Col SymIx)}
include r

lemma high_typed (w : Pass q y) :
    Typed q 0 (fun y => cis (i.high n (location y))) y := by
  have g : Typed 0 0 (fun y => location y) y := (w.probe r.season).loc
  have h : Ev (0 ≤ 1-q) := by upar [r.bounds]
  have t := (g.apply 0).sunHeight w.band.cost h (.of_forall le_rfl)
  have v := (g.apply 1).sunHeight
    (w.slit.v.mono (show Ev (1-q ≤ _) by upar [r.bounds])) h (.of_forall le_rfl)
  have c := (r.aPrice.cost.mul_left (Cost.of_real_one r.octave.1)).div r.hCost
  exact ((Typed.sunLit c).mul (t.mul v)).cis_finer (by upar [r.bounds]) (by upar)

lemma form (hu : VG r.test d u) : Ev (Form u) :=
  Ev.mono hu.form fun h => @h ⟨0,0⟩ trivial

lemma sample_cd (hu : VG r.test d u) :
    Ev (ContDiff ℝ ∞ ((i.ray p n).sample u)) :=
  (r.tracks.and (r.form hu)).mono fun h => h.1.smooth h.2

lemma dead_slot (hu : VG r.test d u) (j : Fin 4)
    (hj : Ev (∀ᶠ z in 𝓝 y, ∀ l, (i.ray p n).tags z j l = 0)) :
    Ev ((i.ray p n).sample u =ᶠ[𝓝 y] 0 ∧ i.low p n u =ᶠ[𝓝 y] 0) := by
  filter_upwards [hj, r.form hu] with _ hj hu
  have h : ∀ᶠ z in 𝓝 y, u ((i.ray p n).arg z) ((i.ray p n).tags z) = 0 := by
    filter_upwards [hj] with z hz
    funext c
    obtain ⟨_, hc⟩ := hu c
    exact hc.vanish (Finset.mem_univ j) _ (fun l _ => hz l)
  exact ⟨h.mono (by intro z hz; simp [Ray.sample, hz]),
    h.mono (by intro z hz; simp [Input.low, hz])⟩

lemma dead (hu : VG r.test d u) (hb : ¬Band q (y none)) :
    Ev ((i.ray p n).sample u =ᶠ[𝓝 y] 0 ∧ i.low p n u =ᶠ[𝓝 y] 0) :=
  r.dead_slot hu 0 ((r.silent hb).mono fun h => Input.Regular.hush h)

lemma sample_typed (hu : VG r.test d u) (w : Slit (fun j => y (some j))) :
    Typed q (d-18) ((i.ray p n).sample u) y := by
  by_cases hb : Band q (y none)
  · have g : Pass q y := ⟨w,hb⟩
    have h := g.probe r.season
    apply (((r.high_typed g).csmul
      ((h.angular_typed r).csmul (h.raw_typed r g hu))).congr_cost
      (.of_forall (by simp))).sunEq
    exact .of_forall (fun [_] => funext fun z => (i.both p n u z).symm)
  · exact Typed.zero.congr ((r.dead hu hb).mono fun h => h.1)

lemma low_typed (hu : VG r.test d u) {z : Hy Point4} (w : Slit z) (t : Hy ℝ) :
    Typed blur (d-18) (fun t => i.low p n u (atTime z t)) t := by
  by_cases hb : Band q t
  · have h := w.probe r.season hb
    exact ((h.angular_typed r).csmul (h.raw_typed r (w.at_pass hb) hu)).congr_cost
      (.of_forall (zero_add _))
  · apply Typed.zero.congr
    filter_upwards [r.dead (y := atTime z t) hu hb] with _ h
    exact h.2.comp_tendsto (atTime_cd z).continuous.continuousAt

end Tone
end

/-! ## Support -/

section

variable [Device] [WriterMap] [Ribbons] [Bench] [Stock] [Annual] [Colors]
  [Playback] [RedRead] [Arena] [Angular] [Projector]

/-- Necessary support conditions for a non-quiet integrand at emission point `e`. -/
structure Wet [Scale] (i : Hy Input) (q : Hy ℝ) (e : Hy Point4) : Prop where
  time : Band q (e 0)
  sockets (j : Fin 4) : j ≠ 0 → Cost (price .cut) (i.send j e)

end

section

set_option linter.unusedSectionVars false
variable [Device] [WriterMap] [Ribbons] [Bench] [Stock] [Annual] [Colors]
  [Playback] [RedRead] [Arena] [Angular] [Projector]
variable [DeviceOK] [RpowAPI] [MarkReady] [ArenaOK] [StencilOK] [AngularOK] [AngularExec]
variable [Palette] [Low.Program] [Pitch] [PaletteOK]

variable [Scale] [Fact Scale.Ok] {i : Hy Input} {p : Hy ℤ} {q : Hy ℝ} {n : Hy Harm}

lemma Wet.tight {e : Hy Point4} (w : Wet i q e) (v : Valid i) (s : Season q)
    (he : Patch e) (hv : Cost (price .v) (e 1)) : Cost (price .cut) e := by
  have c := ((((w.sockets 1 (by decide)).abs.add (w.sockets 2 (by decide)).abs).add
    (w.time.cost.abs.mono (by upar [s.bounds]))).add (hv.abs.mono (by upar)))
  exact (v.arena.by_sockets he).trans c.real

lemma Tone.socket (r : Tone i p q n) {y : Hy Times} (j : Fin 4) (hj : j ≠ 0)
    (hs : ¬ Cost (price .cut) (i.send j (location y))) :
    Ev (∀ᶠ z in 𝓝 y, ∀ l, (i.ray p n).tags z j l = 0) := by
  have hu : Ev (2 < |i.send j (location y) / i.w .cut|) := by
    by_contra h
    rw [← ev_not] at h
    apply hs
    exact ((Cost.const (2:ℝ)).mul_left (r.width .cut).cost).of_le
      (h.mono fun h => by rwa [not_lt, abs_div, abs_of_pos (i.w_pos _),
        div_le_iff₀ (i.w_pos _)] at h)
  filter_upwards [hu, r.regular] with _ hu hr
  have ct := ((hr.sockets j).continuous.comp location_cd.continuous).continuousAt
    (x := y)
  have w := (ct.div_const (i.w .cut)).eventually (wheel_out hu).eventuallyEq_nhds
  filter_upwards [w] with z hz l
  change wheel =ᶠ[𝓝 (i.send j (location z) / i.w .cut)] 0 at hz
  simp [Input.ray, Input.tags, Input.thread, Input.pinArg, hj, hz.iteratedDeriv_eq l]

lemma Tone.wet (r : Tone i p q n) {d : Hy ℝ} {u : Hy (Col SymIx)}
    (hu : VG r.test d u) {y : Hy Times}
    (hy : ¬Ev ((i.ray p n).sample u =ᶠ[𝓝 y] 0)) : Wet i q (location y) where
  time := by
    by_contra h
    exact hy ((r.dead (y := y) hu h).mono fun h => h.1)
  sockets j hj := by
    by_contra h
    exact hy ((r.dead_slot hu j (r.socket j hj h)).mono fun h => h.1)

end

section
variable [Scale] [Fact Scale.Ok] {q : Hy ℝ}

lemma Band.quarter {t : Hy ℝ} (h : Band q t) (s : Season q) :
    Ev (|t| < 1/4) :=
  h.cost.norm_lt (.const (by norm_num)) (by upar [s.bounds]) s.spread (.const _)

lemma Slit.above_bottom {z : Hy Point4} (h : Slit z) (s : Season q)
    {t : Hy ℝ} (b : Band q t) : Ev (z 0 + -1 < t) := by
  have hz := h.time.lt (.const (show (0:ℝ) < 1/4 by norm_num))
    (by upar) (by upar) (.const _)
  filter_upwards [hz, b.quarter s] with _ hz ht
  linarith [(abs_lt.mp ht).1]

/-- Observation times safely above all palette emissions. -/
def Summit (q T : Hy ℝ) : Prop :=
  ∀ t : Hy ℝ, Band q t → Ev (t < T)
end

lemma trail_price [Scale] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a : Hy ℝ} {f : Hy (Times → E)} {z : Hy Point4}
    (h : ∀ t : Hy ℝ, Cost a (f (atTime z t))) :
    Cost a (trail f z) := by
  refine Cost.setIntegral (.of_forall measure_Icc_lt_top) (fun t _ => ?_)
  simpa [Real.volume_real_Icc] using! (h (z 0 + t)).norm

lemma typed_move [Scale] [Fact Scale.Ok] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : Hy ℝ} {f : Hy (Times → E)} {z : Hy Point4} {u : Hy ℝ}
    (h : Typed b a f (move z u)) :
    Typed b a (fun z => f (move z u)) z := by
  refine h.comp_centered (f := fun z => move z u) (.pi ?_)
  rintro (_|j)
  · apply (Typed.id_sub.apply 0).sunEq
    exact .of_forall (fun [_] => funext fun z => by simp [move, atTime])
  · exact Typed.id_sub.apply _

/-! ## Individual harmonic output -/

section

variable [Device] [WriterMap] [Ribbons] [Bench] [Stock] [Annual] [Colors]
  [Playback] [RedRead] [Arena] [Angular] [Projector] [Brushes] [Quad.Driver] [Palette]

namespace Input
variable [UIdx] (i : Input) (p : ℤ) (n : Harm)

/-- Complex parametrix integral in observation coordinates. -/
def beam : Point4 → SymIx → ℂ := trail ((i.ray p n).sample i.fire)

def osc (t : ℝ) : ℂ := (t * (h i.k)⁻¹ : ℝ)

/-- Upper target, also in observation coordinates. -/
def loud (z : Point4) :=
  i.osc (z 0) • (i.ray p n).sample i.force (atTime z (z 0))

/-- Integrand giving the commutator signal, for synthesis. -/
def kickAt (u : Col SymIx) (z : Point4) (t : ℝ) :=
  (i.osc t * i.ia) • (i.ray p n).sample u (atTime z t)

def volley (u : Col SymIx) (z : Point4) := ∫ t, i.kickAt p n u z t

omit [Brushes] [Quad.Driver] in
lemma ray_osc (y : Times) :
    i.frame.freq ((i.ray p n).arg y) = i.osc (y none) :=
  i.ray_freq _ _ _

end Input
end

set_option linter.unusedSectionVars false
variable [Device] [WriterMap] [Ribbons] [Bench] [Stock] [Annual] [Colors]
  [Playback] [RedRead] [Arena] [Angular] [Projector] [Brushes] [Quad.Driver]
variable [Cal.Program] [Built] [Scope] [Ink] [Spec.Pilot] [Meter] [Spec.Shapes]
variable [DeviceOK] [RpowAPI] [MarkReady] [ArenaOK] [StencilOK] [AngularOK] [AngularExec]
  [WriterOK] [BrushesOK] [BrushesExec] [Quad.DriverOK] [AnnualExec]
variable [Palette] [Low.Program] [Pitch] [PaletteOK]

namespace Tone

variable [Scale] [Fact Scale.Ok] {i : Hy Input} {p : Hy ℤ} {q : Hy ℝ} {n : Hy Harm}
  (r : Tone i p q n) {z : Hy Point4}

include r

lemma ready : Ev (Ready i.frame i.fire) :=
  Ev.mono (r.stage.budget.ready r.stage.fire) fun h => @h ⟨0,0⟩ trivial

lemma beam_cd : Ev (ContDiff ℝ ∞ (i.beam p n)) :=
  (r.sample_cd r.stage.fire).mono fun h => trail_cd h

lemma beam_typed (sz : Slit z) : Typed q (-18) (i.beam p n) z :=
  trail_typed (r.sample_cd r.stage.fire) fun _ _ =>
    typed_move ((r.sample_typed r.stage.fire sz).congr_cost (.of_forall (zero_sub _)))

lemma beam_support (h : ¬Ev (i.beam p n =ᶠ[𝓝 z] 0)) :
    ∃ t : Hy ℝ, Ev (t ≤ z 0) ∧ Wet i q (tx t (sp z)) := by
  by_contra g
  apply h
  have d : Ev (∀ u ∈ Set.Icc (-1) 0, (i.ray p n).sample i.fire =ᶠ[𝓝 (move z u)] 0) := by
    refine ev_forall.mpr fun u => ev_imp.mpr fun hu => ?_
    by_contra e
    have w := r.wet r.stage.fire e
    simp only [move, location_atTime] at w
    exact g ⟨_, hu.mono fun h => add_le_of_nonpos_right h.2, w⟩
  exact d.mono fun h => trail_dead h

lemma loud_support (h : ¬ Ev (i.loud p n z = 0)) : Wet i q z := by
  have e : ¬Ev ((i.ray p n).sample i.force =ᶠ[𝓝 (atTime z (z 0))] 0) := fun e =>
    h (e.mono fun e => by rw [Input.loud, e.self_of_nhds, Pi.zero_apply, smul_zero])
  simpa [location_atTime] using r.wet r.stage.force e

lemma loud_summit (h : Summit q (z 0)) : Ev (i.loud p n z = 0) := by
  by_contra e
  exact ev_not.mp (.of_forall (lt_irrefl _)) (h _ (r.loud_support e).time)

private lemma bottom (sz : Slit z) :
    Ev ((i.ray p n).sample i.fire =ᶠ[𝓝 (move z (-1))] 0) :=
  (r.dead r.stage.fire (fun h =>
    ev_not.mp (.of_forall (lt_irrefl _)) (sz.above_bottom r.season h))).mono fun h => h.1

private lemma top (hs : Summit q (z 0)) :
    Ev ((i.ray p n).sample i.fire =ᶠ[𝓝 (move z 0)] 0) := by
  simp only [move, add_zero]
  exact (r.dead r.stage.fire (fun h =>
    ev_not.mp (.of_forall (lt_irrefl _)) (hs _ h))).mono fun h => h.1

lemma osc {t : Hy ℝ} (ht : Cost 0 t) : Cost (-1) (i.osc t) :=
  (ht.mul_left r.hCost.inv.cost).ofReal

lemma res (sz : Slit z) :
    Cost (8*A) ((i.st z).act (jet (i.beam p n) z) - i.loud p n z) := by
  let R := fun [k : UIdx] => i.ray p n
  have D : Cost 0 i.frame.D := r.stage.D
  have H : Cost (-ρ) i.frame.H⁻¹ := r.stage.Hinv
  have c : Cost (8*A) (i.osc (z 0) • i.frame.D •
      R.sample (i.transport.contact i.fire) (atTime z (z 0))) :=
    ((r.osc (sz.time.mono (by upar))).smul (D.smul_left
      ((r.sample_typed (y := atTime z (z 0)) r.stage.accurate.2.2.2 sz).sunVal))).mono (by upar)
  have inn := r.stage.accurate.2.2.1
  have a : Cost (8*A) (trail (fun y => (i.osc (y none) * i.frame.D * i.frame.H⁻¹) •
      R.sample (i.transport.inside i.fire) y) z) := by
    refine trail_price fun t => ?_
    by_cases hb : Band q t
    · have g := r.osc (hb.cost.mono (by upar [r.bounds]))
      have s := r.sample_typed (y := atTime z t) inn sz
      exact (((g.mul_right D).mul H).smul s.sunVal).mono (by upar)
    · exact .of_zero ((r.dead (y := atTime z t) inn hb).mono fun h => by
        dsimp only [R]
        rw [h.1.self_of_nhds, Pi.zero_apply, smul_zero])
  apply (a.add c).of_eq
  filter_upwards [r.tracks, r.ready, r.bottom sz] with _ h g hz
  rw [← lens_res, Input.beam, h.res g hz (i.fixed_lens _ _ _) i.force]
  simp only [Input.ray_osc, move, add_zero]
  rw [smul_add, ← add_assoc]
  exact (sub_eq_iff_eq_add.mpr (add_right_comm _ _ _))

variable {d : Hy ℝ} {u : Hy (Col SymIx)}

lemma kick_support (hu : VG r.test d u) {t : Hy ℝ} (hb : ¬Band q t) :
    Ev (i.kickAt p n u z t = 0) :=
  (r.dead (y := atTime z t) hu hb).mono fun h => by
    rw [Input.kickAt, h.1.self_of_nhds, Pi.zero_apply, smul_zero]

private lemma full (hu : VG r.test d u) (sz : Slit z) (hs : Summit q (z 0)) :
    Ev (trail (fun y =>
      (i.frame.freq ((i.ray p n).arg y) * i.frame.ia) • (i.ray p n).sample u y) z =
      i.volley p n u z) := by
  have h : Ev (∀ w ∉ Set.Icc (-1) 0, i.kickAt p n u z (z 0 + w) = 0) := by
    refine ev_forall.mpr fun w => ev_imp.mpr fun hw =>
      r.kick_support hu (fun b => ev_not.mp hw ?_)
    filter_upwards [sz.above_bottom r.season b, hs _ b] with _ h₁ h₂
    exact ⟨(lt_of_add_lt_add_left h₁).le, (neg_of_add_lt_right h₂).le⟩
  exact h.mono fun h => by
    simp only [Input.ray_osc]
    rw [trail_full]
    · rfl
    · exact h

lemma com (sz : Slit z) (hs : Summit q (z 0)) :
    Ev ((i.st z).com (jet (i.beam p n) z) =
      i.volley p n (i.kick false) z) := by
  filter_upwards [r.tracks, r.ready, r.bottom sz, r.top hs, r.full (r.stage.kick false) sz hs]
    with _ h g hz ht e
  rw [← lens_com, Input.beam, h.com g hz ht (i.fixed_lens _ _ _)]
  exact e

lemma two (sz : Slit z) (hs : Summit q (z 0)) :
    Ev ((i.st z).d • i.beam p n z =
      i.w .ramp • i.volley p n (i.kick true) z) := by
  filter_upwards [r.tracks, r.ready, r.full (r.stage.kick true) sz hs] with _ h g e
  rw [← e, Input.beam, ← Complex.coe_smul, ← Complex.coe_smul (i.w .ramp)]
  exact h.two g.form (i.fixed_lens _ _ _)

lemma kick_cd (hu : VG r.test d u) :
    Ev (ContDiff ℝ ∞ (i.kickAt p n u z)) := by
  filter_upwards [r.sample_cd hu] with _ h
  have g : ContDiff ℝ ∞ (fun t => i.osc t * i.ia) := by
    change ContDiff ℝ ∞ (fun t => Complex.ofRealCLM (t * (Write.h i.k)⁻¹) * i.ia)
    fun_prop
  exact g.smul (h.comp (atTime_cd z))

lemma kick_compact (hu : VG r.test d u) :
    Ev (HasCompactSupport (i.kickAt p n u z)) := by
  have s : Ev (Function.support (i.kickAt p n u z) ⊆ Set.Icc (-1) 1) := by
    refine ev_forall.mpr fun t => ev_imp.mpr fun ht => ?_
    by_cases hb : Band q t
    · exact (hb.quarter r.season).mono fun h =>
        abs_le.mp (h.le.trans (by norm_num))
    · exact (ev_not.mp ht (r.kick_support hu hb)).elim
  exact s.mono fun h => HasCompactSupport.of_support_subset_isCompact isCompact_Icc h

lemma kick_integrable (hu : VG r.test d u) :
    Ev (Integrable (i.kickAt p n u z)) :=
  ((r.kick_cd hu).and (r.kick_compact hu)).mono fun h =>
    h.1.continuous.integrable_of_hasCompactSupport h.2

/-- If the vertical coordinate isn't this small the whole volley integral
is negligible, by nonstationary phase in emission time. -/
lemma near {u : Hy (Col SymIx)} (hu : VG r.test 0 u) (w : Slit z)
    (hv : 1 ≲[powb] ‖i.volley p n u z‖) : Cost (1-blur) (z 1) := by
  let a : Hy (ℝ → SymIx → ℂ) := fun t =>
    (i.osc t * i.ia) • i.low p n u (atTime z t)
  have dead (t : Hy ℝ) (hb : ¬Band q t) : Ev (a =ᶠ[𝓝 t] 0) := by
    filter_upwards [r.dead (y := atTime z t) hu hb] with _ h
    dsimp only [a]
    exact (h.2.comp_tendsto (atTime_cd z).continuous.continuousAt).mono
      fun _ e => (congrArg (_ • ·) e).trans (smul_zero _)
  have b0 : ∀ {t : Hy ℝ}, Band q t → Cost 0 t :=
    fun hb => hb.cost.mono (by upar [r.bounds])
  have supp (t : Hy ℝ) (ht : Ev (a t ≠ 0)) : ‖t-0‖ ≲[powb] 1 := by
    by_cases hb : Band q t
    · simpa only [sub_zero] using (b0 hb).bound_one.mono sub_le_powb
    · exact (ev_not.mp ht ((dead t hb).mono fun e => e.self_of_nhds)).elim
  have ta (t : Hy ℝ) : Typed blur (-20) a t := by
    by_cases hb : Band q t
    · have id := (Typed.id (b0 hb)).mono_p (show Ev (_ ≤ blur) by upar)
      have o := Typed.map Complex.ofRealCLM (id.mul (Typed.sunLit r.hCost.inv.cost))
      have ia : Cost 0 i.ia := r.stage.ia
      exact ((o.mul (Typed.sunLit ia)).csmul (r.low_typed hu w t)).mono_cost (by upar)
    · exact Typed.zero.congr (dead t hb)
  let c : Hy ℝ := i.a * Q i.k n / h i.k * z 1
  let L : Hy (ℝ →L[ℝ] ℝ) := ContinuousLinearMap.lsmul ℝ ℝ c
  have hi : 1 ≲[powb] ‖∫ t, cis (L t) • a t‖ := by
    refine hv.trans (.of_ev_eq (.of_forall ?_))
    intro _
    apply congrArg norm
    unfold Input.volley
    refine integral_congr_ae (.of_forall fun t => ?_)
    dsimp only [a, Input.kickAt]
    have : i.high n (location (atTime z t)) = L t := by
      change _ * (t * z 1) = c * t
      dsimp only [c]
      ring
    rw [i.both, this, smul_comm]
  obtain ⟨t, _, h⟩ := exists_stationary r.ok (d := -20) (by upar) 0 supp
    (fun x _ => ⟨NSPHinge.clm L, ta x⟩) hi
  have op : Cost (-blur) L := by
    simpa only [ContinuousLinearMap.fderiv] using! h
  have hc : Cost (-blur) c := op.of_norm_le (.of_forall fun [_] => by
    have : ‖L 1‖ ≤ ‖L‖ := by simpa using L.le_opNorm 1
    change ‖c * 1‖ ≤ _ at this
    rwa [mul_one] at this)
  have v := r.hCost.cost.mul hc
  have g : Cost (1-blur) ((i.a * Q i.k n) * z 1) :=
    v.congr (.of_forall fun [_] => by
      have := h_pos i.k
      dsimp only [c]
      field_simp)
  have aa : i.a ≐[sub] 1 := by simpa using r.aPrice.same
  have e := (aa.mul r.octave).mul (.refl (z 1))
  simp only [one_mul] at e
  exact .of_real (e.2.trans g.real)

/-- We can replace the observation point by an excellent approximation before
synthesizing the kicks. -/
lemma kick_move {u : Hy (Col SymIx)} (hu : VG r.test 0 u) (w : Slit z)
    {z' : Hy Point4} (e : Cost (100*A) (z'-z)) (t : Hy ℝ) :
    Cost (90*A) (i.kickAt p n u z' t - i.kickAt p n u z t) := by
  by_cases hb : Band q t; swap
  · exact (Cost.of_zero (r.kick_support hu hb)).sub (.of_zero (r.kick_support hu hb))
  have m : Mic (100*A) (atTime z t) (atTime z' t) := by
    apply Mic.of_pos (by upar) (by upar)
    change Cost _ _
    refine Cost.sunPi ?_
    rintro (_|j)
    · exact .of_zero (.of_forall (sub_self _))
    · exact e.sunAp j
  have good (y : Hy Times) (hy : Mic (100*A) (atTime z t) y) : Slit (fun j => y (some j)) := by
    have d : Cost (100*A) (y-atTime z t) := hy.bound
    have dz : Cost (100*A) ((fun j => y (some j)) - z) :=
      .sunPi fun j => d.sunAp (some j)
    exact ⟨w.time.of_diff ((dz.sunAp 0).mono (by upar)),
      w.v.of_diff ((dz.sunAp 1).mono (by upar)),
      w.y.of_diff (dz.sunSp.sunSp.mono (by upar))⟩
  have gap := Typed.sunMove m fun y hy => r.sample_typed hu (good y hy)
  have o := r.osc (hb.cost.mono (by upar [r.bounds]))
  have ia : Cost 0 i.ia := r.stage.ia
  simp only [Input.kickAt, ← smul_sub]
  exact ((o.mul_right ia).smul gap).mono (by upar [r.bounds])

end Tone

end Write.Sun

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU

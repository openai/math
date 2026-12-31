module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinInputCalc
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymComp
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCv
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcReprice
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymSlope
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPDiff
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Sat.CalcMetaSym
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.Sym.CalcSymbolLoss
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcLeibniz
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Sat.CalcTighten
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcArchBack
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstSym
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinAlgebraAPI

/-!
# Carriers and real bilinear operations

A pair of real fields can be a wave (`Solo`); after a rotation to
demodulate, its derivatives no longer cost the large scale. A matrix
of fields can be a pair wave (`Duo`), a condition on its two circular
components. This is what results from applying a bilinear map to
two solos.

Application to the Einstein operator (settings held fixed). Build
the overlap parametrix:

* `Solo.principal`: action of linearization on solos up to
  a lower-order wave, by two differentiations;
* `cross_bound`: mixed forcing costs only two powers by Hessian
  scaling;
* `resolve`: asymptotic summation on any region of two-phase
  ellipticity (no global phase data elsewhere needed).

We work with pairs, not complexifying all the spaces and differential
calculus.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace Duet
open scoped Dominance Est PD Sat.Tactic

open scoped Accelerate FastAdditive

open Filter Topology ER
open ContinuousLinearMap renaming map_add → cl_add, map_smul → cl_smul,
  map_neg → cl_neg, map_sub → cl_sub, map_zero → cl_zero

variable {E F G : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

abbrev Voices (E : Type) := Bool → E

/-! ### Complex scalar action -/

def pair {A : Type} (x y : A) : Voices A
  | false => x
  | true => y

def spin : Voices E →L[ℝ] Voices E :=
  .pi (pair (-ContinuousLinearMap.proj true) (.proj false))

lemma spin_false (u : Voices E) : spin u false = -u true := rfl
lemma spin_true (u : Voices E) : spin u true = u false := rfl

lemma spin_spin (u : Voices E) : spin (spin u) = -u := by
  funext i; cases i <;> rfl

def act (J : E →L[ℝ] E) : ℂ →L[ℝ] E →L[ℝ] E :=
  Complex.reCLM.smulRight (.id ℝ _) + Complex.imCLM.smulRight J

abbrev turn (z : ℂ) : Voices E →L[ℝ] Voices E := act spin z

lemma turn_apply (z : ℂ) (u : Voices E) :
    turn z u = z.re • u + z.im • spin u := rfl

lemma turn_mul (z w : ℂ) (u : Voices E) :
    turn (z * w) u = turn z (turn w u) := by
  simp only [turn_apply, Complex.mul_re, Complex.mul_im, cl_add, cl_smul, spin_spin]
  module

lemma turn_spin (z : ℂ) (u : Voices E) : turn z (spin u) = spin (turn z u) := by
  rw [turn_apply, turn_apply, cl_add, cl_smul, cl_smul]

lemma turn_one (u : Voices E) : turn 1 u = u := by simp [turn_apply]

lemma turn_I (u : Voices E) : turn Complex.I u = spin u := by simp [turn_apply]

lemma turn_map (L : E →L[ℝ] F) (z : ℂ) (u : Voices E) :
    turn z (fun i => L (u i)) = fun i => L (turn z u i) := by
  rw [turn_apply, turn_apply]
  funext i
  simp only [Pi.add_apply, Pi.smul_apply, cl_add, cl_smul]
  cases i
  · rw [spin_false, spin_false, cl_neg]
  · rfl

/-! ### Solo calculus -/

abbrev Slow (K : Scale) (x : ℋ (X 4)) (s : ℋ ℝ) (f : ℋ (X 4 → E)) :=
  K.g.Sym ⊤ f x 1 s

abbrev Fast (K : Scale) (x : ℋ (X 4)) (s : ℋ ℝ) (f : ℋ (X 4 → E)) :=
  K.g.Sym ⊤ f x (fun _ => K.val) s

def osc (k r : ℝ) := Complex.exp (-Complex.I * k * r)

def wrap (k : ℝ) (f : ScalF) (u : X 4 → Voices E) :=
  fun y => turn (osc k (f y)) (u y)

lemma osc_add (k r s : ℝ) : osc k (r+s) = osc k r * osc k s := by
  simp [osc, mul_add, Complex.exp_add]

lemma wrap_unwrap (k : ℝ) (f : ScalF) (u : X 4 → Voices E) :
    wrap k (-f) (wrap k f u) = u := by
  funext x
  rw [wrap, wrap, ← turn_mul, ← osc_add]
  simpa [osc] using turn_one (u x)

/-- The phase condition on a pair of real fields (thought of as
real and imaginary parts), amplitude ≤ s. After demodulation
by exp(-ik f), amplitudes satisfy slow symbol estimates (derivatives
cost only subpower losses). This is a pointwise jets condition;
no phase uniqueness implied. -/
def Solo (K : Scale) (x : ℋ (X 4)) (s : ℋ ℝ) (f : ℋ ScalF) (u : ℋ (X 4 → Voices E)) : Prop :=
  Slow K x s (wrap K.val f u)

variable {K : Scale} {x : ℋ (X 4)} {f g : ℋ ScalF} {s t : ℋ ℝ}
local notation "k" => K.val

lemma slow_fast {u : ℋ (X 4 → E)} (h : Slow K x s u) : Fast K x s u :=
  h.cost fun _ => by dominance

lemma oscillates (h : Slow K x 1 f) : Fast K x 1 (fun y => osc k (f y)) := by
  have hc : Slow K x k (fun _ => -k) := Gauge.Sym.const (by dominance)
  have hd : K.g.Drift ⊤ (fun y => -k * f y) x (fun _ => k) 1 :=
    (hc.mul h).drift.reprice (fun _ => by dominance) (fun _ => by dominance)
  refine hd.phase.congr (Ev.all (Eventually.of_forall fun y => ?_))
  unfold osc; apply congrArg Complex.exp; push_cast; ring

lemma fast_wrap {u : ℋ (X 4 → Voices E)} (h : Fast K x s u) (hp : Slow K x 1 f) :
    Fast K x s (wrap k f u) := by
  simpa only [one_mul] using! (oscillates hp).bilinear h (act spin)

namespace Solo
variable {u v : ℋ (X 4 → Voices E)}

lemma bound (h : Solo K x s f u) : Slow K x s (wrap k f u) := h

lemma fast (h : Solo K x s f u) (hp : Slow K x 1 f) : Fast K x s u := by
  have hn : Slow K x 1 (-f) := hp.neg
  simpa only [wrap_unwrap] using fast_wrap (slow_fast h.bound) hn

lemma congr (h : Solo K x s f u) (he : Ev (v =ᶠ[𝓝 x] u)) : Solo K x s f v :=
  h.bound.congr (he.mono fun he => he.mono fun _ hh => congrArg (turn _) hh)

lemma mono (h : Solo K x s f u) (hd : K.g.Dom s t) : Solo K x t f u :=
  h.bound.mono hd

lemma add (h : Solo K x s f u) (h' : Solo K x s f v) : Solo K x s f (fun y => u y + v y) := by
  unfold Solo wrap
  simp only [cl_add]
  exact h.bound.add h'.bound

lemma neg (h : Solo K x s f u) : Solo K x s f (fun y => -u y) := by
  unfold Solo wrap
  simp only [cl_neg]
  exact h.bound.neg

lemma sub (h : Solo K x s f u) (h' : Solo K x s f v) : Solo K x s f (fun y => u y - v y) := by
  simp only [sub_eq_add_neg]; exact h.add h'.neg

lemma mul {r : ℋ ScalF} (h : Solo K x s f u) (hr : Slow K x t r) :
    Solo K x (t*s) f (fun y => r y • u y) := by
  unfold Solo wrap
  simp only [cl_smul]
  exact hr.smul h.bound

lemma map {L : ℋ (X 4 → E →L[ℝ] F)} (h : Solo K x s f u) (hl : Slow K x t L) :
    Solo K x (t*s) f (fun y i => L y (u y i)) := by
  unfold Solo wrap
  simp only [turn_map]
  exact Gauge.Sym.pi fun i => hl.eval (h.bound.apply i)

lemma clm (h : Solo K x s f u) (L : E →L[ℝ] F) :
    Solo K x s f (fun y i => L (u y i)) := by
  simpa only [one_mul] using h.map (Gauge.Sym.fixed L)

lemma pi {ι : Type} [Fintype ι] {u : ℋ (X 4 → Voices (ι → E))}
    (h : ∀ j, Solo K x s f (fun y i => u y i j)) : Solo K x s f u := by
  refine Gauge.Sym.pi fun i => Gauge.Sym.pi fun j =>
    ((h j).bound.apply i).congr (Ev.all (Eventually.of_forall fun y => ?_))
  exact congrFun (turn_map (ContinuousLinearMap.proj j) (osc k (f y)) (u y)).symm i

lemma comp {ψ : ℋ (X 4 → X 4)}
    (h : Solo K (ψ x) s f u) (hp : K.g.Fits ⊤ ψ x 1 1) :
    Solo K x s (f ∘ ψ) (u ∘ ψ) := h.bound.comp hp

lemma spun (h : Solo K x s f u) : Solo K x s f (fun y => spin (u y)) := by
  unfold Solo wrap
  simp only [turn_spin]
  exact h.bound.clm spin

end Solo

lemma Solo.zero : Solo K x s f (fun _ => (0 : Voices E)) := by
  unfold Solo wrap
  simp only [cl_zero]
  exact Gauge.Sym.zero

lemma Solo.proj {ι : Type} [Fintype ι]
    {u : ℋ (X 4 → Voices (ι → E))} (h : Solo K x s f u) (i : ι) :
    Solo K x s f (fun y a => u y a i) := h.clm (.proj i)

/-! ### Differentiation of a wave -/

lemma slow_pd {u : ℋ (X 4 → E)} (h : Slow K x s u) (i) :
    Slow K x s (pd i u) := by
  simpa only [Pi.one_apply, mul_one] using h.pd i le_top

lemma pd_osc (n : ℝ) {p : ScalF} {y : X 4} (h : CAt 1 p y) (i) :
    pd i (fun y => osc n (p y)) y =
      (-n * pd i p y) • (osc n (p y) * Complex.I) := by
  unfold osc
  pdiff
  rw [Complex.real_smul]
  push_cast
  ring

lemma pd_wrap (n : ℝ) {p : ScalF} {u : X 4 → Voices E} {y : X 4}
    (h : CAt 1 p y) (hu : CAt 1 u y) (i) :
    pd i (wrap n p u) y =
      turn (osc n (p y)) (pd i u y - (n * pd i p y) • spin (u y)) := by
  have he : DifferentiableAt ℝ (fun y => osc n (p y)) y :=
    ((differentiableAt_const _).mul (Complex.ofRealCLM.differentiableAt.comp y h.diff1)).cexp
  unfold wrap turn
  rw [pd_bilinear _ _ he hu.diff1, pd_osc _ h, cl_smul, smul_apply,
    turn_mul, turn_I, cl_sub, cl_smul, neg_mul, neg_smul, add_comm, ← sub_eq_add_neg]

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.UCAt.near_top {x : ℋ E} {f : ℋ (E → F)} (h : UCAt ⊤ f x) (n : ℕ) :
    Ev (∀ᶠ y in 𝓝 x, CAt n f y) :=
  (h n le_top).mono fun h => CAt.ev_nat h

namespace Solo
variable {u : ℋ (X 4 → Voices E)}

lemma transport (h : Solo K x s f u) (hp : Slow K x 1 f) (i) :
    Solo K x s f (fun y => pd i u y - (k * pd i f y) • spin (u y)) := by
  apply (slow_pd h.bound i).congr
  evt [hp.uc.near_top 1, (h.fast hp).uc.near_top 1] with hp hu
  filter_upwards [hp, hu] with y hp hu
  exact (pd_wrap _ hp hu i).symm

private lemma lead (hp : Slow K x 1 f) (i) : Slow K x k (fun y => k * pd i f y) := by
  have hc : Slow K x k (fun _ => k) := Gauge.Sym.const Gauge.Dom.refl
  simpa only [mul_one] using hc.mul (slow_pd hp i)

lemma diff (h : Solo K x s f u) (hp : Slow K x 1 f) (i) :
    Solo K x (k*s) f (pd i u) := by
  simpa only [sub_add_cancel] using!
    ((h.transport hp i).mono (by dominance)).add (h.spun.mul (lead hp i))

/-- Second derivative less its principal part loses only one power. -/
lemma second (h : Solo K x s f u) (hp : Slow K x 1 f) (i j) :
    Solo K x (k*s) f (fun y =>
      pd i (pd j u) y + (k^2 * pd i f y * pd j f y) • u y) := by
  -- D_i(D_j u) residual only requires the transport identities
  have e := (h.diff hp j).transport hp i
  refine (e.add ((h.transport hp j).spun.mul (lead hp i))).congr
    (Ev.all (Eventually.of_forall fun y => ?_))
  simp only [cl_sub, cl_smul, spin_spin]
  module

end Solo

/-! ### Mixing

For the sign + we take (1,i) in both factors; for − we take (1,−i)
in the second factor instead. -/

abbrev Choir (E : Type) := Bool → Bool → E

def sign : Bool → ℝ := pair (-1) 1

def col (j : Bool) : Choir E →L[ℝ] Voices E :=
  .pi fun i => (.proj j : Voices E →L[ℝ] E).comp (.proj i)

/-- Complex combination (by columns), in real coordinates. -/
def diag (b : Bool) : Choir E →L[ℝ] Voices E :=
  col false + sign b • spin.comp (col true)

lemma diag_cols (b : Bool) (u : Choir E) :
    diag b u = col false u + sign b • spin (col true u) := rfl

lemma diag_real (b) (u : Choir E) :
    diag b u false = u false false + sign b • (-u true true) := rfl

lemma diag_imag (b) (u : Choir E) :
    diag b u true = u true false + sign b • u false true := rfl

open ContinuousLinearMap (proj)

/-- Recover from both signs: real and imaginary columns are
half sum, half difference (rotated). -/
def recover : Voices (Voices E) →L[ℝ] Choir E :=
  let p (i) : Voices (Voices E) →L[ℝ] Voices E := proj i
  let c := pair
    ((2 : ℝ)⁻¹ • (p true + p false))
    ((2 : ℝ)⁻¹ • spin.comp (p false - p true))
  .pi fun i => .pi fun j => (proj i : Voices E →L[ℝ] E).comp (c j)

lemma col_real (u : Voices (Voices E)) :
    col false (recover u) = (2 : ℝ)⁻¹ • (u true + u false) := rfl

lemma col_imag (u : Voices (Voices E)) :
    col true (recover u) = (2 : ℝ)⁻¹ • spin (u false - u true) := rfl

lemma diag_recover (u : Voices (Voices E)) (b) : diag b (recover u) = u b := by
  rw [diag_cols, col_real, col_imag, cl_smul, spin_spin]
  cases b <;> simp only [sign, pair] <;> module

lemma recover_diag (u : Choir E) : recover (fun b => diag b u) = u := by
  funext i j
  suffices h : col j (recover (fun b => diag b u)) = col j u from congrFun h i
  cases j <;>
    simp only [col_real, col_imag, diag_cols, sign, pair, cl_sub, cl_add, cl_smul, spin_spin] <;>
    module

lemma diag_map (b) (L : E →L[ℝ] F) (u : Choir E) :
    diag b (fun i j => L (u i j)) = fun m => L (diag b u m) := by
  funext i; cases i <;> simp only [diag_real, diag_imag, cl_add, cl_smul, cl_neg]

def mix (b : Bool) (f g : ScalF) : ScalF := f + sign b • g

/-- Wave condition on a matrix of real fields, with phases f ± g
for the two combinations. -/
def Duo (K : Scale) (x : ℋ (X 4)) (s : ℋ ℝ) (f g : ℋ ScalF) (u : ℋ (X 4 → Choir E)) : Prop :=
  ∀ b, Solo K x s (mix b f g) (fun y => diag b (u y))

private def meet (L : E →L[ℝ] F →L[ℝ] G) (u : Voices E) (v : Voices F) : Choir G :=
  fun i j => L (u i) (v j)

private lemma rot_left (b) (L : E →L[ℝ] F →L[ℝ] G)
    (u : Voices E) (v : Voices F) (z : ℂ) :
    diag b (meet L (turn z u) v) = turn z (diag b (meet L u v)) := by
  have h (j) : col j (meet L (turn z u) v) = turn z (col j (meet L u v)) :=
    (turn_map (L.flip (v j)) z u).symm
  rw [diag_cols, diag_cols, h, h, cl_add, cl_smul, turn_spin]

open scoped ComplexConjugate

private lemma diag_turn (J : E →L[ℝ] E) (h : ∀ v, J (J v) = -v) (c : Voices E)
    (z : ℂ) (b) :
    turn z c false + sign b • J (turn z c true) =
      act J (pair (conj z) z b) (c false + sign b • J (c true)) := by
  have act_eq (z) (v) : act J z v = z.re • v + z.im • J v := rfl
  simp only [turn_apply, Pi.add_apply, Pi.smul_apply, spin_false, spin_true,
    act_eq, cl_add, cl_smul, h]
  cases b <;> simp only [pair, sign, Complex.conj_re, Complex.conj_im] <;> module

private lemma rot_right (b) (L : E →L[ℝ] F →L[ℝ] G)
    (u : Voices E) (v : Voices F) (z : ℂ) :
    diag b (meet L u (turn z v)) = turn (pair (conj z) z b) (diag b (meet L u v)) := by
  let A : F →L[ℝ] Voices G := .pi fun i => L (u i)
  let c j := col j (meet L u v)
  have h (j) : col j (meet L u (turn z v)) = turn z c j :=
    congrFun (turn_map A z v).symm j
  rw [diag_cols, diag_cols, h, h]
  -- Suppress expensive expected-type propagation
  exact (diag_turn spin spin_spin c z b :)

private lemma osc_pair (n r : ℝ) (b) :
    pair (conj (osc n r)) (osc n r) b = osc n (sign b * r) := by
  cases b
  · simp [osc, pair, sign, ← Complex.exp_conj]
  · simp [pair, sign]

/-- A real bilinear map with slow coefficients carries pairs
of waves of phases f and g into two-phase waves. Indeed demodulating
each input corresponds to demodulating each output combination:
rotation on the first input passes to both combinations; rotation
on the second input similarly, but conjugated in one combination. -/
lemma Solo.bilinear {u : ℋ (X 4 → Voices E)} {v : ℋ (X 4 → Voices F)}
    {L : ℋ (X 4 → E →L[ℝ] F →L[ℝ] G)} {a : ℋ ℝ}
    (hu : Solo K x s f u) (hv : Solo K x t g v) (hl : Slow K x a L) :
    Duo K x (a * s * t) f g (fun y i j => L y (u y i) (v y j)) := by
  have hd : Slow K x (a * s * t)
      (fun y => meet (L y) (wrap k f u y) (wrap k g v y)) :=
    Gauge.Sym.pi fun i => Gauge.Sym.pi fun j =>
      (hl.eval (hu.bound.apply i)).eval (hv.bound.apply j)
  intro b
  refine (hd.clm (diag b)).congr (Ev.all (Eventually.of_forall fun y => ?_))
  simp only [wrap]
  rw [rot_left, rot_right, osc_pair, ← turn_mul, ← osc_add]
  rfl

lemma slow_mix (hf : Slow K x 1 f) (hg : Slow K x 1 g) (b) :
    Slow K x 1 (mix b f g) := by
  refine hf.add ?_
  simpa only [one_mul] using! (Gauge.Sym.fixed (sign b)).smul hg

namespace Duo
variable {u v : ℋ (X 4 → Choir E)}

lemma fast (h : Duo K x s f g u) (hp : Slow K x 1 f) (hq : Slow K x 1 g) :
    Fast K x s u := by
  have hd : Fast K x s (fun y b => diag b (u y)) :=
    Gauge.Sym.pi fun b => (h b).fast (slow_mix hp hq b)
  simpa only [recover_diag] using hd.clm recover

lemma mono (h : Duo K x s f g u) (hd : K.g.Dom s t) : Duo K x t f g u :=
  fun b => (h b).mono hd

lemma congr (h : Duo K x s f g u) (he : Ev (v =ᶠ[𝓝 x] u)) : Duo K x s f g v :=
  fun b => (h b).congr (he.mono fun he => he.mono fun _ hh => congrArg (diag b) hh)

lemma add (h : Duo K x s f g u) (h' : Duo K x s f g v) :
    Duo K x s f g (fun y => u y + v y) := by
  intro b
  simp only [cl_add]
  exact (h b).add (h' b)

lemma sub (h : Duo K x s f g u) (h' : Duo K x s f g v) :
    Duo K x s f g (fun y => u y - v y) := by
  intro b
  simp only [cl_sub]
  exact (h b).sub (h' b)

lemma map {L : ℋ (X 4 → E →L[ℝ] F)} (h : Duo K x s f g u) (hl : Slow K x t L) :
    Duo K x (t*s) f g (fun y i j => L y (u y i j)) := by
  intro b
  simp only [diag_map]
  exact (h b).map hl

lemma comp {ψ : ℋ (X 4 → X 4)}
    (h : Duo K (ψ x) s f g u) (hp : K.g.Fits ⊤ ψ x 1 1) :
    Duo K x s (f ∘ ψ) (g ∘ ψ) (u ∘ ψ) :=
  fun b => (h b).comp hp

end Duo

lemma Duo.mul {u : ℋ (X 4 → Choir E)} {r : ℋ ScalF}
    (h : Duo K x s f g u) (hr : Slow K x t r) :
    Duo K x (t*s) f g (fun y => r y • u y) := by
  intro b
  simp only [cl_smul]
  exact (h b).mul hr

lemma Duo.zero : Duo K x s f g (fun _ => (0 : Choir E)) := by
  intro b; simp only [cl_zero]; exact Solo.zero

/-! ### Complex notation -/

variable {ι : Type}

def combine : Voices (ι → ℝ) →L[ℝ] (ι → ℂ) :=
  .pi fun i =>
    let pick b : Voices (ι → ℝ) →L[ℝ] ℝ := (proj i : (ι → ℝ) →L[ℝ] ℝ).comp (.proj b)
    Complex.equivRealProdCLM.symm.toContinuousLinearMap.comp ((pick false).prod (pick true))

lemma combine_apply (u : Voices (ι → ℝ)) (i) : combine u i = ⟨u false i, u true i⟩ := rfl

def parts : (ι → ℂ) →L[ℝ] Voices (ι → ℝ) :=
  .pi fun b => .pi fun l => (pair Complex.reCLM Complex.imCLM b).comp (.proj l)

lemma parts_combine (u : Voices (ι → ℝ)) : parts (combine u) = u := by
  funext b i
  cases b <;> rfl

variable [Fintype ι]

lemma combine_turn (u : Voices (ι → ℝ)) (z : ℂ) :
    combine (turn z u) = z • combine u := by
  funext i
  rw [turn_apply]
  apply Complex.ext <;> simp [combine_apply, spin_false, spin_true, sub_eq_add_neg]

lemma solo_iff {u : ℋ (X 4 → Voices (ι → ℝ))} : Solo K x s f u ↔
    Slow K x s (fun y => osc k (f y) • combine (u y)) := by
  simp_rw [← combine_turn]
  exact ⟨fun h => h.bound.clm combine, fun h => by
    simpa only [parts_combine] using! h.clm parts⟩

/-! ### Quiet fields

`Silent` is negligibility in ordinary derivative coordinates (in
particular UCAt). `Muffled` generalizes, allowing weights and costs.
-/

def Muffled (K : Scale) (x : ℋ (X 4)) (c s : ℋ ℝ) (u : ℋ (X 4 → E)) : Prop :=
  ∀ p : ℝ, K.g.Sym ⊤ u x (fun _ => c) (K.val ^ p * s)

abbrev Silent (K : Scale) (x : ℋ (X 4)) (u : ℋ (X 4 → E)) := Muffled K x 1 1 u

namespace Muffled
variable {u v : ℋ (X 4 → E)} {c d : ℋ ℝ}

lemma zero : Muffled K x c s (0 : ℋ (X 4 → E)) :=
  fun _ => Gauge.Sym.zero

lemma congr (h : Muffled K x c s u) (he : Ev (v =ᶠ[𝓝 x] u)) :
    Muffled K x c s v := fun p => (h p).congr he

lemma add (h : Muffled K x c s u) (h' : Muffled K x c s v) :
    Muffled K x c s (fun y => u y + v y) := fun p => (h p).add (h' p)

lemma sub (h : Muffled K x c s u) (h' : Muffled K x c s v) :
    Muffled K x c s (fun y => u y - v y) := fun p => (h p).sub (h' p)

lemma pi {u : ℋ (X 4 → ι → E)}
    (h : ∀ i, Muffled K x c s (fun y => u y i)) : Muffled K x c s u :=
  fun p => Gauge.Sym.pi fun i => h i p

lemma proj {u : ℋ (X 4 → ι → E)} (h : Muffled K x c s u) (i : ι) :
    Muffled K x c s (fun y => u y i) := fun p => (h p).apply i

lemma clm (h : Muffled K x c s u) (L : E →L[ℝ] F) :
    Muffled K x c s (fun y => L (u y)) := fun p => (h p).clm L

lemma pay (h : Muffled K x c s u) (a : ℝ) (hd : K.g.Dom s (k^a * t)) :
    Muffled K x c t u :=
  fun p => (h (p-a)).mono (by dominance [hd])

lemma mono (h : Muffled K x c s u) (hd : K.g.Dom s t) :
    Muffled K x c t u :=
  fun p => (h p).mono (by dominance [hd])

lemma cost (h : Muffled K x c s u) (hd : K.g.Dom c d) :
    Muffled K x d s u := fun p => (h p).cost fun _ => hd

lemma shift (h : Muffled K x c s u) (a : ℝ) (hd : K.g.Dom c (k^a * d)) :
    Muffled K x d s u :=
  Gauge.Sym.absorb h (fun _ => ⟨a, hd⟩)

end Muffled

lemma silent_iff {u : ℋ (X 4 → E)} :
    Silent K x u ↔ ∀ p : ℝ, Slow K x (k^p) u := by
  unfold Silent Muffled Slow
  simp only [mul_one]; rfl

namespace Muffled
variable {u : ℋ (X 4 → E)}

lemma slow (h : Silent K x u) (p : ℝ) : Slow K x (k^p) u := silent_iff.mp h p

lemma fast (h : Silent K x u) (p : ℝ) : Fast K x (k^p) u := slow_fast (h.slow p)

lemma of_fast (h : ∀ p : ℝ, Fast K x (k^p) u) : Silent K x u := by
  have hm : Muffled K x k 1 u := by intro p; simpa only [mul_one] using h p
  exact hm.shift 1 (by dominance)

lemma solo {u : ℋ (X 4 → Voices E)} (h : Silent K x u) (hp : Slow K x 1 f) (p : ℝ) :
    Solo K x (k^p) f u :=
  (of_fast (fun a => fast_wrap (h.fast a) hp)).slow p

lemma duo {u : ℋ (X 4 → Choir E)} (h : Silent K x u) (hp : Slow K x 1 f)
    (hq : Slow K x 1 g) (p : ℝ) :
    Duo K x (k^p) f g u :=
  fun b => (h.clm (diag b)).solo (slow_mix hp hq b) p
end Muffled

/-! ## Frozen Einstein wave operator -/

abbrev T := Ten ℝ
abbrev P := Inp ℝ

/-- Variation of the operator input (the second jet with zero
variation of the data fields). -/
abbrev variations := (0 : Frozen).input

lemma variations_data (u : TenF) (x : X 4) (i) : variations u x (.data i) = 0 :=
  congrFun (congrFun Frozen.data_zero x) i

lemma variations_sub {y} {u v : TenF} (hu : CAt 2 u y) (hv : CAt 2 v y) :
    variations (u-v) y = variations u y - variations v y := by
  apply eq_sub_of_add_eq
  rw [← Frozen.input_add (g := u - v) 0 (hu.sub hv) hv, sub_add_cancel]

abbrev Two := X 4 → Voices T
abbrev FourVoices := X 4 → Choir T

/-- Take variations componentwise. -/
def castOne (u : Two) : X 4 → Voices P :=
  fun y a => variations (fun z => u z a) y
def castTwo (u : FourVoices) : X 4 → Choir P :=
  fun y a b => variations (fun z => u z a b) y

lemma diag_cast {u : FourVoices} {y} (hu : CAt 2 u y) (b) :
    diag b (castTwo u y) = castOne (fun z => diag b (u z)) y := by
  let v (i j) (z) := u z i j
  have hv (i j) : CAt 2 (v i j) y :=
    contDiffAt_pi.mp (contDiffAt_pi.mp hu i) j
  have h (i j p q) (r : ℝ) :
      variations (v i j + r • v p q) y =
        variations (v i j) y + r • variations (v p q) y := by
    unfold variations
    rw [Frozen.input_add 0 (hv i j) (show CAt 2 (r • v p q) y from
      contDiffAt_const.smul (hv p q)), Frozen.input_smul]
    rfl
  funext i
  unfold castOne
  cases i
  · simp only [diag_real, smul_neg, ← neg_smul]
    exact (h false false true true (-sign b)).symm
  · exact (h true false false true (sign b)).symm

private lemma cast_pd {u : Two} {y} (h : CAt 2 u y) (i) (l) (a) :
    castOne u y a (.p i l) = pd i u y a l :=
  congrFun (pd_apply i (h.diff (by decide)) a) l

private lemma cast_second {u : Two} {y} (h : CAt 2 u y) (i j l) (a) :
    castOne u y a (.q i j l) = pd i (pd j u) y a l :=
  congrFun (pds_apply [i, j] h a) l

namespace Solo
variable {u : ℋ Two} (h : Solo K x s f u) (hp : Slow K x 1 f)
include h hp

lemma c2 : Ev (∀ᶠ y in 𝓝 x, CAt 2 u y) :=
  (h.fast hp).uc.near_top 2

lemma slot (i : IdI) :
    Solo K x (k^i.weight * s) f (fun y a => castOne u y a i) := by
  cases i with
  | g l =>
    simp only [IdI.weight, pow_zero, one_mul]
    exact h.proj l
  | p i l =>
    simp only [IdI.weight, pow_one]
    exact ((h.diff hp i).proj l).congr
      ((h.c2 hp).mono fun hu => hu.mono fun _ hy => funext (cast_pd hy i l))
  | q i j l =>
    simp only [IdI.weight, pow_two, mul_assoc]
    exact (((h.diff hp j).diff hp i).proj l).congr
      ((h.c2 hp).mono fun hu => hu.mono fun _ hy => funext (cast_second hy i j l))
  | data _ =>
    simp only [castOne, variations_data]
    exact Solo.zero

lemma scaled : Solo K x s f (fun y a => (castOne u y a).scale k⁻¹) := by
  refine Solo.pi fun i => ?_
  have hc : Slow K x ((k ^ i.weight)⁻¹) (fun _ => (k⁻¹)^i.weight) := by
    simp only [inv_pow]; exact Gauge.Sym.const Gauge.Dom.refl
  exact ((h.slot hp i).mul hc).mono (by dominance)

lemma cast : Solo K x (k^2 * s) f (castOne u) := by
  refine Solo.pi fun i => (h.slot hp i).mono ?_
  cases i with
  | g | p | q => simp only [IdI.weight]; dominance
  | data d =>
    cases d <;> simp only [IdI.weight, IdD.weight] <;> dominance

end Solo

lemma Duo.cast {u : ℋ FourVoices} (h : Duo K x s f g u)
    (hp : Slow K x 1 f) (hq : Slow K x 1 g) :
    Duo K x (k^2 * s) f g (castTwo u) := by
  intro b
  refine ((h b).cast (slow_mix hp hq b)).congr ?_
  exact ((h.fast hp hq).uc.near_top 2).mono fun hu =>
    hu.mono fun _ hy => diag_cast hy b

/-! ### Principal symbol estimate -/

def symbol (j : P) (p : X 4) := -(j.r * Raw.bil j.u p p)

abbrev diffF := fderiv ℝ Inp.localF
abbrev diff₂F := fderiv ℝ diffF

private def topJet (n : ℝ) (p : X 4) (v : T) : P :=
  Inp.mk 0 0 (fun i j => (n^2 * p i * p j) • v) 0

private lemma top_sym (n : ℝ) (p : X 4) (v : T) {j : P} (hj : j.Good) :
    diffF j (topJet n p v) = -(n^2 * symbol j p) • v := by
  unfold diffF topJet
  rw [← zero_add (Inp.mk _ _ _ _), Inp.fderiv_localF hj, Inp.linF_add_q,
    ← Inp.fderiv_localF hj, cl_zero, zero_add]
  ext i
  simp only [Raw.wave, symbol, Raw.bil, Pi.smul_apply, smul_eq_mul]
  simp only [mul_neg, neg_neg, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

private lemma Solo.gap {u : ℋ Two} (h : Solo K x s f u) (hp : Slow K x 1 f) :
    Solo K x (k*s) f (fun y a => castOne u y a + topJet k (grad4 f y) (u y a)) := by
  refine Solo.pi fun i => ?_
  cases i with
  | g l =>
    change Solo _ _ _ _ (fun y a => u y a l + 0)
    simp only [add_zero]
    exact (h.proj l).mono (by dominance)
  | p i l =>
    change Solo _ _ _ _ (fun y a => castOne u y a (.p i l) + 0)
    simp only [add_zero]
    simpa only [IdI.weight, pow_one] using h.slot hp (.p i l)
  | q i j l =>
    refine ((h.second hp i j).proj l).congr ((h.c2 hp).mono ?_)
    intro a hu
    filter_upwards [hu] with y hy
    funext v
    rw [Pi.add_apply, cast_second hy]
    rfl
  | data i =>
    change Solo _ _ _ _ (fun y a => castOne u y a (.data i) + 0)
    simp only [add_zero, castOne, variations_data]
    exact Solo.zero

/-- Local operator background hypotheses: slow symbol estimate
on the input and regular standard part of its value. -/
structure Calm (K : Scale) (x : ℋ (X 4)) (j : ℋ (X 4 → P)) : Prop where
  slow : Slow K x 1 j
  standard : ∃ v, Cv (j x) v ∧ v.Good

lemma symbol_reg {v : P} (h : v.Good) (p : X 4) :
    CAt ⊤ (Function.uncurry symbol) (v, p) := by
  have hr : CAt ⊤ (fun z : P × X 4 => z.1.r) (v, p) :=
    (Inp.smooth_r h).chain contDiffAt_fst
  have hu : CAt ⊤ (fun z : P × X 4 => z.1.u) (v, p) :=
    (Inp.smooth_u h.1).chain contDiffAt_fst
  unfold Function.uncurry symbol Raw.bil unpack
  est

lemma dF_reg {v : P} (h : v.Good) : CAt ⊤ diffF v :=
  (Inp.localF_cAt h).fderiv_right (by simp)

variable {j : ℋ (X 4 → P)}

lemma Calm.dF (h : Calm K x j) : Slow K x 1 (fun y => diffF (j y)) := by
  obtain ⟨_, hv, hg⟩ := h.standard
  exact h.slow.drift.post_smooth_cv hv (dF_reg hg)

lemma Calm.good (h : Calm K x j) : Ev (∀ᶠ y in 𝓝 x, (j y).Good) := by
  obtain ⟨_, hv, hg⟩ := h.standard
  exact (h.slow.uc.continuous.and (hv.ev (Inp.good_eventually hg))).mono fun h' =>
    h'.1.eventually (Inp.good_eventually h'.2)

/-- The frozen Einstein operator's principal symbol reads off the
leading action of the linearization on a wave: the remainder
is itself a wave, and gains one power. -/
lemma Solo.principal {u : ℋ Two}
    (h : Solo K x s f u) (hp : Slow K x 1 f) (hj : Calm K x j) :
    Solo K x (k*s) f (fun y a =>
      diffF (j y) (castOne u y a) - (k^2 * symbol (j y) (grad4 f y)) • u y a) := by
  refine (((h.gap hp).map hj.dF).mono (by simp only [one_mul]; exact Gauge.Dom.refl)).congr ?_
  refine hj.good.mono ?_
  intro i hi
  filter_upwards [hi] with y hy
  funext a
  simp only [cl_add, top_sym _ _ _ hy, neg_smul, sub_eq_add_neg]

/-! ### Quadratic forcing costs two derivatives, not four -/

private lemma scale_good {v : P} (h : v.Good) (r : ℝ) : (v.scale r).Good := by
  simpa only [Inp.Good, Inp.detG, Inp.uTime, Inp.u, Inp.scale_g] using h

private lemma d_scale {v : P} (h : v.Good) (r : ℝ) (b : P) :
    diffF (v.scale r) (b.scale r) = r^2 • diffF v b := by
  unfold diffF
  rw [Inp.fderiv_localF (scale_good h r), Inp.fderiv_localF h, Inp.linF_scale]
  simp only [Inp.u, Inp.r, Inp.scale_g]

private lemma slope₂ {v : P} (h : v.Good) (a b : P) :
    HasDerivAt (fun t : ℝ => diffF (v + t • a) b) (diff₂F v a b) 0 := by
  have hd : HasDerivAt (fun t : ℝ => diffF (v + t • a)) (diff₂F v a) 0 :=
    Frozen.deriv_line (dF_reg h) rfl
  simpa only [cl_zero, add_zero] using hd.clm_apply (hasDerivAt_const _ b)

private lemma d₂_scale {v : P} (h : v.Good) (r : ℝ) (a b : P) :
    diff₂F (v.scale r) (a.scale r) (b.scale r) = r^2 • diff₂F v a b := by
  refine (slope₂ (scale_good h r) (a.scale r) (b.scale r)).unique
    (((slope₂ h a b).const_smul (r^2)).congr_of_eventuallyEq ?_)
  have hc : Tendsto (fun t : ℝ => v + t • a) (𝓝 0) (𝓝 v) :=
    (continuous_const.add (continuous_id'.smul continuous_const)).tendsto' _ _ (by simp)
  filter_upwards [hc.eventually (Inp.good_eventually h)] with t ht
  have he : v.scale r + t • a.scale r = Inp.scale r (v + t • a) := by
    funext i; simp [Inp.scale]; ring
  rw [he]; exact d_scale ht r b

lemma d₂F_reg {v : P} (h : v.Good) : CAt ⊤ diff₂F v :=
  (dF_reg h).fderiv_right (by simp)

lemma Calm.d₂_scaled (h : Calm K x j) :
    Slow K x 1 (fun y => diff₂F ((j y).scale k⁻¹)) := by
  obtain ⟨v, hv, hg⟩ := h.standard
  have hc : CAt ⊤ (fun a : P × ℝ => a.1.scale a.2) (v, 0) := by
    unfold Inp.scale
    est
  have hl : Cv (k⁻¹) 0 := (tendsto_atTop.2 K.large).inv_tendsto_atTop
  exact (h.slow.prodMk (Gauge.Sym.const hl.dom.of_ordinary)).drift.post_smooth_cv
    (hv.prodMk_nhds hl) ((d₂F_reg (scale_good hg 0)).chain
      (f := fun a : P × ℝ => a.1.scale a.2) (x := (v, 0)) hc)

def crossF (j : X 4 → P) (u v : Two) : FourVoices :=
  fun y i l => diff₂F (j y) (castOne u y i) (castOne v y l)

/-- Hessian forcing. Each variation jet may cost two powers,
but by derivative-count scaling there is no further loss in pairing. -/
lemma cross_bound {u v : ℋ Two}
    (hj : Calm K x j) (hp : Slow K x 1 f) (hq : Slow K x 1 g)
    (hu : Solo K x 1 f u) (hv : Solo K x 1 g v) :
    Duo K x (k^2) f g (crossF j u v) := by
  have hc : Slow K x (k^2) (fun _ => k^2) := Gauge.Sym.const Gauge.Dom.refl
  have he := ((hu.scaled hp).bilinear (hv.scaled hq) hj.d₂_scaled).mul hc
  simp only [mul_one] at he
  refine he.congr (hj.good.mono ?_)
  intro a hh
  filter_upwards [hh] with y hy
  funext i l
  simp only [Pi.smul_apply, d₂_scale hy, inv_pow, smul_inv_smul₀ (pow_ne_zero 2 K.pos.ne')]
  rfl

/-! ### Elliptic inversion at the two phases -/

/-- First variation of the operator: for each component,
the local differential on the component variation jet. Used here in
matrix form; `diag_linear` to work on combinations instead. -/
def linear (j : X 4 → P) (u : FourVoices) : FourVoices :=
  fun y i l => diffF (j y) (castTwo u y i l)

lemma diag_linear {u : FourVoices} (j : X 4 → P) (b) {y} (hu : CAt 2 u y) :
    diag b (linear j u y) =
    fun i => diffF (j y) (castOne (fun z => diag b (u z)) y i) := by
  rw [← diag_cast hu]; exact diag_map ..

def price (j : X 4 → P) (f : ScalF) (y : X 4) := symbol (j y) (grad4 f y)

def key (j : X 4 → P) (f : ScalF) (n : ℝ) (y : X 4) : ℝ :=
  (n^2 * price j f y)⁻¹

structure Elliptic (K : Scale) (x : ℋ (X 4)) (j : ℋ (X 4 → P)) (f : ℋ ScalF) : Prop where
  nonzero : Ev (∀ᶠ y in 𝓝 x, price j f y ≠ 0)
  slow : Slow K x 1 (fun y => (price j f y)⁻¹)

lemma Elliptic.bound (h : Elliptic K x j f) : Slow K x ((k^2)⁻¹) (key j f k) := by
  have hc : Slow K x ((k^2)⁻¹) (fun _ => (k^2)⁻¹) := Gauge.Sym.const Gauge.Dom.refl
  unfold key
  simp only [mul_inv]
  simpa only [mul_one] using hc.mul h.slow

def divideModes (j : X 4 → P) (f g : ScalF) (n : ℝ) (u : FourVoices) : FourVoices :=
  fun y => recover (fun b => key j (mix b f g) n y • diag b (u y))

lemma diag_divide (j : X 4 → P) (f g : ScalF) (n : ℝ) (u : FourVoices) (b y) :
    diag b (divideModes j f g n u y) = key j (mix b f g) n y • diag b (u y) :=
  diag_recover ..

/-- Local ellipticity, required at the two mixed phases, not at
the individual phases. -/
structure Regular (K : Scale) (x : ℋ (X 4)) (j : ℋ (X 4 → P)) (f g : ℋ ScalF) : Prop where
  calm : Calm K x j
  left : Slow K x 1 f
  right : Slow K x 1 g
  both (b) : Elliptic K x j (mix b f g)

lemma Duo.c2 {u : ℋ FourVoices} (hu : Duo K x s f g u) (hr : Regular K x j f g) :
    Ev (∀ᶠ y in 𝓝 x, CAt 2 u y) :=
  (hu.fast hr.left hr.right).uc.near_top 2

namespace Regular
variable (h : Regular K x j f g)
include h

lemma divide {u : ℋ FourVoices} (hu : Duo K x s f g u) :
    Duo K x ((k^2)⁻¹ * s) f g (divideModes j f g k u) := by
  intro b
  simp only [diag_divide]
  exact (hu b).mul (h.both b).bound

private lemma error {u : ℋ FourVoices} (hu : Duo K x s f g u) (b) :
    Solo K x (k*s) (mix b f g) (fun y =>
      (k^2 * price j (mix b f g) y) • diag b (u y) - diag b (linear j u y)) := by
  apply ((hu b).principal (slow_mix h.left h.right b) h.calm).neg.congr
  refine (hu.c2 h).mono fun hy => hy.mono fun y hy => ?_
  dsimp only
  rw [diag_linear _ _ hy]
  exact funext fun _ => (neg_sub _ _).symm

/-- Accuracy of the principal-symbol parametrix — apply the
remainder estimate to its output. -/
lemma right_inv {u : ℋ FourVoices} (hu : Duo K x s f g u) :
    Duo K x (k⁻¹ * s) f g (u - linear j (divideModes j f g k u)) := by
  intro b
  apply ((h.error (h.divide hu) b).mono (by dominance)).congr
  evt [(h.both b).nonzero] with hn
  filter_upwards [hn] with y hy
  rw [diag_divide, key, smul_inv_smul₀ (mul_ne_zero (pow_ne_zero 2 K.pos.ne') hy)]
  exact cl_sub ..

/-- On any part of the interaction region where the source is
negligible, the mixed metric we construct will be negligible too.
This direct ellipticity argument also proves uniqueness modulo
negligible waves locally. -/
lemma negligible {u : ℋ FourVoices} (hu : Duo K x 1 f g u)
    (hl : Silent K x (linear j u)) :
    Silent K x u := by
  suffices h' : ∀ p : ℝ, Duo K x (k^p) f g u from
    Muffled.of_fast fun p => (h' p).fast h.left h.right
  intro q
  refine arch_back (fun p => Duo K x (k^p) f g u) zero_lt_one 0
    (fun p hp => hu.mono (by dominance)) ?_
  intro p _ ih b
  have hu := h.error ih b
  have hv := hl.duo h.left h.right (p+2) b
  have hs := (hu.add (hv.mono (by dominance))).mul (h.both b).bound
  apply (hs.mono (by dominance)).congr
  evt [(h.both b).nonzero] with hn
  filter_upwards [hn] with y hy
  rw [sub_add_cancel, key, inv_smul_smul₀ (mul_ne_zero (pow_ne_zero 2 K.pos.ne') hy)]

end Regular

lemma linear_sub (j : X 4 → P) {u v : FourVoices} {y}
    (hu : CAt 2 u y) (hv : CAt 2 v y) :
    linear j (u - v) y = linear j u y - linear j v y := by
  funext i l
  unfold linear castTwo
  have h := variations_sub (contDiffAt_pi.mp (contDiffAt_pi.mp hu i) l)
    (contDiffAt_pi.mp (contDiffAt_pi.mp hv i) l)
  simpa only [cl_sub] using! congrArg (diffF (j y)) h

lemma linear_zero (j : X 4 → P) : linear j 0 = 0 := by
  funext y i l
  change diffF (j y) (variations 0 y) = 0
  rw [variations, Frozen.input_zero, Pi.zero_apply, cl_zero]

/-- Asymptotic summation on the overlap: solve for the mixed metric
with negligible local frozen-law residual, in the two-phase class.
No openness of the set is needed for these local derivative estimates. -/
theorem resolve {S : ℋ (Set (X 4))} (source : ℋ FourVoices)
    (hr : ∀ x : ℋ (X 4), Ev (x ∈ S) → Regular K x j f g)
    (hc : ∀ x : ℋ (X 4), Ev (x ∈ S) → Duo K x (k^2) f g source) :
    ∃ u : ℋ FourVoices, ∀ x : ℋ (X 4), Ev (x ∈ S) →
      Duo K x 1 f g u ∧ Silent K x (source + linear j u) := by
  let goal (r : ℝ) (u : ℋ FourVoices) := ∀ x : ℋ (X 4), Ev (x ∈ S) →
    Duo K x 1 f g u ∧ Duo K x (k^r) f g (source + linear j u)
  suffices ∃ u, ∀ r, goal r u by
    obtain ⟨u, hu⟩ := this
    exact ⟨u, fun x hx => ⟨(hu 0 x hx).1, Muffled.of_fast fun r =>
      (hu r x hx).2.fast (hr x hx).left (hr x hx).right⟩⟩
  refine Sat.tighten goal (b := 2) zero_lt_one ?_ ?_ ?_ ?_
  · intro r; unfold goal Duo Solo Slow; sati
  · exact fun hu h x hx => ⟨(hu x hx).1, (hu x hx).2.mono (by dominance)⟩
  · refine ⟨0, fun x hx => ⟨Duo.zero, ?_⟩⟩
    simpa [linear_zero] using hc x hx
  · intro r u rn hu
    let v : ℋ FourVoices := divideModes j f g k (source + linear j u)
    refine ⟨u - v, fun x hx => ?_⟩
    have h := hr x hx
    obtain ⟨hw, hs⟩ := hu x hx
    have hv : Duo K x 1 f g v := (h.divide hs).mono (by dominance)
    refine ⟨hw.sub hv, ((h.right_inv hs).mono (by dominance)).congr ?_⟩
    evt [hw.c2 h, hv.c2 h] with hw hv
    filter_upwards [hw, hv] with y hw hv
    simp only [Pi.add_apply, Pi.sub_apply, linear_sub _ hw hv, ← add_sub_assoc]
    rfl

end Duet

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

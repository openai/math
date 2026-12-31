module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Spec.Polaris.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Holo
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Spec.Volterra
import Mathlib.Analysis.Convex.Integral

/-!
# Two-power Euler system: bounds, moments and continuation

Working normal form (`Drift`). On right half-plane or rather where all
diagonal weights have nonnegative real part, solutions are bounded and
the traces in the zero block exist. Elsewhere they have locally uniform
polynomial growth.

Also here: moments indexed by pairs of naturals. Deep moments converge
even outside the good half-plane. The identities reducing moments to
deeper ones are `Drift.moment_split` and `Drift.identity`.

Moments continue meromorphically, with controlled poles. A key refinement
for a symbol that factors through a fixed finite-dimensional projection:
that moment continues as a compact holomorphic family plus a meromorphic
finite-factor family. Here we are talking about the moments at positive depth,
and at depth zero for vanishing constant term. Also, at this generality
"meromorphic" refers to an identity on `Good` points by an expression
holomorphic up to denominators, nonzero off resonance. This makes no claim
of uniqueness where `Good` points are sparse (and on components resonant
everywhere the claim is vacuous).

We apply this to a two-output observation of the Euler system. One output
(metric) is finite-dimensional. The other (packet) has self-coupling plus
inputs only from a finite-dimensional slot; adjoint transfer reduces it to
the finite-factor moment case. The continuation is thus "Fred-friendly":
holomorphic plus finite-factor singularity, and the packet Fred property
at `t = 1` persists in the holomorphic part (`Drift.continuation`).
See SB Rb6, PRS I.C.5.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Spec.Polaris.Outer

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Set
open Function (uncurry comp_apply Bijective)
open scoped Topology
open scoped FastInstances FastInstances.Normed Tempo

-- Shortcuts for the spaces here; real scalars by restriction.

namespace Swift
variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]

@[reducible] scoped instance (priority := 1300) : NormedSpace ℝ E :=
  NormedSpace.complexToReal
@[reducible] scoped instance (priority := 1300) : DistribMulAction ℂ E := by infer_instance
scoped instance (priority := 1300) : ContinuousConstSMul ℂ E := by infer_instance
scoped instance (priority := 1300) : SMulCommClass ℂ ℂ E := by infer_instance
scoped instance (priority := 1300) : IsScalarTower ℝ ℂ E := by infer_instance
scoped instance (priority := 1300) : SMulCommClass ℝ ℂ E := by infer_instance
scoped instance (priority := 1300) : SMulCommClass ℂ ℝ E := by infer_instance

end Swift
open scoped Swift

abbrev Pair := ℂ × ℂ
abbrev J := Icc (0 : ℝ) 1
abbrev J' := Ioc (0 : ℝ) 1

lemma subJ : J' ⊆ J := Ioc_subset_Icc_self
lemma oneJ' : 1 ∈ J' := right_mem_Ioc.mpr one_pos
lemma oneJ : 1 ∈ J := subJ oneJ'
lemma zeroJ : 0 ∈ J := left_mem_Icc.mpr zero_le_one
lemma uJ : uIcc (0 : ℝ) 1 = J := uIcc_of_le zero_le_one

variable {E I G : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup I] [NormedSpace ℂ I] [NormedAddCommGroup G] [NormedSpace ℂ G]
variable {p q : Pair} {x t : ℝ} {a : ℂ}

/-! ## Power calculus -/

def power (a : ℂ) (t : ℝ) : ℂ := (t : ℂ) ^ a

theorem power_zero (ha : 0 < a.re) : power a 0 = 0 := by
  rw [power, Complex.ofReal_zero, Complex.zero_cpow (Complex.ne_zero_of_re_pos ha)]

theorem power_one (a : ℂ) : power a 1 = 1 := by simp [power]
theorem zero_power (t : ℝ) : power 0 t = 1 := Complex.cpow_zero _
theorem one_power (t : ℝ) : power 1 t = t := Complex.cpow_one _

theorem power_mul (hx : 0 ≤ x) (ht : 0 ≤ t) (a : ℂ) :
    power a (x * t) = power a x * power a t := by
  rw [power, Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg hx ht]
  rfl

theorem power_add (ht : 0 < t) (a b : ℂ) : power (a + b) t = power a t * power b t :=
  Complex.cpow_add a b (Complex.ofReal_ne_zero.mpr ht.ne')

theorem power_shift (ht : 0 < t) (a : ℂ) :
    power (a - 1) t = power a t * (t : ℂ)⁻¹ := by
  rw [sub_eq_add_neg, power_add ht]
  simp only [power, Complex.cpow_neg, Complex.cpow_one]

theorem power_deriv (ht : 0 < t) (a : ℂ) : HasDerivAt (power a) (a * power (a - 1) t) t := by
  by_cases ha : a = 0
  · subst a
    rw [zero_mul, show power 0 = fun _ => 1 from funext zero_power]
    exact hasDerivAt_const ..
  · exact hasDerivAt_ofReal_cpow_const ht.ne' ha

theorem power_norm (ht : 0 < t) (a : ℂ) : ‖power a t‖ = t ^ a.re :=
  Complex.norm_cpow_eq_rpow_re_of_pos ht a

theorem power_le (ha : 0 < a.re) (ht : t ∈ J) : ‖power a t‖ ≤ 1 := by
  rw [power, Complex.norm_cpow_eq_rpow_re_of_nonneg ht.1 ha.ne']
  exact Real.rpow_le_one ht.1 ht.2 ha.le

theorem power_cont {X : Type} [TopologicalSpace X] {s : Set X} {f : X → ℝ} {g : X → ℂ}
    (hf : ContinuousOn f s) (hg : ContinuousOn g s) (h : ∀ y ∈ s, 0 < (g y).re ∨ f y ≠ 0) :
    ContinuousOn (fun y => power (g y) (f y)) s := fun y hy =>
  (Complex.continuousAt_ofReal_cpow _ _ (h y hy)).comp_continuousWithinAt
    (f := fun x => (f x, g x))
    ((hf.prodMk hg) y hy)

theorem power_diff {s : Set E} {g : E → ℂ}
    (hg : DifferentiableOn ℂ g s) (h : ∀ y ∈ s, 0 < (g y).re) (t : ℝ) :
    DifferentiableOn ℂ (fun y => power (g y) t) s :=
  hg.const_cpow (.inr fun y hy => Complex.ne_zero_of_re_pos (h y hy))

/-! ## Analytic symbols for the two-power remainder -/

abbrev Slot := Fin 4

structure Weights where
  β : ℂ
  eig : Slot → ℂ

def Weights.P (w : Weights) (t : ℝ) : Pair :=
  (power 4 t, power w.β t)

def Weights.Good (w : Weights) : Prop :=
  ∀ j, 0 ≤ (w.eig j).re

lemma Weights.P_mul (w : Weights) (hx : 0 ≤ x) (ht : 0 ≤ t) :
    w.P (x * t) = w.P x * w.P t :=
  Prod.ext (power_mul hx ht _) (power_mul hx ht _)

structure Base where
  Ω : Set Pair
  r : ℝ
  w : Pair → Weights
  openΩ : IsOpen Ω
  one_r : 1 < r
  re : ∀ p ∈ Ω, 2 ≤ (w p).β.re
  diffβ : DifferentiableOn ℂ (fun p => (w p).β) Ω
  diffEig : ∀ j, DifferentiableOn ℂ (fun p => (w p).eig j) Ω

namespace Base

variable (d : Base)

def disk := ball (0 : Pair) d.r

def domain := d.Ω ×ˢ d.disk

lemma open_domain : IsOpen d.domain := d.openΩ.prod isOpen_ball

lemma disk_zero : 0 ∈ d.disk := mem_ball_self (one_pos.trans d.one_r)

lemma in_disk (hq : ‖q‖ ≤ 1) : q ∈ d.disk :=
  mem_ball_zero_iff.mpr (hq.trans_lt d.one_r)

lemma disk_one : 1 ∈ d.disk := d.in_disk (by simp)
lemma re_pos (hp : p ∈ d.Ω) : 0 < (d.w p).β.re := zero_lt_two.trans_le (d.re _ hp)

lemma P_zero (hp : p ∈ d.Ω) : (d.w p).P 0 = 0 :=
  Prod.ext (power_zero (a := 4) (by norm_num)) (power_zero (d.re_pos hp))

lemma P_le (hp : p ∈ d.Ω) (ht : t ∈ J) : ‖(d.w p).P t‖ ≤ 1 :=
  max_le (power_le (a := 4) (by norm_num) ht) (power_le (d.re_pos hp) ht)

lemma P_disk (hp : p ∈ d.Ω) (ht : t ∈ J) : (d.w p).P t ∈ d.disk :=
  d.in_disk (d.P_le hp ht)

lemma P_dom (hp : p ∈ d.Ω) (ht : t ∈ J) : (p, (d.w p).P t) ∈ d.domain :=
  ⟨hp, d.P_disk hp ht⟩

lemma P_cont : ContinuousOn (fun z : Pair × ℝ => (d.w z.1).P z.2) (d.Ω ×ˢ J) :=
  (power_cont continuousOn_snd continuousOn_const (fun _ _ => .inl (by norm_num))).prodMk
    (power_cont continuousOn_snd (d.diffβ.continuousOn.comp continuousOn_fst (fun _ h => h.1))
      (fun _ h => .inl (d.re_pos h.1)))

lemma P_diff (t : ℝ) : DifferentiableOn ℂ (fun p => (d.w p).P t) d.Ω :=
  (differentiableOn_const (power 4 t)).prodMk (power_diff d.diffβ (fun _ => d.re_pos) t)

variable {F : Pair × Pair → E}

lemma slice (hF : DifferentiableOn ℂ F d.domain) (hq : q ∈ d.disk) :
    DifferentiableOn ℂ (fun p => F (p, q)) d.Ω :=
  hF.comp (differentiableOn_id.prodMk (differentiableOn_const q)) (fun _ h => ⟨h, hq⟩)

lemma curve_diff (hF : DifferentiableOn ℂ F d.domain) (ht : t ∈ J) :
    DifferentiableOn ℂ (fun p => F (p, (d.w p).P t)) d.Ω :=
  hF.comp (differentiableOn_id.prodMk (d.P_diff _)) (fun _ h => d.P_dom h ht)

lemma curve_cont (hF : DifferentiableOn ℂ F d.domain) :
    ContinuousOn (fun z : Pair × ℝ => F (z.1, (d.w z.1).P z.2)) (d.Ω ×ˢ J) :=
  hF.continuousOn.comp (continuousOn_fst.prodMk d.P_cont) (fun _ h => d.P_dom h.1 h.2)

/-- Split into the constant term plus two new symbols. -/
lemma split [CompleteSpace E] (hF : DifferentiableOn ℂ F d.domain) :
    ∃ G H : Pair × Pair → E, DifferentiableOn ℂ G d.domain ∧
      DifferentiableOn ℂ H d.domain ∧
      ∀ p ∈ d.Ω, ∀ q ∈ d.disk,
        F (p, q) = F (p, 0) + (q.1 • G (p, q) + q.2 • H (p, q)) := by
  let S (z : Pair × Pair) (t : ℝ) := (z.1, t • z.2)
  let f (z : Pair × Pair) (t : ℝ) := fderiv ℂ F (S z t)
  let D z := ∫ t in (0 : ℝ)..1, f z t
  have maps (z) (hz : z ∈ d.domain) (t) (ht : t ∈ uIcc (0 : ℝ) 1) : S z t ∈ d.domain := by
    rw [uJ] at ht
    refine ⟨hz.1, mem_ball_zero_iff.mpr ?_⟩
    change ‖t • z.2‖ < d.r
    rw [norm_smul, Real.norm_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans_lt (mem_ball_zero_iff.mp hz.2)
  have df := Holo.diff_fderiv d.open_domain hF
  have c : ContinuousOn (uncurry f) (d.domain ×ˢ uIcc (0 : ℝ) 1) :=
    df.continuousOn.comp (continuousOn_fst.fst.prodMk (continuousOn_snd.smul
      continuousOn_fst.snd)) (fun _ h => maps _ h.1 _ h.2)
  have diff : DifferentiableOn ℂ D d.domain :=
    Holo.interval d.open_domain c fun t ht =>
      df.comp (differentiableOn_fst.prodMk (differentiableOn_snd.const_smul t))
        (fun _ h => maps _ h t ht)
  let e₁ : Pair × Pair := (0, (1, 0))
  let e₂ : Pair × Pair := (0, (0, 1))
  refine ⟨_, _, diff.clm_apply (differentiableOn_const e₁),
    diff.clm_apply (differentiableOn_const e₂), ?_⟩
  intro p hp q hq
  have h : (p, q) ∈ d.domain := ⟨hp, hq⟩
  have ci : ContinuousOn (f (p, q)) (uIcc (0 : ℝ) 1) :=
    c.comp (continuousOn_const.prodMk continuousOn_id) (fun _ ht => ⟨h, ht⟩)
  rw [← map_smul, ← map_smul, ← map_add,
    show q.1 • e₁ + q.2 • e₂ = (0, q) by ext <;> simp [e₁, e₂]]
  suffices D (p, q) (0, q) = F (S (p, q) 1) - F (S (p, q) 0) by
    simp only [this, S, zero_smul, one_smul, add_sub_cancel]
  unfold D
  rw [ContinuousLinearMap.intervalIntegral_apply ci.intervalIntegrable]
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := F ∘ S (p, q)) ?_
    (ci.clm_apply continuousOn_const).intervalIntegrable
  intro t ht
  have g : HasDerivAt (S (p, q)) (0, q) t := by
    refine (hasDerivAt_const t p).prodMk ?_
    simpa only [one_smul] using ((hasDerivAt_id' t).smul_const q)
  exact (((hF.differentiableAt (d.open_domain.mem_nhds (maps _ h _ ht))).hasFDerivAt)
    |>.restrictScalars ℝ).comp_hasDerivAt t g

/-- Scaling in both variables. -/
def dil (z : Pair × Pair) (t : ℝ) := (z.1, z.2 * (d.w z.1).P t)

lemma dil_mem {z} (hz : z ∈ d.domain) (ht : t ∈ J) : d.dil z t ∈ d.domain :=
  ⟨hz.1, mem_ball_zero_iff.mpr <| (norm_mul_le z.2 _).trans_lt <|
    (mul_le_of_le_one_right (norm_nonneg _) (d.P_le hz.1 ht)).trans_lt
      (mem_ball_zero_iff.mp hz.2)⟩

lemma dil_cont : ContinuousOn (uncurry d.dil) (d.domain ×ˢ J) :=
  continuousOn_fst.fst.prodMk (continuousOn_fst.snd.mul (d.P_cont.comp
    (continuousOn_fst.fst.prodMk continuousOn_snd) (fun _ h => ⟨h.1.1, h.2⟩)))

lemma dil_diff (t : ℝ) : DifferentiableOn ℂ (fun z => d.dil z t) d.domain :=
  differentiableOn_fst.prodMk (differentiableOn_snd.mul
    ((d.P_diff t).comp differentiableOn_fst (fun _ h => h.1)))

/-- Symbol divided by the scaling variable. -/
def reg (F : Pair × Pair → E) (z : Pair × Pair) (t : ℝ) := (t : ℂ)⁻¹ • F (d.dil z t)

lemma reg_zero (z) : d.reg F z 0 = 0 := by simp [reg]
lemma reg_unit : d.reg F (p, 1) t = (t : ℂ)⁻¹ • F (p, (d.w p).P t) := by
  simp only [reg, dil, one_mul]

lemma reg_diff (hF : DifferentiableOn ℂ F d.domain) (ht : t ∈ J) :
    DifferentiableOn ℂ (fun z => d.reg F z t) d.domain :=
  (hF.comp (d.dil_diff _) (fun _ h => d.dil_mem h ht)).const_smul _

lemma reg_cont [CompleteSpace E] (hF : DifferentiableOn ℂ F d.domain)
    (h0 : ∀ p ∈ d.Ω, F (p, 0) = 0) : ContinuousOn (uncurry (d.reg F)) (d.domain ×ˢ J) := by
  obtain ⟨G, H, g, h, eq⟩ := d.split hF
  let s := d.domain ×ˢ J
  have ha : 0 < (4 - (1 : ℂ)).re := by norm_num
  have hb {p} (hp : p ∈ d.Ω) : 0 < ((d.w p).β - 1).re :=
    sub_pos.mpr (one_lt_two.trans_le (d.re p hp))
  have u : ContinuousOn (fun y => power (4 - 1) y.2) s :=
    power_cont continuousOn_snd continuousOn_const (fun _ _ => .inl ha)
  have v : ContinuousOn (fun y => power ((d.w y.1.1).β - 1) y.2) s :=
    power_cont continuousOn_snd ((d.diffβ.continuousOn.comp continuousOn_fst.fst
      (fun _ h => h.1.1)).sub continuousOn_const) (fun _ h => .inl (hb h.1.1))
  have m : MapsTo (uncurry d.dil) s d.domain := fun _ h => d.dil_mem h.1 h.2
  refine (((continuousOn_fst.snd.fst.mul u).smul (g.continuousOn.comp d.dil_cont m)).add
    ((continuousOn_fst.snd.snd.mul v).smul (h.continuousOn.comp d.dil_cont m))).congr ?_
  rintro ⟨⟨p, q⟩, t⟩ ⟨hpq, ht⟩
  dsimp only at hpq ht
  simp only [Pi.add_apply, Pi.smul_apply', Pi.mul_apply, comp_apply, uncurry]
  rcases ht.1.eq_or_lt with rfl | ht'
  · rw [reg_zero, power_zero ha, power_zero (hb (p := p) hpq.1)]
    simp only [mul_zero, zero_smul, add_zero]
  · simp only [reg, dil]
    rw [eq p hpq.1 (q * (d.w p).P t) (d.dil_mem hpq ht).2, h0 p hpq.1, zero_add, smul_add,
      smul_smul, smul_smul, power_shift ht', power_shift ht']
    simp only [Weights.P, Prod.fst_mul, Prod.snd_mul, mul_comm (t : ℂ)⁻¹, mul_assoc]

lemma cont_reg_unit [CompleteSpace E] (hF : DifferentiableOn ℂ F d.domain)
    (h0 : ∀ p ∈ d.Ω, F (p, 0) = 0) :
    ContinuousOn (fun z : Pair × ℝ => d.reg F (z.1, 1) z.2) (d.Ω ×ˢ J) :=
  (d.reg_cont hF h0).comp
    ((continuousOn_fst.prodMk continuousOn_const).prodMk continuousOn_snd)
    (fun _ h => ⟨⟨h.1, d.disk_one⟩, h.2⟩)

end Base

/-! ## Euler equation -/

open ContinuousLinearMap (opNorm_comp_le)

-- Postcomposition and shortcuts specialized to the normed instances.

def post (I : Type) [NormedAddCommGroup I] [NormedSpace ℂ I] :
    (E →L[ℂ] G) →L[ℂ] (I →L[ℂ] E) →L[ℂ] (I →L[ℂ] G) :=
  ContinuousLinearMap.compL ℂ I E G

/-- CLM composition specialized throughout these arguments, for speed. -/
def chain (f : E →L[ℂ] G) (g : I →L[ℂ] E) : I →L[ℂ] G :=
  post I f g

scoped infixr:80 " ∘P " => chain

lemma diff_chain {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {f : X → E →L[ℂ] G} {g : X → I →L[ℂ] E} {s : Set X}
    (hf : DifferentiableOn ℂ f s) (hg : DifferentiableOn ℂ g s) :
    DifferentiableOn ℂ (fun x => f x ∘P g x) s :=
  hf.clm_comp hg

section
variable (f f' : E →L[ℂ] G) (g g' : I →L[ℂ] E) (b : ℂ)

lemma zero_comp : (0 : E →L[ℂ] G) ∘P g = 0 := rfl
lemma comp_zero : f ∘P (0 : I →L[ℂ] E) = 0 := map_zero (post I f)
lemma id_comp : (.id _ _) ∘P g = g := rfl
lemma neg_comp : (-f) ∘P g = -(f ∘P g) := rfl
lemma post_apply : post I f g = f ∘P g := rfl
lemma comp_smul : f ∘P (b • g) = b • (f ∘P g) := ContinuousLinearMap.comp_smul f b g
lemma smul_comp : (b • f) ∘P g = b • (f ∘P g) := rfl
lemma comp_add : f ∘P (g + g') = f ∘P g + f ∘P g' := ContinuousLinearMap.comp_add ..
lemma add_comp : (f + f') ∘P g = f ∘P g + f' ∘P g := rfl
lemma comp_sub : f ∘P (g - g') = f ∘P g - f ∘P g' := ContinuousLinearMap.comp_sub ..
lemma comp_assoc {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X] (h : X →L[ℂ] I) :
    (f ∘P g) ∘P h = f ∘P g ∘P h := rfl

end

lemma left_deriv {F : ℝ → I →L[ℂ] E} {F' s} (T : E →L[ℂ] G)
    (h : HasDerivWithinAt F F' s t) :
    HasDerivWithinAt (fun u => T ∘P F u) (T ∘P F') s t :=
  ((post I T).restrictScalars ℝ).hasFDerivAt.comp_hasDerivWithinAt _ h

/-- A weighted Euler system. -/
structure Drift (d : Base) (I E : Type) [NormedAddCommGroup I] [NormedSpace ℂ I]
    [NormedAddCommGroup E] [NormedSpace ℂ E] where
  Y : Pair → ℝ → I →L[ℂ] E
  A : Pair → E →L[ℂ] E
  L : Pair × Pair → E →L[ℂ] E
  proj : Slot → E →L[ℂ] E
  sum : ∀ v, ∑ j, proj j v = v
  diagonal : ∀ p ∈ d.Ω, ∀ j, proj j ∘P A p = (d.w p).eig j • proj j
  diffL : DifferentiableOn ℂ L d.domain
  zeroL : ∀ p ∈ d.Ω, L (p, 0) = 0
  contY : ContinuousOn (uncurry Y) (d.Ω ×ˢ J')
  diffY : ∀ t ∈ J', DifferentiableOn ℂ (fun p => Y p t) d.Ω
  euler : ∀ p ∈ d.Ω, ∀ t ∈ J', HasDerivWithinAt (Y p)
    ((t : ℂ)⁻¹ • ((A p + L (p, (d.w p).P t)) ∘P Y p t)) J' t

variable {d : Base}
namespace Drift
variable (s : Drift d I E)

lemma decomp (y : I →L[ℂ] E) : ∑ j, s.proj j ∘P y = y := by
  ext v
  rw [sum_apply]
  exact s.sum (y v)

/-- Scalar-slot evolution (also the moment identity before integrating). -/
lemma slot {T : E →L[ℂ] G} (hp : p ∈ d.Ω) (h : T ∘P s.A p = a • T) (ht : t ∈ J') (b : ℂ) :
    HasDerivWithinAt (fun u => power b u • (T ∘P s.Y p u))
      ((b + a) • power (b - 1) t • (T ∘P s.Y p t) +
        power (b - 1) t • (T ∘P s.L (p, (d.w p).P t) ∘P s.Y p t)) J' t := by
  refine ((power_deriv ht.1 b).hasDerivWithinAt.smul
    (left_deriv T (s.euler p hp t ht))).congr_deriv ?_
  rw [comp_smul, add_comp, comp_add, ← comp_assoc T (s.A p), h, smul_comp, smul_smul,
    ← power_shift ht.1, smul_add, smul_comm _ a, add_smul, mul_smul]
  exact (add_rotate _ _ _).symm

lemma modified {T : E →L[ℂ] G} (hp : p ∈ d.Ω) (h : T ∘P s.A p = a • T) (ht : t ∈ J') :
    HasDerivWithinAt (fun u => power (-a) u • (T ∘P s.Y p u))
      (power (-a) t • (T ∘P d.reg s.L (p, 1) t ∘P s.Y p t)) J' t := by
  refine (s.slot hp h ht _).congr_deriv ?_
  rw [neg_add_cancel, zero_smul, zero_add, d.reg_unit, smul_comp, comp_smul, smul_smul,
    power_shift ht.1]

/-! ## Growth estimate, integrating factors -/

variable {c : ℂ} {M K B : ℝ}

/-- From larger `t` to smaller `x`, the scalar propagator for the weighted quantity
has norm at most 1. Use MVT on this interval with the integrating factor. -/
private lemma propagate (hx : 0 < x) (hxt : x ≤ t) (h : 0 ≤ (c + a).re) {y f : ℝ → G}
    (hd : ∀ u ∈ Icc x t, HasDerivWithinAt (fun v => power (-a) v • y v)
      (power (-a) u • f u) (Icc x t) u)
    (hb : ∀ u ∈ Icc x t, ‖power c u • f u‖ ≤ B) :
    ‖power c x • y x‖ ≤ ‖power c t • y t‖ + B * t := by
  let z := power (c + a) x
  have eq {u : ℝ} (hu : 0 < u) (v : G) :
      power (c + a) u • power (-a) u • v = power c u • v := by
    rw [smul_smul, ← power_add hu, add_neg_cancel_right]
  have est {u : ℝ} (hu : x ≤ u) (v : G) :
      ‖z • power (-a) u • v‖ ≤ ‖power c u • v‖ := by
    rw [← eq (hx.trans_le hu), norm_smul, norm_smul (power (c + a) _)]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    rw [show z = power (c + a) x from rfl, power_norm hx, power_norm (hx.trans_le hu)]
    exact Real.rpow_le_rpow hx.le hu h
  let g (u : ℝ) := z • power (-a) u • y u
  have hl := left_mem_Icc.mpr hxt
  have hr := right_mem_Icc.mpr hxt
  have hB : 0 ≤ B := (norm_nonneg _).trans (hb _ hl)
  have gap : ‖x - t‖ ≤ t := by
    rw [Real.norm_of_nonpos (sub_nonpos.mpr hxt), neg_sub]
    exact sub_le_self _ hx.le
  rw [← eq hx]
  calc
    ‖g x‖ ≤ ‖g t‖ + ‖g x - g t‖ := norm_le_insert' ..
    _ ≤ _ := by
      refine add_le_add (est hxt _) (le_trans ?_ (mul_le_mul_of_nonneg_left gap hB))
      exact (convex_Icc ..).norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun u hu => (hd _ hu).const_smul z)
        (fun u hu => (est hu.1 _).trans (hb u hu)) hr hl

private lemma small (hp : p ∈ d.Ω) (hc : ∀ j, 0 ≤ (c + (d.w p).eig j).re)
    (hx : 0 < x) (hxt : x ≤ t) (ht : t ≤ 1)
    (hm : ∀ u ∈ Icc x t, ‖power c u • s.Y p u‖ ≤ M)
    (hk : ∀ u ∈ J', ‖d.reg s.L (p, 1) u‖ ≤ K) :
    ‖power c x • s.Y p x‖ ≤
      (∑ j, ‖s.proj j‖) * (‖power c t • s.Y p t‖ + K * M * t) := by
  have sub : Icc x t ⊆ J' := fun _ hu => ⟨hx.trans_le hu.1, hu.2.trans ht⟩
  have hK := (norm_nonneg _).trans (hk _ oneJ')
  rw [← s.decomp (s.Y p x), Finset.smul_sum, Finset.sum_mul]
  refine (norm_sum_le ..).trans <| Finset.sum_le_sum (fun j _ => ?_)
  let T := s.proj j
  let f u := T ∘P d.reg s.L (p, 1) u ∘P s.Y p u
  have hb (u) (hu : u ∈ Icc x t) : ‖power c u • f u‖ ≤ ‖T‖ * (K * M) := by
    unfold f
    rw [← comp_smul, ← comp_smul]
    exact (opNorm_comp_le ..).trans <| mul_le_mul_of_nonneg_left
      ((opNorm_comp_le ..).trans (mul_le_mul (hk _ (sub hu)) (hm _ hu) (norm_nonneg _) hK))
      (norm_nonneg _)
  refine (propagate (y := fun u => T ∘P s.Y p u) hx hxt (hc j)
    (fun u hu => (s.modified hp (s.diagonal p hp j) (sub hu)).mono sub) hb).trans ?_
  rw [mul_add, mul_assoc ‖T‖, ← comp_smul]
  exact add_le_add (opNorm_comp_le ..) le_rfl

variable {k : Set Pair}

private lemma absorb {P : ℝ} (hm : 0 ≤ M) (hsm : P * K * t ≤ 1 / 2)
    (h : M ≤ P * (B + K * M * t)) : M ≤ 2 * (P * B) := by
  linarith only [h, mul_le_mul_of_nonneg_right hsm hm]

-- Close the preceding estimate by taking an interval max in it close enough to zero.

private lemma via_max (hk : IsCompact k) {P : ℝ} (hP : 0 ≤ P) (K : ℝ)
    (g : Pair → ℝ → ℝ) (nn : ∀ p x, 0 ≤ g p x) (cont : ContinuousOn (uncurry g) (k ×ˢ J'))
    (h : ∀ p ∈ k, ∀ ⦃x t M⦄, 0 < x → x ≤ t → t ≤ 1 → (∀ u ∈ Icc x t, g p u ≤ M) →
      g p x ≤ P * (g p t + K * M * t)) :
    ∃ M, ∀ p ∈ k, ∀ u ∈ J', g p u ≤ M := by
  obtain ⟨t, ht, hsm⟩ : ∃ t ∈ J', P * K * t ≤ 1 / 2 := by
    have h : Tendsto (fun t => P * K * t) (𝓝[>] 0) (𝓝 0) := by
      have i : Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0) := tendsto_id'.mpr nhdsWithin_le_nhds
      simpa only [id_eq, mul_zero] using i.const_mul (P * K)
    exact (eventually_mem_set.mpr (Ioc_mem_nhdsGT one_pos) |>.and
      (h.eventually (ge_mem_nhds (half_pos one_pos)))).exists
  obtain ⟨B, hB⟩ := (hk.prod isCompact_Icc).bddAbove_image
    (cont.mono (prod_mono .rfl (Icc_subset_Ioc_left ht.1)))
  have big (p) (hp : p ∈ k) (u) (hu : u ∈ Icc t 1) : g p u ≤ B := hB ⟨(p, u), ⟨hp, hu⟩, rfl⟩
  refine ⟨max B (2 * (P * B)), fun p hp u hu => ?_⟩
  rcases le_total t u with htu | hut
  · exact le_max_of_le_left (big p hp u ⟨htu, hu.2⟩)
  have cts : ContinuousOn (g p) (Icc u t) :=
    cont.comp (continuousOn_const.prodMk continuousOn_id)
      (fun _ h => ⟨hp, hu.1.trans_le h.1, h.2.trans ht.2⟩)
  obtain ⟨x, hx, mx⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hut) cts
  refine le_max_of_le_right ((mx (left_mem_Icc.mpr hut)).trans ?_)
  let M := g p x
  have hm : 0 ≤ M := nn ..
  change M ≤ 2 * (P * B)
  apply absorb hm hsm
  calc
    M ≤ P * (g p t + K * M * t) :=
      h p hp (hu.1.trans_le hx.1) hx.2 ht.2
        (fun y hy => mx ⟨hx.1.trans hy.1, hy.2⟩)
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (add_le_add (big p hp t (left_mem_Icc.mpr ht.2)) le_rfl) hP

variable [CompleteSpace E]

/-- Uniform growth estimate when we have control on negative indicial growth. -/
lemma bound (hk : IsCompact k) (hs : k ⊆ d.Ω)
    (hc : ∀ p ∈ k, ∀ j, 0 ≤ (c + (d.w p).eig j).re) :
    ∃ M, ∀ p ∈ k, ∀ u ∈ J', ‖power c u • s.Y p u‖ ≤ M := by
  obtain ⟨K, hK⟩ := (hk.prod isCompact_Icc).exists_bound_of_continuousOn
    ((d.cont_reg_unit s.diffL s.zeroL).mono (prod_mono hs .rfl))
  let P := ∑ j, ‖s.proj j‖
  have hP : 0 ≤ P := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  let g p u := ‖power c u • s.Y p u‖
  have cont : ContinuousOn (uncurry g) (d.Ω ×ˢ J') :=
    ((power_cont continuousOn_snd continuousOn_const
      (fun _ h => .inr h.2.1.ne')).smul s.contY).norm
  exact via_max hk hP K g (fun _ _ => norm_nonneg _) (cont.mono (prod_mono hs .rfl))
    fun p hp _ _ _ hx hxt ht hm => s.small (hs hp) (hc p hp) hx hxt ht hm
      (fun y hy => hK (p, y) ⟨hp, subJ hy⟩)

lemma bounded (hp : p ∈ d.Ω) (h : (d.w p).Good) :
    ∃ M, ∀ u ∈ J', ‖s.Y p u‖ ≤ M := by
  simpa only [mem_singleton_iff, forall_eq, zero_power, one_smul] using
    s.bound (c := 0) isCompact_singleton (singleton_subset_iff.mpr hp) (by
      simpa only [mem_singleton_iff, forall_eq, Weights.Good, zero_add] using h)

/-- Strong weights extend to zero, uniformly in parameters. -/
lemma heavy_cont (hk : IsCompact k) (hs : k ⊆ d.Ω) (hc0 : 0 ≤ c.re)
    (hc : ∀ p ∈ k, ∀ j, 0 ≤ (c + (d.w p).eig j).re)
    {b : Pair → ℂ} (hb : ContinuousOn b k) (h : ∀ p ∈ k, c.re < (b p).re) :
    ContinuousOn (fun z : Pair × ℝ => power (b z.1) z.2 • s.Y z.1 z.2) (k ×ˢ J) := by
  obtain ⟨M, hM⟩ := s.bound hk hs hc
  have pos (p) (hp : p ∈ k) := hc0.trans_lt (h p hp)
  have pos' (p) (hp : p ∈ k) : 0 < (b p - c).re := sub_pos.mpr (h p hp)
  rintro ⟨p, t⟩ ⟨hp, ht⟩
  dsimp only at hp ht
  rcases ht.1.eq_or_lt with rfl | ht'
  · let g (z : Pair × ℝ) := ‖power (b z.1 - c) z.2‖ * M
    have cg : ContinuousOn g (k ×ˢ J) :=
      (power_cont continuousOn_snd ((hb.comp continuousOn_fst
        (fun _ hz => hz.1)).sub continuousOn_const) (fun _ hz => .inl (pos' _ hz.1))).norm.mul
          continuousOn_const
    have l := cg (p, 0) ⟨hp, ht⟩
    rw [ContinuousWithinAt, show g (p, 0) = 0 by
      simp only [g, power_zero (pos' p hp), norm_zero, zero_mul]] at l
    simp only [ContinuousWithinAt, power_zero (pos p hp), zero_smul]
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (.of_forall (fun _ => norm_nonneg _)) ?_ l
    filter_upwards [self_mem_nhdsWithin] with z hz
    unfold g
    rcases hz.2.1.eq_or_lt with h | h
    · rw [← h, power_zero (pos _ hz.1), zero_smul, power_zero (pos' _ hz.1),
        norm_zero, norm_zero, zero_mul]
    · nth_rw 1 [← sub_add_cancel (b z.1) c]
      rw [power_add h, mul_smul, norm_smul]
      exact mul_le_mul_of_nonneg_left (hM _ hz.1 _ ⟨h, hz.2.2⟩) (norm_nonneg _)
  · apply ContinuousWithinAt.smul (f := fun z : Pair × ℝ => power (b z.1) z.2)
      (g := uncurry (s.Y))
    · exact power_cont continuousOn_snd (hb.comp continuousOn_fst
        (fun _ hz => hz.1)) (fun _ hz => .inl (pos _ hz.1)) _ ⟨hp, ht⟩
    refine (s.contY (p, t) ⟨hs hp, ht', ht.2⟩).mono_of_mem_nhdsWithin ?_
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (continuous_snd.continuousAt (x := (p, t)) (lt_mem_nhds ht'))] with z hz ht
    exact ⟨hs hz.1, ht, hz.2.2⟩

end Drift

/-! ## Resonance and depth -/

abbrev Index := ℕ × ℕ
def Index.size (n : Index) := n.1 + n.2
def Index.up (n : Index) : Index := (n.1 + 1, n.2)
def Index.next (n : Index) : Index := (n.1, n.2 + 1)

variable {n : Index}

lemma Index.size_up (n : Index) : n.up.size = n.size + 1 := add_right_comm ..
lemma Index.size_next (n : Index) : n.next.size = n.size + 1 := (add_assoc ..).symm
lemma Index.up_pos (n : Index) : 0 < n.up.size := by rw [size_up]; exact Nat.zero_lt_succ _
lemma Index.next_pos (n : Index) : 0 < n.next.size := by rw [size_next]; exact Nat.zero_lt_succ _

namespace Weights
variable (w : Weights)
def σ (n : Index) : ℂ := n.1 * 4 + n.2 * w.β
lemma σ_zero : w.σ 0 = 0 := by simp [σ]
lemma σ_up : w.σ n.up = w.σ n + 4 := by
  simp only [σ, Index.up, Nat.cast_add, Nat.cast_one]; ring
lemma σ_next : w.σ n.next = w.σ n + w.β := by
  simp only [σ, Index.next, Nat.cast_add, Nat.cast_one]; ring

/-- No resonance between negative indicial roots and the strictly positive
power lattice. (That is, no *negatives of* indicial roots on that lattice.) -/
def Clear := ∀ n : Index, 0 < n.size → ∀ j, w.σ n + w.eig j ≠ 0
end Weights

namespace Base
variable (d : Base)
lemma diffσ (n : Index) : DifferentiableOn ℂ (fun p => (d.w p).σ n) d.Ω :=
  (d.diffβ.const_mul _).const_add _

lemma σ_large {N : ℕ} (hp : p ∈ d.Ω) (hn : N < n.size) :
    (N : ℝ) + 2 ≤ ((d.w p).σ n).re := calc
  _ ≤ 2 * (N + 1 : ℝ) := by linarith only [Nat.cast_nonneg (α := ℝ) N]
  _ ≤ 2 * n.size := mul_le_mul_of_nonneg_left (by exact_mod_cast hn) zero_le_two
  _ ≤ _ := by
    simp [Weights.σ, Index.size]
    linarith only [Nat.cast_nonneg (α := ℝ) n.1,
      mul_le_mul_of_nonneg_left (d.re p hp) (Nat.cast_nonneg (α := ℝ) n.2)]

lemma clear (hp : p ∈ d.Ω) (h : (d.w p).Good) : (d.w p).Clear := by
  intro n hn j
  apply Complex.ne_zero_of_re_pos
  rw [Complex.add_re]
  have b := d.σ_large hp hn
  norm_num at b
  exact add_pos_of_pos_of_nonneg (zero_lt_two.trans_le b) (h j)
end Base

/-- Relatively compact open parameter patch for continuation; later a product of disks. -/
structure Window (d : Base) where
  O : Set Pair
  K : Set Pair
  hop : IsOpen O
  compact : IsCompact K
  inside : O ⊆ K
  buffer : K ⊆ d.Ω

namespace Window

variable (v : Window d)
lemma sub : v.O ⊆ d.Ω := v.inside.trans v.buffer

lemma bounded : ∃ N : ℕ, ∀ p ∈ v.K, ∀ j, 0 ≤ ((N : ℂ) + (d.w p).eig j).re := by
  choose M hM using fun j => v.compact.exists_bound_of_continuousOn
    ((d.diffEig j).continuousOn.mono v.buffer)
  obtain ⟨C, hC⟩ := Finite.exists_le M
  obtain ⟨N, hN⟩ := exists_nat_gt C
  refine ⟨N, fun p hp j => ?_⟩
  rw [Complex.add_re, Complex.natCast_re, ← neg_le_iff_add_nonneg]
  exact (neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans
    ((hM j p hp).trans ((hC j).trans hN.le)))

def level := v.bounded.choose

lemma eig_bound : ∀ p ∈ v.K, ∀ j, 0 ≤ ((v.level : ℂ) + (d.w p).eig j).re :=
  v.bounded.choose_spec

end Window

lemma prod_diff {ι : Type} {f : ι → E → ℂ} {s : Set E} (t : Finset ι)
    (hf : ∀ i, DifferentiableOn ℂ (f i) s) : DifferentiableOn ℂ (fun x => ∏ i ∈ t, f i x) s := by
  classical
  induction t using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact differentiableOn_const _
  | insert i t hi ih => simp only [Finset.prod_insert hi]; exact (hf i).mul ih

/-- Resonance is a finite analytic test on each window. -/
lemma Window.resonance (v : Window d) : ∃ F, DifferentiableOn ℂ F v.O ∧
    ∀ p ∈ v.O, F p ≠ (0 : ℂ) ↔ (d.w p).Clear := by
  let t := Finset.range (v.level + 1)
  let u : Finset Index := (t ×ˢ t).filter fun n : Index => 0 < n.size
  refine ⟨fun p => ∏ n ∈ u, ∏ j, ((d.w p).σ n + (d.w p).eig j), ?_, fun p hp => ?_⟩
  · exact prod_diff _ (fun n => prod_diff _ (fun j =>
      ((d.diffσ n).add (d.diffEig j)).mono v.sub))
  simp only [Finset.prod_ne_zero_iff, Finset.mem_univ, forall_true_left, u, t, Finset.mem_filter,
    Finset.mem_product, Finset.mem_range]
  refine ⟨fun h n hn j => ?_, fun h n hm => h n hm.2⟩
  by_cases hl : v.level < n.size
  · have a := d.σ_large (v.sub hp) hl
    have b := v.eig_bound p (v.inside hp) j
    rw [Complex.add_re, Complex.natCast_re] at b
    apply Complex.ne_zero_of_re_pos
    rw [Complex.add_re]
    linarith only [a, b]
  · unfold Index.size at hl
    exact h n ⟨by omega, hn⟩ j

/-! ## Integration helpers -/

structure Accum (f : ℝ → E) (v : E) : Prop where
  int : IntervalIntegrable f volume 0 1
  eq : ∫ t in (0 : ℝ)..1, f t = v

omit [NormedSpace ℂ E] in
lemma tends_zero {f : ℝ → E} (c : ContinuousOn f J) :
    Tendsto f (𝓝[>] 0) (𝓝 (f 0)) :=
  (c _ zeroJ).mono_of_mem_nhdsWithin (Icc_mem_nhdsGT one_pos)

namespace Accum

variable {f g : ℝ → E} {v w : E}

lemma of_cont (c : ContinuousOn f J) : Accum f (∫ t in (0 : ℝ)..1, f t) :=
  ⟨(show ContinuousOn f (uIcc 0 1) from uJ.symm ▸ c).intervalIntegrable, rfl⟩

lemma congr (h : Accum f v) (e : ∀ t ∈ J', g t = f t) : Accum g v := by
  have eq : EqOn g f J' := fun _ => e _
  refine ⟨h.int.congr (by rw [uIoc_of_le zero_le_one]; exact eq.symm), ?_⟩
  simp only [← h.eq, intervalIntegral.integral_of_le zero_le_one]
  exact setIntegral_congr_fun measurableSet_Ioc eq

lemma add (h : Accum f v) (k : Accum g w) : Accum (fun t => f t + g t) (v + w) :=
  ⟨h.int.add k.int, by rw [intervalIntegral.integral_add h.int k.int, h.eq, k.eq]⟩

lemma smul (h : Accum f v) (a : ℂ) : Accum (fun t => a • f t) (a • v) :=
  ⟨h.int.smul a, by rw [intervalIntegral.integral_smul, h.eq]⟩

variable [CompleteSpace E] [CompleteSpace G]

lemma map (h : Accum f v) (T : E →L[ℂ] G) : Accum (fun t => T (f t)) (T v) :=
  ⟨⟨T.integrableOn_comp h.int.1, T.integrableOn_comp h.int.2⟩,
    by rw [T.intervalIntegral_comp_comm h.int, h.eq]⟩

lemma left {F : ℝ → I →L[ℂ] E} {x} (h : Accum F x) (T : E →L[ℂ] G) :
    Accum (fun t => T ∘P F t) (T ∘P x) :=
  h.map (post I T)

lemma limit (h : Accum g v) (hd : ∀ t ∈ J', HasDerivWithinAt f (g t) J' t) :
    Tendsto f (𝓝[>] 0) (𝓝 (f 1 - v)) := by
  let G (t : ℝ) := ∫ x in (1 : ℝ)..t, g x
  have c : ContinuousOn G J := uJ ▸
    intervalIntegral.continuousOn_primitive_interval' h.int right_mem_uIcc
  rw [sub_eq_add_neg, ← h.eq, ← intervalIntegral.integral_symm]
  refine ((tends_zero c).const_add (f 1)).congr' ?_
  filter_upwards [Ioc_mem_nhdsGT one_pos] with t ht
  suffices ∫ x in t..1, g x = f 1 - f t by
    unfold G
    rw [intervalIntegral.integral_symm, this, ← sub_eq_add_neg, sub_sub_cancel]
  have sub : Icc t 1 ⊆ J' := Icc_subset_Ioc_left ht.1
  refine intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht.2
    (fun _ hx => (hd _ (sub hx)).continuousWithinAt.mono sub) ?_ (h.int.mono_set ?_)
  · intro x hx
    exact ((hd x (sub ⟨hx.1.le, hx.2.le⟩)).hasDerivAt
      (Ioc_mem_nhds (ht.1.trans hx.1) hx.2)).hasDerivWithinAt
  · rw [uJ, uIcc_of_le ht.2]
    exact sub.trans subJ

end Accum

/-! ## Moments -/

lemma Base.gap (d : Base) {N : ℕ} (hp : p ∈ d.Ω) (hn : N < n.size) :
    (N : ℂ).re < ((d.w p).σ n - 1).re := by
  rw [Complex.natCast_re, Complex.sub_re, Complex.one_re]
  linarith only [d.σ_large hp hn]

lemma Base.positive (d : Base) (hp : p ∈ d.Ω) (hn : 0 < n.size) :
    0 < ((d.w p).σ n - 1).re := by simpa using d.gap hp hn

namespace Drift

variable (s : Drift d I E)

/-- Integrand of the basic moment. -/
def term (n : Index) (p : Pair) (t : ℝ) :=
  power ((d.w p).σ n - 1) t • s.Y p t

def basic (n : Index) (p : Pair) :=
  ∫ t in (0 : ℝ)..1, s.term n p t

def integrand (n : Index) (F : Pair × Pair → E →L[ℂ] G) (p : Pair) (t : ℝ) :=
  F (p, (d.w p).P t) ∘P s.term n p t

/-- Moment against an analytic symbol. -/
def moment (n : Index) (F : Pair × Pair → E →L[ℂ] G) (p : Pair) :=
  ∫ t in (0 : ℝ)..1, s.integrand n F p t

lemma term_zero (hp : p ∈ d.Ω) (hn : 0 < n.size) : s.term n p 0 = 0 := by
  rw [term, power_zero (d.positive hp hn), zero_smul]

lemma term_diff (hn : 0 < n.size) (ht : t ∈ J) :
    DifferentiableOn ℂ (fun p => s.term n p t) d.Ω := by
  rcases ht.1.eq_or_lt with rfl | h
  · exact (differentiableOn_const _).congr (fun _ hp => s.term_zero hp hn)
  exact (power_diff ((d.diffσ n).sub_const 1) (fun _ hp => d.positive hp hn) t).smul
    (s.diffY _ ⟨h, ht.2⟩)

lemma term_up (ht : 0 < t) :
    s.term n.up p t = ((d.w p).P t).1 • s.term n p t := by
  unfold term
  rw [Weights.σ_up, add_comm _ 4, add_sub_assoc, power_add ht, mul_smul]
  rfl

lemma term_next (ht : 0 < t) :
    s.term n.next p t = ((d.w p).P t).2 • s.term n p t := by
  unfold term
  rw [Weights.σ_next, add_comm _ (d.w p).β, add_sub_assoc, power_add ht, mul_smul]
  rfl

variable [CompleteSpace E] {F : Pair × Pair → E →L[ℂ] G}

lemma integrand_deep (v : Window d) (hn : v.level < n.size)
    (hF : DifferentiableOn ℂ F d.domain) :
    ContinuousOn (uncurry (s.integrand n F)) (v.O ×ˢ J) := by
  have t : ContinuousOn (uncurry (s.term n)) (v.K ×ˢ J) :=
    s.heavy_cont (b := fun p => (d.w p).σ n - 1) v.compact v.buffer (by simp) v.eig_bound
      (((d.diffσ n).sub_const 1).continuousOn.mono v.buffer)
      (fun _ hp => d.gap (v.buffer hp) hn)
  exact ((d.curve_cont hF).mono (prod_mono v.sub .rfl)).clm_comp (t.mono (prod_mono v.inside .rfl))

/-- Deep moments converge and are holomorphic on the whole window. -/
lemma moment_deep [CompleteSpace G] (v : Window d) (hn : v.level < n.size)
    (hF : DifferentiableOn ℂ F d.domain) :
    DifferentiableOn ℂ (s.moment n F) v.O := by
  refine Holo.interval v.hop ?_ ?_
  · rw [uJ]; exact s.integrand_deep v hn hF
  · rw [uJ]
    exact fun _ ht => (diff_chain (d.curve_diff hF ht)
      (s.term_diff (Nat.zero_le _ |>.trans_lt hn) ht)).mono v.sub

section
omit [NormedSpace ℂ G] in
lemma freeze {Z : Type} [TopologicalSpace Z] {m : Set Z} {g : Z → ℝ → G}
    (c : ContinuousOn (uncurry g) (m ×ˢ J)) {z} (hz : z ∈ m) :
    ContinuousOn (g z) J :=
  c.comp (continuousOn_const.prodMk continuousOn_id) (fun _ ht => ⟨hz, ht⟩)

variable (hp : p ∈ d.Ω) (h : (d.w p).Good)
include hp h

lemma term_cont (hn : 0 < n.size) : ContinuousOn (s.term n p) J := by
  have c : ContinuousOn (uncurry (s.term n)) ({p} ×ˢ J) :=
    s.heavy_cont (b := fun p => (d.w p).σ n - 1) isCompact_singleton (singleton_subset_iff.mpr hp)
      (c := 0) le_rfl
      (by simpa only [mem_singleton_iff, forall_eq, zero_add, Weights.Good] using h)
      (continuousOn_singleton (fun p => (d.w p).σ n - 1) _) (by simpa using d.positive hp hn)
  exact freeze c rfl

lemma basic_accum (hn : 0 < n.size) : Accum (s.term n p) (s.basic n p) :=
  .of_cont (s.term_cont hp h hn)

lemma moment_accum (hn : 0 < n.size) (hF : DifferentiableOn ℂ F d.domain) :
    Accum (s.integrand n F p) (s.moment n F p) :=
  .of_cont (((d.curve_cont hF).comp (continuousOn_const.prodMk continuousOn_id)
    (fun _ ht => ⟨hp, ht⟩)).clm_comp (s.term_cont hp h hn))

variable [CompleteSpace G]
variable {F₁ F₂ : Pair × Pair → E →L[ℂ] G}
  (h₁ : DifferentiableOn ℂ F₁ d.domain) (h₂ : DifferentiableOn ℂ F₂ d.domain)
  (eqn : ∀ q ∈ d.disk, F (p, q) = F (p, 0) + (q.1 • F₁ (p, q) + q.2 • F₂ (p, q)))
include h₁ h₂ eqn

lemma split_accum (hn : 0 < n.size ∨ F (p, 0) = 0) :
    Accum (s.integrand n F p)
      (F (p, 0) ∘P s.basic n p + (s.moment n.up F₁ p + s.moment n.next F₂ p)) := by
  have c : Accum (fun t => F (p, 0) ∘P s.term n p t) (F (p, 0) ∘P s.basic n p) := by
    rcases hn with hn | hz
    · exact (s.basic_accum hp h hn).left _
    · simp only [hz, zero_comp]
      exact ⟨intervalIntegrable_const, intervalIntegral.integral_zero⟩
  refine (c.add ((s.moment_accum hp h n.up_pos h₁).add
    (s.moment_accum hp h n.next_pos h₂))).congr ?_
  intro t ht
  unfold integrand
  rw [eqn _ (d.P_disk hp (subJ ht)), add_comp, add_comp, s.term_up ht.1, s.term_next ht.1,
    smul_comp, smul_comp, comp_smul, comp_smul]

/-- Symbol splitting raises moment depth except for a multiple of the basic moment.
At depth zero we require zero constant term. -/
lemma moment_split (hn : 0 < n.size ∨ F (p, 0) = 0) :
    s.moment n F p =
      F (p, 0) ∘P s.basic n p + (s.moment n.up F₁ p + s.moment n.next F₂ p) :=
  (s.split_accum hp h h₁ h₂ eqn hn).eq

end

section
variable (hp : p ∈ d.Ω) (h : (d.w p).Good)
include hp h

lemma singular_accum [CompleteSpace G] (hF : DifferentiableOn ℂ F d.domain) (hz : F (p, 0) = 0) :
    Accum (s.integrand 0 F p) (s.moment 0 F p) := by
  obtain ⟨_, _, h₁, h₂, e⟩ := d.split hF
  rw [s.moment_split hp h h₁ h₂ (e p hp) (.inr hz)]
  exact s.split_accum hp h h₁ h₂ (e p hp) (.inr hz)

/-- Integration by parts. -/
lemma identity (hn : 0 < n.size) (j : Slot) :
    ((d.w p).σ n + (d.w p).eig j) • (s.proj j ∘P s.basic n p) =
      s.proj j ∘P (s.Y p 1 - s.moment n s.L p) := by
  let T := s.proj j
  let b := (d.w p).σ n
  let f t := power b t • (T ∘P s.Y p t)
  have c : ContinuousOn (fun t : ℝ => (t : ℂ) • (T ∘P s.term n p t)) J :=
    Complex.continuous_ofReal.continuousOn.smul
      (continuousOn_const.clm_comp (s.term_cont hp h hn))
  have l : Tendsto f (𝓝[>] 0) (𝓝 0) := by
    have l := tends_zero c
    simp only [Complex.ofReal_zero, zero_smul] at l
    refine l.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [term, comp_smul, smul_smul, ← one_power t, ← power_add ht, add_sub_cancel]
  rw [comp_sub, eq_sub_iff_add_eq]
  apply Eq.symm
  rw [← sub_eq_zero, ← show f 1 = T ∘P s.Y p 1 by simp only [f, power_one, one_smul]]
  refine tendsto_nhds_unique (((((s.basic_accum hp h hn).left T).smul _).add
    ((s.moment_accum hp h hn s.diffL).left T)).limit (f := f) ?_) l
  intro t ht
  simp only [integrand, term, comp_smul]
  exact s.slot hp (s.diagonal p hp j) ht b

lemma trace [CompleteSpace G] {T : E →L[ℂ] G} (hz : T ∘P s.A p = 0) :
    Tendsto (fun t => T ∘P s.Y p t) (𝓝[>] 0)
      (𝓝 (T ∘P (s.Y p 1 - s.moment 0 s.L p))) := by
  rw [comp_sub]
  refine ((s.singular_accum hp h s.diffL (s.zeroL p hp)).left T).limit ?_
  intro t ht
  refine (left_deriv T (s.euler p hp t ht)).congr_deriv ?_
  rw [comp_smul, add_comp, comp_add, ← comp_assoc T (s.A p), hz,
    zero_comp, zero_add, integrand, term, Weights.σ_zero,
    power_shift ht.1, zero_power, one_mul, comp_smul, comp_smul]

end

end Drift

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]

/-! ## Compact-operator helpers -/

/-- Typed compactness, for working directly at CLM level. -/
def KOp (T : I →L[ℂ] E) : Prop := IsCompactOperator T

namespace KOp

variable {f g : I →L[ℂ] E}

lemma zero : KOp (0 : I →L[ℂ] E) := isCompactOperator_zero
lemma add (hf : KOp f) (hg : KOp g) : KOp (f + g) := IsCompactOperator.add hf hg
lemma sub (hf : KOp f) (hg : KOp g) : KOp (f - g) := IsCompactOperator.sub hf hg
lemma smul (hf : KOp f) (a : ℂ) : KOp (a • f) := IsCompactOperator.smul hf a
lemma left (hf : KOp f) (T : E →L[ℂ] G) : KOp (T ∘P f) := IsCompactOperator.clm_comp hf T
lemma right (hf : KOp f) (T : G →L[ℂ] I) : KOp (f ∘P T) := IsCompactOperator.comp_clm hf T

lemma of_target [FiniteDimensional ℂ E] (f : I →L[ℂ] E) : KOp f :=
  letI := FiniteDimensional.proper ℂ E
  isCompactOperator_of_locallyCompactSpace_dom f

lemma integral [CompleteSpace E] {f : ℝ → I →L[ℂ] E}
    (c : ContinuousOn f J) (h : ∀ t, KOp (f t)) :
    KOp (∫ t in (0 : ℝ)..1, f t) := by
  have convex : Convex ℝ {x : I →L[ℂ] E | KOp x} :=
    fun _ hx _ hy a b _ _ _ => add (smul hx a) (smul hy b)
  have : IsProbabilityMeasure (volume.restrict (Ioc (0 : ℝ) 1)) :=
    ⟨by rw [Measure.restrict_apply_univ]; simp⟩
  rw [intervalIntegral.integral_of_le zero_le_one]
  exact convex.integral_mem isClosed_setOfPred_isCompactOperator (.of_forall h)
    (Accum.of_cont c).int.1

end KOp

/-! ## Two continuation classes -/

variable {v : Window d}

namespace Window

/-- Meromorphic continuation off resonance, with all identities from the
initial region required only on `Good` points. -/
def Mero (v : Window d) (f : Pair → E) : Prop :=
  ∃ (δ : Pair → ℂ) (a : Pair → E),
    DifferentiableOn ℂ δ v.O ∧ DifferentiableOn ℂ a v.O ∧
    (∀ p ∈ v.O, (d.w p).Clear → δ p ≠ 0) ∧
    ∀ p ∈ v.O, (d.w p).Good → δ p • f p = a p

namespace Mero

variable {f g : Pair → E}

lemma of_diff (hf : DifferentiableOn ℂ f v.O) : v.Mero f :=
  ⟨_, _, differentiableOn_const 1, hf, fun _ _ _ => one_ne_zero, fun _ _ _ => one_smul _ _⟩

lemma congr (hf : v.Mero f) (h : ∀ p ∈ v.O, (d.w p).Good → g p = f p) : v.Mero g :=
  let ⟨_, _, dd, da, nz, eqn⟩ := hf
  ⟨_, _, dd, da, nz, fun p hp hg => by rw [h p hp hg, eqn p hp hg]⟩

lemma div (hf : v.Mero f) {z : Pair → ℂ} (hz : DifferentiableOn ℂ z v.O)
    (hne : ∀ p ∈ v.O, (d.w p).Clear → z p ≠ 0)
    (h : ∀ p ∈ v.O, (d.w p).Good → z p • g p = f p) :
    v.Mero g := by
  obtain ⟨_, _, dd, da, nz, eqn⟩ := hf
  refine ⟨_, _, dd.fun_mul hz, da,
    fun p hp hp' => mul_ne_zero (nz p hp hp') (hne p hp hp'), fun p hp hg => ?_⟩
  rw [mul_smul, h p hp hg, eqn p hp hg]

lemma add (hf : v.Mero f) (hg : v.Mero g) : v.Mero (fun p => f p + g p) := by
  obtain ⟨δ, a, dδ, da, nz, ea⟩ := hf
  obtain ⟨ε, b, dε, db, nz', eb⟩ := hg
  refine ⟨_, _, dδ.fun_mul dε, (dε.fun_smul da).fun_add (dδ.fun_smul db),
    fun p hp hp' => mul_ne_zero (nz p hp hp') (nz' p hp hp'), fun p hp h => ?_⟩
  rw [mul_smul, smul_add, smul_add, smul_comm, ea p hp h, eb p hp h]

lemma sub (hf : v.Mero f) (hg : v.Mero g) : v.Mero (fun p => f p - g p) := by
  simp only [sub_eq_add_neg]
  apply hf.add
  obtain ⟨_, _, dd, da, nz, eqn⟩ := hg
  exact ⟨_, _, dd, da.fun_neg, nz, fun p hp h => by rw [smul_neg, eqn p hp h]⟩

lemma sum {ι : Type} (s : Finset ι) {f : ι → Pair → E} (hf : ∀ i, v.Mero (f i)) :
    v.Mero (fun p => ∑ i ∈ s, f i p) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact of_diff (differentiableOn_const _)
  | insert i _ h ih => simp only [Finset.sum_insert h]; exact (hf i).add ih

lemma left {f : Pair → I →L[ℂ] E} (hf : v.Mero f)
    {T : Pair → E →L[ℂ] G} (hT : DifferentiableOn ℂ T v.O) :
    v.Mero (fun p => T p ∘P f p) :=
  let ⟨_, _, dd, da, nz, eqn⟩ := hf
  ⟨_, _, dd, diff_chain hT da, nz, fun p hp h => by rw [← comp_smul, eqn p hp h]⟩

lemma map {f : Pair → I →L[ℂ] E} (hf : v.Mero f) (T : E →L[ℂ] G) :
    v.Mero (fun p => T ∘P f p) :=
  hf.left (differentiableOn_const _)

end Mero

/-- Holomorphic compact family plus meromorphic finite-factor corrections. -/
def Principal (v : Window d) (f : Pair → I →L[ℂ] E) : Prop :=
  ∃ (a : Pair → I →L[ℂ] E), DifferentiableOn ℂ a v.O ∧ (∀ p ∈ v.O, KOp (a p)) ∧
  ∃ (S : Space) (_ : FiniteDimensional ℂ S) (u : Pair → S →L[ℂ] E) (b : Pair → I →L[ℂ] S),
    DifferentiableOn ℂ u v.O ∧ v.Mero b ∧
    ∀ p ∈ v.O, (d.w p).Good → f p = a p + u p ∘P b p

namespace Principal

variable {f g : Pair → I →L[ℂ] E}

lemma of_diff (hf : DifferentiableOn ℂ f v.O) (hk : ∀ p ∈ v.O, KOp (f p)) :
    v.Principal f := by
  refine ⟨f, hf, hk, Space.of ℂ, inferInstanceAs (FiniteDimensional ℂ ℂ),
    _, _, differentiableOn_const 0, .of_diff (differentiableOn_const 0), fun p hp h => ?_⟩
  rw [zero_comp, add_zero]

lemma zero : v.Principal (fun _ => (0 : I →L[ℂ] E)) :=
  of_diff (differentiableOn_const _) (fun _ _ => .zero)

lemma of_finite [CompleteSpace E] [FiniteDimensional ℂ E] (hf : v.Mero f) : v.Principal f :=
  ⟨_, differentiableOn_const 0, fun _ _ => .zero, Space.of E,
    inferInstanceAs (FiniteDimensional ℂ E), _, f, differentiableOn_const (.id ..), hf,
    fun _ _ _ => by rw [zero_add, id_comp]⟩

lemma congr (hf : v.Principal f) (h : ∀ p ∈ v.O, (d.w p).Good → g p = f p) :
    v.Principal g :=
  let ⟨_, da, hk, S, s, _, _, du, mb, eqn⟩ := hf
  ⟨_, da, hk, S, s, _, _, du, mb, fun p hp hg => (h p hp hg).trans (eqn p hp hg)⟩

lemma left (hf : v.Principal f) {T : Pair → E →L[ℂ] G}
    (hT : DifferentiableOn ℂ T v.O) : v.Principal (fun p => T p ∘P f p) :=
  let ⟨_, da, hk, S, s, _, _, du, mb, eqn⟩ := hf
  ⟨_, diff_chain hT da, fun p hp => (hk p hp).left _, S, s, _, _, diff_chain hT du, mb,
    fun p hp h => by simp only [eqn p hp h, comp_add, comp_assoc]⟩

open ContinuousLinearMap (fst snd inl inr)

private lemma join (u : G →L[ℂ] E) (w : X →L[ℂ] E)
    (a : I →L[ℂ] G) (b : I →L[ℂ] X) :
    (u ∘P fst ℂ G X + w ∘P snd ..) ∘P (inl .. ∘P a + inr .. ∘P b) =
      u ∘P a + w ∘P b := by
  ext i
  change u (a i + 0) + w (0 + b i) = u (a i) + w (b i)
  rw [add_zero, zero_add]

lemma add (hf : v.Principal f) (hg : v.Principal g) :
    v.Principal (fun p => f p + g p) := by
  obtain ⟨_, da, hk, S, s, u, b, du, mb, e⟩ := hf
  obtain ⟨_, da', hk', S', s', u', b', du', mb', e'⟩ := hg
  have h := (diff_chain du (differentiableOn_const (fst ℂ S S'))).fun_add
    (diff_chain du' (differentiableOn_const (snd ℂ S S')))
  have m := (mb.map (inl ℂ S S')).add (mb'.map (inr ℂ S S'))
  refine ⟨_, da.fun_add da', fun p hp => (hk p hp).add (hk' p hp),
    Space.of (S × S'), inferInstanceAs (FiniteDimensional ℂ (S × S')), _, _, h, m, ?_⟩
  intro p hp hg
  beta_reduce
  rw [e p hp hg, e' p hp hg, join, add_add_add_comm]

lemma map (hf : v.Principal f) (T : E →L[ℂ] G) : v.Principal (fun p => T ∘P f p) :=
  hf.left (differentiableOn_const _)

end Principal
end Window

/-! ## Continuing moments -/

private lemma deeper {P : Index → Prop} (N : ℕ) (far : ∀ n : Index, N < n.size → P n)
    (step : ∀ n : Index, P n.up → P n.next → P n) : ∀ n, P n := by
  have go (k : ℕ) (n : Index) (h : N < n.size + k) : P n := by
    induction k generalizing n with
    | zero => exact far n h
    | succ k ih =>
      exact step n (ih _ (by rw [Index.size_up]; omega)) (ih _ (by rw [Index.size_next]; omega))
  exact fun n => go (N + 1) n (by omega)

namespace Drift

variable (s : Drift d I E) [CompleteSpace E]
open Window

omit [CompleteSpace E] in
lemma mero_start (v : Window d) : v.Mero (fun p => s.Y p 1) :=
  .of_diff ((s.diffY 1 oneJ').mono v.sub)

-- Integration by parts gives the basic moment from the moment against L.

private lemma via_identity (hn : 0 < n.size) (h : v.Mero (s.moment n s.L)) :
    v.Mero (s.basic n) := by
  have part (j) : v.Mero (fun p => s.proj j ∘P s.basic n p) :=
    (((s.mero_start v).sub h).map (s.proj j)).div
      (((d.diffσ n).fun_add (d.diffEig j)).mono v.sub) (fun _ _ hp => hp n hn j)
      (fun _ hp hg => s.identity (v.sub hp) hg hn j)
  exact (Mero.sum Finset.univ part).congr (fun _ _ _ => (s.decomp _).symm)

lemma mero_moment (v : Window d) :
    ∀ (n : Index) (F : Pair × Pair → E →L[ℂ] E), DifferentiableOn ℂ F d.domain →
      (0 < n.size ∨ ∀ p ∈ d.Ω, F (p, 0) = 0) → v.Mero (s.moment n F) := by
  refine deeper v.level (fun n hn _ hF _ => Mero.of_diff (s.moment_deep v hn hF)) ?_
  intro n e₁ e₂
  -- Split any symbol vanishing at zero.
  have van (F) (hF : DifferentiableOn ℂ F d.domain) (hz : ∀ p ∈ d.Ω, F (p, 0) = 0) :
      v.Mero (s.moment n (G := E) F) := by
    obtain ⟨_, _, h₁, h₂, e⟩ := d.split hF
    refine ((e₁ _ h₁ (.inl n.up_pos)).add (e₂ _ h₂ (.inl n.next_pos))).congr ?_
    intro p hp hg
    have h := v.sub hp
    rw [s.moment_split h hg h₁ h₂ (e p h) (.inr (hz p h)), hz p h,
      zero_comp, zero_add]
  intro F hF hn
  rcases hn with hn | hz
  · -- This applies to L. So we also have the basic moment and can split any symbol.
    have b := s.via_identity hn (van _ s.diffL s.zeroL)
    obtain ⟨_, _, h₁, h₂, e⟩ := d.split hF
    refine ((b.left ((d.slice hF d.disk_zero).mono v.sub)).add
      ((e₁ _ h₁ (.inl n.up_pos)).add (e₂ _ h₂ (.inl n.next_pos)))).congr ?_
    exact fun p hp hg => s.moment_split (v.sub hp) hg h₁ h₂ (e p (v.sub hp)) (.inl hn)
  · exact van F hF hz

lemma mero_basic (v : Window d) (hn : 0 < n.size) : v.Mero (s.basic n) :=
  s.via_identity hn (s.mero_moment v _ _ s.diffL (.inl hn))

variable [FiniteDimensional ℂ X] [CompleteSpace X] [CompleteSpace G]

/-- Moments against symbols factoring through a fixed finite-dimensional
projection. -/
lemma factored (v : Window d) (P : E →L[ℂ] X) :
    ∀ (n : Index) (F : Pair × Pair → X →L[ℂ] G), DifferentiableOn ℂ F d.domain →
      (0 < n.size ∨ ∀ p ∈ d.Ω, F (p, 0) = 0) →
      v.Principal (s.moment n (fun z => F z ∘P P)) := by
  refine deeper v.level ?_ ?_
  · -- The convergent integral is of compact operators.
    intro n hn F hF _
    have df := diff_chain hF (differentiableOn_const P)
    refine Principal.of_diff (s.moment_deep v hn df) (fun p hp => KOp.integral
      (freeze (s.integrand_deep v hn df) hp) ?_)
    exact fun _ => ((KOp.of_target P).left _).right _
  intro n e₁ e₂ F hF hn
  obtain ⟨F₁, F₂, h₁, h₂, e⟩ := d.split hF
  have base : v.Principal (fun p => (F (p, 0) ∘P P) ∘P s.basic n p) := by
    rcases hn with h | h
    · -- Through X by construction; ordinary meromorphic continuation suffices.
      simp only [comp_assoc]
      exact (Principal.of_finite ((s.mero_basic v h).map P)).left
        ((d.slice hF d.disk_zero).mono v.sub)
    · refine Principal.zero.congr (fun p hp _ => ?_)
      simp only [h p (v.sub hp), zero_comp]
  refine (base.add ((e₁ _ h₁ (.inl n.up_pos)).add (e₂ _ h₂ (.inl n.next_pos)))).congr ?_
  intro p hp hg
  refine s.moment_split (v.sub hp) hg (diff_chain h₁ (differentiableOn_const P))
    (diff_chain h₂ (differentiableOn_const P)) ?_ (hn.imp_right ?_)
  · intro q hq
    rw [e p (v.sub hp) q hq, add_comp, add_comp, smul_comp, smul_comp]
  · intro h
    simp only [h p (v.sub hp), zero_comp]

end Drift

/-! ## Regular IVPs along scaling rays -/

private def Solution (A : ℝ → E →L[ℂ] E) (f : ℝ → E) : Prop :=
  ∀ t ∈ J, HasDerivWithinAt f (A t (f t)) J t

section IVP

open Volterra

variable [CompleteSpace E]

private def solve (ht : t ∈ J) (a : E) (A : ℝ → E →L[ℂ] E) :=
  atTime (ivp ht (ContinuousMap.mkD (J.domRestrict A) 0) a 0)

private lemma solve_spec (ht : t ∈ J) (a : E) {A : ℝ → E →L[ℂ] E} (c : ContinuousOn A J) :
    solve ht a A t = a ∧ Solution A (solve ht a A) := by
  obtain ⟨e, h⟩ := ivp_spec ht (ContinuousMap.mkD (J.domRestrict A) 0) a 0
  refine ⟨e, fun u hu => (h u hu).congr_deriv ?_⟩
  rw [atTime_mem _ hu, ContinuousMap.mkD_apply_of_continuous c.domRestrict,
    atTime_mem 0 hu, ContinuousMap.zero_apply, add_zero]
  rfl

private lemma solve_diff {s : Set X} {A : X → ℝ → E →L[ℂ] E} (hs : IsOpen s)
    (c : ContinuousOn (uncurry A) (s ×ˢ J))
    (h : ∀ u ∈ J, DifferentiableOn ℂ (fun z => A z u) s)
    (ht : t ∈ J) (a : E) : DifferentiableOn ℂ (fun z => solve ht a (A z) 1) s := by
  let B (z : X) := ContinuousMap.mkD (J.domRestrict (A z)) 0
  have b : DifferentiableOn ℂ B s :=
    Holo.mkD hs (c.comp (continuousOn_fst.prodMk
      (continuous_subtype_val.comp_continuousOn continuousOn_snd))
      (fun z hz => ⟨hz.1, z.2.property⟩)) (fun u => h _ u.property)
  have y : DifferentiableOn ℂ (fun z => ivp ht (B z) a 0) s :=
    (differentiable_ivp ht).comp_differentiableOn (b.prodMk (differentiableOn_const (a, 0)))
  let T := ContinuousMap.evalCLM ℂ (M := E) (⟨1, oneJ⟩ : J)
  exact (T.differentiable.comp_differentiableOn y).congr
    (fun z _ => atTime_mem (ivp ht (B z) a 0) oneJ)

end IVP

namespace Base

variable (d : Base)

lemma ray_cont {F : Pair × Pair → E} [CompleteSpace E]
    (hf : DifferentiableOn ℂ F d.domain) (hz : ∀ p ∈ d.Ω, F (p, 0) = 0) {z} (h : z ∈ d.domain) :
    ContinuousOn (d.reg F z) J :=
  Drift.freeze (d.reg_cont hf hz) h

lemma ray_mul {F : Pair × Pair → E} (hp : p ∈ d.Ω) (hz : F (p, 0) = 0)
    (ht : 0 ≤ t) {u : ℝ} (hu : 0 ≤ u) :
    d.reg F (p, (d.w p).P t) u = (t : ℂ) • d.reg F (p, 1) (t*u) := by
  rcases ht.eq_or_lt with rfl | ht
  · simp only [reg, dil, d.P_zero hp, zero_mul, hz, smul_zero, Complex.ofReal_zero, zero_smul]
  rw [d.reg_unit, Complex.ofReal_mul, mul_inv, smul_smul, ← mul_assoc,
    mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr ht.ne'), one_mul, Weights.P_mul _ ht.le hu]
  rfl

private lemma extension [CompleteSpace E] {F : Pair × Pair → E →L[ℂ] E}
    (hf : DifferentiableOn ℂ F d.domain) (hz : ∀ p ∈ d.Ω, F (p, 0) = 0) (a : E) :
    ∃ H, DifferentiableOn ℂ H d.domain ∧
      ∀ p ∈ d.Ω, ∃ y, y 0 = a ∧ Solution (d.reg F (p, 1)) y ∧
        ∀ t ∈ J, H (p, (d.w p).P t) = y t := by
  refine ⟨_, solve_diff d.open_domain (d.reg_cont hf hz)
    (fun _ ht => d.reg_diff hf ht) zeroJ a, fun p hp => ?_⟩
  let y := solve zeroJ a (d.reg F (p, 1))
  have h : y 0 = a ∧ Solution (d.reg F (p, 1)) y :=
    solve_spec zeroJ a (d.ray_cont hf hz ⟨hp, d.disk_one⟩)
  refine ⟨y, h.1, h.2, fun t ht => ?_⟩
  have c := d.ray_cont hf hz (d.P_dom hp ht)
  obtain ⟨e, sol⟩ := solve_spec zeroJ a c
  have maps : MapsTo (fun u => t*u) J J := fun _ hu =>
    ⟨mul_nonneg ht.1 hu.1, (mul_le_of_le_one_left hu.1 ht.2).trans hu.2⟩
  have s : Solution (d.reg F (p, (d.w p).P t)) (fun u => y (t*u)) := by
    intro u hu
    have g := (hasDerivAt_id' u).const_mul t
    rw [mul_one] at g
    rw [d.ray_mul hp (hz p hp) ht.1 hu.1]
    exact (h.2 _ (maps hu)).scomp u g.hasDerivWithinAt maps
  exact (Volterra.unique_hom ordConnected_Icc zeroJ c sol s
    (e.trans (by rw [mul_zero, h.1])) oneJ).trans (congrArg y (mul_one t))

end Base

private lemma bil_deriv {f : ℝ → E} {g : ℝ → G} {f' g' k}
    (B : E →L[ℂ] G →L[ℂ] X) (hf : HasDerivWithinAt f f' k t)
    (hg : HasDerivWithinAt g g' k t) :
    HasDerivWithinAt (fun u => B (f u) (g u)) (B (f t) g' + B f' (g t)) k t :=
  ContinuousLinearMap.hasDerivWithinAt_of_bilinear (B := B.bilinearRestrictScalars ℝ) hf hg

structure Back (A Z : ℝ → G →L[ℂ] G) : Prop where
  continuous : ContinuousOn A J
  zero : Z 0 = .id ..
  deriv : ∀ t ∈ J, HasDerivWithinAt Z (-(Z t ∘P A t)) J t

namespace Back

variable {A Z : ℝ → G →L[ℂ] G}

private lemma constant (h : Back A Z) {f : ℝ → G} (hf : Solution A f) :
    Z 1 (f 1) = f 0 := by
  have d (t) (ht : t ∈ J) : HasDerivWithinAt (fun u => Z u (f u)) 0 J t := by
    refine (bil_deriv (.id ..) (h.deriv t ht) (hf t ht)).congr_deriv ?_
    exact add_neg_cancel _
  exact Volterra.eqOn_of_deriv (convex_Icc ..) zeroJ d
    (fun _ _ => hasDerivWithinAt_const _ _ (f 0)) (by rw [h.zero]; rfl) oneJ

lemma bij [CompleteSpace G] (h : Back A Z) : Bijective (Z 1) := by
  constructor
  · intro x y e
    obtain ⟨fx, sx⟩ := solve_spec oneJ x h.continuous
    obtain ⟨fy, sy⟩ := solve_spec oneJ y h.continuous
    refine fx.symm.trans ((Volterra.unique_hom ordConnected_Icc zeroJ h.continuous
      sx sy ?_ oneJ).trans fy)
    rw [← h.constant sx, ← h.constant sy, fx, fy, e]
  · intro x
    obtain ⟨fx, sx⟩ := solve_spec zeroJ x h.continuous
    exact ⟨_, (h.constant sx).trans fx⟩

lemma deriv_product (h : Back A Z) (ht : t ∈ J') {f : ℝ → I →L[ℂ] G} {g}
    (hf : HasDerivWithinAt f (A t ∘P f t + g) J' t) :
    HasDerivWithinAt (fun u => Z u ∘P f u) (Z t ∘P g) J' t := by
  refine (bil_deriv (post I) ((h.deriv t (subJ ht)).mono subJ) hf).congr_deriv ?_
  rw [post_apply, post_apply, comp_add, neg_comp,
    comp_assoc, add_right_comm, add_neg_cancel, zero_add]

end Back

lemma Base.back [CompleteSpace G] {F : Pair × Pair → G →L[ℂ] G}
    (hf : DifferentiableOn ℂ F d.domain) (hz : ∀ p ∈ d.Ω, F (p, 0) = 0) :
    ∃ H, DifferentiableOn ℂ H d.domain ∧
      ∀ p ∈ d.Ω, ∃ Z, Back (d.reg F (p, 1)) Z ∧ ∀ t ∈ J, H (p, (d.w p).P t) = Z t := by
  let B := -(post (E := G) (G := G) G).flip
  have g : DifferentiableOn ℂ (fun z => B (F z)) d.domain :=
    B.differentiable.comp_differentiableOn hf
  obtain ⟨H, dh, e⟩ := d.extension g (fun p hp => by rw [hz p hp, map_zero]) (.id ..)
  refine ⟨H, dh, fun p hp => ?_⟩
  obtain ⟨Z, z₀, sol, eqn⟩ := e p hp
  refine ⟨Z, ⟨d.ray_cont hf hz ⟨hp, d.disk_one⟩, z₀, fun t ht => ?_⟩, eqn⟩
  refine (sol t ht).congr_deriv ?_
  simp only [Base.reg, ← map_smul B]
  rfl

private lemma binary_tendsto {α β γ δ : Type}
    [TopologicalSpace β] [TopologicalSpace γ] [TopologicalSpace δ]
    {l : Filter α} {f : α → β} {g : α → γ} {x y}
    (b : β → γ → δ) (hc : Continuous (Function.uncurry b))
    (hf : Tendsto f l (𝓝 x)) (hg : Tendsto g l (𝓝 y)) :
    Tendsto (fun i => b (f i) (g i)) l (𝓝 (b x y)) :=
  (hc.tendsto (x, y)).comp (hf.prodMk_nhds hg)

lemma chain_tendsto {α : Type} {l : Filter α} {f : α → E →L[ℂ] G} {g : α → I →L[ℂ] E} {x y}
    (hf : Tendsto f l (𝓝 x)) (hg : Tendsto g l (𝓝 y)) :
    Tendsto (fun i => f i ∘P g i) l (𝓝 (x ∘P y)) :=
  binary_tendsto chain (post I).isBoundedBilinearMap.continuous hf hg

lemma Back.formula [CompleteSpace G] {A Z : ℝ → G →L[ℂ] G}
    {f g : ℝ → I →L[ℂ] G} {x y} (h : Back A Z)
    (hf : ∀ t ∈ J', HasDerivWithinAt f (A t ∘P f t + g t) J' t)
    (hl : Tendsto f (𝓝[>] 0) (𝓝 x))
    (hy : Accum (fun t => Z t ∘P g t) y) :
    Z 1 ∘P f 1 - x = y := by
  have hz := tends_zero (fun t ht => (h.deriv t ht).continuousWithinAt)
  rw [h.zero] at hz
  have c := chain_tendsto hz hl
  rw [id_comp] at c
  have e := tendsto_nhds_unique (hy.limit (fun t ht => h.deriv_product ht (hf t ht))) c
  rw [← e, sub_sub_cancel]

/-! ## Packet transfer -/

namespace Drift

variable (s : Drift d I E)

/-- For a trace slot `T` we read the trace as `T ∘P arrival s p`. -/
def arrival (p : Pair) := s.Y p 1 - s.moment 0 s.L p

variable {T : E →L[ℂ] G} {P : E →L[ℂ] X}
  {F : Pair × Pair → G →L[ℂ] G} {D : Pair × Pair → X →L[ℂ] G}
  (hT : ∀ p ∈ d.Ω, T ∘P s.A p = 0)
  (row : ∀ z ∈ d.domain, T ∘P s.L z = F z ∘P T + D z ∘P P)
include hT row

-- The second term is written as a moment integrand; the first is self-coupling.

private lemma derivative_row (hp : p ∈ d.Ω) (ht : t ∈ J') :
    HasDerivWithinAt (fun t => T ∘P s.Y p t)
      (d.reg F (p, 1) t ∘P T ∘P s.Y p t + s.integrand 0 (fun z => D z ∘P P) p t) J' t := by
  refine (left_deriv T (s.euler p hp t ht)).congr_deriv ?_
  rw [comp_smul, ← comp_assoc, comp_add, hT p hp, zero_add,
    row _ (d.P_dom hp (subJ ht)), add_comp, smul_add,
    d.reg_unit, smul_comp, integrand, term, comp_smul, Weights.σ_zero,
    power_shift ht.1, zero_power, one_mul, comp_assoc]

variable [CompleteSpace E] [CompleteSpace X] [FiniteDimensional ℂ X] [CompleteSpace G]

/-- Compare to the free transfer of the endpoint. -/
private lemma transfer (v : Window d)
    (hf : DifferentiableOn ℂ F d.domain) (hf0 : ∀ p ∈ d.Ω, F (p, 0) = 0)
    (hd : DifferentiableOn ℂ D d.domain) (hd0 : ∀ p ∈ d.Ω, D (p, 0) = 0) :
    ∃ C : Pair → G →L[ℂ] G, DifferentiableOn ℂ C v.O ∧ (∀ p ∈ v.O, Bijective (C p)) ∧
      v.Principal (fun p => C p ∘P T ∘P s.Y p 1 - T ∘P s.arrival p) := by
  obtain ⟨H, dh, run⟩ := Base.back hf hf0
  refine ⟨_, (d.curve_diff dh oneJ).mono v.sub, ?_, ?_⟩
  · intro p hp
    obtain ⟨Z, hz, e⟩ := run p (v.sub hp)
    simpa only [e _ oneJ] using hz.bij
  let B z := H z ∘P D z
  have hB : DifferentiableOn ℂ B d.domain := diff_chain dh hd
  have h0 (p) (hp : p ∈ d.Ω) : B (p, 0) = 0 := by
    unfold B
    rw [hd0 p hp, comp_zero]
  refine (s.factored v P 0 B hB (.inr h0)).congr ?_
  intro p hp hg
  have h := v.sub hp
  obtain ⟨Z, hz, e⟩ := run p h
  rw [e 1 oneJ]
  unfold arrival
  refine hz.formula (f := fun t => T ∘P s.Y p t)
    (g := s.integrand 0 (fun z => D z ∘P P) p) (fun _ => s.derivative_row hT row h)
    (s.trace h hg (hT p h)) ?_
  refine (s.singular_accum h hg (diff_chain hB (differentiableOn_const P))
    (by rw [h0 p h, zero_comp])).congr ?_
  intro t ht
  simp only [integrand, B, e t (subJ ht), comp_assoc]

end Drift

/-! ## Two-output continuation theorem -/

/-- Normal form for the continuation of a scattering test. -/
structure Form (I E : Type) [NormedAddCommGroup I] [NormedSpace ℂ I]
    [NormedAddCommGroup E] [NormedSpace ℂ E] where
  S : Space
  [finite : FiniteDimensional ℂ S]
  A : Pair → I →L[ℂ] E
  U : Pair → S →L[ℂ] E
  V : Pair → I →L[ℂ] S
  δ : Pair → ℂ

attribute [scoped instance] Form.finite

namespace Form

variable (f : Form I E)

def eval (p : Pair) := f.A p + (f.δ p)⁻¹ • (f.U p ∘P f.V p)

structure Regular (O : Set Pair) : Prop where
  A : DifferentiableOn ℂ f.A O
  U : DifferentiableOn ℂ f.U O
  V : DifferentiableOn ℂ f.V O
  δ : DifferentiableOn ℂ f.δ O

end Form

lemma Window.Principal.toForm {F g : Pair → I →L[ℂ] E}
    (h : v.Principal (fun p => F p - g p))
    (hg : DifferentiableOn ℂ g v.O) :
    ∃ f : Form I E, f.Regular v.O ∧
      (∀ p ∈ v.O, f.δ p ≠ 0 ↔ (d.w p).Clear) ∧
      (∀ p ∈ v.O, (d.w p).Good → f.eval p = F p) ∧
      (∀ p ∈ v.O, KOp (f.A p - g p)) := by
  obtain ⟨a, da, k, S, s, u, b, du, mb, e⟩ := h
  obtain ⟨r, dr, nr⟩ := v.resonance
  obtain ⟨δ, V, dd, dv, nz, eb⟩ := mb
  refine ⟨{ S, A := fun p => a p + g p, U := u,
            V := fun p => r p • V p, δ := fun p => r p * δ p },
    ⟨da.fun_add hg, du, dr.fun_smul dv, dr.fun_mul dd⟩, ?_, ?_, ?_⟩
  · intro p hp
    simp only [mul_ne_zero_iff, nr p hp]
    exact and_iff_left_of_imp (nz p hp)
  · intro p hp h
    have cl := d.clear (v.sub hp) h
    have n := mul_ne_zero ((nr p hp).mpr cl) (nz p hp cl)
    simp only [Form.eval]
    rw [← eb p hp h, comp_smul, comp_smul, smul_smul (r p), inv_smul_smul₀ n,
      add_right_comm]
    exact (sub_eq_iff_eq_add.mp (e p hp h)).symm
  · intro p hp
    simpa only [add_sub_cancel_right] using k p hp

lemma fred_shift {a b : G →L[ℂ] G} (h : Fred a) (k : KOp (b - a)) : Fred b := by
  obtain ⟨c, hc, kc⟩ := h
  refine ⟨c, hc, ?_⟩
  rw [← sub_add_sub_cancel b a c]
  exact k.add kc

lemma fred_left {a c : G →L[ℂ] G} (h : Fred a) (hc : Bijective c) :
    Fred (c ∘P a) := by
  obtain ⟨b, hb, k⟩ := h
  refine ⟨c ∘P b, hc.comp hb, ?_⟩
  rw [← comp_sub]
  exact KOp.left k _

lemma sub_comp (f g : E →L[ℂ] G) (h : I →L[ℂ] E) :
    (f - g) ∘P h = f ∘P h - g ∘P h := rfl

open ContinuousLinearMap (fst snd inl inr)

private lemma fred_packet {a b : I →L[ℂ] X × G} {c : G →L[ℂ] G}
    (k : KOp (b - inr .. ∘P c ∘P snd .. ∘P a)) (hc : Bijective c) (j : G →L[ℂ] I)
    (h : Fred (snd .. ∘P a ∘P j)) :
    Fred (snd .. ∘P b ∘P j) := by
  apply fred_shift (fred_left h hc)
  have K := (k.right j).left (snd ..)
  rw [sub_comp, comp_sub] at K
  exact K

private lemma assemble [FiniteDimensional ℂ X] [CompleteSpace X]
    {f : Pair → I →L[ℂ] X × G} {g : Pair → I →L[ℂ] G}
    (hf : v.Mero f) (h : v.Principal (fun p => g p - snd .. ∘P f p)) :
    v.Principal (fun p => f p - inr .. ∘P g p) := by
  have h₁ := (Window.Principal.of_finite (hf.map (fst ..))).map (inl ℂ X G)
  refine (h₁.add (h.map (-inr ℂ X G))).congr ?_
  intro p _ _
  ext i
  · change (f p i).1 - 0 = (f p i).1 + -0
    rw [neg_zero, add_zero, sub_zero]
  · change (f p i).2 - g p i = 0 + -(g p i - (f p i).2)
    rw [zero_add, neg_sub]

variable {U : Type} [NormedAddCommGroup U] [NormedSpace ℂ U] [CompleteSpace U]
  [FiniteDimensional ℂ U] [FiniteDimensional ℂ X] [CompleteSpace X] [CompleteSpace G]
  [CompleteSpace E]

/-- Observe traces in finite-dimensional `U` plus packet `G`. Assume the packet row
only feels packet values plus a projection into a finite-dimensional `X`: the rest
of the state has zero direct coupling. We get a holomorphic-plus-pole continuation
on the window, with these properties:
* Denominator cuts out exactly the resonances.
* On the initial region the trace exists and agrees with the evaluation of this form.
* Where the packet block at the starting end was Fredholm of index zero (in the sense
  of `Fred`), so is the packet block for the regular part of the continuation — even
  at resonance.
-/
lemma Drift.continuation (s : Drift d I E) (v : Window d) (T : E →L[ℂ] U × G)
    (trace_slot : ∀ p ∈ d.Ω, T ∘P s.A p = 0)
    (P : E →L[ℂ] X) (Q : X →L[ℂ] E) (W : G →L[ℂ] E)
    (coupling : ∀ z ∈ d.domain, ∀ x, (T (s.L z (x - (W (T x).2 + Q (P x))))).2 = 0) :
    ∃ f : Form I (U × G), f.Regular v.O ∧
      (∀ p ∈ v.O, f.δ p ≠ 0 ↔ (d.w p).Clear) ∧
      (∀ p ∈ v.O, (d.w p).Good →
        Tendsto (fun t => T ∘P s.Y p t) (𝓝[>] 0) (𝓝 (f.eval p))) ∧
      (∀ p ∈ v.O, ∀ j : G →L[ℂ] I, Fred (snd .. ∘P (T ∘P s.Y p 1) ∘P j) →
        Fred (snd .. ∘P f.A p ∘P j)) := by
  let t := snd .. ∘P T
  let F z := (t ∘P s.L z) ∘P W
  let D z := (t ∘P s.L z) ∘P Q
  have hT (p) (hp : p ∈ d.Ω) : t ∘P s.A p = 0 := by
    unfold t
    rw [comp_assoc, trace_slot p hp, comp_zero]
  have row (z) (hz : z ∈ d.domain) : t ∘P s.L z = F z ∘P t + D z ∘P P := by
    ext x
    have h : (t ∘P s.L z) (x - (W (T x).2 + Q (P x))) = 0 := coupling z hz x
    rw [map_sub, map_add] at h
    exact sub_eq_zero.mp h
  have r := diff_chain (differentiableOn_const t) s.diffL
  obtain ⟨C, hC, bij, k⟩ := s.transfer hT row v
    (diff_chain r (differentiableOn_const W))
    (by intro p hp; unfold F; rw [s.zeroL p hp, comp_zero, zero_comp])
    (diff_chain r (differentiableOn_const Q))
    (by intro p hp; unfold D; rw [s.zeroL p hp, comp_zero, zero_comp])
  let g p := C p ∘P t ∘P s.Y p 1
  have dg : DifferentiableOn ℂ g v.O :=
    diff_chain hC (diff_chain (differentiableOn_const t) ((s.diffY _ oneJ').mono v.sub))
  have me : v.Mero (fun p => T ∘P s.arrival p) :=
    ((s.mero_start v).sub (s.mero_moment v _ _ s.diffL (.inr s.zeroL))).map T
  have k' : v.Principal (fun p => g p - snd .. ∘P (T ∘P s.arrival p)) := by
    simp only [← comp_assoc]
    exact k
  obtain ⟨f, hf, nd, e, kf⟩ := (assemble (g := g) me k').toForm
    (diff_chain (differentiableOn_const (inr ..)) dg)
  refine ⟨f, hf, nd, fun p hp h => ?_, fun p hp j =>
    fred_packet (a := T ∘P s.Y p 1) (c := C p) (kf p hp) (bij p hp) j⟩
  rw [e p hp h]
  exact s.trace (v.sub hp) h (trace_slot p (v.sub hp))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Spec.Polaris.Outer

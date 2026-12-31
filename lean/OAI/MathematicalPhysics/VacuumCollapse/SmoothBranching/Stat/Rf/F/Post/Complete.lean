module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFE.CartanBridgeAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFE.EvolutionAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.PropagateAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.F.CompilerAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.F.AuxAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.F.Program
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.Regularity
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.SysAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.F.Post.Decoder
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFE.CartanBridgeExtra
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetricLocal

/-!
# The return from a statistical slab

Transfers moment tests from the slots of the analytic solution to geometry.
Ricci on the actual solution is read using only first derivatives of the low fields,
undifferentiated higher slot, and smoothly varying coefficients. The normalized
metric difference is even slightly better: linear on normalized low increments,
with smoothly varying coefficients. Thus moment stability transfers to single tests
for both quantities and pair tests for the metric difference.

Combines with the equation recovery and extraction of Kernel estimates from moment
tests. This completes the return from a played program.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.F.Post

set_option autoImplicit false

noncomputable section

open scoped VacuumCollapse.Extensions.Matrix PolyFamily

open scoped ContDiff Topology Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

open CEFE Micro
open scoped FastFD
open Filter

open Ultra
local notation "Z" => V 4
local notation "N" => Freq.N

/-!
## Segment moment calculus

This is deterministic. Given the statistical moment output (stability of straight
segment averages under translation), we transfer it through

* fixed linear operations;
* slowly varying linear operations (freeze coefficients);
* scaled first derivatives (tiny-step finite difference).

For pair moments only the first two rules are needed.

`Quiet S f` includes all jets at inverse-frequency scale, with subpower cost,
and single moment stability for a specified set S of tests. `Duo` is used
for pairs. Throughout, "tiny" means strict smallness with subpower budget;
we never appeal to stability at a quantitative exponent known in advance.
-/

section
open scoped Ultra.Grow

open Short

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-! ## Contrast -/

def contrast (z z' v : Z) (f : Z → ℝ) : ℝ :=
  avg f z' v - avg f z v

namespace contrast
open MeasureTheory
variable (z z' v : Z) {f g : Z → ℝ}

lemma int (hf : Continuous f) :
    IntervalIntegrable (fun t => f (z + t • v)) volume (0 : ℝ) 1 :=
  (hf.comp' (by fun_prop)).intervalIntegrable ..

lemma const (c : ℝ) : contrast z z' v (fun _ => c) = 0 := sub_self _

lemma add (hf : Continuous f) (hg : Continuous g) :
    contrast z z' v (fun x => f x + g x) = contrast z z' v f + contrast z z' v g := by
  unfold contrast avg
  simp only [intervalIntegral.integral_add (int _ _ hf) (int _ _ hg)]
  abel

lemma sub (hf : Continuous f) (hg : Continuous g) :
    contrast z z' v (fun x => f x - g x) = contrast z z' v f - contrast z z' v g := by
  unfold contrast avg
  simp only [intervalIntegral.integral_sub (int _ _ hf) (int _ _ hg)]
  abel

lemma mul (c : ℝ) :
    contrast z z' v (fun x => c * f x) = c * contrast z z' v f := by
  simp only [contrast, avg, intervalIntegral.integral_const_mul, mul_sub]

lemma cl (L : ℝ →L[ℝ] ℝ) :
    contrast z z' v (fun x => L (f x)) = L 1 * contrast z z' v f := by
  rw [← mul]
  congr 1
  ext x
  rw [mul_comm (L 1), ← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]

lemma shift (b : Z) :
    contrast z z' v (fun x => f (x+b)) = contrast (z+b) (z'+b) v f := by
  simp only [contrast, avg, add_right_comm _ _ b]

end contrast

variable [Freq]

lemma avg_tiny (f : Hy (Z → ℝ)) (z v : Hy Z)
    (h : ∀ t : Hy ℝ, Ev (t ∈ Set.Icc (0 : ℝ) 1) → f (z + t • v) ≺ₛ 1) :
    avg f z v ≺ₛ 1 := by
  obtain ⟨C, hC, -, bound⟩ := Budget.uniform_little subpow (· ∈ Set.Icc (0 : ℝ) 1)
    (fun t => f (z + t • v)) (fun _ => 1) fun t ht => (h t ht).little
  have : Ev (|avg f z v| ≤ C) := by
    filter_upwards [bound] with i hi
    have hn (t : ℝ) (ht : t ∈ Set.uIoc (0 : ℝ) 1) : ‖f (z + t • v)‖ ≤ C := by
      rw [Set.uIoc_of_le zero_le_one] at ht
      simpa using hi t ⟨ht.1.le, ht.2⟩
    simpa [avg] using intervalIntegral.norm_integral_le_of_norm_le_const hn
  ugrow [this, hC]

/-- A comparison of two averages. -/
structure Probe where
  z : Hy Z
  w : Hy Z
  v : Hy Z
  near : ‖w-z‖ ≺ₛ 1
  short : ‖v‖ ≺ₛ 1

namespace Probe
variable (p : Probe)

/-- Tiny contrast. -/
def checks (f : Hy (Z → ℝ)) := contrast p.z p.w p.v f ≺ₛ 1

lemma segment {x : Hy Z} (hx : ‖x - p.z‖ ≺ₛ 1)
    {t : Hy ℝ} (ht : Ev (t ∈ Set.Icc (0 : ℝ) 1)) :
    ‖x + t • p.v - p.z‖ ≺ₛ 1 := by
  have : Ev (‖x + t • p.v - p.z‖ ≤ ‖x - p.z‖ + ‖p.v‖) := by
    filter_upwards [ht] with i hi
    rw [add_sub_right_comm]
    refine (norm_add_le ..).trans (add_le_add le_rfl ?_)
    rw [norm_smul, Real.norm_of_nonneg hi.1]
    exact mul_le_of_le_one_left (norm_nonneg _) hi.2
  ugrow [this, hx, p.short]

lemma const (c : Hy ℝ) : p.checks (fun _ => c) := by
  unfold checks
  simp only [contrast.const]
  ugrow []

lemma checks_small {f : Hy (Z → ℝ)} (h : ∀ x : Hy Z, ‖x-p.z‖ ≺ₛ 1 → f x ≺ₛ 1) :
    p.checks f := by
  have ht (x : Hy Z) (hx : ‖x-p.z‖ ≺ₛ 1) : avg f x p.v ≺ₛ 1 :=
    avg_tiny _ _ _ fun _ t => h _ (p.segment hx t)
  have hz : ‖p.z-p.z‖ ≺ₛ 1 := by simp only [sub_self, norm_zero]; ugrow []
  unfold checks contrast
  ugrow [ht p.z hz, ht p.w p.near]

variable {p} {f g : Hy (Z → ℝ)}

lemma checks.add (vf : p.checks f) (vg : p.checks g)
    (hf : Ev (Continuous f)) (hg : Ev (Continuous g)) :
    p.checks (fun x => f x + g x) := by
  have eq := (ev_and.mpr ⟨hf, hg⟩).mono fun h => contrast.add p.z p.w p.v h.1 h.2
  unfold Probe.checks at *
  ugrow [eq, vf, vg]

lemma checks.mul (vf : p.checks f) {c : Hy ℝ} (hc : c ≲ₛ 1) :
    p.checks (fun x => c * f x) := by
  unfold Probe.checks at *
  simp only [contrast.mul]
  ugrow [hc, vf]

lemma checks.cl (vf : p.checks f) (L : ℝ →L[ℝ] ℝ) :
    p.checks (fun x => L (f x)) := by
  unfold Probe.checks at *
  simp only [contrast.cl]
  ugrow [vf]

lemma checks.approx (vf : p.checks f) (hf : Ev (Continuous f))
    (hg : Ev (Continuous g))
    (h : ∀ x : Hy Z, ‖x-p.z‖ ≺ₛ 1 → g x - f x ≺ₛ 1) :
    p.checks g := by
  have cd : Ev (Continuous fun x => g x - f x) := by
    filter_upwards [hf, hg] with i cf cg using cg.sub cf
  simpa only [sub_add_cancel] using (p.checks_small h).add vf cd hf

end Probe

/-! ## Single moments -/

variable {S : Set Probe} {A : Hy ℝ}

namespace Ripple
variable {f g : Hy (Z → X)}

lemma congr (hf : Ripple A f) (eq : Ev (f = g)) : Ripple A g := by
  refine ⟨fun x => (hf.jet x).congr ?_⟩
  filter_upwards [eq] with i e
  rw [e]

lemma cont (hf : Ripple A f) : Ev (Continuous f) :=
  (hf.cd 0).mono fun h => h.continuous

lemma diff (hf : Ripple A f) : Ev (Differentiable ℝ f) :=
  (hf.cd 1).mono fun h => h.differentiable (by simp)

lemma const (c : X) : Ripple 1 (fun _ : Z => c) :=
  ⟨fun _ => .const (by ugrow [])⟩

lemma translate (hf : Ripple A f) (d : Hy Z) : Ripple A (fun x => f (x+d)) := by
  refine ⟨fun x => ?_⟩
  refine (hf.jet (x+d)).congr (.of_forall (.of_forall fun _ => ?_))
  exact congrArg f (add_right_comm ..)

lemma mul {u v : Hy (Z → ℝ)} (hu : Ripple 1 u) (hv : Ripple 1 v) :
    Ripple 1 (fun x => u x * v x) :=
  ⟨fun x => by simpa only [one_mul] using (hu.jet x).mul (hv.jet x)⟩

end Ripple

/-- Stability of single moments of a signal. -/
structure Quiet (S : Set Probe) (f : Hy (Z → X)) : Prop where
  ripple : Ripple 1 f
  checks {p} : p ∈ S → ∀ L : X →L[ℝ] ℝ, p.checks fun x => L (f x)

namespace Quiet
variable {f g : Hy (Z → X)}

lemma real {f : Hy (Z → ℝ)} (hf : Ripple 1 f) (h : ∀ p ∈ S, p.checks f) :
    Quiet S f := ⟨hf, fun hp => (h _ hp).cl⟩

lemma tiny {f : Hy (Z → ℝ)} (hf : Quiet S f) {p} (hp : p ∈ S) : p.checks f :=
  hf.checks hp (.id ℝ ℝ)

lemma const (c : X) : Quiet S (fun _ => c) := ⟨.const c, fun _ _ => Probe.const _ _⟩

lemma mono (hf : Quiet S f) {T} (h : T ⊆ S) : Quiet T f :=
  ⟨hf.ripple, fun hp => hf.checks (h hp)⟩

lemma congr (hf : Quiet S f) (eq : Ev (f = g)) : Quiet S g where
  ripple := hf.ripple.congr eq
  checks {p} hp L := by
    have h := hf.checks hp L
    have he : Ev (contrast p.z p.w p.v (fun x => L (f x)) =
        contrast p.z p.w p.v (fun x => L (g x))) := by
      filter_upwards [eq] with i e; rw [e]
    unfold Probe.checks at *
    ugrow [he, h]

lemma cl (hf : Quiet S f) (L : X →L[ℝ] Y) : Quiet S (fun x => L (f x)) :=
  ⟨hf.ripple.cl L, fun hp i => hf.checks hp (i.comp L)⟩

lemma lin [FiniteDimensional ℝ X] (hf : Quiet S f) {L : X → Y} (l : Lin L) :
    Quiet S (fun x => L (f x)) := hf.cl l.cl

lemma neg (hf : Quiet S f) : Quiet S (fun x => -f x) := hf.cl (-.id ℝ X)

lemma add (hf : Quiet S f) (hg : Quiet S g) : Quiet S (fun x => f x + g x) where
  ripple := hf.ripple.add hg.ripple
  checks hp L := by
    simp only [map_add]
    exact (hf.checks hp L).add (hg.checks hp L) (hf.ripple.cl L).cont (hg.ripple.cl L).cont

lemma sub (hf : Quiet S f) (hg : Quiet S g) : Quiet S (fun x => f x - g x) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

lemma prod (hf : Quiet S f) {g : Hy (Z → Y)} (hg : Quiet S g) :
    Quiet S (fun x => (f x, g x)) := by
  refine ((hf.cl (.inl ℝ X Y)).add (hg.cl (.inr ℝ X Y))).congr (.of_forall ?_)
  intro; ext <;> simp

lemma sum {ι : Type} [Fintype ι] {f : Hy (ι → Z → X)} (hf : ∀ i, Quiet S (f i)) :
    Quiet S (fun x => ∑ i, f i x) := by
  classical
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact const 0
  | @insert i s hi h => simp only [Finset.sum_insert hi]; exact (hf i).add h

lemma pi {ι : Type} [Fintype ι] {f : Hy (Z → ι → X)} (hf : ∀ i, Quiet S (fun x => f x i)) :
    Quiet S f := by
  classical
  refine (sum (fun i => (hf i).cl (.single ℝ (fun _ => X) i))).congr (.of_forall ?_)
  intro; funext x i
  simp [Finset.sum_apply]

end Quiet

/-! ## Freezing mild factors -/

lemma tiny_variation {f : Hy (Z → X)} (hd : Ev (Differentiable ℝ f))
    (h : ∀ x : Hy Z, ‖fderiv ℝ f x‖ ≲ₛ A) {x y : Hy Z} (hs : A * ‖y-x‖ ≺ₛ 1) :
    ‖f y - f x‖ ≺ₛ 1 := by
  obtain ⟨C, hC, -, b⟩ := Budget.uniform subpow (fun _ => True)
    (fun x => ‖fderiv ℝ f x‖) (fun _ => A) fun x _ => h x
  have e : Ev (‖f y - f x‖ ≤ (C * |A|) * ‖y-x‖) := by
    filter_upwards [hd, b] with i d bd
    exact convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun z _ => d z)
      (fun z _ => (le_abs_self _).trans (bd z trivial)) trivial trivial
  ugrow [e, hC, hs]

/-- Slow variation: also subpower cost for unscaled first jet. -/
structure Mild (f : Hy (Z → X)) : Prop where
  ripple : Ripple 1 f
  first : ∀ z : Hy Z, JetAt subpow 1 1 f z

namespace Mild
variable {f : Hy (Z → X)}

lemma of_jet (h : ∀ z : Hy Z, AllJetAt subpow 1 f z) : Mild f :=
  ⟨.of_jet h, fun z => h z 1⟩

lemma of_low (hf : Ripple N⁻¹ f) : Mild f where
  ripple := hf.mono n_small.bound
  first z := by
    have hd := hf.deriv_normal
    refine JetAt.of_hasFDerivAt (.of_order_zero ?_ (hd.val z))
      ((hf.val z).trans n_small.bound) ?_
    · filter_upwards [hd.cd 0] with i hi
      simpa using hi.contDiffAt (x := z)
    · exact hf.diff.mono fun hi => .of_forall fun y => (hi y).hasFDerivAt

lemma cl (hf : Mild f) (L : X →L[ℝ] Y) : Mild (fun x => L (f x)) :=
  ⟨hf.ripple.cl L, fun z => (hf.first z).map L⟩

lemma prod (hf : Mild f) {g : Hy (Z → Y)} (hg : Mild g) :
    Mild (fun x => (f x, g x)) :=
  ⟨hf.ripple.prod hg.ripple, fun z => (hf.first z).prodMk (hg.first z)⟩

lemma map (hf : Mild f) {g : Hy (X → Y)}
    (hg : ∀ z : Hy Z, AllJetAt subpow 1 g (f z)) : Mild (fun x => g (f x)) :=
  ⟨hf.ripple.map hg, fun z => (hf.first z).comp_left (hg z 1) (.const _)⟩

lemma translate (hf : Mild f) (d : Hy Z) : Mild (fun x => f (x+d)) where
  ripple := hf.ripple.translate d
  first z := by
    refine ((hf.first _).comp_add_left d).congr (.of_forall (.of_forall ?_))
    exact fun _ => congrArg _ (add_comm ..)

lemma variation (hf : Mild f) {x y : Hy Z} (h : ‖y-x‖ ≺ₛ 1) : ‖f y - f x‖ ≺ₛ 1 :=
  tiny_variation hf.ripple.diff (fun z => ((hf.first z).fderiv (k := 0)).val) (by simpa)

lemma quiet (hf : Mild f) : Quiet S f where
  ripple := hf.ripple
  checks {p} _ L := by
    refine (p.const (L (f p.z))).approx (.of_forall continuous_const)
      (hf.cl L).ripple.cont fun x hx => ?_
    ugrow [(hf.cl L).variation hx]

lemma times {f g : Hy (Z → ℝ)} (hf : Mild f) (hg : Quiet S g) :
    Quiet S (fun x => f x * g x) := by
  have both := hf.ripple.mul hg.ripple
  refine .real both fun p hp => ?_
  have val : f p.z ≲ₛ 1 := by ugrow [hf.ripple.val p.z]
  refine ((hg.tiny hp).mul val).approx (hg.ripple.cont.mono fun h => continuous_const.mul h)
    both.cont fun x hx => ?_
  simp only [← sub_mul]
  ugrow [hf.variation hx, hg.ripple.val x]

end Mild

namespace Mild
variable [FiniteDimensional ℝ X] {a : Hy (Z → X →L[ℝ] Y)} {f : Hy (Z → X)}

lemma combine (ha : Mild a) {g : Hy (Z → ℝ)}
    (h : ∀ i : X →L[ℝ] ℝ, Quiet S (fun x => g x * i (f x))) (j : Y →L[ℝ] ℝ) :
    Quiet S (fun x => g x * j (a x (f x))) := by
  let b := Module.finBasis ℝ X
  have each (i) : Quiet S (fun x => j (a x (b i)) * (g x * b.repr (f x) i)) :=
    (ha.cl (j.comp (.apply ℝ Y (b i)))).times (h (b.coord i).toContinuousLinearMap)
  refine (Quiet.sum each).congr (.of_forall ?_)
  intro; funext x
  conv => rhs; rw [← b.sum_repr (f x)]
  simp only [map_sum, map_smul, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun i _ => by ring)

/-- Apply a mildly varying linear map. -/
theorem varying (ha : Mild a) (hf : Quiet S f) :
    Quiet S (fun x => a x (f x)) where
  ripple := ⟨fun x => by
    simpa only [one_mul] using (ha.ripple.jet x).clm_apply (hf.ripple.jet x)⟩
  checks hp j := by
    have : Quiet S (fun x => 1 * j (a x (f x))) :=
      ha.combine (fun i => by simpa only [one_mul] using hf.cl i) j
    simpa only [one_mul] using this.tiny hp

end Mild

/-! ## Pair moments -/

/-- Stability of second moments with offset d. -/
def Duo (S : Set Probe) (d : Hy Z) (f : Hy (Z → X)) : Prop :=
  ∀ i j : X →L[ℝ] ℝ, Quiet S (fun x => i (f x) * j (f (x+d)))

lemma swap {f g : Hy (Z → ℝ)} (h : Quiet S (fun x => f x * g x)) :
    Quiet S (fun x => g x * f x) :=
  h.congr (.of_forall (funext fun _ => mul_comm ..))

lemma combine_pi {ι : Type} [Fintype ι] {f : Hy (Z → ι → ℝ)} {g : Hy (Z → ℝ)}
    (h : ∀ i, Quiet S (fun x => g x * f x i)) (j : (ι → ℝ) →L[ℝ] ℝ) :
    Quiet S (fun x => g x * j (f x)) := by
  have hq : Quiet S (fun x => g x • f x) := .pi h
  simpa only [map_smul, smul_eq_mul] using hq.cl j

namespace Duo
variable {d : Hy Z} {f g : Hy (Z → X)}

lemma congr (hf : Duo S d f) (eq : Ev (f = g)) : Duo S d g := fun i j =>
  (hf i j).congr (by filter_upwards [eq] with _ e; rw [e])

lemma cl (hf : Duo S d f) (L : X →L[ℝ] Y) : Duo S d (fun x => L (f x)) :=
  fun i j => hf (i.comp L) (j.comp L)

lemma pi {ι : Type} [Fintype ι] {f : Hy (Z → ι → ℝ)}
    (h : ∀ i j, Quiet S (fun x => f x i * f (x+d) j)) : Duo S d f := fun i j =>
  combine_pi (fun n => swap (combine_pi (fun k => swap (h k n)) i)) j

theorem varying [FiniteDimensional ℝ X] (hf : Duo S d f)
    {a : Hy (Z → X →L[ℝ] Y)} (ha : Mild a) :
    Duo S d (fun x => a x (f x)) := fun i j =>
  (ha.translate d).combine (fun n => swap (ha.combine (fun k => swap (hf k n)) i)) j

end Duo

/-! ## A derivative

Pass moment control to first derivatives by a finite difference. We need stability
of the original moment also for simultaneously shifted tests; a one-wavelength margin
suffices. -/

def Probe.shift (p : Probe) (h : Hy Z) : Probe where
  z := p.z + h
  w := p.w + h
  v := p.v
  near := by simpa only [add_sub_add_right_eq_sub] using p.near
  short := p.short

def inset (S : Set Probe) : Set Probe :=
  {p | p ∈ S ∧ ∀ h : Hy Z, Ev (‖h‖ ≤ N⁻¹) → p.shift h ∈ S}

lemma inset_sub : inset S ⊆ S := fun _ h => h.1

namespace Difference

/-- Difference quotient at scaled time t. -/
def step (k : ℝ) (e : Z) (t : ℝ) := (t * k⁻¹) • e
def quot (k : ℝ) (e : Z) (t : ℝ) (g : Z → ℝ) (x : Z) :=
  t⁻¹ * (g (x + step k e t) - g x)

omit [Freq] in
lemma reads {g v : Z → ℝ} {k : ℝ} {e : Z} {x : Z}
    (h : ∀ s, HasDerivAt (fun a => g (x + step k e a)) (v (x + step k e s)) s)
    {t : ℝ} (ht : 0 < t) :
    ∃ s ∈ Set.Ioo 0 t, v (x + step k e s) = quot k e t g x := by
  simpa [quot, step, div_eq_inv_mul] using exists_hasDerivAt_eq_slope _ _ ht
    (fun s _ => (h s).continuousAt.continuousWithinAt) (fun s _ => h s)

omit [Freq] in
lemma scales {k : ℝ} (hk : k ≠ 0) {f : Z → X} (hf : Differentiable ℝ f)
    (L : X →L[ℝ] ℝ) (e x : Z) (s : ℝ) :
    HasDerivAt (fun a => L (k • f (x + step k e a)))
      (L (fderiv ℝ f (x + step k e s) e)) s := by
  have h : HasDerivAt (fun a => x + step k e a) (k⁻¹ • e) s := by
    simpa [step] using (((hasDerivAt_id' s).mul_const k⁻¹).smul_const e).const_add x
  have hs := ((hf _).hasFDerivAt.comp_hasDerivAt s h).const_smul k
  have hL := L.hasFDerivAt.comp_hasDerivAt s hs
  rw [map_smul (fderiv ℝ f _), smul_smul, mul_inv_cancel₀ hk, one_smul] at hL
  exact hL

omit [Freq] in
lemma contrast_quot (k : ℝ) (e : Z) (t : ℝ) (z w v : Z) {g : Z → ℝ} (hg : Continuous g) :
    contrast z w v (quot k e t g) = t⁻¹ *
      (contrast (z + step k e t) (w + step k e t) v g - contrast z w v g) := by
  unfold quot
  rw [contrast.mul, contrast.sub _ _ _ _ hg, contrast.shift]
  fun_prop

lemma tiny_step (e : Z) {t : Hy ℝ} (ht : t ≺ₛ 1) : N * ‖step N e t‖ ≺ₛ 1 := by
  simp only [step, norm_smul]
  ugrow [ht]

variable {g v : Hy (Z → ℝ)} {e : Z}

/-- For tiny t the finite difference recovers the derivative to tiny error. -/
lemma accurate (hv : Ripple 1 v)
    (h : Ev (∀ x s, HasDerivAt (fun a => g (x + step N e a)) (v (x + step N e s)) s))
    {t : Hy ℝ} (ht : t ≺ₛ 1) (hp : Ev (0 < t)) (x : Hy Z) :
    v x - quot N e t g x ≺ₛ 1 := by
  have hr : Ev (∃ s ∈ Set.Ioo 0 t, v (x + step N e s) = quot N e t g x) := by
    filter_upwards [h, hp] with i d ht using reads (d x) ht
  obtain ⟨s, hs⟩ := ev_exists.mp hr
  obtain ⟨hs, eq⟩ := ev_and.mp hs
  obtain ⟨pos, lt⟩ := ev_and.mp hs
  have tiny : s ≺ₛ 1 := by ugrow [pos, lt, ht]
  have var : ‖v x - v (x + step N e s)‖ ≺ₛ 1 := by
    apply tiny_variation hv.diff hv.deriv.val
    simpa using tiny_step e tiny
  have : Ev (v x - v (x + step N e s) = v x - quot N e t g x) :=
    eq.mono (congrArg _)
  ugrow [this, var]

lemma checks (hv : Ripple 1 v)
    (h : Ev (∀ x s, HasDerivAt (fun a => g (x + step N e a)) (v (x + step N e s)) s))
    (hg : Quiet S g) {p} (hp : p ∈ inset S) :
    p.checks v := by
  have hd (x : Hy Z) (hx : Ev (‖x‖ ≤ N⁻¹)) :
      contrast (p.z + x) (p.w + x) p.v g - contrast p.z p.w p.v g ≺ₛ 1 := by
    have shift : contrast (p.z + x) (p.w + x) p.v g ≺ₛ 1 := hg.tiny (p := p.shift x) (hp.2 x hx)
    have here : contrast p.z p.w p.v g ≺ₛ 1 := hg.tiny (p := p) hp.1
    ugrow [shift, here]
  obtain ⟨C, hC, pos, b⟩ := Budget.uniform_little subpow (fun x => ‖x‖ ≤ N⁻¹)
    (fun x => contrast (p.z+x) (p.w+x) p.v g - contrast p.z p.w p.v g)
    (fun _ => 1) fun x hx => (hd x hx).little
  let t : Hy ℝ := √C
  have ht : t ≺ₛ 1 := by unfold t; ugrow [hC]
  have tp : Ev (0 < t) := pos.mono Real.sqrt_pos_of_pos
  have short : Ev (‖step N e t‖ ≤ N⁻¹) := by ugrow [tiny_step e ht, Freq.huge.pos]
  -- Divide the uniform bound by t.
  have small : Ev (|contrast p.z p.w p.v (quot N e t g)| ≤ t) := by
    filter_upwards [short, b, tp, pos, hg.ripple.cont] with i sh bd tp Cp cg
    rw [contrast_quot _ _ _ _ _ _ cg, abs_mul, abs_of_pos (inv_pos.mpr tp),
      inv_mul_le_iff₀ tp, Real.mul_self_sqrt Cp.le]
    simpa using bd _ sh
  have q : p.checks (quot N e t g) := by
    unfold Probe.checks
    ugrow [small, ht]
  refine q.approx ?_ hv.cont fun x _ => accurate hv h ht tp x
  filter_upwards [hg.ripple.cont] with i cg
  unfold quot
  fun_prop

end Difference

theorem derivative {f : Hy (Z → X)} (hf : Ripple N⁻¹ f)
    (hq : Quiet S (fun x => N • f x)) (e : Z) :
    Quiet (inset S) (fun x => fderiv ℝ f x e) := by
  have r := hf.deriv_normal.cl (.apply ℝ X e)
  refine ⟨r, fun hp L => Difference.checks (e := e) (r.cl L) ?_ (hq.cl L) hp⟩
  filter_upwards [Freq.huge.pos, hf.diff] with i hn hd
  exact Difference.scales hn.ne' hd L e

lemma parts_quiet {f : Hy (Z → X)} (hf : Ripple N⁻¹ f)
    (hq : Quiet S (fun x => N • f x)) : Quiet (inset S) (parts f) :=
  .pi fun _ => derivative hf hq _

/-! ## From these tests to the quantitative Kernel estimates

Choose an intermediate segment scale, longer than one wavelength by a power, and
still short enough (including offsets) to use moment stability. K can be chosen
arbitrarily large within subpower costs. Error tolerance will be inverse-subpower;
thus any tiny contrast passes, with no further uniformization needed.
-/

def tests (σ : Hy ℝ) (d : Hy Z) : Set Probe :=
  {p | Short.Test σ p.z p.w p.v d}

def inside (σ : Hy ℝ) := inset (tests σ 0)

open Geometry Geometry.Kernel
local notation "G" => Z → Mat 4 4

/-- The observables for Kernel tests, extended globally. -/
structure Observable (σ : Hy ℝ) (D : Hy (Set Z)) (g g' O R : Hy G) : Prop where
  sub : Ev (D ⊆ domain)
  metric : Ev (∀ z ∈ D, O =ᶠ[𝓝 z] fun x => N • (g' x - g x))
  ric : Ev (Set.EqOn R (ricDiff g g') (interior D))
  quiet : Quiet (inside σ) O
  ric_quiet : Quiet (inside σ) R
  pair (d) : Duo (tests σ d) d O

namespace Extraction
local notation "Gauge" => Kernel.Scale

lemma tall : 1 ≺ₛ N := Freq.huge.one_strict

lemma log : Real.log N⁻¹ ≲ₛ 1 := by
  simp only [Real.log_inv]
  have h : Real.log N ≲ₛ 1 := Freq.huge.log_subpow
  ugrow [h]

variable {σ : Hy ℝ} {s : Hy Gauge}

structure Tune (σ : Hy ℝ) (s : Hy Gauge) : Prop where
  r : Ev (s.r = N⁻¹)
  σ_pos : Ev (0 < σ)
  η_pos : Ev (0 < s.η)
  long : N⁻¹ ≺ₛ s.η
  short : s.η ≺ₛ N⁻¹ ^ (0.99 : ℝ)
  offset : (N*s.η)^2 ≺ₛ σ
  k : s.K ≲ₛ 1
  e : 1 ≲ₛ s.e
  e_pos : Ev (0 < s.e)

lemma both {x y : Hy ℝ} (hx : 1 ≺ₛ x) (hy : 1 ≺ₛ y) :
    ∃ u : Hy ℝ, Ev (0 < u) ∧ 1 ≺ₛ u ∧ u ≺ₛ x ∧ u ≺ₛ y := by
  rcases subpow.total x y with h|h
  · exact ⟨√|x|, by ugrow [hx, h]⟩
  · exact ⟨√|y|, by ugrow [hy, h]⟩

lemma length (pos : Ev (0 < σ)) (large : 1 ≺ₛ σ) :
    ∃ η : Hy ℝ, Ev (0 < η) ∧ N⁻¹ ≺ₛ η ∧ η ≺ₛ N⁻¹ ^ (0.99 : ℝ) ∧
      (N*η)^2 ≺ₛ σ := by
  have hn := Freq.huge.pos
  have hx : 1 ≺ₛ N * (N⁻¹ ^ (0.99 : ℝ)) := by ugrow [tall, hn]
  have hy : 1 ≺ₛ √σ := by ugrow [pos, large]
  obtain ⟨u, p, l, a, b⟩ := both hx hy
  exact ⟨u/N, by ugrow [p, l, a, b, pos, hn]⟩

lemma choose (pos : Ev (0 < σ)) (large : 1 ≺ₛ σ)
    (m : ℕ) {K : Hy ℝ} (gt : Ev (1 < K)) (logK : Ev (|Real.log N⁻¹| ≤ K)) (k : K ≲ₛ 1) :
    ∃ s : Hy Gauge, Ev (s.K = K) ∧ Ev (s.Good m) ∧ Tune σ s := by
  obtain ⟨η, p, l, t, o⟩ := length pos large
  have km : K^m ≲ₛ 1 := by simpa using k.pow m
  have kp : Ev (0 < K^m) := gt.mono fun h => pow_pos (zero_lt_one.trans h) _
  have e : 1 ≲ₛ (2*K^m)⁻¹ := by ugrow [km, kp]
  have ep : Ev (0 < (2*K^m)⁻¹) := by ugrow [kp]
  refine ⟨⟨N⁻¹, η, K, (2*K^m)⁻¹⟩, .of_forall rfl, ?_, .mk (.of_forall rfl) pos p l t o k e ep⟩
  have lt : Ev (N⁻¹ * K^m < η) := by ugrow [km, l, p]
  have sh : Ev (η ≤ N⁻¹ ^ (0.99 : ℝ)) := by ugrow [t, Freq.huge.pos]
  filter_upwards [Freq.huge.one_lt, gt, logK, ep, lt, sh, kp] with i n g log ep lt sh kp
  refine ⟨g, inv_pos.mpr (zero_lt_one.trans n), inv_lt_one_of_one_lt₀ n, log, lt, sh, ep, ?_⟩
  exact (inv_mul_lt_iff₀ (mul_pos (by norm_num) kp)).mpr (by linarith)

namespace Tune
variable (h : Tune σ s)
include h

lemma tiny : s.η ≺ₛ 1 := by ugrow [h.short, tall, Freq.huge.pos]

lemma shift : s.shiftRadius ≺ₛ N ^ (-0.05 : ℝ) := by
  unfold Kernel.Scale.shiftRadius
  ugrow [h.r, tall, Freq.huge.pos]

lemma shift_tiny : s.shiftRadius ≺ₛ 1 := by ugrow [h.shift, tall, Freq.huge.pos]

lemma pair_tiny : s.pairRadius ≺ₛ 1 := by
  unfold Kernel.Scale.pairRadius
  ugrow [h.short, h.r, tall, Freq.huge.pos]

lemma reach : s.reach ≺ₛ 1 := by
  unfold Kernel.Scale.reach
  ugrow [h.pair_tiny, h.shift_tiny, h.tiny]

lemma gap {τ : Hy ℝ} (pos : Ev (0 < τ)) (b : 1 ≲ₛ τ) : Ev (s.reach * s.K ^ 2 ≤ τ) := by
  ugrow [h.reach, h.k, pos, b]

lemma wavelength : Ev (N⁻¹ ≤ s.pairRadius) := by
  unfold Kernel.Scale.pairRadius
  ugrow [h.r, h.long, Freq.huge.pos]

lemma radius {d : Hy Z} (hd : Ev (‖d‖ ≤ s.pairRadius)) :
    Ev (N * ‖d‖ ≤ σ) := by
  unfold Kernel.Scale.pairRadius at hd
  ugrow [hd, h.r, h.σ_pos, h.offset, Freq.huge.pos]

end Tune

/-- Coverage, with room to spare. -/
structure Covered (s : Gauge) (D : Set Z) (z : Z) : Prop where
  η_pos : 0 < s.η
  shift_pos : 0 < s.shiftRadius
  pair_pos : 0 < s.pairRadius
  sub : D ⊆ domain
  cover : Metric.closedBall z (20*s.reach) ⊆ D

namespace Covered
omit [Freq]
variable {a : Gauge} {D : Set Z} {z : Z} (c : Covered a D z)
include c

lemma pair : a.pairRadius ≤ a.reach := by
  unfold Kernel.Scale.reach
  linarith [c.η_pos, c.shift_pos]

lemma point {x d : Z} (hx : dist x z ≤ a.reach) (hd : ‖d‖ ≤ a.pairRadius) :
    x + d ∈ interior D := by
  have op := Metric.isOpen_ball (x := z) (ε := 20*a.reach)
  apply interior_maximal (Metric.ball_subset_closedBall.trans c.cover) op
  rw [Metric.mem_ball]
  refine lt_of_le_of_lt (dist_triangle _ x _) ?_
  rw [dist_eq_norm, add_sub_cancel_left]
  linarith [c.pair, c.pair_pos]

lemma inside {x : Z} (hx : dist x z ≤ a.reach) : x ∈ interior D := by
  simpa using c.point hx (d := 0) (by simpa using c.pair_pos.le)

lemma center : z ∈ interior D := c.inside (by simpa using c.pair_pos.le.trans c.pair)

lemma segment {x v : Z} (hx : dist x z ≤ a.shiftRadius) (hv : ‖v‖ ≤ 2*a.η)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    dist (x + t • v) z ≤ a.reach := by
  refine (dist_triangle _ x _).trans ?_
  rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1]
  unfold Kernel.Scale.reach
  linarith [mul_le_of_le_one_left (norm_nonneg v) ht.2, c.pair_pos]

lemma shift {x v d : Z} (hx : dist x z ≤ a.shiftRadius) (hv : ‖v‖ ≤ 2*a.η)
    (hd : ‖d‖ ≤ a.pairRadius) : legal (x+d) v := by
  intro t ht
  rw [add_right_comm]
  exact c.sub (interior_subset (c.point (c.segment hx hv ht) hd))

lemma plain {x v : Z} (hx : dist x z ≤ a.shiftRadius) (hv : ‖v‖ ≤ 2*a.η) :
    legal x v := fun _ ht => c.sub (interior_subset (c.inside (c.segment hx hv ht)))

lemma read {f g : Z → ℝ} (eq : ∀ x, dist x z ≤ a.reach → f x = g x)
    {x v : Z} (hx : dist x z ≤ a.shiftRadius) (hv : ‖a.η • v‖ ≤ 2*a.η) :
    Kernel.mean a g v x = avg f x (a.η • v) := by
  unfold Kernel.mean avg
  simp only [mul_smul]
  apply intervalIntegral.integral_congr
  rw [Set.uIcc_of_le zero_le_one]
  exact fun _ ht => (eq _ (c.segment hx hv ht)).symm

lemma self : dist z z ≤ a.shiftRadius := by simpa using c.shift_pos.le

end Covered

/-- Probe qualifies for pair moments for all offsets up to the pair radius.
In particular for first moments, even with wavelength margin. -/
def full (σ : Hy ℝ) (s : Hy Gauge) (p : Probe) : Prop :=
  ∀ d : Hy Z, Ev (‖d‖ ≤ s.pairRadius) → p ∈ tests σ d

variable {D : Hy (Set Z)}

namespace Tune
variable (h : Tune σ s)
include h

lemma inset_of_full {p} (hp : full σ s p) : p ∈ inside σ := by
  have e : Ev (‖(0 : Z)‖ ≤ s.pairRadius) := by
    filter_upwards [h.wavelength, Freq.huge.pos] with i b n
    simpa using (inv_pos.mpr n).le.trans b
  refine ⟨hp _ e, fun x hx => ?_⟩
  have hx' : Ev (‖x‖ ≤ s.pairRadius) := by
    filter_upwards [hx, h.wavelength] with i a b using a.trans b
  have t : Short.Test σ p.z p.w p.v x := hp x hx'
  change Short.Test σ (p.z+x) (p.w+x) p.v 0
  refine ⟨t.long, t.len, h.radius e, ?_, t.here', t.there', ?_, ?_⟩
  · simpa only [add_sub_add_right_eq_sub] using t.near
  · simpa using t.here'
  · simpa using t.there'

variable {z : Hy Z} (c : Ev (Covered s D z))
include c

lemma qualify {f : Hy (Z → ℝ)} (hf : ∀ p, full σ s p → p.checks f)
    {w v : Hy Z} (hw : Ev (dist w z ≤ s.shiftRadius))
    (lo : Ev (s.η ≤ ‖v‖)) (hi : Ev (‖v‖ ≤ 2*s.η)) :
    Ev (|contrast z w v f| < s.e) := by
  have hn := Freq.huge.pos
  have same : Ev (dist z z ≤ s.shiftRadius) := c.mono Covered.self
  have abs : Ev (‖w-z‖ ≤ s.shiftRadius) := by simpa only [dist_eq_norm] using hw
  have small : contrast z w v f ≺ₛ 1 := by
    apply hf ⟨z, w, v, by ugrow [abs, h.shift_tiny], by ugrow [hi, h.tiny]⟩
    intro d hd
    change Short.Test σ z w v d
    refine ⟨?_, ?_, h.radius hd, ?_, ?_, ?_, ?_, ?_⟩
    · ugrow [hn, lo, h.long, h.η_pos]
    · ugrow [hn, hi, h.σ_pos, h.offset, h.long]
    · ugrow [abs, h.shift, hn]
    · filter_upwards [c, same, hi] with i r a b using r.plain a b
    · filter_upwards [c, hw, hi] with i r a b using r.plain a b
    · filter_upwards [c, same, hi, hd] with i r a b e using r.shift a b e
    · filter_upwards [c, hw, hi, hd] with i r a b e using r.shift a b e
  ugrow [small, h.e, h.e_pos]

lemma stable {f g : Hy (Z → ℝ)} (hf : ∀ p, full σ s p → p.checks f)
    (eq : Ev (∀ x, dist x z ≤ s.reach → f x = g x)) :
    Ev (Kernel.Stable s z g) := by
  unfold Kernel.Stable
  rw [ev_forall]
  intro v
  rw [ev_forall]
  intro u
  rw [ev_imp]
  intro hl
  rw [ev_imp]
  intro hv
  rw [ev_imp]
  intro hu
  have lo : Ev (s.η ≤ ‖s.η • v‖) := by
    simp only [norm_smul]; ugrow [hl]
  have hi : Ev (‖s.η • v‖ ≤ 2*s.η) := by
    simp only [norm_smul]; ugrow [hv, h.η_pos]
  have hw : Ev (dist (z+u) z ≤ s.shiftRadius) := by
    simpa only [dist_eq_norm, add_sub_cancel_left] using hu
  filter_upwards [h.qualify c hf hw lo hi, c, eq, hw, hi] with i pass r e w b
  rw [r.read e w b, r.read e r.self b]
  exact pass

def jetCost (r : ℝ) (f : G) (x : Z) :=
  jnorm 50 (fun y => f (x + r • y)) 0

def entry (i j : Fin 4) : Mat 4 4 →L[ℝ] ℝ :=
  (Matrix.entryLinearMap ℝ ℝ i j).toContinuousLinearMap

omit c h [Freq] in
lemma many {P : Hy (Fin 4 → Prop)} (h : ∀ i : Fin 4, Ev (P i)) :
    Ev (∀ i, P i) :=
  eventually_all.mpr h

lemma single {f g : Hy G} (hf : Quiet (inside σ) f)
    (eq : Ev (Set.EqOn f g (interior D)))
    (cost : Ev (jetCost N⁻¹ f z < s.K)) :
    Ev (Single s z g) := by
  have st : Ev (∀ i j, Kernel.Stable s z (fun x => g x i j)) := by
    refine many fun i => many fun j => ?_
    refine h.stable c (fun p hp => hf.checks (h.inset_of_full hp) (entry i j)) ?_
    filter_upwards [c, eq] with k r e x hx
    exact congrArg (entry i j) (e (r.inside hx))
  filter_upwards [st, c, eq, cost, h.r] with k s' r e cheap eq
  refine ⟨?_, s'⟩
  rw [eq]
  refine lt_of_eq_of_lt (jnorm_congr ?_) cheap
  have germ : g =ᶠ[𝓝 z] f := by
    filter_upwards [isOpen_interior.mem_nhds r.center] with x hx using (e hx).symm
  have tend : Tendsto (fun y => z + N⁻¹ • y) (𝓝 0) (𝓝 z) := by
    simpa using (show ContinuousAt (fun y => z + N⁻¹ • y) 0 from by fun_prop).tendsto
  exact germ.comp_tendsto tend

lemma pair {f g : Hy G}
    (hf : ∀ d, Duo (tests σ d) d f) (eq : Ev (Set.EqOn f g (interior D))) :
    Ev (∀ d : Z, ‖d‖ ≤ s.pairRadius → ∀ i j k l, Kernel.Stable s z
      (fun x => g x i j * g (x+d) k l)) := by
  rw [ev_forall]
  intro d
  rw [ev_imp]
  intro hd
  refine many fun i => many fun j => many fun k => many fun l => ?_
  have q : Quiet (tests σ d) (fun x => f x i j * f (x+d) k l) :=
    hf d (entry i j) (entry k l)
  refine h.stable c (fun p hp => q.tiny (hp d hd)) ?_
  filter_upwards [c, eq, hd] with a r e hd x hx
  rw [e (r.inside hx), e (r.point hx hd)]

lemma pass {g g' O R : Hy G} (o : Observable σ D g g' O R)
    (a : Ev (jetCost N⁻¹ O z < s.K)) (b : Ev (jetCost N⁻¹ R z < s.K)) :
    Ev (Kernel.Test s g g' z) := by
  have eq : Ev (Set.EqOn O (osc s g g') (interior D)) := by
    filter_upwards [o.metric, h.r] with i m r x hx
    rw [Kernel.osc, r, inv_inv]
    exact (m x (interior_subset hx)).self_of_nhds
  filter_upwards [h.single c o.quiet eq a, h.single c o.ric_quiet o.ric b,
    h.pair c o.pair eq] with i A B C using ⟨A, B, C⟩

end Tune

open Tune

variable {g g' O R : Hy G}

def coarseCost (r : ℝ) (f : G) (x : Z) := ‖fderiv ℝ (fun y => r • f y) x‖

lemma jet_cost {f : Hy G} (hf : Ripple 1 f) (x : Hy Z) :
    jetCost N⁻¹ f x ≲ₛ 1 := (hf.jet x 50).bound

lemma coarse_cost {f : Hy G} (hf : Ripple 1 f) (x : Hy Z) :
    coarseCost N⁻¹ f x ≲ₛ 1 := by
  have h : Ripple N⁻¹ (fun y => N⁻¹ • f y) := by
    simpa only [mul_one] using hf.const_smul (.refl N⁻¹)
  exact h.deriv_normal.val x

lemma coarse (o : Observable σ D g g' O R)
    (cost : Ev (∀ x, coarseCost N⁻¹ O x < s.K)) :
    Ev (∀ x ∈ D, ‖fderiv ℝ (g' - g) x‖ ≤ s.K) := by
  filter_upwards [cost, o.metric, Freq.huge.pos] with i c m p x hx
  have germ : g' - g =ᶠ[𝓝 x] fun y => N⁻¹ • O y := by
    filter_upwards [m x hx] with y hy
    rw [hy]
    exact (inv_smul_smul₀ p.ne' _).symm
  rw [germ.fderiv_eq]
  exact (c x).le

lemma overload (o : Observable σ D g g' O R)
    {M : Hy ℝ} (hm : M ≲ₛ 1) :
    ∃ K : Hy ℝ, K ≲ₛ 1 ∧ Ev (1 < K) ∧ Ev (|Real.log N⁻¹| ≤ K) ∧ Ev (M < K) ∧
      Ev (∀ x, jetCost N⁻¹ O x < K ∧ jetCost N⁻¹ R x < K ∧ coarseCost N⁻¹ O x < K) := by
  let cost : Hy (Z → ℝ) := fun x =>
    2 + |M| + |Real.log N⁻¹| + |jetCost N⁻¹ O x| + |jetCost N⁻¹ R x| + |coarseCost N⁻¹ O x|
  have soft (x : Hy Z) : cost x ≲ₛ 1 := by
    unfold cost
    ugrow [hm, log, jet_cost o.quiet.ripple x, jet_cost o.ric_quiet.ripple x,
      coarse_cost o.quiet.ripple x]
  obtain ⟨K, hK, -, b⟩ := Budget.uniform subpow (fun _ => True) cost (fun _ => 1)
    (fun x _ => soft x)
  refine ⟨K, subpow.bound_one.mpr hK, ?_⟩
  rw [← ev_and, ← ev_and, ← ev_and]
  filter_upwards [b] with i bound
  have each (a b c d e k : ℝ)
      (h : |2 + |a| + |b| + |c| + |d| + (|e|)| ≤ k * |1|) :
      1 < k ∧ |b| ≤ k ∧ a < k ∧ c < k ∧ d < k ∧ e < k := by
    rw [abs_one, mul_one] at h
    have := (le_abs_self _).trans h
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      linarith only [this, abs_nonneg a, abs_nonneg b, abs_nonneg c, abs_nonneg d, abs_nonneg e,
        le_abs_self a, le_abs_self c, le_abs_self d, le_abs_self e]
  unfold cost at bound
  obtain ⟨p, l, m, -⟩ := each _ _ _ _ _ _ (bound 0 trivial)
  exact ⟨p, l, m, fun x => (each _ _ _ _ _ _ (bound x trivial)).2.2.2⟩

/-- Obtain coarse and Kernel tests. -/
theorem extract (pos : Ev (0 < σ)) (large : 1 ≺ₛ σ) (o : Observable σ D g g' O R)
    (m : ℕ) {M τ : Hy ℝ} (hm : M ≲ₛ 1) (ht : 1 ≲ₛ τ) (tp : Ev (0 < τ)) :
    Ev (∃ s : Gauge, s.Good m ∧ M < s.K ∧ s.reach * s.K ^ 2 ≤ τ ∧
      (∀ x ∈ D, ‖fderiv ℝ (g' - g) x‖ ≤ s.K) ∧
      ∀ z, Metric.closedBall z (20*s.reach) ⊆ D → Kernel.Test s g g' z) := by
  obtain ⟨K, k, gt, l, mK, b⟩ := overload o hm
  obtain ⟨s, e, good, h⟩ := choose pos large m gt l k
  have cost : Ev (∀ x, coarseCost N⁻¹ O x < s.K) := by
    filter_upwards [b, e] with i b e x; rw [e]; exact (b x).2.2
  have tests : Ev (∀ z, Metric.closedBall z (20*s.reach) ⊆ D → Kernel.Test s g g' z) := by
    rw [ev_forall]
    intro z
    rw [ev_imp]
    intro cover
    have c : Ev (Covered s D z) := by
      filter_upwards [good, o.sub, cover] with i g sub cov using
        ⟨g.η_pos, g.shiftRadius_pos, g.pairRadius_pos, sub, cov⟩
    apply h.pass c o
    · filter_upwards [b, e] with i b e; rw [e]; exact (b z).1
    · filter_upwards [b, e] with i b e; rw [e]; exact (b z).2.1
  filter_upwards [good, e, mK, h.gap tp ht, coarse o cost, tests]
    with i g e mk a b t using ⟨s, g, e.symm ▸ mk, a, b, t⟩

end Extraction

open DeckStat

/-- Returning from observables. -/
theorem Recovered.back [Later]
    {s : Hy Scene} {f : Hy Slab} {δ : Hy ℝ} {b : Hy Slab.Bottom}
    (r : Recovered s f δ b)
    {σ : Hy ℝ} (pos : Ev (0 < σ)) (large : 1 ≺ₛ σ)
    {O R : Hy G} (o : Observable σ f.guard f.g s.g O R)
    (k m : ℕ) (M τ : Hy ℝ) (hm : Std 2 M) (ht : Std 2 τ) (tp : Ev (0 < τ)) :
    Ev (∃ a : Kernel.Scale, a.Good m ∧ M < a.K ∧ a.reach * a.K ^ 2 ≤ τ ∧
      ∃ u, f.Back b k τ a u) := by
  have fit := r.aligned.mono fun h => h.fit
  have close := r.controlled.close fit ht tp
  have t : 1 ≲ₛ τ := by ugrow [tp, (ht.map (·⁻¹)).level_bound.mono sharp_le]
  have scales := Extraction.extract pos large o m (hm.level_bound.mono sharp_le) t tp
  filter_upwards [r.ready k, r.aligned, r.eqn, r.norm, close, scales]
    with i ready al eqn norm cl ex
  obtain ⟨a, g, gt, gap, c, test⟩ := ex
  refine ⟨a, g, gt, gap, s.u, al.start.init, fun hz => ?_, eqn _, norm _,
    fun hz => cl.lowI (al.slab.sub hz),
    fun hz => cl.lowU (al.slab.sub hz), c _, test _⟩
  exact (ready.u_reg.mono le_self_add).cd (al.slab.sub hz)

end

open DeckStat

/-! ## Geometric readout -/

namespace Scene

def baseG (d : Backdrop) := metric d.cof

def polar (p : Plate) (l : Low) :=
  l.cofᵀ * eta 4 * front p + (back p)ᵀ * eta 4 * l.cof

lemma polar_bi : Bi polar where
  left l := plin% (fun p => polar p l)
  right p := plin% (polar p)

lemma polar_eqn (d : Backdrop) (l : Low) :
    polar (d,l) l = metric (front (d,l)) - baseG d := by
  unfold polar front back baseG metric pull
  simp only [Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add]
  abel

def tone (p : Plate) : RicReader.Low := (p.1.bg.I + p.2.I, p.1.bg.A + p.2.U)

def reader (p : Plate) := RicReader.ric (tone p)

lemma reader_cd (d : Backdrop) (hd : d.Regular) :
    ContDiffAt ℝ ∞ reader (d,0) := by
  apply ContDiffAt.comp _ (RicReader.cd_ric _ ?_) (by poly_fam)
  change (front (d,0)).det ≠ 0
  rw [front₀]; exact hd.frame.det

variable (s : Scene)

def background (z : Z) := baseG (s.c.base z)

/-- Extended normalized metric difference. -/
def wave (k : ℝ) (z : Z) := polar_bi.cl (s.plate z) (k • s.l z)

def notes (z : Z) : RicReader.High :=
  (1, (s.u z).a, parts (fun y => (s.u y).U) z)

/-- Extended Ricci difference. -/
def curvature (z : Z) :=
  reader (s.plate z) (s.notes z) - Coord.ricci s.background z

lemma wave_eqn (k : ℝ) (z : Z) :
    s.wave k z = k • (s.g z - s.background z) := by
  rw [wave, map_smul]
  exact congrArg _ (polar_eqn _ _)

lemma cap_metric : (CEFE.cap (raw s.u)).g = s.g := by
  funext z
  exact congrArg metric (Split.raw_cof _ _)

namespace Aligned

variable {s} {f : Slab} {δ : ℝ} {b : Slab.Bottom} (a : s.Aligned f δ b)
include a

lemma bg_germ {z} (hz : z ∈ f.guard) : s.background =ᶠ[𝓝 z] f.g :=
  (a.fit.bg (a.slab.sub hz)).mono fun _ e => congrArg Raw.metric e

lemma wave_metric (k : ℝ) :
    ∀ z ∈ f.guard, s.wave k =ᶠ[𝓝 z] fun x => k • (s.g x - f.g x) :=
  fun _ hz => (a.bg_germ hz).mono fun _ e => by rw [wave_eqn, e]

lemma curvature_ric [Cartan.GeometryAPI] [BridgeAPI] [DivAPI]
    (r : s.Ready 2)
    (eqn : ∀ z ∈ f.guard, resAt s.u z 0 = 0)
    (norm : ∀ z ∈ f.guard, (s.u z).I.dot (s.u z).I = 0) :
    Set.EqOn s.curvature (Geometry.Kernel.ricDiff f.g s.g) (interior f.guard) := by
  have cd : ∀ z ∈ f.guard, ContDiffAt ℝ 3 s.u z := fun _ h => r.u_reg.cd (a.slab.sub h)
  have he : ∀ z ∈ f.guard, Exact (raw s.u) 0 z 0 := by
    intro z hz
    refine ⟨?_, norm _ hz, ?_⟩
    · rw [raw, Split.raw_cof]
      exact (r.frame (a.slab.sub hz)).det
    · exact (unsplit_zero ((cd z hz).of_le (by decide))
        ((cd z hz).snd.snd.snd.of_le (by decide)) _).mpr (eqn _ hz)
  intro z hz
  have h := interior_subset hz
  have ric := RicReader.read_ric (cd z h) (mem_of_superset (mem_interior_iff_mem_nhds.mp hz) he)
  rw [cap_metric] at ric
  exact congrArg₂ (· - ·) ric.symm (Coord.ricci_congr (a.bg_germ h))

end Aligned

end Scene

/-! ## Moment stability on geometry -/

section

variable {a : Budget} {z : Hy Z}

lemma jet_mul {f g : Hy (Z → ℝ)} (hf : AllJetAt a 1 f z) (hg : AllJetAt a 1 g z) :
    AllJetAt a 1 (fun x => f x * g x) z := by simpa only [one_mul] using hf.mul hg

lemma jet_ric {g : Hy (Z → Mat 4 4)} (h : AllJetAt a 1 g z)
    (i : AllJetAt a 1 (fun x => (g x)⁻¹) z) :
    AllJetAt a 1 (Coord.ricci g) z := by
  have c : AllJetAt a 1 (Coord.christ g) z := by
    refine .pi fun _ => .pi fun _ => .pi fun _ => jet_mul (.const (.const _))
      (.sum fun _ _ => jet_mul ((i.apply _).apply _) (.sub (.add ?_ ?_) ?_))
    all_goals exact ((h.pd _).apply _).apply _
  refine .pi fun j => .pi fun l => ?_
  change AllJetAt a 1 (fun x => ∑ k, Coord.riemannUp g x k j k l) z
  refine .sum fun _ _ => ?_
  unfold Coord.riemannUp
  refine .add (.sub ?_ ?_) (.sum fun _ _ => .sub (jet_mul ?_ ?_) (jet_mul ?_ ?_))
  · exact (((c.pd _).apply _).apply _).apply _
  · exact (((c.pd _).apply _).apply _).apply _
  all_goals exact ((c.apply _).apply _).apply _

end

section
variable [Freq]

/-- Moment information expected from the analytic slots. -/
structure Music (σ : Hy ℝ) (s : Hy Scene) : Prop where
  low : Quiet (tests σ 0) (fun x => N • s.l x)
  high : Quiet (tests σ 0) s.h
  pair (d) : Duo (tests σ d) d (fun x => N • s.l x)

namespace Scene.Controlled
open SmoothBranching.Extensions

variable [Later] {s : Hy Scene} (h : Controlled s)
include h
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

lemma soft_base (z : Hy Z) : AllJetAt subpow 1 s.c.base z := (h.base z).mono_budget sharp_le

lemma background_ric : Mild (Coord.ricci s.background) := by
  refine .of_jet fun z => ?_
  obtain ⟨d, hd, dz⟩ := h.macroBase z
  have cd : ContDiff ℝ ∞ baseG := by poly_fam
  have inv : Ev (ContDiffAt ℝ ∞ (fun b => (baseG b)⁻¹) d) :=
    hd.mono fun r => cd.contDiffAt.matrix_inv (det_pull_eta r.frame.det)
  refine AllJetAt.mono_budget (jet_ric ?_ ?_) sharp_le
  · exact (h.base z).comp_left (jet_std (g := baseG) dz (Eventually.of_forall fun _ => cd.contDiffAt))
  · exact (h.base z).comp_left (jet_std dz inv)

lemma plate_mild : Mild s.plate :=
  (Mild.of_jet h.soft_base).prod (.of_low h.low)

lemma reader_mild : Mild (fun z => reader (s.plate z)) := by
  apply h.plate_mild.map
  intro z
  obtain ⟨d, hd, dz⟩ := h.around z
  exact (jet_std dz (hd.mono (reader_cd _))).mono_budget sharp_le

variable {σ : Hy ℝ} (m : Music σ s)
include m

lemma gradient (a : Backdrop →L[ℝ] X) (l : Low →L[ℝ] X) :
    Quiet (inside σ) (parts (fun x => a (s.c.base x) + l (s.l x))) := by
  have mild : Mild (parts (fun x => a (s.c.base x))) :=
    .of_jet fun z => .pi fun i => ((h.soft_base z).map a).pd i
  have low : Quiet (tests σ 0) (fun x => N • l (s.l x)) :=
    (m.low.cl l).congr (Eventually.of_forall fun _ => funext fun _ => map_smul l _ _)
  refine (mild.quiet.add (parts_quiet (h.low.cl l) low)).congr ?_
  filter_upwards [(h.back_ripple.cl a).diff, (h.low.cl l).diff] with _ u v
  exact funext fun x => funext fun _ => (pd_add (u x) (v x)).symm

lemma notes_quiet : Quiet (inside σ) s.notes := by
  have qa : Quiet (inside σ) (fun x => (s.u x).a) :=
    (Quiet.const 0).add ((m.high.mono inset_sub).lin (plin% HighFields.a))
  exact (Quiet.const 1).prod (qa.prod (h.gradient m
    (Lin.cl (plin% (fun d : Backdrop => d.bg.A))) (Lin.cl (plin% Low.U))))

lemma curvature_quiet : Quiet (inside σ) s.curvature :=
  (h.reader_mild.varying (h.notes_quiet m)).sub h.background_ric.quiet

lemma wave_quiet : Quiet (inside σ) (s.wave N) :=
  (h.plate_mild.cl polar_bi.cl).varying (m.low.mono inset_sub)

lemma wave_pair (d) : Duo (tests σ d) d (s.wave N) :=
  (m.pair d).varying (h.plate_mild.cl polar_bi.cl)

end Scene.Controlled

theorem Recovered.observable [Later] [Cartan.GeometryAPI] [BridgeAPI] [DivAPI]
    {σ δ : Hy ℝ} {s : Hy Scene} {f : Hy Slab} {b : Hy Slab.Bottom}
    (r : Recovered s f δ b) (m : Music σ s) :
    Observable σ f.guard f.g s.g (s.wave N) s.curvature where
  sub := r.aligned.mono fun a => a.slab.sub
  metric := r.aligned.mono fun a => a.wave_metric _
  ric := by
    filter_upwards [r.aligned, r.ready 2, r.eqn, r.norm] with _ a hr e n
    exact a.curvature_ric hr e n
  quiet := r.controlled.wave_quiet m
  ric_quiet := r.controlled.curvature_quiet m
  pair := r.controlled.wave_pair m

/-! ## Getting the moments from an analytic solution -/

namespace Sound

def split : Z →L[ℝ] ℝ × V 3 :=
  (ContinuousLinearMap.proj 0).prod (.pi fun i => .proj i.succ)

variable {J : Type}

def track (S : Slot I J) (v : Path) (x : Z) (j : J) : ℝ :=
  (S.read (x 0) (v (x 0)) (sp x) j).re

variable [Fintype J] {g : Hy System} {v : Hy Path}

lemma track_ripple {S : Hy (Slot I J)} {m : ℝ} (hs : SlotGood m S) (hm : -1 ≤ m)
    (sol : RegularSolution g v) :
    Ripple (N ^ m) (track S v) where
  jet x := by
    have j := sol.jet hm hs.smooth (split x)
    have c : AllJetAt subpow 1 (fun y => split y) 0 :=
      (AllJetAt.id (.const _)).map _
    exact (c.comp_left j).map (.pi fun j => Complex.reCLM.comp (.proj j))

def low : (layout.L → ℝ) →L[ℝ] Low := coords.symm.toContinuousLinearMap

def high : (layout.U₀ → ℝ) →L[ℝ] HighFields :=
  (Lin.cl (plin% (fun x : In₀ => x.2.h))).comp coords.symm.toContinuousLinearMap

variable {r : Hy Reply} {c : Hy Canvas}

omit [Freq] in
lemma low_eq : Ev ((fun x => low (track g.L v x)) = (render r c g v).l) :=
  Eventually.of_forall fun _ => funext fun _ => (vreal_lo ..).symm

lemma low_scaled : Ev ((fun x => low (N • track g.L v x)) =
    (fun x => N • (render r c g v).l x)) :=
  Eventually.of_forall fun _ => funext fun _ => (map_smul low _ _).trans
    (congrArg _ (vreal_lo ..).symm)

omit [Freq] in
lemma high_eq : Ev ((fun x => high (track g.U₀ v x)) = (render r c g v).h) :=
  Eventually.of_forall fun _ => funext fun _ => (vreal_hi ..).symm

variable {σ : Hy ℝ} {f : Hy (Z → J → ℝ)}

lemma quiet (r : Ripple 1 f) (s : ∀ i, Short.Stable σ (fun x => f x i)) :
    Quiet (tests σ 0) f :=
  .pi fun i => .real (r.cl (.proj i)) (fun _ h => s i h)

lemma duo (r : Ripple 1 f) (s : ∀ i j, Short.Pair σ (fun x => f x i) (fun x => f x j)) (d) :
    Duo (tests σ d) d f :=
  .pi fun i j => .real ((r.cl (.proj i)).mul ((r.cl (.proj j)).translate d))
    (fun _ h => s i j h)

theorem decode (good : Good g) (sol : RegularSolution g v)
    (q : Short.Quality σ (g.readout N v)) :
    Resolution (render r c g v) ∧ Music σ (render r c g v) := by
  have l : Ripple N⁻¹ (track g.L v) := by
    simpa only [Real.rpow_neg_one] using track_ripple good.L le_rfl sol
  have h : Ripple 1 (track g.U₀ v) := by
    simpa only [Real.rpow_zero] using track_ripple good.U₀ (by norm_num) sol
  constructor
  · exact ⟨(l.cl low).congr low_eq, (h.cl high).congr high_eq⟩
  constructor
  · exact ((quiet l.normalized fun i => q.single (.inl i)).cl low).congr low_scaled
  · exact ((quiet h fun i => q.single (.inr i)).cl high).congr high_eq
  · exact fun d => ((duo l.normalized (fun i j => q.pair (.inl i) (.inl j)) d).cl low).congr low_scaled

end Sound

/-! ## Return -/

lemma hit_congr {q q' : Hy (MSym 3 I I)} (e : Ev (q = q'))
    {g : Family Dice} {w : Hy (FSeq 3 I)} {F : Family (Blocks I NoiseSlot)}
    (h : Hit q g w F) : Hit q' g w F :=
  { h with
    cov := by
      refine ⟨PairBd.congr h.cov.close ?_, PairBall.congr h.cov.cost ?_⟩
      all_goals filter_upwards [e] with _ he; rw [he] }

lemma card : ↑(Fintype.card NoiseSlot) ≲[poly] 1 := by
  refine Budget.Bound.trans (.of_le (Eventually.of_forall fun _ => Nat.cast_nonneg _) noise_card) ?_
  have n : N ≲[poly] 1 := Freq.huge.same_poly.1
  simpa using (Budget.Bound.const 3).mul (n.pow 12)

end

public theorem provideReturn
    [AuxAPI] [CompilerAPI] [RegularityAPI] [SlabAnalyticAPI]
    [Cartan.GeometryAPI] [BridgeAPI] [DivAPI] [MaxwellAPI] [EvolutionAPI]
    [Wave.FeedbackAPI] [QTAPI] [PDE.FinitePropagation] :
    ReturnAPI := by
  constructor
  intro _ _ f δ ℓ hf hδ fam hℓ a pr
  obtain ⟨r, c, law, valid, fit, model⟩ :=
    AuxAPI.make hf hδ fam hℓ pr.long pr.ink pr.paint
  obtain ⟨s, good, image, wt⟩ := CompilerAPI.compile law valid
  obtain ⟨q, hq, qm⟩ := model s good wt
  let := a.test
  refine (SlabAnalyticAPI.evolve good hq pr.seed card).mono ?_
  rintro g goodNoise b init ⟨p, hit⟩
  obtain ⟨u, hu, sol, moments⟩ := goodNoise p (shot (f ℓ) b)
    (Eventually.of_forall fun _ => vflipConj_shot ..)
    (hit_congr (qm.mono Eq.symm) hit)
  obtain ⟨v, ext, reg⟩ := RegularityAPI.extend good.coat sol
  obtain ⟨σ, pos, large, quality⟩ := moments.congrOn ext
  obtain ⟨res, music⟩ := Sound.decode (r := r) (c := c) good reg quality
  have slab := ((fam 1).and hℓ).mono fun ⟨d,j⟩ => d.good j
  have hv := (ext.and hu).mono fun ⟨e,i⟩ => (e (Set.left_mem_Icc.mpr zero_le_one)).trans i
  have recov := recover law valid hδ slab fit good image reg.toSolution (init 1) hv res
  exact recov.back pos large (recov.observable music)

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Stat.Rf.F.Post.provideReturn

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.F.Post

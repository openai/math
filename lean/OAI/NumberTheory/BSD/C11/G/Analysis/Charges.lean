module

public import OAI.NumberTheory.BSD.C11.G.Analysis.Compare
import OAI.NumberTheory.BSD.C11.F.Resolve.Fee
import OAI.NumberTheory.BSD.C11.F.Resolve.Energy
import Mathlib.MeasureTheory.Function.L2Space

set_option autoImplicit false

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.C11.G
open HeckeWeil.AR Paints MeasureTheory Filter Plane
open scoped RealInnerProductSpace Topology

namespace Charge

variable {Ω : Type*} [MeasurableSpace Ω]

/-- A scalar arises as an integral, tracking integrability. -/
structure Paid (μ : Measure Ω) (f : Ω → ℝ) (r : ℝ) : Prop where
  int : Integrable f μ
  eqn : ∫ z, f z ∂μ = r

namespace Paid
variable {μ : Measure Ω} {f g : Ω → ℝ} {r t : ℝ}

lemma add (hf : Paid μ f r) (hg : Paid μ g t) :
    Paid μ (fun z => f z + g z) (r + t) :=
  ⟨hf.int.add hg.int, by rw [integral_add hf.int hg.int, hf.eqn, hg.eqn]⟩

lemma sub (hf : Paid μ f r) (hg : Paid μ g t) :
    Paid μ (fun z => f z - g z) (r - t) :=
  ⟨hf.int.sub hg.int, by rw [integral_sub hf.int hg.int, hf.eqn, hg.eqn]⟩

lemma scale (hf : Paid μ f r) (a : ℝ) : Paid μ (fun z => a * f z) (a*r) :=
  ⟨hf.int.const_mul _, by rw [integral_const_mul, hf.eqn]⟩

lemma congr (hf : Paid μ f r) (h : ∀ z, f z = g z) : Paid μ g r := funext h ▸ hf

end Paid

/-- Product increment polynomial. -/
def inc (x y a b : ℝ) := a*y + b*x + a*b

lemma inc_diff (x y a b : ℝ) : inc x y a b = (x+a)*(y+b) - x*y := by
  unfold inc; ring

variable {ι : Type} [Fintype ι] {S : ι → Set Ω}

/-- Total of event charges, not assuming a partition yet. -/
def bump (S : ι → Set Ω) (a : ι → ℝ) (z : Ω) : ℝ :=
  ∑ k, (S k).indicator (fun _ => a k) z

omit [MeasurableSpace Ω] in
lemma bump_add (a b : ι → ℝ) (z : Ω) : bump S (a+b) z = bump S a z + bump S b z := by
  simp [bump, Set.indicator_add, Finset.sum_add_distrib]

lemma paid_bump (hS : ∀ i, MeasurableSet (S i)) {μ : Measure Ω}
    {f : Ω → ℝ} (hf : Integrable f μ) (a : ι → ℝ) :
    Paid μ (fun z => bump S a z * f z)
      (∑ k, a k * ∫ z in S k, f z ∂μ) := by
  simp_rw [bump, Finset.sum_mul, ← Set.indicator_mul_left]
  have hi k := (hf.const_mul (a k)).indicator (hS k)
  refine ⟨integrable_finsetSum _ fun k _ => hi k, ?_⟩
  rw [integral_finsetSum _ fun k _ => hi k]
  exact Finset.sum_congr rfl (fun k _ => by rw [integral_indicator (hS k), integral_const_mul])

lemma paid_simple (hS : ∀ i, MeasurableSet (S i)) (μ : Measure Ω) [IsFiniteMeasure μ]
    (a : ι → ℝ) :
    Paid μ (bump S a) (∑ k, a k * μ.real (S k)) := by
  simpa using paid_bump hS (integrable_const (μ := μ) 1) a

variable {β : Set.Ioc (0 : ℝ) 1} {L : Type*} [RankLat L]
  {D : PlaneDegree β L} {y : Label L Ω} {s : Ω → Plane}

def cuts (y : Label L Ω) (S : ι → Set Ω) (k : ι) := y.ev (S k)

lemma paid_two (hS : ∀ i, MeasurableSet (S i)) (y : Label L Ω) (a b : ι → ℝ) :
    Paid y.mass (fun z => bump S a z * bump S b z)
      (∑ k, ∑ l, a k * b l * len (cuts y S k ⊓ cuts y S l)) := by
  have h := paid_bump hS (paid_simple hS y.mass b).int a
  refine Eq.mp (congrArg _ ?_) h
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [(paid_simple hS (y.mass.restrict (S k)) b).eqn, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [measureReal_restrict_apply (hS l), Set.inter_comm, ← y.len_ev,
    y.ev_inter (hS l), ← mul_assoc]
  rfl

/-- Read swatch as plane test. -/
def read (X : (twoInk β).Swatch) (M : Plane) := ⟪X (), M⟫

lemma read_add (X : (twoInk β).Swatch) (M N : Plane) :
    read X (M+N) = read X M + read X N :=
  inner_add_right ..

section

variable (h : Renders D y s) (hi : Integrable s y.mass)
  (hS : ∀ i, MeasurableSet (S i))

include h hi hS

lemma paid_read (X : (twoInk β).Swatch) (a : ι → ℝ) :
    Paid y.mass (fun z => bump S a z * read X (s z))
      (∑ k, a k * (X ⬝ₘ D.d (cuts y S k))) := by
  have hm (T) : ∫ z in T, read X (s z) ∂y.mass = X ⬝ₘ D.d (y.ev T) := by
    rw [show X ⬝ₘ D.d _ = ⟪X (), D.dm (y.ev T)⟫ from sw_dot β (X ()) _, h.event hi]
    exact integral_inner hi.restrict _
  have hx : Integrable (fun z => read X (s z)) y.mass := hi.const_inner _
  simpa only [hm, cuts] using paid_bump hS hx a

/-- Euler 'pay' correction is a product increment, integrated. -/
lemma paid_pay (e : (twoInk β).Euler) (X Y : (twoInk β).Swatch) (a b : ι → ℝ) :
    Paid y.mass (fun z => inc (read X (s z)) (read Y (s z)) (bump S a z) (bump S b z))
      (D.pay e (bid X (cuts y S) a) (bid Y (cuts y S) b) - e X Y) := by
  rw [D.pay_bid, add_assoc (e X Y), add_assoc (e X Y), add_sub_cancel_left]
  exact ((paid_read h hi hS Y a).add (paid_read h hi hS X b)).add (paid_two hS y a b)

lemma paid_tax (X : (twoInk β).Swatch) (a : ι → ℝ) :
    Paid y.mass (fun z => inc (read X (s z)) (read X (s z)) (bump S a z) (bump S a z))
      (D.tax (bid X (cuts y S) a)) := by
  simpa only [Biform.zero_apply, sub_zero, MatrixDegree.tax] using paid_pay h hi hS 0 X X a a

omit hi in
lemma resolved_fee {X : (twoInk β).Swatch} (hX : 0 ≤ X) {a : ι → ℝ} (ha : 0 ≤ a) :
    ((D.view X).fee (cuts y S) a).Resolved y
      (fun z => read X (s z) + bump S a z) :=
  (h (X ()) (hX ())).fee hS ha

omit hi in
lemma paid_fee {X : (twoInk β).Swatch} (hX : 0 ≤ X) {a : ι → ℝ} (ha : 0 ≤ a) :
    Paid y.mass (fun z => read X (s z) + bump S a z)
      (((D.view X).fee (cuts y S) a).d ⊤) :=
  let g := resolved_fee h hS hX ha
  ⟨g.integrable, g.d_top.symm⟩

omit h hi hS in
lemma paid_const (y : Label L Ω) (u : ℝ) :
    Paid y.mass (fun _ => u) (u * len (⊤ : L)) :=
  ⟨integrable_const _, by rw [integral_const, smul_eq_mul, ← y.len_ev, y.ev_univ, mul_comm]⟩

/-- Shifted mixed pay-tax correction (both shifts the same). -/
lemma paid_correct (e : (twoInk β).Euler)
    {X Y : (twoInk β).Swatch} (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (Z : (twoInk β).Swatch) {a b : ι → ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (c : ι → ℝ) (u : ℝ) :
    Paid y.mass
      (fun z => inc (read X (s z)) (read Y (s z)) (bump S a z + u) (bump S b z + u)
        - β * inc (read Z (s z)) (read Z (s z)) (bump S c z) (bump S c z))
      (D.pay e (bid X (cuts y S) a) (bid Y (cuts y S) b)
        - β * D.tax (bid Z (cuts y S) c)
        + u * (((D.view Y).fee (cuts y S) b).d ⊤)
        + u * (((D.view X).fee (cuts y S) a).d ⊤)
        + u * u * len (⊤ : L)
        - e X Y) := by
  rw [add_sub_right_comm, add_sub_right_comm, add_sub_right_comm, sub_right_comm]
  have hpt := (paid_pay h hi hS e X Y a b).sub ((paid_tax h hi hS Z c).scale β)
  apply (((hpt.add ((paid_fee h hS hY hb).scale u)).add
    ((paid_fee h hS hX ha).scale u)).add (paid_const y (u*u))).congr
  intro z
  unfold inc
  ring

end

/-- One finite family of events for all three charges and offset.
Positivity by compensating any negative part by a global shift. -/
lemma realize (J : SimpleFunc Ω Plane) (x t w : Plane → ℝ) :
    ∃ (ι : Type) (_ : Fintype ι) (S : ι → Set Ω) (a b c : ι → ℝ) (u : ℝ),
      (∀ k, MeasurableSet (S k)) ∧ 0 ≤ a ∧ 0 ≤ b ∧ (∀ k, c k ^ 2 ≤ a k * b k) ∧
      (∀ z, bump S a z + u = x (J z)) ∧
      (∀ z, bump S b z + u = t (J z)) ∧
      (∀ z, bump S c z = w (J z)) := by
  let S (k : J.range) : Set Ω := J ⁻¹' {k.1}
  have at_fiber (p : Plane → ℝ) (z : Ω) : bump S (fun k => p k.1) z = p (J z) := by
    let k : J.range := ⟨_, J.mem_range_self z⟩
    unfold bump
    rw [Finset.sum_eq_single_of_mem k (Finset.mem_univ _)]
    · exact Set.indicator_of_mem (show z ∈ S k from rfl) _
    · intro l _ hl
      exact Set.indicator_of_notMem (fun h => hl (Subtype.ext (Eq.symm h))) _
  obtain ⟨u, hu⟩ := (Set.finite_range
    (fun k : J.range => min (x k.1 - |w k.1|) (t k.1 - |w k.1|))).bddBelow
  have h (k : J.range) : |w k.1| ≤ x k.1 - u ∧ |w k.1| ≤ t k.1 - u := by
    obtain ⟨h,k⟩ := le_min_iff.mp (hu (Set.mem_range_self k))
    exact ⟨le_sub_comm.mp h, le_sub_comm.mp k⟩
  have shifted (p : Plane → ℝ) (z : Ω) :
      bump S (fun k => p k.1 - u) z + u = p (J z) :=
    (congrArg (· + u) (at_fiber (fun M => p M - u) z)).trans (sub_add_cancel _ _)
  refine ⟨J.range, inferInstance, S, (fun k => x k.1 - u), (fun k => t k.1 - u),
    (fun k => w k.1), u, (fun k => J.measurableSet_fiber _),
    (fun k => (abs_nonneg _).trans (h k).1), (fun k => (abs_nonneg _).trans (h k).2),
    ?_, shifted x, shifted t, at_fiber w⟩
  intro k
  rw [← sq_abs, sq]
  exact mul_le_mul (h k).1 (h k).2 (abs_nonneg _) ((abs_nonneg _).trans (h k).1)

lemma shift_energy (h : Renders D y s)
    (hS : ∀ i, MeasurableSet (S i)) (J : SimpleFunc Ω Plane)
    {X Y : (twoInk β).Swatch} (hX : 0 ≤ X) (hY : 0 ≤ Y)
    {a b : ι → ℝ} {u : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hx : ∀ z, bump S a z + u = read X (J z))
    (ht : ∀ z, bump S b z + u = read Y (J z)) :
    (((D.view (X+Y)).fee (cuts y S) (a+b)).shift (u+u)).energy =
      (∫ z, read (X+Y) (s z + J z)^2 ∂y.mass) / 2 := by
  apply Degree.Resolved.energy_eq
  refine ((resolved_fee h hS (add_nonneg hX hY) (add_nonneg ha hb)).shift (u+u)).congr ?_
  refine .of_forall fun z => ?_
  have r : read (X+Y) (J z) = read X (J z) + read Y (J z) := inner_add_left ..
  dsimp only
  rw [bump_add, read_add, r, ← hx, ← ht]
  abel

def correction (X Y Z : (twoInk β).Swatch) (M N : Plane) : ℝ :=
  inc (read X M) (read Y M) (read X N) (read Y N) -
    β * inc (read Z M) (read Z M) (read Z N) (read Z N)

lemma mix_bound {e : (twoInk β).Euler} (h : Renders D y s)
    (hi : Integrable s y.mass)
    (p q : Fin 2 → ℝ) (hm : D.Mixed e () p q) (J : SimpleFunc Ω Plane) :
    let X := (twoInk β).probe () p
    let Y := (twoInk β).probe () q
    let Z := (twoInk β).mix () p q
    e X Y + (∫ z, correction X Y Z (s z) (J z) ∂y.mass) ≤
      (∫ z, read (X+Y) (s z + J z)^2 ∂y.mass) / 2 := by
  intro X Y Z
  obtain ⟨ι, _, S, a, b, c, u, hS, ha, hb, hc, hx, ht, hw⟩ :=
    realize J (read X) (read Y) (read Z)
  have hX : 0 ≤ X := Paint.probe_nonneg _ _ _
  have hY : 0 ≤ Y := Paint.probe_nonneg _ _ _
  have paid := (paid_correct h hi hS e hX hY Z ha hb c u).eqn
  simp_rw [hx, ht, hw] at paid
  unfold correction
  rw [paid, add_sub_cancel, ← shift_energy h hS J hX hY ha hb hx ht]
  exact hm (V := cuts y S) (fun _ => h.reg _) ha hb hc u u

end Charge

/-! ### Taking the axis probes whose sum is A -/

namespace Charge

def weight (f : Bool) (k : Fin 2) := if k = i f then (1:ℝ) else b

lemma wt_prod (f) : weight f 0 * weight f 1 = b := by cases f <;> simp [weight]

def vec (f : Bool) (k : Fin 2) : Fin 2 → ℝ :=
  weight f k • Pi.single k 1

variable (β : Set.Ioc (0 : ℝ) 1) (f : Bool)

def diag (k : Fin 2) := (twoInk β).probe () (vec f k)
def off := (twoInk β).mix () (vec f 0) (vec f 1)

lemma diag_eq (k) : diag β f k = (weight f k)^2 • sw β (basis k) := by
  rw [diag, vec, Paint.probe_smul, sw_basis]

lemma diag_add : diag β f 0 + diag β f 1 = sw β (A f) := by
  cases f
  · simp [diag_eq, weight, A]
  · rw [add_comm]
    simp [diag_eq, weight, A]

lemma e_diag (e : (twoInk β).Euler) :
    e (diag β f 0) (diag β f 1) =
      b^2 * e (sw β (basis 0)) (sw β (basis 1)) := by
  rw [diag_eq, diag_eq, Biform.smul_left, Biform.smul_right,
    ← mul_assoc, ← mul_pow, wt_prod]

lemma read_diag (k) (M : Plane) :
    read (diag β f k) M = (weight f k)^2 * M k k := by
  rw [read, diag_eq, Pi.smul_apply, sw_apply, real_inner_smul_left _ M, inner_basis]

lemma read_dot (X : (twoInk β).Swatch) (M : Plane) :
    read X M = X ⬝ₘ sw β M := by
  have h := sw_dot β (X ()) (sw β M)
  rw [sw_eta, sw_apply] at h
  exact h.symm

lemma read_off (M : Plane) : read (off β f) M = b * M 0 1 := by
  rw [read_dot, off, vec, vec, Paint.mix_smul_left, Paint.mix_smul_right,
    Paint.dot_smul_left, Paint.dot_smul_left, ← mul_assoc, wt_prod, Paint.mix_dot]
  simp

lemma corr_axis (M N : Plane) :
    correction (diag β f 0) (diag β f 1) (off β f) M N =
      b^2 * (penalty β (M + N) - penalty β M) := by
  rw [correction, inc_diff, inc_diff]
  simp only [← read_add]
  simp only [read_diag, read_off, penalty]
  rw [← wt_prod f]
  ring

end Charge

open Charge

/-- Shifted energy inequality and balance result for the triangular
limit with its score resolution and no loss at A. Mixed inequality
only needed in one fixed instance. -/
theorem Depicts.balanced {β : Set.Ioc (0 : ℝ) 1} {f : Bool} {e : (twoInk β).Euler}
    {L Ω : Type*} [RankLat L] [MeasurableSpace Ω]
    {ν : Measure Ω} {s : Ω → Plane} {D : PlaneDegree β L}
    (h : Depicts D ν s) (hi : Integrable s ν) (good : Settled f ν s)
    (hm : D.Mixed e () (vec f 0) (vec f 1)) :
    Balanced f β (e (sw β (basis 0)) (sw β (basis 1))) ν s := by
  refine ⟨good.1, good.2, fun _ J => ?_⟩
  obtain ⟨y,rfl,hy⟩ := h.renders
  have mx :
      e (diag β f 0) (diag β f 1) +
        (∫ z, correction (diag β f 0) (diag β f 1) (off β f) (s z) (J z) ∂y.mass) ≤
      (∫ z, read (diag β f 0 + diag β f 1) (s z + J z)^2 ∂y.mass) / 2 :=
    mix_bound hy hi _ _ hm J
  simp only [e_diag, corr_axis, integral_const_mul, ← mul_add, diag_add, Charge.read, sw_apply] at mx
  exact mx.trans (div_le_self (integral_nonneg fun _ => sq_nonneg _) (by norm_num))

end OAI.NumberTheory.BSD.C11.G

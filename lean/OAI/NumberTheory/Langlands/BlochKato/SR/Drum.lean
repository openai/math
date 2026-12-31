module

public import OAI.NumberTheory.Langlands.UFrame.SpotRates
public import OAI.NumberTheory.Langlands.BlochKato.SR.Voice
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Spot totals

Applying spot dominance to linear combinations with representable totals.
Derivatives pass to totals.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SR

open Filter
open scoped Topology

open _root_.MeasureTheory
open scoped InnerProductSpace RealInnerProductSpace

variable {I : Type} {U : UFrame I}
    {Ω : I → Type} [∀ i, MeasurableSpace (Ω i)] {μ : ∀ i, Measure (Ω i)}

/-- A picture of a total by spots. -/
def Pic (f : U.Spot μ → ℝ) (x : ℝ) : Prop :=
  U.Thick μ ∧ ∃ g, U.Tame μ g ∧ (∀ w : U.Spot μ, w.eval g = f w) ∧ U.mean μ g = x

namespace Pic
variable {f g : U.Spot μ → ℝ} {x y : ℝ}

lemma mean (h : U.Thick μ) {j} (t : U.Tame μ j) (e : ∀ w : U.Spot μ, w.eval j = f w) :
    Pic f (U.mean μ j) :=
  ⟨h,j,t,e,rfl⟩

lemma mono (a : Pic f x) (b : Pic g y) (le : ∀ w, f w ≤ g w) : x ≤ y := by
  obtain ⟨h,_,t,e,rfl⟩ := a
  obtain ⟨_,_,s,d,rfl⟩ := b
  exact t.mean_mono s h fun w => by rw [e,d]; exact le w

lemma uniq (a : Pic f x) (b : Pic g y) (e : ∀ w, f w = g w) : x = y :=
  le_antisymm (a.mono b fun _ => (e _).le) (b.mono a fun _ => (e _).ge)

lemma add (a : Pic f x) (b : Pic g y) : Pic (fun w => f w + g w) (x+y) := by
  obtain ⟨h,_,t,e,rfl⟩ := a
  obtain ⟨_,_,s,d,rfl⟩ := b
  rw [←t.mean_add s h,←funext e,←funext d]
  exact mean h (t.add s) fun w => w.eval_eq ((t.tendsto w).add (s.tendsto w))

lemma sub (a : Pic f x) (b : Pic g y) : Pic (fun w => f w - g w) (x-y) := by
  obtain ⟨h,_,t,e,rfl⟩ := a
  obtain ⟨_,_,s,d,rfl⟩ := b
  rw [←t.mean_sub s h,←funext e,←funext d]
  exact mean h (t.sub s) fun w => w.eval_eq ((t.tendsto w).sub (s.tendsto w))

lemma mul (a : Pic f x) (c : ℝ) : Pic (fun w => c * f w) (c*x) := by
  obtain ⟨h,_,t,e,rfl⟩ := a
  rw [←smul_eq_mul, ←t.mean_smul h, ←funext e]
  exact mean h ((UFrame.Tame.const c).smul t) fun w => w.eval_eq ((t.tendsto w).const_mul c)

lemma const (h : U.Thick μ) {m : ℝ}
    (l : Tendsto (fun i => (μ i).real Set.univ) U.f (𝓝 m)) (c : ℝ) :
    Pic (fun _ : U.Spot μ => c) (m*c) := by
  refine ⟨h,_,.const c, fun w => w.eval_eq tendsto_const_nhds, UFrame.mean_eq ?_⟩
  simpa using l.mul_const c

lemma zero (h : U.Thick μ) : Pic (fun _ : U.Spot μ => 0) 0 :=
  ⟨h,_,.const 0,fun w => w.eval_eq tendsto_const_nhds,UFrame.mean_eq (by simp)⟩

lemma sum {ι : Type} (h : U.Thick μ) {s : Finset ι}
    {f : ι → U.Spot μ → ℝ} {x : ι → ℝ} (a : ∀ i ∈ s, Pic (f i) (x i)) :
    Pic (fun w => ∑ i ∈ s, f i w) (∑ i ∈ s, x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp; exact zero h
  | @insert i s hi ih =>
    simp [hi]
    exact (a i (Finset.mem_insert_self ..)).add (ih fun i hi => a i (Finset.mem_insert_of_mem hi))

end Pic

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem rates_total
    (h : U.Thick μ) {f : E → ∀ i, Ω i → ℝ}
    (t : ∀ x, U.Tame μ (f x))
    (c : ∀ (w : U.Spot μ) (x : E), ConcaveOn ℝ Set.univ (fun s : ℝ => w.eval (f (s • x))))
    {r : U.Spot μ → E}
    (d : ∀ (w : U.Spot μ) x, HasDerivAt (fun s : ℝ => w.eval (f (s • x))) ⟪r w, x⟫ 0)
    {p : ∀ i, Ω i → ℝ} (hp : U.Tame μ p) :
    ∃ g : E,
      (∀ x, HasDerivAt
        (fun s : ℝ => U.mean μ (fun i y => p i y * f (s • x) i y)) ⟪g,x⟫ 0) ∧
      ∀ x, Pic (fun w : U.Spot μ => w.eval p * ⟪r w,x⟫) ⟪g,x⟫ := by
  obtain ⟨R,a,e⟩ := UFrame.exists_rates t c r d
  have t := hp.smul a.rates
  have l (x : E) :
      ⟪U.mean μ (fun i y => p i y • R i y),x⟫ =
        U.mean μ (fun i y => p i y * ⟪R i y,x⟫) := by
    symm
    apply UFrame.mean_eq
    refine ((t.tendsto_mean h).inner tendsto_const_nhds).congr' ?_
    filter_upwards [t.integrable h] with i hi
    rw [real_inner_comm]
    refine ((innerSL ℝ x).integral_comp_comm hi).symm.trans ?_
    congr 1
    ext
    rw [innerSL_apply_apply,real_inner_comm, real_inner_smul_left]
  refine ⟨_, fun x => by rw [l]; exact a.weighted h hp x, fun x => ?_⟩
  rw [l,←funext e]
  exact Pic.mean h (hp.mul (a.rates.comp (continuous_id'.inner (continuous_const (y := x))))) fun w =>
    w.eval_eq ((hp.tendsto w).mul ((a.rates.tendsto w).inner tendsto_const_nhds))

end OAI.NumberTheory.Langlands.BlochKato.SR

/-!
# Passing audible microphones to flat response

SR. A microphone represented on a finite-mass range, with a bounded
scalar weight times a spotwise differentiable acoustic reading.
-/


namespace OAI.NumberTheory.Langlands.BlochKato.SR

open Filter
open scoped Topology

open _root_.MeasureTheory EN Lab Cal
open scoped ENNReal

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {n m : ℕ} {B : Movie K n m} {S : Roll K}
  {T : Screen B S} {a : T.R}

open scoped RealInnerProductSpace

private lemma zoom_rate {I : Type} {U : UFrame I} {s : I → ℝ → ℝ}
    {f : ℝ → ℝ} (l : ∀ t, Tendsto (fun i => s i t - s i 0) U.f (𝓝 (f t)))
    {g} (d : HasDerivAt f g 0) :
    Tendsto (fun ti => (s ti.2 ti.1 - s ti.2 0)/ti.1) (Assay.zoom U).f (𝓝 g) := by
  have z : f 0 = 0 := tendsto_nhds_unique (l 0) (by simp)
  rw [tendsto_nhds]
  intro V h v
  change ∀ᶠ ti in (Assay.small.prod U).f, (s ti.2 ti.1 - s ti.2 0)/ti.1 ∈ V
  rw [UFrame.eventually_prod]
  have e := d.tendsto_slope.mono_left (Assay.small_le.trans (nhdsGT_le_nhdsNE _))
  filter_upwards [e.eventually (h.mem_nhds v)] with t t'
  rw [slope_def_field,z,sub_zero,sub_zero] at t'
  exact ((l t).div_const t).eventually (h.mem_nhds t')

namespace Mic

abbrev Sounding (r : Render a) (i : T.I) := State (T.E i).X (r.full i).lab

variable {r : Render a} {Ω : T.I → Type} [∀ i, MeasurableSpace (Ω i)]
    {μ : ∀ i, Measure (Ω i)}

/-- A drum for a microphone. `μ` may be infinite; we localize to ν.
Assume exact mass `A`, allowed zero. -/
structure Drum (c : Mic r μ)
    (ν : ∀ i, Measure (Ω i)) (A : ℝ)
    (p : ∀ i, Ω i → ℝ) (k : ∀ i, Sounding r i → Ω i → ℝ) : Prop where
  fin i : IsFiniteMeasure (ν i)
  mass i : (ν i).real Set.univ = A
  weight i : Measurable (p i)
  bdd : ∃ C, 0 ≤ C ∧ ∀ i, ∀ᵐ z ∂ν i, |p i z| ≤ C
  meas i x : AEMeasurable (k i x) (ν i)
  zero i z : k i 0 z = 0
  lip : ∃ L : ℝ, 0 ≤ L ∧ ∀ i, ∀ᵐ z ∂ν i, ∀ x y,
    |k i y z - k i x z| ≤ L * dist x y
  eqn i x : Integrable (fun z => p i z * k i x z) (ν i) →
    Integrable (c.read i x) (μ i) ∧ c.total i x = ∫ z, p i z * k i x z ∂ν i

namespace Drum
variable {ν : ∀ i, Measure (Ω i)} {c : Mic r μ} {A : ℝ}
    {p : ∀ i, Ω i → ℝ} {k : ∀ i, Sounding r i → Ω i → ℝ}
    (h : c.Drum ν A p k) {u : T.Rep a}
include h

lemma thick : T.U.Thick ν :=
  ⟨A.toNNReal,Eventually.of_forall fun i => by
    have := h.fin i
    rw [←h.mass i,ENNReal.coe_nnreal_eq]
    simp⟩

lemma const (b : ℝ) : Pic (fun _ : T.U.Spot ν => b) (A*b) :=
  Pic.const h.thick (by simp_rw [h.mass]; exact tendsto_const_nhds) _

lemma bound : ∃ L, ∀ i x y, ∀ᵐ z ∂ν i,
    |p i z * k i y z - p i z * k i x z| ≤ L * dist x y := by
  obtain ⟨L,_,b⟩ := h.lip
  obtain ⟨C,c,a⟩ := h.bdd
  refine ⟨C*L,fun i x y => ?_⟩
  filter_upwards [b i,a i] with z hz wz
  rw [←mul_sub,abs_mul,mul_assoc]
  exact mul_le_mul wz (hz x y) (abs_nonneg _) c

lemma int (i x) : Integrable (fun z => p i z * k i x z) (ν i) := by
  obtain ⟨L,b⟩ := h.bound
  have := h.fin i
  refine Integrable.of_bound ((h.weight i).aemeasurable.mul (h.meas ..)).aestronglyMeasurable
    (L * dist 0 x) ?_
  simpa only [h.zero,mul_zero,sub_zero,Real.norm_eq_abs] using b i 0 x

lemma regular : ∃ L, ∀ i x y, |c.total i y - c.total i x| ≤ L * dist x y := by
  obtain ⟨L,b⟩ := h.bound
  refine ⟨A*L, fun i x y => ?_⟩
  have := h.fin i
  rw [(h.eqn i y (h.int ..)).2,(h.eqn i x (h.int ..)).2,
    ←integral_sub (h.int ..) (h.int ..), mul_assoc,mul_comm A,←h.mass i]
  rw [←Real.norm_eq_abs]
  apply norm_integral_le_of_norm_le_const
  exact b i x y

lemma wt : T.U.Tame ν p := by
  obtain ⟨C,_,a⟩ := h.bdd
  exact ⟨⟨Set.Icc (-C) C,isCompact_Icc,Eventually.of_forall fun i =>
    (a i).mono fun _ e => abs_le.mp e⟩,
    Eventually.of_forall fun i => (h.weight i).aestronglyMeasurable⟩

variable {x y : ∀ i, Sounding r i}

lemma tame (b : ∃ d, ∀ᶠ i in T.U.f, dist (x i) (y i) ≤ d) :
    T.U.Tame ν (fun i z => k i (y i) z - k i (x i) z) := by
  obtain ⟨d,b⟩ := b
  obtain ⟨L,hL,a⟩ := h.lip
  exact ⟨⟨Set.Icc (-(L*d)) (L*d),isCompact_Icc,b.mono fun i bi => (a i).mono fun _ e =>
    abs_le.mp ((e _ _).trans (mul_le_mul_of_nonneg_left bi hL))⟩,
    Eventually.of_forall fun _ => ((h.meas ..).sub (h.meas ..)).aestronglyMeasurable⟩

lemma total (b : ∃ d, ∀ᶠ i in T.U.f, dist (x i) (y i) ≤ d) :
    Tendsto (fun i => c.total i (y i) - c.total i (x i)) T.U.f
      (𝓝 (T.U.mean ν fun i z => p i z * (k i (y i) z - k i (x i) z))) :=
  ((h.wt.mul (h.tame b)).tendsto_mean h.thick).congr fun i => by
    simp_rw [mul_sub]
    rw [integral_sub (h.int ..) (h.int ..),
      (h.eqn i _ (h.int ..)).2,(h.eqn i _ (h.int ..)).2]

end Drum

/-- Flat increments of the unweighted reading. -/
def hit (k : ∀ i, Sounding r i → Ω i → ℝ) (u : T.Rep a) (x : r.V)
    (i : T.I) (z : Ω i) : ℝ :=
  k i (r.ins i (u i) x.ofLp) z - k i (r.ins i (u i) 0) z

theorem Drum.play
    {ν : ∀ i, Measure (Ω i)} {c : Mic r μ} {A : ℝ}
    {p : ∀ i, Ω i → ℝ} {k : ∀ i, Sounding r i → Ω i → ℝ}
    (h : c.Drum ν A p k) {u : T.Rep a}
    (b : ∀ x : r.V, ∃ d, ∀ᶠ i in T.U.f, dist (r.ins i (u i) 0) (r.ins i (u i) x.ofLp) ≤ d)
    {g : T.U.Spot ν → r.V}
    (spot : ∀ (w : T.U.Spot ν) (x : r.V),
      let f := fun s : ℝ => w.eval (hit k u (s • x))
      ConcaveOn ℝ Set.univ f ∧ HasDerivAt f ⟪g w,x⟫ 0) :
    c.Audible u ∧ ∀ j, Pic (fun w : T.U.Spot ν => w.eval p * g w j) (c.grad u j) := by
  obtain ⟨e,d,pic⟩ := rates_total h.thick (f := hit k u)
    (fun x => h.tame (b x)) (fun w x => (spot w x).1) (fun w x => (spot w x).2) h.wt
  have j : Assay.Deriv T.U (c.flat u) e := fun x => by
    simpa only [zero_smul] using zoom_rate (s := fun i t => c.flat u i (t • x))
      (fun t => by simp only [zero_smul]; exact h.total (b _)) (d x)
  have j' : Assay.Deriv T.U (c.flat u) (c.grad u) := Classical.epsilon_spec ⟨_,j⟩
  refine ⟨⟨fun i x => (h.eqn i x (h.int ..)).1,h.regular,j'⟩,fun k => ?_⟩
  specialize pic (EuclideanSpace.single k 1)
  rw [tendsto_nhds_unique (j _) (j' _)] at pic
  simpa [EuclideanSpace.inner_single_right] using pic

end Mic
end OAI.NumberTheory.Langlands.BlochKato.SR

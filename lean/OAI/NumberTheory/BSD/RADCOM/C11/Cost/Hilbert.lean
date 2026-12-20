module
public import Mathlib.MeasureTheory.Function.L2Space
public import OAI.NumberTheory.BSD.RADCOM.C05.EI.Defs

/-!
# Mixed charges in the score Hilbert space

Cells consist of an indicator plus a scalar shift.
In particular they can realize negative indicators
(complement and shift -1).

We charge cells in triples of coefficients forming PSD
matrices. Such triple-charges are dense in all triples of
L² scores: PSD matrices span and any signed indicator
can be reached.

Payments become quadratic polynomials via inner products.
If a cross-payment inequality holds after triple-charges,
it therefore holds also after *canceling* all scores.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C11.Cost
open MeasureTheory Energy
open scoped RealInnerProductSpace

variable {α : Type} [MeasurableSpace α]

structure Cell (α : Type) [MeasurableSpace α] where
  s : Set α
  ms : MeasurableSet s
  c : ℝ

abbrev Room (μ : Measure α) := Lp ℝ 2 μ

variable (μ : Measure α) [IsFiniteMeasure μ]

def unit {s : Set α} (ms : MeasurableSet s) : Room μ :=
  indicatorConstLp 2 ms (measure_ne_top μ _) 1

def Cell.weight (u : Cell α) : Room μ :=
  unit μ u.ms + u.c • unit μ MeasurableSet.univ

theorem unit_rep {s : Set α} (ms : MeasurableSet s) :
    unit μ ms =ᵐ[μ] s.indicator fun _ => 1 :=
  indicatorConstLp_coeFn

theorem unit_inner {s : Set α} (ms : MeasurableSet s) (f : Room μ) :
    ⟪unit μ ms, f⟫ = ∫ x in s, f x ∂μ :=
  L2.inner_indicatorConstLp_one ..

theorem unit_inner_unit {s t : Set α} (ms : MeasurableSet s) (mt : MeasurableSet t) :
    ⟪unit μ ms, unit μ mt⟫ = μ.real (s ∩ t) := by
  rw [unit,unit,L2.inner_indicatorConstLp_indicatorConstLp,Real.inner_apply]
  simp

theorem Cell.rep (u : Cell α) :
    u.weight μ =ᵐ[μ] fun x => u.s.indicator (fun _ => 1) x + u.c := by
  refine (Lp.coeFn_add _ _).trans ((unit_rep μ u.ms).add ?_)
  refine (Lp.coeFn_smul _ _).trans ?_
  filter_upwards [unit_rep μ MeasurableSet.univ] with x hx
  simp [hx]

theorem Cell.indic {s : Set α} (ms : MeasurableSet s) (t : ℝ) :
    ∃ (u : Cell α) (a : ℝ), 0 ≤ a ∧
      indicatorConstLp 2 ms (measure_ne_top μ _) t = a • u.weight μ := by
  rcases le_total 0 t with h|h
  · let u : Cell α := ⟨s,ms,0⟩
    refine ⟨u,t,h,Lp.ext (indicatorConstLp_coeFn.trans (Filter.EventuallyEq.trans ?_
      (Lp.coeFn_smul _ _).symm))⟩
    filter_upwards [u.rep μ] with x hx
    rw [Pi.smul_apply,hx]
    by_cases h : x ∈ s <;> simp [u,h]
  · let u : Cell α := ⟨sᶜ,ms.compl,-1⟩
    refine ⟨u,-t,neg_nonneg.mpr h,Lp.ext (indicatorConstLp_coeFn.trans (Filter.EventuallyEq.trans ?_
      (Lp.coeFn_smul _ _).symm))⟩
    filter_upwards [u.rep μ] with x hx
    rw [Pi.smul_apply,hx]
    by_cases h : x ∈ s <;> simp [u,h]

variable {ι : Type} [Fintype ι]

def put (u : ι → Cell α) (a : ι → ℝ) : Room μ :=
  ∑ i, a i • (u i).weight μ

theorem put_add (u : ι → Cell α) (a b : ι → ℝ) :
    put μ u (a+b) = put μ u a + put μ u b := by
  simp [put, add_smul, Finset.sum_add_distrib]

theorem put_rep (u : ι → Cell α) (a : ι → ℝ) :
    put μ u a =ᵐ[μ] fun x =>
      (∑ i, (u i).s.indicator (fun _ => a i) x) + ∑ i, a i * (u i).c := by
  classical
  simp_rw [put, ← Finset.sum_add_distrib]
  generalize (Finset.univ : Finset ι) = s
  induction s using Finset.induction_on with
  | empty => simpa using! (Lp.coeFn_zero (E := ℝ) (p := 2) (μ := μ))
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    refine (Lp.coeFn_add _ _).trans (Filter.EventuallyEq.add ?_ ih)
    refine (Lp.coeFn_smul _ _).trans ?_
    filter_upwards [(u i).rep μ] with x hx
    rw [Pi.smul_apply,hx,smul_eq_mul,mul_add]
    by_cases h : x ∈ (u i).s <;> simp [h]

section Reach

private def span : Set (Room μ × Room μ × Room μ) :=
  {T | ∃ (ι : Type) (_ : Fintype ι) (u : ι → Cell α) (a b z : ι → ℝ),
    Coeff a b z ∧ T = (put μ u a, put μ u b, put μ u z)}

private theorem span_add : Set.MapsTo (fun p => p.1 + p.2) (span μ ×ˢ span μ) (span μ) := by
  rintro ⟨x,y⟩ ⟨hx,hy⟩
  rcases hx with ⟨j,_,u,a,b,z,h,rfl⟩
  rcases hy with ⟨k,_,u',a',b',z',h',rfl⟩
  refine ⟨j ⊕ k,inferInstance,Sum.elim u u',Sum.elim a a',Sum.elim b b',Sum.elim z z',
    ⟨?_,?_,?_⟩,?_⟩
  · rintro (i|i); exact h.left i; exact h'.left i
  · rintro (i|i); exact h.right i; exact h'.right i
  · rintro (i|i); exact h.sq i; exact h'.sq i
  · simp [put,Fintype.sum_sum_type]


private theorem close_add {x y} (hx : x ∈ closure (span μ)) (hy : y ∈ closure (span μ)) :
    x + y ∈ closure (span μ) := by
  have h := (span_add μ).closure (by fun_prop)
  rw [closure_prod_eq] at h
  exact h (x := (x,y)) ⟨hx,hy⟩

private theorem close_ray (s t : ℝ) (f : Room μ) :
    (s^2 • f, t^2 • f, (s*t) • f) ∈ closure (span μ) := by
  induction f using Lp.induction (p := 2) (hp_ne_top := by norm_num) with
  | indicatorConst c hs _ =>
    obtain ⟨u,a,ha,e⟩ := Cell.indic μ hs c
    rw [Lp.simpleFunc.coe_indicatorConst,e]
    apply subset_closure
    refine ⟨Unit,inferInstance,fun _ => u,fun _ => s^2*a,fun _ => t^2*a,fun _ => (s*t)*a,
      ⟨fun _ => mul_nonneg (sq_nonneg _) ha,fun _ => mul_nonneg (sq_nonneg _) ha,fun _ => ?_⟩,?_⟩
    · exact le_of_eq (by ring)
    · simp [put,mul_smul]
  | add _ _ _ hf hg =>
    simpa only [smul_add] using! close_add μ hf hg
  | isClosed =>
    exact isClosed_closure.preimage (f := fun f => (s^2 • f, t^2 • f, (s*t) • f)) (by fun_prop)

private theorem close_span (f g h : Room μ) : (f,g,h) ∈ closure (span μ) := by
  simpa using close_add μ (close_add μ (close_ray μ 1 0 (f-h)) (close_ray μ 0 1 (g-h)))
    (close_ray μ 1 1 h)

end Reach

variable {μ}

def bill (l r x y : Room μ) : ℝ :=
  ⟪x,r⟫ + ⟪y,l⟫ + ⟪x,y⟫

def sqHalf (f : Room μ) : ℝ := ⟪f,f⟫/2

theorem recover (l r b : Room μ) (k e : ℝ)
    (h : ∀ {ι : Type} [Fintype ι] (u : ι → Cell α) (a c z : ι → ℝ),
      Coeff a c z →
      let X := put μ u a
      let Y := put μ u c
      let Z := put μ u z
      e + (bill l r X Y - k * bill b b Z Z) ≤ sqHalf (l+r+(X+Y))) :
    e ≤ ⟪l,r⟫ - k * ⟪b,b⟫ := by
  have g : closure (span μ) ⊆
      {p | e + (bill l r p.1 p.2.1 - k * bill b b p.2.2 p.2.2) ≤
        sqHalf (l+r+(p.1+p.2.1))} := by
    apply closure_minimal
    · rintro _ ⟨i,_,u,a,c,z,hc,rfl⟩
      exact h u a c z hc
    · unfold bill sqHalf
      exact isClosed_le (by fun_prop) (by fun_prop)
  have t := g (close_span μ (-l) (-r) (-b))
  simp [bill,sqHalf,show l+r+(-l+-r) = 0 by abel,inner_neg_left,inner_neg_right,
    real_inner_comm l r] at t
  rw [real_inner_self_eq_norm_sq]
  linarith


theorem payment_eq {B : Blocks} {v : Dims B} (X Y : Form v) (l r : Room μ)
    (m : ι → Form v) (g : ι → ι → ℝ)
    (u : ι → Cell α)
    (hx : ∀ i, X.dot (m i) = ⟪(u i).weight μ,l⟫)
    (hy : ∀ i, Y.dot (m i) = ⟪(u i).weight μ,r⟫)
    (hg : ∀ i j, g i j = ⟪(u i).weight μ,(u j).weight μ⟫)
    (a c : ι → ℝ) :
    payment 0 m g (X,a) (Y,c) = bill l r (put μ u a) (put μ u c) := by
  rw [payment_apply,bill]
  simp only [put, sum_inner]
  simp only [inner_sum]
  simp only [show (0 : Euler v) X Y = 0 from rfl, zero_add, hx, hy, hg, real_inner_smul_left]
  simp only [real_inner_smul_right, mul_assoc]

end OAI.NumberTheory.BSD.RADCOM.C11.Cost

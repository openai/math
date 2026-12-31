module
public import OAI.NumberTheory.Langlands.FiniteRS.GCD.Expansion
import OAI.NumberTheory.Langlands.FiniteRS.ShellSeries

/-!
# Expansions by shells

Given a family of zeta integrals entire on every input, one wants the
Laurent coefficients given by the shell integrals to be entire. Here
is a convenient argument: finite image of the integrand on the shell
for each of uncountably many parameters implies *finite image of the
whole family at once*. Thus we can sum over a fixed finite partition.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FiniteRS.GCD

open Filter _root_.MeasureTheory Set

private lemma finite_family {X : Type*} (f : X → ℂ → ℂ)
    (hd : ∀ x, Differentiable ℂ (f x))
    (hf : ∀ z : ℂ, z.re = 0 → (range (fun x => f x z)).Finite) :
    (range f).Finite := by
  by_contra! hn
  let e : ℕ ↪ range f := hn.natEmbedding _
  have d i : Differentiable ℂ (e i).val :=
    (e i).property.elim fun x h => h ▸ hd x
  have inj : ∀ᶠ z in cocountable, Function.Injective (fun i => (e i).val z) := by
    unfold Function.Injective
    have : CountableInterFilter (cocountable : Filter ℂ) := by
      constructor
      intro S h hS
      rw [mem_cocountable,sInter_eq_biInter,compl_iInter₂]
      exact h.biUnion (fun s hs => mem_cocountable.mp (hS s hs))
    refine eventually_countable_forall.mpr fun i => eventually_countable_forall.mpr fun j => ?_
    by_cases h : i = j
    · exact Eventually.of_forall fun _ _ => h
    apply cocount_punctured
    intro z
    by_contra! bad
    apply h
    exact e.injective (Subtype.ext (AnalyticOnNhd.eq_of_frequently_eq
      (fun z _ => (d i).analyticAt _) (fun z _ => (d j).analyticAt _)
      (bad.mono (fun _ b => b.1))))

  have t : Tendsto (Complex.mk 0) cocountable cocountable :=
    fun _ hs => mem_cocountable.mpr ((mem_cocountable.mp hs).preimage
      (fun _ _ h => congrArg Complex.im h))
  have : (cocountable : Filter ℝ).NeBot := ⟨by
    intro h
    have he : ∅ ∈ (cocountable : Filter ℝ) := by simp [h]
    apply Set.not_countable_univ (α:=ℝ)
    simpa using mem_cocountable.mp he⟩
  obtain ⟨y,hy⟩ := (t.eventually inj).exists
  apply (infinite_range_of_injective hy)
  apply (hf ⟨0,y⟩ rfl).subset
  rintro _ ⟨i,rfl⟩
  obtain ⟨x,hx⟩ := (e i).property
  exact ⟨x,congrFun hx _⟩


variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]

private lemma analytic_integral (μ : Measure X) (f : X → ℂ → ℂ) (lc : IsLocallyConstant f)
    (d : ∀ x, Differentiable ℂ (f x))
    (hf : ∀ z : ℂ, z.re = 0 → (range (fun x => f x z)).Finite) :
    ∃ c, Differentiable ℂ c ∧ ∀ z, Integrable (fun x => f x z) μ → c z = ∫ x, f x z ∂μ := by
  let := (finite_family f d hf).fintype
  let s (i : range f) := {x | f x = i.val}
  have hs i : MeasurableSet (s i) := (lc.isOpen_fiber _).measurableSet
  have u : ⋃ i, s i = univ := by ext; simp [s]
  have p : Pairwise (Function.onFun Disjoint s) :=
    fun _ _ h => disjoint_left.mpr fun _ hx hy => h (Subtype.ext (hx.symm.trans hy))
  refine ⟨fun z => ∑ i, (μ.real (s i) : ℂ) * i.val z, ?_, fun z hz => ?_⟩
  · exact Differentiable.fun_sum fun ⟨_,x,h⟩ _ =>
      (show Differentiable ℂ _ from h ▸ d x).const_mul _

  · rw [← setIntegral_univ, ← u, integral_iUnion hs p hz.integrableOn,tsum_fintype]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [setIntegral_congr_fun (hs i) (g:=fun _ => i.val z) (fun _ hx => congrFun hx z),
      setIntegral_const, Complex.real_smul]


lemma expansion_shell {q : ℕ} {e : Side} {μ : Measure X} {Z : ℂ → Mer}
    (f : ℂ → ℂ → X → ℂ) (d : X → ℤ) (hd : IsLocallyConstant d)
    (shift : ∀ z s x, f z s x = f z 0 x * Q q s ^ d x)
    (lc : IsLocallyConstant (fun x z => f z 0 x))
    (entire : ∀ x, Differentiable ℂ (fun z => f z 0 x))
    (fin : ∀ z : ℂ, z.re = 0 → ∀ i, (f z 0 '' {x | d x = i}).Finite)
    (support : ∀ᶠ i in tail e, ∀ x, d x = i → f 1 0 x = 0)
    (line : ∀ z : ℂ, z.re = 0 → ∀ s : ℂ, s.re = 1/2 → Value μ (f z) (Z z) s)
    (far : ∀ᶠ s in endHalf e, Value μ (f 1) (Z 1) s) : Expansion q e Z := by
  let g i x z := if d x = i then f z 0 x else 0
  have lc' i : IsLocallyConstant (g i) := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro x
    filter_upwards [(IsLocallyConstant.iff_eventually_eq _).mp hd x,
      (IsLocallyConstant.iff_eventually_eq _).mp lc x] with y h k
    funext z
    have kw : f z 0 y = f z 0 x := congrFun k z
    simp [g,h,kw]
  have an i x : Differentiable ℂ (g i x) := by
    by_cases h : d x = i
    · simpa [g,h] using entire x
    · simp [g,h]

  have finite i (z : ℂ) (hz : z.re = 0) : (range (fun x => g i x z)).Finite := by
    refine ((fin z hz i).insert 0).subset ?_
    rintro _ ⟨x,rfl⟩
    by_cases h : d x = i
    · exact mem_insert_of_mem _ ⟨x,h,(ite_eq_left h).symm⟩
    · exact Or.inl (ite_eq_right h)
  choose c dc hc using fun i => analytic_integral μ (g i) (lc' i) (an i) (finite i)
  have eval {z s} (v : Value μ (f z) (Z z) s) : SeriesAt q (fun i => c i z) (Z z) s := by
    refine ⟨v.reg,?_⟩
    rw [v.eq]
    refine (shell_sum hd.continuous.measurable v.integrable).congr_fun fun i => ?_
    let w := {x | d x = i}
    have hw : MeasurableSet w := (hd.isOpen_fiber i).measurableSet
    have he : (fun x => g i x z) = fun x => w.indicator (f z s) x * (Q q s ^ i)⁻¹ := by
      funext x
      by_cases h : d x = i
      · simp [g,h,w,shift z s,mul_assoc,mul_inv_cancel₀ (zpow_ne_zero i (Q_ne_zero q s))]
      · simp [g,h,w]
    have hi : Integrable (fun x => g i x z) μ := by
      rw [he]
      exact (v.integrable.indicator hw).mul_const _
    dsimp only
    rw [hc i z hi,he, integral_mul_const, integral_indicator hw, mul_assoc,
      inv_mul_cancel₀ (zpow_ne_zero _ (Q_ne_zero q s)), mul_one]
    rfl
  refine ⟨_, dc,?_,fun _ h _ hs => eval (line _ h _ hs), far.mono (fun _ => eval)⟩

  filter_upwards [support] with i h
  have eq : (fun x => g i x 1) = 0 := by funext x; simpa [g] using h x
  rw [hc i 1 (by rw [eq]; exact integrable_zero ..),eq]
  exact integral_zero ..

end OAI.NumberTheory.Langlands.FiniteRS.GCD

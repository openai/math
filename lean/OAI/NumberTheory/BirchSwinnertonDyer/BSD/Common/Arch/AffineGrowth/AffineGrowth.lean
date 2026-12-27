module
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.StandardEtaleTopology
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Polynomial.CauchyBound
public import Mathlib.Analysis.Polynomial.Basic
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.LinearAlgebra.Lagrange

/-!
# Continuous integral functions on complex affine space

A continuous function satisfying a monic polynomial equation is itself polynomial.
Reduce to one variable via interpolation. In one variable, vertical differentiation
and connectedness away from finite sets show complex differentiability outside a finite
set, hence everywhere. Growth is controlled by the monic equation.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Filter Topology

set_option autoImplicit false

namespace BSD.Common.Arch.AffineGrowth
open Polynomial

/-- A function integral over functions coming from a ring. -/
def Integral {A Y : Type} [CommRing A] (i : Y → A →+* ℂ) (f : Y → ℂ) : Prop :=
  ∃ p : A[X], p.Monic ∧ ∀ y, eval₂ (i y) (f y) p = 0

section
variable {A Y : Type} [CommRing A] {i : Y → A →+* ℂ} {f : Y → ℂ}

lemma eval₂_pi (p : A[X]) (y : Y) : eval₂ (RingHom.pi i) f p y = eval₂ (i y) (f y) p :=
  p.hom_eval₂ (RingHom.pi i) (Pi.evalRingHom (fun _ => ℂ) y) f

lemma integral_iff : Integral i f ↔ (RingHom.pi i).IsIntegralElem f := by
  simp [Integral, RingHom.IsIntegralElem, funext_iff, eval₂_pi]

lemma Integral.eval₂ (h : Integral i f) (p : A[X]) :
    Integral i (fun y => eval₂ (i y) (f y) p) := by
  simp_rw [← eval₂_pi]
  rw [integral_iff] at *
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [eval₂_add]; exact hp.add _ hq
  | monomial n a =>
    rw [eval₂_monomial]
    refine RingHom.IsIntegralElem.mul _ (RingHom.isIntegralElem_map _) ?_
    induction n with
    | zero => rw [pow_zero]; exact RingHom.isIntegralElem_one _
    | succ _ ih => rw [pow_succ]; exact ih.mul _ h

end

variable {f : ℂ → ℂ}

lemma analytic_poly (p : ℂ[X]) (x : ℂ) : AnalyticAt ℂ (fun t => p.eval t) x := by
  simp_rw [eval_eq_sum_range]
  exact Finset.analyticAt_fun_sum _ (fun _ _ => analyticAt_const.mul (analyticAt_id.pow _))

lemma continuous_eval (hf : Continuous f) (p : Polynomial ℂ[X]) :
    Continuous (fun t => eval₂ (evalRingHom t) (f t) p) := by
  simp_rw [eval₂_eq_sum_range]
  exact continuous_finsetSum _ (fun _ _ => (continuous_iff_continuousAt.mpr (fun x =>
    (analytic_poly _ x).continuousAt)).mul (hf.pow _))

lemma finite_zeros (hf : Continuous f) (hi : Integral evalRingHom f)
    {a} (ha : f a ≠ 0) : {t | f t = 0}.Finite := by
  obtain ⟨p,hp,h⟩ := hi
  obtain ⟨q,e,hq⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd p hp.ne_zero 0
  rw [map_zero,sub_zero] at e hq
  rw [X_dvd_iff] at hq
  let S := {t | (q.coeff 0).IsRoot t}
  have hs : S.Finite := _root_.Polynomial.finite_setOfPred_isRoot hq
  have hc : IsPreconnected Sᶜ :=
    (hs.countable.isConnected_compl_of_one_lt_rank (by simp)).isPreconnected
  let g t := eval₂ (evalRingHom t) (f t) q
  have cover t (ht : t ∉ S) (hz : f t = 0) : g t ≠ 0 := by
    unfold g; rw [hz,eval₂_at_zero]; exact ht
  have hun : (Sᶜ ∩ {t | f t ≠ 0}).Nonempty := by
    by_contra hn
    exact infinite_of_mem_nhds a (hf.continuousAt.eventually_ne ha)
      (hs.subset (fun t ht => by_contra fun h' => hn ⟨t,h',ht⟩))
  apply hs.subset
  intro t hz
  by_contra ht
  obtain ⟨z,-,h₁,h₂⟩ := hc _ _ (isOpen_ne_fun hf continuous_const)
    (isOpen_ne_fun (continuous_eval hf q) continuous_const)
    (fun x hx => (ne_or_eq (f x) 0).imp_right (cover x hx)) hun ⟨t,ht,cover t ht hz⟩
  specialize h z
  rw [e, eval₂_mul, eval₂_pow, eval₂_X] at h
  exact mul_ne_zero (pow_ne_zero _ h₁) h₂ h

open scoped Analytic in
lemma analytic_simple (hf : Continuous f) (p : Polynomial ℂ[X])
    (h : ∀ t, eval₂ (evalRingHom t) (f t) p = 0)
    {t} (ht : eval₂ (evalRingHom t) (f t) p.derivative ≠ 0) :
    AnalyticAt ℂ f t := by
  let Z := Sch.spec (C : ℂ →+* ℂ[X])
  let y (s : ℂ) : Z.pt (.id ℂ) := ⟨evalRingHom s,RingHom.ext fun _ => eval_C⟩
  have hy : Z.AnalyticPtAt y t := Sch.analyticPtAt_spec.mpr (fun q => analytic_poly q t)
  obtain ⟨r,-,-,-,hr,ha⟩ := Sch.StandardEtale.root p (y t) (f t) (h t) ht
  exact (ha rfl hy).congr
    (((hy.continuousAt.prodMk (hf.continuousAt)).eventually hr).mono
      fun s hs => (hs (h s)).symm)

lemma entire (hf : Continuous f) (hi : Integral evalRingHom f) : Differentiable ℂ f := by
  obtain ⟨p,hp,h⟩ := hi
  have hi : Integral evalRingHom f := ⟨p,hp,h⟩
  replace hp := hp.ne_zero
  induction p using (measure (natDegree (R := ℂ[X]))).wf.induction with
  | h p ih =>
    by_cases e : ∃ a, eval₂ (evalRingHom a) (f a) p.derivative ≠ 0
    · obtain ⟨a,ha⟩ := e
      have hs := finite_zeros (continuous_eval hf _) (hi.eval₂ _) ha
      exact fun t => (Complex.hasFPowerSeriesOnBall_of_differentiable_off_countable
        (c := t) hs.countable hf.continuousOn
        (fun _ hz => (analytic_simple hf p h hz.2).differentiableAt) zero_lt_one).analyticAt.differentiableAt
    · have hd : p.natDegree ≠ 0 := by
        intro hz
        rw [eq_C_of_natDegree_eq_zero hz] at h hp
        simp only [eval₂_C] at h
        have h0 : p.coeff 0 = 0 := Polynomial.funext fun t => (h t).trans (eval_zero).symm
        rw [h0,map_zero] at hp
        contradiction
      push Not at e
      exact ih p.derivative (natDegree_derivative_lt hd) e (derivative_ne_zero.mpr hd)

open Asymptotics Bornology

lemma growth_poly {p : ℂ[X]} {n : ℕ} (h : p.natDegree ≤ n) :
    (fun t => p.eval t) =O[cobounded ℂ] (fun t => t ^ n) := by
  simpa using isBigO_cobounded_of_degree_le (P := p) (Q := X ^ n)
    (by simpa [degree_X_pow] using degree_le_of_natDegree_le h)

lemma poly_of_growth (hf : Differentiable ℂ f) {n : ℕ}
    (h : f =O[cobounded ℂ] (fun t => t ^ n)) :
    ∃ p : ℂ[X], p.natDegree ≤ n ∧ ∀ t, p.eval t = f t := by
  induction n generalizing f with
  | zero =>
    have hb : Bornology.IsBounded (Set.range f) := by
      simp only [pow_zero, Metric.cobounded_eq_cocompact] at h
      obtain ⟨B,hB⟩ := h.isBoundedUnder_le
      obtain ⟨s,hs,k⟩ := mem_cocompact.mp (mem_map.mp hB)
      apply ((hs.image hf.continuous).isBounded.union
        (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := B))).subset
      rintro _ ⟨x,rfl⟩
      by_cases hx : x ∈ s
      · exact .inl ⟨x,hx,rfl⟩
      · right; rw [Metric.mem_closedBall, dist_zero_right]; exact k hx
    obtain ⟨c,hc⟩ := hf.exists_const_forall_eq_of_bounded hb
    exact ⟨C c,by simp, by simp [hc]⟩
  | succ n ih =>
    have hd : Differentiable ℂ (dslope f 0) :=
      differentiableOn_univ.mp ((Complex.differentiableOn_dslope univ_mem).mpr hf.differentiableOn)
    have hn : ∀ᶠ t in cobounded ℂ, t ≠ 0 :=
      (tendsto_norm_cobounded_atTop.eventually (eventually_gt_atTop 0)).mono
        (fun _ => norm_pos_iff.mp)
    have e t : t * dslope f 0 t = f t - f 0 := by simpa using sub_smul_dslope f 0 t
    have g : dslope f 0 =O[cobounded ℂ] (fun t => t ^ n) := by
      apply ((isBigO_refl (fun t => t⁻¹) _).mul
        (h.sub (growth_poly (p := C (f 0)) (by simp)))).congr'
      · filter_upwards [hn] with t ht
        rw [eval_C, ← e, inv_mul_cancel_left₀ ht]
      · filter_upwards [hn] with t ht
        rw [pow_succ', inv_mul_cancel_left₀ ht]
    obtain ⟨p,hp,he⟩ := ih hd g
    refine ⟨X * p + C (f 0),
      (natDegree_add_le ..).trans (max_le (natDegree_mul_le.trans ?_) (by simp)), ?_⟩
    · rw [natDegree_X]; omega
    · intro t; simp [he, e]

lemma poly_one_variable (hf : Continuous f) (p : Polynomial ℂ[X]) (hp : p.Monic)
    (h : ∀ t, eval₂ (evalRingHom t) (f t) p = 0)
    (n : ℕ) (hn : ∀ i < p.natDegree, (p.coeff i).natDegree ≤ n) :
    ∃ q : ℂ[X], q.natDegree ≤ n ∧ ∀ t, q.eval t = f t := by
  apply poly_of_growth (entire hf ⟨p,hp,h⟩)
  let s := Finset.range p.natDegree
  have hg : (fun t => ∑ i ∈ s, ‖(p.coeff i).eval t‖) =O[cobounded ℂ] (fun t => t ^ n) :=
    IsBigO.fun_sum (fun _ hi => (growth_poly (hn _ (Finset.mem_range.mp hi))).norm_left)
  have hc : (fun _ => (1 : ℝ)) =O[cobounded ℂ] (fun t => t ^ n) := by
    simpa using (growth_poly (p := 1) (n := n) (by simp)).norm_left
  refine (isBigO_of_le _ ?_).trans (hg.add hc)
  intro t
  have hm := hp.map (evalRingHom t)
  have k : (p.map (evalRingHom t)).IsRoot (f t) := by rw [IsRoot.def,eval_map,h]
  have b := (k.norm_lt_cauchyBound hm.ne_zero).le
  rw [cauchyBound,hm.leadingCoeff,nnnorm_one,div_one,hp.natDegree_map] at b
  have hb : ‖f t‖₊ ≤ (∑ i ∈ s, ‖(p.coeff i).eval t‖₊) + 1 :=
    b.trans (add_le_add_left (Finset.sup_le (fun i hi => by
      rw [coeff_map]; exact Finset.single_le_sum (f := fun j => ‖(p.coeff j).eval t‖₊)
        (by intros; positivity) hi)) _)
  rw [Real.norm_of_nonneg (by positivity)]
  simpa using NNReal.coe_le_coe.mpr hb

open Function

variable {ι : Type} {g : (ι → ℂ) → ℂ}

lemma degree_bound (p : MvPolynomial ι ℂ) : ∃ n : ℕ,
    ∀ y : ι → ℂ[X], (∀ i, (y i).natDegree ≤ 1) →
      (MvPolynomial.aeval y p).natDegree ≤ n := by
  induction p using MvPolynomial.induction_on with
  | C c => exact ⟨0,fun _ _ => by simp⟩
  | add p q hp hq =>
    obtain ⟨m,hm⟩ := hp
    obtain ⟨n,hn⟩ := hq
    refine ⟨max m n, fun y hy => ?_⟩
    rw [map_add]
    exact (natDegree_add_le ..).trans (max_le_max (hm y hy) (hn y hy))
  | mul_X p i hp =>
    obtain ⟨m,hm⟩ := hp
    refine ⟨m+1, fun y hy => ?_⟩
    rw [map_mul, MvPolynomial.aeval_X]
    exact natDegree_mul_le.trans (add_le_add (hm y hy) (hy i))

lemma slices [DecidableEq ι] (hc : Continuous g) (h : Integral MvPolynomial.eval g) :
    ∃ n, ∀ (x : ι → ℂ) (i : ι), ∃ p : ℂ[X], p.natDegree ≤ n ∧
      ∀ t, p.eval t = g (update x i t) := by
  obtain ⟨p,hp,h⟩ := h
  choose d hd using fun j => degree_bound (p.coeff j)
  refine ⟨(Finset.range p.natDegree).sup d, fun x i => ?_⟩
  let y := update (fun i => C (x i)) i X
  let u := (MvPolynomial.aeval (R := ℂ) y).toRingHom
  refine poly_one_variable
    (hc.comp ((continuous_update i).comp (continuous_const.prodMk continuous_id)))
    _ (hp.map u) ?_ _ ?_
  · intro t
    have e : (evalRingHom t).comp u = MvPolynomial.eval (update x i t) := by
      ext j
      · simp [u]
      · by_cases hj : j = i <;> simp [u,y,hj]
    rw [eval₂_map, e]
    exact h _
  · rw [hp.natDegree_map]
    intro j hj
    rw [coeff_map]
    refine (hd j y ?_).trans (Finset.le_sup (Finset.mem_range.mpr hj))
    intro k; by_cases hk : k = i <;> simp [y,hk]

theorem polynomial [Finite ι] (hc : Continuous g) (h : Integral MvPolynomial.eval g) :
    ∃ p : MvPolynomial ι ℂ, ∀ x, MvPolynomial.eval x p = g x := by
  classical
  cases nonempty_fintype ι
  obtain ⟨n,hn⟩ := slices hc h
  let D := Finset.range (n+1)
  let v : ℕ → ℂ := Nat.cast
  have hv : Set.InjOn v D := Nat.cast_injective.injOn
  suffices ∀ (s : Finset ι) (z : ι → ℂ),
      ∃ p : MvPolynomial ι ℂ, ∀ x, MvPolynomial.aeval x p = g (s.piecewise x z) by
    simpa [MvPolynomial.aeval_eq_eval] using this Finset.univ 0
  intro s
  induction s using Finset.induction_on with
  | empty => exact fun z => ⟨MvPolynomial.C (g z),by simp⟩
  | @insert i s hi ih =>
    intro z
    choose p hp using fun j => ih (update z i (v j))
    refine ⟨∑ j ∈ D, p j * aeval (MvPolynomial.X i) (Lagrange.basis D v j), fun x => ?_⟩
    obtain ⟨q,hq,e⟩ := hn (s.piecewise x z) i
    have hd : q.degree < ↑D.card := degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr
      (by simpa [D, Nat.lt_succ_iff] using hq))
    rw [Finset.piecewise_insert, ← e, Lagrange.eq_interpolate hv hd, Lagrange.interpolate_apply,
      eval_finsetSum, map_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [map_mul,hp,eval_mul,eval_C,e,← aeval_algHom_apply,MvPolynomial.aeval_X]
    have he : s.piecewise x (update z i (v j)) = update (s.piecewise x z) i (v j) := by
      ext k; by_cases hk : k = i <;> simp [hk, Finset.piecewise, hi]
    rw [he]
    rfl

end BSD.Common.Arch.AffineGrowth

end OAI.NumberTheory.BirchSwinnertonDyer

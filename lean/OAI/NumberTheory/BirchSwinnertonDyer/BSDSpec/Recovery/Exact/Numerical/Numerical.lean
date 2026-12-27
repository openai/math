module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Exact.Sound
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.FP.AF.Matrix
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.FP.Bisect
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Fan.Quad

/-!
# FP numerical evaluation of exact expressions
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Exact

open FP Set

namespace Numerical

variable {α : Type} [Code α]

lemma via_step {f : α → ℝ} (h : ∀ i, |f i| ≤ 1)
    {s : α × ℚ → ℝ} (hs : AR s)
    (he : ∀ i (q : ℚ), |(q:ℝ)| ≤ 1 → |s (i,q) - f i| ≤ 1/2 * |q - f i|) : AR f := by
  refine AF.bracket FE.one.neg FE.one (fun i => abs_le.mp (h i))
    (AF.sub (AF.ratCastR .second) hs) F.second.succ ?_ ?_
  · dsimp only
    intro i n q hq hi
    have := ulp_pos n
    have a := he i q (abs_le.mpr ⟨hq, by linarith [(abs_le.mp (h i)).2]⟩)
    rw [abs_le, abs_of_neg (by linarith)] at a
    rw [ulp_succ]
    linarith
  · dsimp only
    intro i n q hq hi
    have := ulp_pos n
    have a := he i q (abs_le.mpr ⟨by linarith [(abs_le.mp (h i)).1], hq⟩)
    rw [abs_le, abs_of_pos (by linarith)] at a
    rw [ulp_succ]
    linarith

lemma scalar_x : AR Scalar.x := by
  apply via_step (s := fun p => p.1.step p.2) (fun i => i.fixed.1)
  · unfold Scalar.step Scalar.scale
    with_reducible_and_instances fun_prop
  · intro i q h
    simpa only [i.fixed.2] using! i.holds.lip _ _ h i.fixed.1

@[local fun_prop]
lemma scalar {s : α → Scalar} (hs : F s) : AR (fun i => (s i).value) := by
  have hx := scalar_x.comp hs
  change AR (fun i => (s i).1 + (s i).2.1 * (s i).x)
  with_reducible_and_instances fun_prop

variable {P : α → Poly} {t y : α → ℂ}

@[local fun_prop]
lemma weight (hP : F P) : F (fun i => (P i).weight) := by
  unfold Poly.weight Scalar.bound
  with_reducible_and_instances fun_prop

@[local fun_prop]
lemma eval (hP : F P) (ht : AC t) (hy : AC y) :
    AC (fun i => (P i).eval (t i) (y i)) := by
  unfold Poly.eval
  with_reducible_and_instances fun_prop

@[local fun_prop]
lemma small (hP : F P) (ht : AC t) (hy : AC y) :
    AC (fun i => (P i).small (t i) (y i)) := by
  unfold Poly.small
  with_reducible_and_instances fun_prop

lemma fn {b : α → Branch} {u : α → ℝ} (hb : F b) (hu : AR u)
    (hr : ∀ i, ‖(u i:ℂ)‖ ≤ 32) : AC (fun i => (b i).fn (u i)) := by
  let r (i : α) := ((b i).y (u i)).re
  have e (i : α) : (r i:ℂ) = (b i).y (u i) :=
    Complex.conj_eq_iff_re.mp ((b i).conj_y (u i) (hr i))
  have ha : AR r := by
    refine via_step (s := fun p => ((b p.1).step (u p.1) (p.2:ℝ)).re)
      (fun i => (Complex.abs_re_le_norm _).trans ((b i).fixed (hr i)).1) ?_ ?_
    · unfold Branch.step
      with_reducible_and_instances fun_prop
    · intro i q h
      apply (Complex.abs_re_le_norm ((b i).step (u i) (q:ℝ) - (b i).y (u i))).trans
      obtain ⟨hy,eq⟩ := (b i).fixed (hr i)
      have := ((b i).holds (hr i)).lip ((q:ℝ):ℂ) _ (by rwa [Complex.norm_real]) hy
      rwa [eq, ← e i, ← Complex.ofReal_sub, Complex.norm_real, e i] at this
  have : AC (fun i => (b i).y (u i)) := ha.ofReal.congr e
  exact (eval hb.snd.snd hu.ofReal this).div <| (AF.one.add
    (small hb.snd.fst hu.ofReal this)).invC (.const 1) fun i =>
      (by norm_num [ulp] : ulp 1 ≤ 1/2).trans ((b i).denom_ge (hr i) ((b i).fixed (hr i)).1)

@[local fun_prop]
lemma integral : AR Branch.integral := by
  have hi (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : ‖(t:ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
    exact ht.2
  have h : FR (fun b : Branch => b.bound) := by unfold Branch.bound; fun_prop
  obtain ⟨d,hd,hd'⟩ := h.size
  have e : AC (fun b : Branch => ∫ t : ℝ in 0..1, b.fn t) := by
    refine Fan.quad (fun hb hu hr => fn hb hu (fun i =>
      (hi _ (hr i)).trans (by norm_num))) hd ?_
    intro b t ht z hz
    have h1 : dist z t ≤ 1 :=
      hz.trans (div_le_one_of_le₀ (by simp) (by positivity))
    rw [dist_eq_norm] at h1
    have h2 : ‖z‖ < 32 :=
      (norm_le_norm_sub_add z t).trans_lt (by linarith [hi t ht])
    refine ⟨(b.analytic_fn h2).differentiableAt,
      ((b.fn_bound h2.le).trans ((le_abs_self _).trans (hd' b))).trans ?_⟩
    rw [← mul_one (d b:ℝ), Real.exp_nat_mul]
    gcongr
    linarith [Real.add_one_le_exp 1]
  refine e.re.congr fun b => (Complex.reCLM.intervalIntegral_comp_comm ?_).symm
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le zero_le_one]
  exact fun t ht => ((b.analytic_fn ((hi t ht).trans_lt (by norm_num))).continuousAt.comp
    Complex.continuous_ofReal.continuousAt).continuousWithinAt

theorem value : AR Expression.value := by
  have : AR (fun e : Expression => detN e.2.length (fun i j =>
      Branch.integral (((e.2[i]?.getD [])[j]?).getD ([],[],[])))) := by
    with_reducible_and_instances fun_prop
  unfold Expression.value
  apply AF.mul
  · unfold Expression.factor; with_reducible_and_instances fun_prop
  apply AF.absR
  refine this.congr fun e => congrArg Matrix.det ?_
  ext i j
  simp [matN,Expression.matrix]

theorem approximation :
    ∃ g : Expression × ℕ → ℚ, F g ∧ ∀ e n, |e.value - g (e,n)| ≤ 1 / 2^n := by
  obtain ⟨g,hg,h⟩ := value
  exact ⟨g,hg, fun e n => by rw [abs_sub_comm, one_div]; exact h e n⟩

end Numerical
end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Exact

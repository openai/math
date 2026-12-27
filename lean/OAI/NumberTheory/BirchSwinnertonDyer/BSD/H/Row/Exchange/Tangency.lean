module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row.Exchange.Curvature

/-!
# Differentiability at product scales
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row.Exchange

open Real Filter Set
open scoped Topology

private theorem touch {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℝ} {x : E} (h : ConvexOn ℝ univ f) (dg : DifferentiableAt ℝ g x)
    (le : f ≤ g) (eq : g x = f x) :
    DifferentiableAt ℝ f x := by
  obtain ⟨d,hd⟩ := dg
  rw [hasFDerivAt_iff_isLittleO_nhds_zero] at hd
  refine ⟨d, hasFDerivAt_iff_isLittleO_nhds_zero.mpr (.of_bound fun c hc => ?_)⟩
  have t : Tendsto Neg.neg (𝓝 (0:E)) (𝓝 0) := by simpa using continuous_neg.tendsto (0:E)
  filter_upwards [hd.bound hc, t.eventually (hd.bound hc)] with v hp hn
  have hm := h.2 (mem_univ (x+v)) (mem_univ (x+ -v))
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  rw [show (1/2:ℝ) • (x+v) + (1/2:ℝ) • (x+ -v) = x by module, smul_eq_mul, smul_eq_mul] at hm
  rw [map_neg, norm_neg] at hn
  rw [norm_eq_abs, abs_le]
  constructor <;> linarith [le (x+v), le (x+ -v),
    (le_abs_self _).trans hp, (le_abs_self _).trans hn]

private theorem tangent {g : ℝ → ℝ} (h : ConvexOn ℝ univ g) :
    ∃ d, ∀ t, g 0 + t*d ≤ g t := by
  have z : 0 ∈ interior (univ : Set ℝ) := by simp
  refine ⟨derivWithin g (Ioi 0) 0, fun t => ?_⟩
  rcases lt_trichotomy t 0 with ht|rfl|ht
  · have k := (h.slope_le_leftDeriv_of_mem_interior trivial z ht).trans
      (h.leftDeriv_le_rightDeriv_of_mem_interior z)
    rw [slope_def_field, div_le_iff₀ (by linarith)] at k
    linarith
  · simp
  · have k := h.rightDeriv_le_slope_of_mem_interior z trivial ht
    rw [slope_def_field, le_div_iff₀ (by linarith)] at k
    linarith

variable {I : Type} [Fintype I] {f : (I → ℝ) → ℝ} {x : I → ℝ}

theorem Stack.linear (h : Stack f) (x u : I → ℝ) :
    ConvexOn ℝ univ (fun t : ℝ => f (x + t • u)) := by
  convert! h.convex.comp_affineMap (AffineMap.lineMap x (x+u)) using 1
  ext t; simp [AffineMap.lineMap_apply,add_comm]

private theorem inf_diff (h : Stack f) {u v : I → ℝ}
    (hu : DifferentiableAt ℝ (fun t : ℝ => f (x + t • u)) 0)
    (hv : DifferentiableAt ℝ (fun t : ℝ => f (x + t • v)) 0) :
    DifferentiableAt ℝ (fun t : ℝ => f (x + t • (u ⊓ v))) 0 := by
  obtain ⟨d,hd⟩ := tangent (h.linear x (u ⊔ v))
  have k : DifferentiableAt ℝ (fun t => f x + t*d) 0 := by fun_prop
  refine touch (h.linear ..) ((hu.add hv).sub k) ?_ (by simp)
  intro t
  have p := h.submod (x+t • u) (x+t • v)
  rw [← add_sup, ← add_inf] at p
  simp only [zero_smul,add_zero] at hd
  simp only [Pi.add_apply,Pi.sub_apply]
  rcases le_total 0 t with ht|ht
  · have a : t • u ⊔ t • v = t • (u ⊔ v) := funext fun _ => (mul_max_of_nonneg _ _ ht).symm
    have b : t • u ⊓ t • v = t • (u ⊓ v) := funext fun _ => (mul_min_of_nonneg _ _ ht).symm
    rw [a,b] at p
    linarith [hd t]
  · have r : Antitone (t*·) := fun _ _ q => mul_le_mul_of_nonpos_left q ht
    have a : t • u ⊔ t • v = t • (u ⊓ v) := funext fun _ => (r.map_min).symm
    have b : t • u ⊓ t • v = t • (u ⊔ v) := funext fun _ => (r.map_max).symm
    rw [a,b] at p
    linarith [hd t]

theorem Stack.diff [DecidableEq I] (h : Stack f)
    (hd : ∀ i : I, DifferentiableAt ℝ (fun t : ℝ => f (x+t • Pi.single i 1)) 0) :
    DifferentiableAt ℝ f x := by
  cases isEmpty_or_nonempty I
  · exact (differentiableAt_const (f x)).congr_of_eventuallyEq
      (.of_forall fun _ => congrArg _ (Subsingleton.elim ..))
  let c : ℝ := Fintype.card I
  have hc : 0 < c := by unfold c; positivity
  let u i (y : I → ℝ) := x + (c * (y i - x i)) • Pi.single i (1:ℝ)
  have sum : ∑ _i : I, c⁻¹ = 1 := by simp [c]
  have d i : DifferentiableAt ℝ (fun y => f (u i y)) x := by
    exact DifferentiableAt.comp x (g:=fun t : ℝ => f (x+t • Pi.single i 1))
      (f:=fun y => c * (y i - x i)) (by simpa using hd i) (by fun_prop)
  apply touch h.convex (g:=fun y => ∑ i, c⁻¹ • f (u i y))
      (DifferentiableAt.fun_sum fun i _ => (d i).const_smul c⁻¹)
  · intro y
    have e : ∑ i, c⁻¹ • u i y = y := by
      simp only [u,smul_add,smul_smul,inv_mul_cancel_left₀ hc.ne',Finset.sum_add_distrib]
      rw [← Finset.sum_smul,sum,one_smul]
      ext; simp [Pi.single_apply]
    exact (congrArg f e).symm.le.trans
      (h.convex.map_sum_le (fun _ _ => by positivity) sum (fun _ _ => trivial))
  · simp only [u,sub_self,mul_zero,zero_smul,add_zero,← Finset.sum_smul,sum,one_smul]

/-- An interior differentiability point, recentered to scale 1. -/
structure Regular (f : (I → ℝ) → ℝ) : Prop where
  stack : Stack f
  pos : 0 < f 1
  diff : DifferentiableAt ℝ f 1

/-- Expectation at the scale of evaluation. -/
def expect (f : (I → ℝ) → ℝ) : (I → ℝ) →L[ℝ] ℝ :=
  (f 1)⁻¹ • fderiv ℝ f 1

namespace Regular

omit [Fintype I] in
theorem mul (hf : Regular f) (u) : f 1 * expect f u = fderiv ℝ f 1 u := by
  simp [expect,hf.pos.ne']

theorem line (hf : Regular f) (u) :
    HasDerivAt (fun t : ℝ => f (1+t • u)) (f 1 * expect f u) 0 := by
  rw [hf.mul]
  exact hf.diff.hasFDerivAt.comp_hasDerivAt_of_eq 0
    (show HasDerivAt (fun t : ℝ => 1+t • u) u 0 by
      simpa using ((hasDerivAt_id' (0:ℝ)).smul_const u).const_add 1) (by simp)

theorem one (hf : Regular f) : expect f 1 = 1 := by
  have d : HasDerivAt (fun t => (1+t)*f 1) (f 1) 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).const_add 1).mul_const (f 1)
  apply mul_left_cancel₀ hf.pos.ne'
  rw [mul_one]
  apply (hf.line 1).unique (d.congr_of_eventuallyEq ?_)
  filter_upwards [le_mem_nhds (show (-1:ℝ) < 0 by norm_num)] with t ht
  rw [← hf.stack.hom 1 (by linarith), add_smul, one_smul]

theorem support (hf : Regular f) (u) : expect f u ≤ f u / f 1 := by
  have h := (hf.stack.linear ..).le_slope_of_hasDerivAt trivial trivial
    zero_lt_one (hf.line (u-1))
  simp only [slope_def_field, one_smul, zero_smul, add_zero, add_sub_cancel,
    sub_zero, div_one, map_sub,hf.one] at h
  exact (le_div_iff₀ hf.pos).mpr (by linarith)

theorem mono (hf : Regular f) : Monotone (expect f) := by
  intro u v huv
  rw [← sub_nonpos, ← map_sub]
  apply (hf.support _).trans
  exact div_nonpos_of_nonpos_of_nonneg
    ((hf.stack.mono (sub_nonpos.mpr huv)).trans_eq hf.stack.zero) hf.pos.le

variable {J : Type} [Fintype J] {g : (J → ℝ) → ℝ}

theorem marginal (hf : Regular f) (hg : Regular g)
    (π : J → I) (c) (h : ∀ u, g (u ∘ π) = f u * c) (u) :
    expect g (u ∘ π) = expect f u := by
  have e : g 1 = f 1 * c := h 1
  apply mul_left_cancel₀ hg.pos.ne'
  have d := (hf.line u).mul_const c
  rw [mul_right_comm, ← e] at d
  exact (hg.line _).unique (d.congr_of_eventuallyEq
    (.of_forall fun t => h (1+t • u)))

theorem joint (hf : Regular f) (hg : Regular g)
    {p : (I × J → ℝ) → ℝ} (hp : Stack p)
    (fst : ∀ u, p (u ∘ Prod.fst) = f u * g 1)
    (snd : ∀ u, p (u ∘ Prod.snd) = g u * f 1) :
    Regular p := by
  classical
  have e : p 1 = f 1 * g 1 := fst 1
  refine ⟨hp, e.symm ▸ mul_pos hf.pos hg.pos, hp.diff ?_⟩
  rintro ⟨i,j⟩
  let u : I → ℝ := Pi.single i 1
  let v : J → ℝ := Pi.single j 1
  have eq : Pi.single (i,j) 1 = u ∘ Prod.fst ⊓ v ∘ Prod.snd := by
    ext ⟨a,b⟩
    simp [u,v,Pi.single_apply]
    split_ifs <;> norm_num <;> aesop
  rw [eq]
  apply inf_diff hp
  · exact (((hf.line u).mul_const _).congr_of_eventuallyEq
      (.of_forall fun t => fst (1+t • u))).differentiableAt
  · exact (((hg.line v).mul_const _).congr_of_eventuallyEq
      (.of_forall fun t => snd (1+t • v))).differentiableAt

end Regular
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row.Exchange

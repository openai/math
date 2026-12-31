module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Distr.Parameters
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManODEPath
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# Transport and operations

Providers `transport_thm` for propagation of bounds along transport, and
`operations_thm` including transverse Fourier inversion.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Distr

set_option autoImplicit false

@[expose] public section

noncomputable section

open Filter Set MeasureTheory
open scoped Topology ContDiff FastInstances FastInstances.Normed

section

open Ultra
open scoped FastComplex FastFD

/-! ## Iterated pullback -/

namespace Transverse

variable {E F D X G : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [MeasureSpace E]
  {u : Sq (E → F)} {f : D → E} {g : X → D} {y : D} {x : X}

theorem from_onto (hf : Sm f y) (hu : Weak u (f y))
    (hs : Function.Surjective (fderiv ℝ f y)) : Transverse u f y :=
  ⟨hf, hu, fun _ hn he => False.elim (hn (ContinuousLinearMap.ext
    (hs.forall.mpr fun z => DFunLike.congr_fun he z)))⟩

theorem factor₁ (h : Transverse u (f ∘ g) x)
    (hf : Sm f (g x)) (hg : Sm g x) : Transverse u f (g x) := by
  refine ⟨hf, h.weak, fun ξ hn he => h.vertical ξ hn ?_⟩
  rw [fderiv_comp x (hf.cd.differentiableAt (by simp)) (hg.cd.differentiableAt (by simp)),
    ← ContinuousLinearMap.comp_assoc, he]
  rfl

variable [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

theorem carry_clm (h : Transverse u f y) {L : E → F →L[ℝ] G} (hL : Sm L (f y)) :
    Transverse (fun z => L z (u z)) f y :=
  ⟨h.sm, h.weak.clm_apply hL, fun ξ n e => (h.vertical ξ n e).clm_apply hL⟩

variable [FiniteDimensional ℝ D] [MeasureSpace D] [BorelSpace D]
  [Measure.IsAddHaarMeasure (volume : Measure D)]

theorem factor₂ [Calculus] (h : Transverse u (f ∘ g) x)
    (hf : Sm f (g x)) (hg : Sm g x) : Transverse (u ∘ f) g x := by
  have a := h.factor₁ hf hg
  refine ⟨hg, a.pull_weak, fun ξ hn he => a.pull_rf hn fun η eq => h.vertical η ?_ ?_⟩
  · rintro rfl
    exact hn eq.symm
  · rw [fderiv_comp x (hf.cd.differentiableAt (by simp)) (hg.cd.differentiableAt (by simp)),
      ← ContinuousLinearMap.comp_assoc, eq, he]

end Transverse

/-! ## Transport -/

namespace Tr
open Ultra.Extensions

variable {E F : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

open scoped unitInterval

omit [FiniteDimensional ℝ F] in
/-- Unit-time Gronwall, with forcing in any budget but coefficients limited. -/
theorem ode_bound {b : Budget} {M f : Hy (ℝ → F)} {A : Hy (ℝ → F →L[ℝ] F)}
    (he : Ev (∀ t ∈ I, HasDerivAt M (A t (M t) + f t) t))
    (hM : ‖M 0‖ ≲[b] 1)
    (hf : ∀ t : Hy ℝ, Ev (t ∈ I) → ‖f t‖ ≲[b] 1)
    (hA : ∀ t : Hy ℝ, Ev (t ∈ I) → ‖A t‖ ≲ 1)
    {t : Hy ℝ} (ht : Ev (t ∈ I)) :
    ‖M t‖ ≲[b] 1 := by
  obtain ⟨K, hK, hk⟩ := uniformizeBound (· ∈ I) (fun t => ‖A t‖) (fun _ => 1) hA
  obtain ⟨C, hC, hc, hc'⟩ := b.uniform (· ∈ I) (fun t => ‖f t‖) (fun _ => 1) hf
  simp only [abs_norm, abs_one, mul_one] at hk hc'
  have g : gronwallBound ‖M 0‖ K C 1 ≲[b] 1 := by
    simp only [gronwallBound, ite_eq_right hK.ne', div_eq_mul_inv]
    exact (hM.mul_right (.const _)).add
      (((b.bound_one.mpr hC).mul_right (.const _)).mul_right (.const _))
  refine .trans (.of_le (.of_forall (norm_nonneg _)) ?_) g
  filter_upwards [he, ht, hk, hc, hc'] with _ he ht hk hc hf
  have sub : uIcc 0 t ⊆ I := by
    rw [uIcc_of_le ht.1]
    exact Icc_subset_Icc_right ht.2
  refine (norm_le_gronwall
    (fun _ hu => (he _ (sub hu)).hasDerivWithinAt) le_rfl ?_).trans
    (gronwallBound_mono (norm_nonneg _) hc.le hK.le (by
      rw [sub_zero, abs_of_nonneg ht.1]; exact ht.2))
  intro u hu
  refine (norm_add_le ..).trans (add_le_add ?_ (hf _ (sub hu)))
  exact (A u).le_of_opNorm_le (hk _ (sub hu)) _

open Secants

section
omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

/-- One-variable specialization of `Secants.Sep`. -/
abbrev Sep₀ (b : Budget) (x : E) (k : ℕ) (f : Hy (E → F)) : Prop :=
  Sep b x (0:ℝ) k (fun y _ => f y)

theorem sep_val {b : Budget} {x : E} {k : ℕ} {f : Hy (E → F)}
    (hf : Sep₀ b x k f) {y : Hy E} (hy : Near (𝓝 x) y) : ‖f y‖ ≲[b] 1 :=
  (hf.jets hy 0 (.const _)).val

/-- Difference estimates in y for the solution of a linear ODE. -/
theorem sep_ode {b : Budget} {x : E} {k : ℕ}
    {M f : Hy (ℝ → E → F)} {A : Hy (ℝ → E → F →L[ℝ] F)}
    (he : Ev (∀ t ∈ I, ∀ y, HasDerivAt (M · y) (A t y (M t y) + f t y) t))
    (hM : Sep₀ b x k (M 0))
    (hf : ∀ t : Hy ℝ, Ev (t ∈ I) → Sep₀ b x k (f t))
    (hA : ∀ t : Hy ℝ, Ev (t ∈ I) → Sep₀ b x k (A t))
    (ha : ∀ t : Hy ℝ, Ev (t ∈ I) → ∀ y : Hy E, Near (𝓝 x) y → ‖A t y‖ ≲ 1) :
    ∀ t : Hy ℝ, Ev (t ∈ I) → Sep₀ b x k (M t) := by
  induction k using Nat.strong_induction_on generalizing M f with
  | h k ih =>
    intro t ht
    refine .mk (fun y hy _ _ => .const ?_) fun j hj s => ?_
    · exact ode_bound (he.mono fun h t ht => h t ht y)
        (sep_val hM hy) (fun t g => sep_val (hf t g) hy)
        (fun t g => ha t g y hy) ht
    · have hA' (t : Hy ℝ) (ht : Ev (t ∈ I)) : Sep₀ b x j (A t) := (hA t ht).down hj.le
      have m := ih j hj he (hM.down hj.le) (fun t g => (hf t g).down hj.le) hA'
      refine ih j hj (M := fun t => s.dif (M t)) (f := fun t y =>
        s.dif (A t) y (M t (y+s.v)) + s.dif (f t) y)
        ?_ (hM.dif hj s) ?_ hA' t ht
      · filter_upwards [he] with _ he t ht y
        simp only [Step.dif, map_smul, smul_apply, ← smul_add, map_sub, sub_apply,
          ← add_assoc]
        rw [add_comm (_ - _), sub_add_sub_cancel, ← add_sub_add_comm]
        exact ((he t ht _).sub (he t ht _)).const_smul _
      · exact fun t g => (((hA t g).dif hj s).bilinear (.id ℝ _) ((m t g).shift s)).add
          ((hf t g).dif hj s)

end

omit [FiniteDimensional ℝ E] in
theorem sep_iff {b : Budget} {x : E} {f : Hy (E → F)} :
    (∀ k, Sep₀ b x k f) ↔ Jets b x f := by
  constructor
  · exact Jets.criterion (fun f => ∀ k, Sep₀ b x k f)
      (fun _ h _ => sep_val (h 0))
      (fun _ h s j => (h _).dif (Nat.lt_succ_self j) s)
  · intro h k
    induction k using Nat.strong_induction_on generalizing f with
    | h k ih =>
      exact .mk (fun y hy _ _ => .const (h y hy).val)
        fun j hj s => ih j hj (h.dif s)

/-- Smooth linear evolution with parameters. -/
theorem exists_matrix {A : E × ℝ → F →L[ℝ] F} (hA : ContDiff ℝ ∞ A) (i : F) :
    ∃ M : E × ℝ → F, ContDiff ℝ ∞ M ∧ (∀ y, M (y,0) = i) ∧
      ∀ y t, HasDerivAt (fun t => M (y,t)) (A (y,t) (M (y,t))) t := by
  choose m hm hd using fun y : E => exists_homogeneous_ode isPreconnected_univ
    ((hA.continuous.comp (continuous_const (y := y) |>.prodMk continuous_id)).continuousOn)
    (mem_univ 0) i
  refine ⟨Function.uncurry m, ?_, hm,
    fun y t => (hd y t (mem_univ _)).hasDerivAt univ_mem⟩
  -- Smoothness from the flow in (y,m).
  let V : ℝ × E × F → E × F := fun p => (0, A (p.2.1,p.1) p.2.2)
  have hv : ContDiff ℝ ∞ V :=
    contDiff_const.prodMk ((hA.comp (contDiff_snd.fst.prodMk contDiff_fst)).clm_apply
      contDiff_snd.snd)
  let P := ode univ V
  have hP : P.Good := ode_good_of_contDiff isOpen_univ (hv.of_le (by simp))
  have sol (y : E) : P.Sol (fun t => (y,m y t)) univ :=
    fun t ht => ⟨mem_univ _, ((hasFDerivAt_const y _).prodMk (hasFDerivAt_id _)).comp_hasDerivAt t
      ((hd y t ht).hasDerivAt univ_mem) |>.hasDerivWithinAt⟩
  have eq : Function.uncurry m = fun p => (P.flowMap (0,(p.1,i),p.2)).2 := by
    ext ⟨y,t⟩
    rw [← hm y]
    exact congrArg Prod.snd (hP.eq_of_sol isPreconnected_univ (sol y) trivial trivial).symm
  rw [eq, contDiff_iff_contDiffAt]
  rintro ⟨y,t⟩
  have hl : P.Lives 0 (y,i) t := by
    rw [← hm y]
    exact hP.lives_of_sol isPreconnected_univ (sol y) trivial trivial
  have hs : ContDiff ℝ ∞ (fun p : E × ℝ => ((0:ℝ),(p.1,i),p.2)) :=
    contDiff_const.prodMk ((contDiff_fst.prodMk contDiff_const).prodMk contDiff_snd)
  exact ((hP.contDiffAt_flowMap hl (by simp) (by simp)
    (fun _ _ => hv.contDiffAt)).comp (y,t) hs.contDiffAt).snd

variable {b : Budget}

def LimVal (C : Hy (E → F)) (x : E) : Prop :=
  ∀ y : Hy E, Near (𝓝 x) y → ‖C y‖ ≲ 1

/-- Global coefficient bounds for convenience. -/
structure Coeff (b : Budget) (C : Hy (E → F)) : Prop where
  cd : Ev (ContDiff ℝ ∞ C)
  cb : ∀ x, CB b C x 1
  lim : ∀ x, LimVal C x

theorem Coeff.matrix {A : Hy (E × ℝ → F →L[ℝ] F)}
    (hA : Coeff b A) (i : F) :
    ∃ M : Hy (E × ℝ → F),
      Ev (ContDiff ℝ ∞ M ∧ (∀ y, M (y,0) = i) ∧
        ∀ y t, HasDerivAt (fun t => M (y,t)) (A (y,t) (M (y,t))) t) ∧
      ∀ t : Hy ℝ, Ev (t ∈ I) → ∀ x, CB b (fun y => M (y,t)) x 1 := by
  obtain ⟨M, h⟩ := ev_exists.mp (hA.cd.mono fun g => exists_matrix g i)
  refine ⟨M,h, fun t ht x => .of_jet (.of_cd (fun _ _ => h.left.mono fun cd =>
    (cd.comp (contDiff_id.prodMk contDiff_const)).contDiffAt)) (.of_forall (fun x => ?_))⟩
  refine sep_iff.mp fun k => sep_ode (M := fun t y => M (y,t))
    (f := fun _ _ => 0) (A := fun t y => A (y,t)) ?_ ?_ ?_ ?_ ?_ t ht
  · filter_upwards [h.right.right] with _ h t _ y
    rw [add_zero]
    exact h y t
  · refine sep_iff.mpr (fun _ _ => (AllJetAt.const (.const ‖i‖)).congr ?_) k
    exact h.right.left.mono fun g => .of_forall g
  · exact fun _ _ => sep_iff.mpr (fun _ _ => .const (.const _)) k
  · intro t ht
    obtain ⟨_, -, hn⟩ := isCompact_Icc.exists_near ht
    exact sep_iff.mpr (fun _ hy =>
      ((hA.cb _).comp (cnear_id.prodMk (.const hn))).jet hy) k
  · intro t ht y hy
    obtain ⟨_, -, hn⟩ := isCompact_Icc.exists_near ht
    exact hA.lim _ _ (hy.prodMk hn)

/-! ### Flow -/

def P (V : E → E) : Evolution E :=
  ode univ (V ∘ Prod.snd)

/-- Flow from time zero. -/
def G (V : E → E) (p : E × ℝ) : E :=
  (P V).flowMap (0, p)

omit [FiniteDimensional ℝ E] in
theorem G_zero (V : E → E) (y : E) : G V (y,0) = y :=
  Evolution.flow_self ..

section

variable {V : E → E} (h : Test V univ)
include h

theorem good : (P V).Good :=
  ode_good_of_contDiff isOpen_univ ((h.cd.comp contDiff_snd).of_le (by simp))

theorem lives (s : ℝ) (y : E) (t : ℝ) : (P V).Lives s y t := by
  obtain ⟨K,hK⟩ := h.cd.lipschitzWith_of_hasCompactSupport h.compact (by simp)
  obtain ⟨γ,hγ,rfl⟩ := ode_solvable isPreconnected_univ
    (h.cd.continuous.comp continuous_snd).continuousOn continuousOn_const
    (fun _ _ => hK) (mem_univ s) y
  rw [univ_prod_univ] at hγ
  exact (good h).lives_of_sol isPreconnected_univ hγ trivial trivial

theorem flow_cd : ContDiff ℝ ∞ (P V).flowMap :=
  contDiff_iff_contDiffAt.mpr fun _ =>
    (good h).contDiffAt_flowMap (lives h ..) (by simp) (by simp)
      fun _ _ => (h.cd.comp contDiff_snd).contDiffAt

theorem G_cd : ContDiff ℝ ∞ (G V) :=
  (flow_cd h).comp (contDiff_const.prodMk contDiff_id)

theorem G_deriv (y : E) (t : ℝ) :
    HasDerivAt (fun t => G V (y,t)) (V (G V (y,t))) t :=
  (good h).hasDerivAt (lives h ..)

theorem G_surj (y : E) (t : ℝ) :
    Function.Surjective (fderiv ℝ (fun y => G V (y,t)) y) :=
  ((good h).stateDeriv_isInvertible (lives h ..)
    (fun _ _ => ((h.cd.comp contDiff_snd).of_le (by simp)).contDiffAt)).surjective

end

structure FieldOK (V : Hy (E → E)) (V₀ : E → E) : Prop where
  ev : Ev (Test V univ)
  test : Test V₀ univ
  cnear : ∀ x, CNear V V₀ x

variable {V : Hy (E → E)} {V₀ : E → E}

theorem FieldOK.flow (h : FieldOK V V₀) (p : E × ℝ) : CNear (G V) (G V₀) p := by
  suffices c : CNear (P V).flowMap (P V₀).flowMap (0,p) from
    c.comp ((CNear.const (.const 0)).prodMk cnear_id)
  refine ⟨.of_cd (fun _ _ => h.ev.mono fun g => (flow_cd g).contDiffAt), .of_forall fun _ => ?_⟩
  apply And.left <| (good h.test).tendsCAt_flowMap (lives h.test ..) (h.ev.mono good)
    (by simp) (by simp) (fun _ _ => .of_forall fun _ => trivial) (fun _ _ => ?_)
  exact ((h.cnear _).comp (Sm.cnear (.of_forall fun _ => contDiffAt_snd))).tends

structure Back (V : E → E) (C : E → F →L[ℝ] F) (M : E × ℝ → F →L[ℝ] F) : Prop where
  cd : ContDiff ℝ ∞ M
  init : ∀ y, M (y,0) = .id ℝ F
  deriv : ∀ y t, HasDerivAt (fun t => M (y,t)) ((M (y,t)).comp (C (G V (y,t)))) t

variable {C : Hy (E → F →L[ℝ] F)}

theorem Coeff.back (h : Coeff b C) (v : FieldOK V V₀) :
    ∃ M : Hy (E × ℝ → F →L[ℝ] F), Ev (Back V C M) ∧
      ∀ t : Hy ℝ, Ev (t ∈ I) → ∀ x, CB b (fun y => M (y,t)) x 1 := by
  let L := (ContinuousLinearMap.compL ℝ F F F).flip
  suffices a : Coeff b (fun p => L (C (G V p))) by
    obtain ⟨M, e, cb⟩ := a.matrix (.id ℝ F)
    exact ⟨M, e.mono (fun p => ⟨p.1,p.2.1,p.2.2⟩), cb⟩
  refine ⟨(h.cd.and v.ev).mono (fun p => L.contDiff.comp (p.1.comp (G_cd p.2))),
    fun p => ((h.cb _).comp (v.flow p)).clm L, fun p z hz => ?_⟩
  refine .trans (.of_le (.of_forall (norm_nonneg _)) (.of_forall (L.le_opNorm _))) ?_
  simpa only [one_mul] using (Bound.const ‖L‖).mul (h.lim _ _ ((v.flow p).near hz))

def src (V : E → E) (C : E → F →L[ℝ] F) (u : E → F) (y : E) : F :=
  fderiv ℝ u y (V y) + C y (u y)

def carry (V : E → E) (M : E × ℝ → F →L[ℝ] F) (u : E → F) (p : E × ℝ) : F :=
  M p (u (G V p))

theorem Back.transport {V : E → E} {C : E → F →L[ℝ] F}
    {M : E × ℝ → F →L[ℝ] F} {y : E} {u : E → F}
    (h : Back V C M) (hv : Test V univ)
    (hu : ∀ t ∈ I, ContDiffAt ℝ ∞ u (G V (y,t)))
    (hs : ∀ t ∈ I, ContDiffAt ℝ ∞ (src V C u) (G V (y,t))) :
    carry V M u (y,1) - ∫ t in I, carry V M (src V C u) (y,t) = u y := by
  have hd : ∀ t ∈ uIcc (0:ℝ) 1, HasDerivAt (fun t => carry V M u (y,t))
      (carry V M (src V C u) (y,t)) t := by
    rw [uIcc_of_le zero_le_one]
    intro t ht
    unfold carry src
    rw [map_add, add_comm]
    exact (h.deriv y t).clm_apply (((hu t ht).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt
      t (G_deriv hv y t))
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd, sub_sub_cancel, carry, G_zero, h.init]
  · rfl
  · apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le zero_le_one]
    intro t ht
    exact ((h.deriv y t).continuousAt.clm_apply
      ((hs t ht).continuousAt.comp (f := fun t => G V (y,t))
        (G_deriv hv y t).continuousAt)).continuousWithinAt

variable [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]
  [Calculus]

theorem Back.transverse {V : E → E} {C : E → F →L[ℝ] F}
    {M : E × ℝ → F →L[ℝ] F} {y : E} {t : ℝ} {u : Sq (E → F)}
    (h : Back V C M) (hv : Test V univ) (hu : Weak u (G V (y,t))) :
    Transverse (carry V M u) (fun z => (z,t)) y := by
  have f : Sm (G V) (y,t) := .of_forall fun _ => (G_cd hv).contDiffAt
  have g : Sm (fun z => (z,t)) y :=
    .of_forall fun _ => contDiffAt_id.prodMk contDiffAt_const
  have a := Transverse.from_onto (f.comp (f := fun z => (z,t)) g) hu (G_surj hv y t)
  exact (a.factor₂ f g).carry_clm (.of_forall fun _ => h.cd.contDiffAt)

variable {r : Hy ℝ} {u : Hy (Sq (E → F))} {x : E}

theorem carry_db {M : Hy (E × ℝ → F →L[ℝ] F)} {t : Hy ℝ} {t₀ : ℝ}
    (h : FieldOK V V₀) (ht : Near (𝓝 t₀) t)
    (hm : CB b (fun y => M (y,t)) x 1) (hu : DB b u (G V₀ (x,t₀)) r) :
    DB b (fun y => carry V M u (y,t)) x r :=
  ((hu.pull_submersion (f₀ := (G V₀) ∘ (fun y => (y,t₀)))
    ((h.flow _).comp (cnear_id.prodMk (.const ht)))
    (G_surj h.test x t₀)).clm_apply hm).one_mul

/-- Global-fields, unit-time version of transport. Flow from x with V;
deduce bound at x from source along limiting curve and bound at its end. -/
theorem transport_unit (hb : DCountable b)
    (v : FieldOK V V₀) (c : Coeff b C)
    (hw : ∀ t ∈ I, HWeak u (G V₀ (x,t)))
    (hs : ∀ t ∈ I, DB b (src V C u) (G V₀ (x,t)) r)
    (hu : DB b u (G V₀ (x,1)) r) :
    DB b u x r := by
  obtain ⟨M, back, cb⟩ := c.back v
  have ev (y : Hy E) (hy : Near (𝓝 x) y) : Ev (∀ t ∈ I,
      Weak u (G V (y,t)) ∧ Weak (src V C u) (G V (y,t))) := by
    refine ev_forall.mpr fun t => ev_imp.mpr fun ht => ?_
    obtain ⟨_, hm, hn⟩ := isCompact_Icc.exists_near ht
    have h := (v.flow _).near (hy.prodMk hn)
    exact ((hw _ hm).ev h).and ((hs _ hm).hweak.ev h)
  have db : DB b (avg I (carry V M (src V C u))) x r := by
    refine Calculus.avg_db_slice hb isCompact_Icc (exists_set_of_near _ ?_) (fun t ht => ?_)
    · intro y hy
      filter_upwards [v.ev, back, ev y hy] with _ v h e t ht
      exact h.transverse v (e t ht).2
    · obtain ⟨_, hm, hn⟩ := isCompact_Icc.exists_near ht
      exact carry_db v hn (cb t ht x) (hs _ hm)
  have last := carry_db v (.const 1) (cb 1 (.of_forall unitInterval.one_mem) x) hu
  refine (last.sub db).congr fun y hy => ?_
  filter_upwards [v.ev, back, ev y hy] with _ v h e _
  exact (h.transport v (fun t ht => (e t ht).1.reps.cd)
    (fun t ht => (e t ht).2.reps.cd)).symm

/-! ### Localization and time change -/

section
omit [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]
  [FiniteDimensional ℝ F] [Calculus]

variable {χ : E → ℝ} {s : Set E} {f : Hy (E → F)}

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedSpace ℝ F] in
theorem LimVal.eventually (h : LimVal f x) : ∀ᶠ z in 𝓝 x, LimVal f z := by
  obtain ⟨K,hK,t,ht,e⟩ := uniformizeBound_near (fun _ => True) (fun y => ‖f y‖)
    (fun _ => 1) (fun y hy _ => h y hy)
  exact (eventually_eventually_nhds.mpr ht).mono fun _ hm _ hy =>
    ⟨K, hK, (e.and (hy.ev hm)).mono fun p => p.1 _ p.2 trivial⟩

theorem cut_cb (hχ : Test χ s) (h : ∀ y ∈ s, CB b f y 1) :
    Ev (Test (fun y => χ y • f y) univ) ∧ ∀ x, CB b (fun y => χ y • f y) x 1 := by
  constructor
  · exact (HSm.compact hχ.compact (fun y g => (h y (hχ.support g)).hsm)).mono fun g =>
      (hχ.tsupp.smul_right g).mono (subset_univ _)
  intro x
  by_cases hx : x ∈ tsupport χ
  · exact ((hχ.sm.cb.mono_budget b.base_le).smul (h x (hχ.support hx))).one_mul
  · exact CB.zero.congr fun _ hy => (hy.ev (notMem_tsupport_iff_eventuallyEq.mp hx)).mono
      fun e => by rw [e, Pi.zero_apply, zero_smul]; rfl

theorem coeff_cut (hχ : Test χ s) (h : ∀ y ∈ s, CB b f y 1)
    (l : ∀ y ∈ s, LimVal f y) :
    Coeff b (fun y => χ y • f y) := by
  obtain ⟨he,hb⟩ := cut_cb hχ h
  refine ⟨he.mono Test.cd, hb, fun x y hy => ?_⟩
  by_cases hx : x ∈ tsupport χ
  · simp only [norm_smul]
    simpa only [one_mul] using (bound_near (hχ.sm.cnear.near hy).norm).mul
      (l x (hχ.support hx) y hy)
  · exact .of_le (.of_forall (norm_nonneg _)) ((hy.ev (notMem_tsupport_iff_eventuallyEq.mp hx)).mono
      fun e => by simpa only [e, Pi.zero_apply, zero_smul, norm_zero] using (zero_le_one' ℝ))

theorem field_cut (hχ : Test χ s) (h : ∀ y ∈ s, CNear V V₀ y) :
    FieldOK (fun y => χ y • V y) (fun y => χ y • V₀ y) := by
  obtain ⟨he,hb⟩ := cut_cb hχ (fun y g => (h y g).cb)
  refine ⟨he, (hχ.smul_right (fun y g => (h y g).sm)).mono (subset_univ _),
    fun x => .of_pointwise (hb x) (.of_forall fun y => ?_)⟩
  by_cases hy : y ∈ tsupport χ
  · exact (Near.const _).smul ((h y (hχ.support hy)).near (.const _))
  · simp only [image_eq_zero_of_notMem_tsupport hy, zero_smul]
    exact .const _

end

end Tr

open Tr in
open scoped unitInterval in
/-- Transport of distributional bounds. -/
theorem transport_thm [Calculus] : Transport where
  db_transport' := by
    intro E _ _ _ _ _ _ F _ _ _ u V C x V₀ b r s t t' hb hs ht ht' hv hc lim dx hw hsrc hu
    let a := t - t'
    let q : ℝ → ℝ := fun w => t' + w * a
    have qs {w} (h : w ∈ I) : q w ∈ s :=
      hs.ordConnected.uIcc_subset ht' ht (pathTime_mem t' t ⟨w,h⟩)
    have dq (w) : HasDerivAt q a w := by
      simpa only [one_mul] using! ((hasDerivAt_id w).mul_const a).const_add t'
    let γ := x ∘ q
    have dγ (w) (h : w ∈ I) : HasDerivAt γ (a • V₀ (γ w)) w :=
      (dx _ (qs h)).scomp w (dq w)
    have start : γ 0 = x t' := by simp [γ,q]
    have finish : γ 1 = x t := by simp [γ,q,a]
    have hk : IsCompact (γ '' I) :=
      isCompact_Icc.image_of_continuousOn fun w h =>
        (dγ w h).continuousAt.continuousWithinAt
    let s' := {y | CNear V V₀ y ∧ CB b C y 1 ∧ LimVal C y}
    obtain ⟨f,hf,e⟩ := exists_cutoff (s := s') hk (by
      rintro _ ⟨w,h,rfl⟩
      exact (hv _ (qs h)).eventually.and
        ((hc _ (qs h)).eventually.and (LimVal.eventually (lim _ (qs h)))))
    let χ : E → ℝ := fun y => a * f y
    have hχ : Test χ s' := hf.clm (ContinuousLinearMap.mul ℝ ℝ a)
    have v := field_cut hχ (fun _ h => h.1)
    have c := coeff_cut hχ (fun _ h => h.2.1) (fun _ h => h.2.2)
    have sol : (P (fun y => χ y • V₀ y)).Sol γ I := by
      refine fun w h => ⟨trivial, ?_⟩
      change HasDerivWithinAt γ ((a * f (γ w)) • V₀ (γ w)) _ _
      rw [(e _ ⟨w,h,rfl⟩).self_of_nhds, Pi.one_apply, mul_one]
      exact (dγ w h).hasDerivWithinAt
    have g (w) (h : w ∈ I) : G (fun y => χ y • V₀ y) (γ 0,w) = γ w :=
      (good v.test).eq_of_sol isPreconnected_Icc sol unitInterval.zero_mem h
    rw [← start]
    refine transport_unit hb v c (fun w h => ?_) (fun w h => ?_) ?_
    · rw [g w h]
      exact hw _ (qs h)
    · rw [g w h]
      unfold src
      simpa only [map_smul, smul_apply, ← smul_add] using!
        ((hsrc _ (qs h)).smul (hχ.sm.cb.mono_budget b.base_le)).one_mul
    · rw [g _ unitInterval.one_mem, finish]
      exact hu

/-! ## Fourier δ -/

namespace Delta

open Stab.Laser

variable {E D : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup D] [NormedSpace ℝ D]

def ωtest (a : E → ℂ) (ψ : E → ℝ) (t : ℝ) (y : E) : ℂ →L[ℝ] ℂ :=
  ContinuousLinearMap.mul ℝ ℂ (wave t (ψ y) * a y)

theorem test_ω {a : E → ℂ} {ψ : E → ℝ} {s}
    (ha : Test a s) (hψ : ∀ y ∈ s, Sm ψ y) (t : ℝ) :
    Test (ωtest a ψ t) s := by
  have g : ∀ y ∈ s, Sm (fun y => wave t (ψ y)) y := by
    intro y hy
    refine (hψ y hy).mono fun _ h => ?_
    unfold wave
    exact (contDiffAt_const.mul (Complex.ofRealCLM.contDiff.contDiffAt.comp _ h)).cexp
  exact ((ha.clm (ContinuousLinearMap.mul ℝ ℂ).flip).clm_apply g).clm (ContinuousLinearMap.mul ℝ ℂ)

variable [MeasureSpace E]

/-- Vanishing against the level measure, in the sense of the Fourier hypothesis. -/
def Vanish (u : Sq (E → ℂ)) (ψ : E → ℝ) (x : E) : Prop :=
  ∃ s ∈ 𝓝 x, ∀ a : E → ℂ, Test a s →
    ∫ t, pair u (ωtest a ψ t) = 0

variable [FiniteDimensional ℝ E] [BorelSpace E]
  [Measure.IsAddHaarMeasure (volume : Measure E)]
  {x : E} {u : Sq (E → ℂ)} {ψ : E → ℝ}

omit [MeasureSpace E] [FiniteDimensional ℝ E] [BorelSpace E]
  [Measure.IsAddHaarMeasure (volume : Measure E)] in
theorem test_int {a : E × ℝ → ℂ} {s} (ha : Test a (s ×ˢ univ)) :
    Test (fun y => ∫ r, a (y,r)) s := by
  let K := Prod.fst '' tsupport a
  let J := Prod.snd '' tsupport a
  have e : (fun y => ∫ r, a (y,r)) = avg J a := funext fun y =>
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun r hr =>
      image_eq_zero_of_notMem_tsupport fun h => hr (mem_image_of_mem _ h)).symm
  refine Test.mono (Test.of_compact (s := K) (ha.compact.image continuous_fst) ?_ ?_)
    (image_subset_iff.mpr (fun _ h => (ha.support h).1))
  · intro y hy
    by_contra h
    have z : ∀ r, a (y,r) = 0 := fun r =>
      image_eq_zero_of_notMem_tsupport fun g => h (mem_image_of_mem _ g)
    exact hy (by simp only [z, integral_zero])
  · rw [e]
    exact fun _ _ => (sm_avg (ha.compact.image continuous_snd) (fun _ _ => ha.sm)).cd

/-- Lift with a dummy variable. -/
theorem Vanish.dummy (h : Vanish u ψ x) (hu : Reps u x) (hψ : Sm ψ x) :
    Vanish (u ∘ Prod.fst) (ψ ∘ Prod.fst) (x,(0:ℝ)) := by
  obtain ⟨s, hs, g⟩ := h
  let S := {y | y ∈ s ∧ Reps u y ∧ Sm ψ y}
  refine ⟨S ×ˢ univ, prod_mem_nhds (inter_mem hs (hu.eventually.and hψ.eventually)) univ_mem,
    fun a ha => ?_⟩
  refine (integral_congr_ae (.of_forall fun t => ?_)).trans
    (g _ ((test_int ha).mono fun _ h => h.1))
  refine congrArg sqlim ?_
  funext i
  have fst (p : E × ℝ) : Sm Prod.fst p := .of_forall fun _ => contDiffAt_fst
  have ta := test_ω ha (fun p hp => hp.1.2.2.comp (fst p)) t
  have hi := (ta.clm_apply (fun p hp => hp.1.2.1.sm.comp (fst p))).integrable
  refine (integral_prod _ hi).trans ?_
  unfold eval
  simp only [ωtest, ContinuousLinearMap.mul_apply', Function.comp_apply]
  simp_rw [integral_mul_const, integral_const_mul]

/-! ### Coordinate invariance -/

omit [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)] in
theorem cd_det : ContDiff ℝ ∞ (fun L : E →L[ℝ] E => L.det) := by
  let b := Module.finBasis ℝ E
  have c : Continuous (fun v => b.det v) := by
    simp only [Module.Basis.det_apply]
    exact b.continuous_toMatrix.matrix_det
  let D : ContinuousMultilinearMap ℝ _ ℝ := ⟨b.det.toMultilinearMap,c⟩
  have eq : (fun L : E →L[ℝ] E => L.det) = fun L => D (fun i => L (b i)) := by
    funext L
    change LinearMap.det L.toLinearMap = b.det (L.toLinearMap ∘ b)
    rw [b.det_comp, b.det_self, mul_one]
  rw [eq]
  exact D.contDiff.comp (contDiff_pi.mpr fun _ => contDiff_id.clm_apply contDiff_const)

omit [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)] in
theorem sm_jac {f : E → E} (hf : Sm f x) (hn : (fderiv ℝ f x).det ≠ 0) :
    Sm (fun y => |(fderiv ℝ f y).det|) x := by
  have h : Sm (fun y => (fderiv ℝ f y).det) x :=
    hf.fderiv.mono fun y g => cd_det.contDiffAt.comp y g
  rcases hn.lt_or_gt with n|p
  · exact h.neg.congr ((h.cd.continuousAt.eventually (gt_mem_nhds n)).mono
      fun _ g => abs_of_neg g)
  · exact h.congr ((h.cd.continuousAt.eventually (lt_mem_nhds p)).mono
      fun _ g => abs_of_pos g)

/-- Transfer via the local diffeomorphism f, inverse g. -/
theorem Vanish.coords {f g : E → E} {ψ' : E → ℝ}
    (h : Vanish u ψ x) (hf : Sm f x) (hn : (fderiv ℝ f x).det ≠ 0)
    (hg : ContinuousAt g (f x))
    (hl : ∀ᶠ y in 𝓝 x, g (f y) = y)
    (hr : ∀ᶠ z in 𝓝 (f x), f (g z) = z)
    (eq : ∀ᶠ y in 𝓝 x, ψ' (f y) = ψ y) :
    Vanish (u ∘ g) ψ' (f x) := by
  obtain ⟨s, hs, h⟩ := h
  let J y := |(fderiv ℝ f y).det|
  let U := {y | y ∈ s ∧ Sm f y ∧ Sm J y ∧ g (f y) = y ∧ ψ' (f y) = ψ y}
  have hU : U ∈ 𝓝 x :=
    inter_mem hs (hf.eventually.and ((sm_jac hf hn).eventually.and (hl.and eq)))
  obtain ⟨χ,hχ,eχ⟩ := exists_cutoff (K := {x}) isCompact_singleton
    (s := U) (by simpa only [mem_singleton_iff, forall_eq] using hU)
  have gt : Tendsto g (𝓝 (f x)) (𝓝 x) := by
    simpa only [ContinuousAt, hl.self_of_nhds] using hg
  refine ⟨{z | f (g z) = z ∧ χ (g z) = 1},
    hr.and (gt.eventually (eχ x rfl)), fun a ha => ?_⟩
  let b (y : E) := χ y • (J y • a (f y))
  have tb : Test b s :=
    (hχ.smul_right fun y hy =>
      (hy.2.2.1.and hy.2.1).mono fun z p => p.1.smul (ha.cd.contDiffAt.comp z p.2)).mono (fun _ h => h.1)
  refine (integral_congr_ae (.of_forall fun t => ?_)).trans (h b tb)
  refine congrArg sqlim ?_
  funext i
  unfold eval ωtest
  simp only [ContinuousLinearMap.mul_apply', Function.comp_apply]
  let K := tsupport χ
  have inj : InjOn f K := LeftInvOn.injOn (f₁' := g)
    (fun _ hy => (hχ.support hy).2.2.2.1)
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := f '' K),
    integral_image_eq_integral_abs_det_fderiv_smul volume (hχ.compact.measurableSet)
      (fun _ hy => ((hχ.support hy).2.1.cd.differentiableAt
        (by simp)).hasFDerivAt.hasFDerivWithinAt) inj]
  · refine (setIntegral_congr_fun hχ.compact.measurableSet ?_).trans
      (setIntegral_eq_integral_of_forall_compl_eq_zero ?_)
    · intro y hy
      obtain ⟨hl',eq'⟩ := (hχ.support hy).2.2.2
      dsimp only
      rw [hl', eq']
      by_cases hz : a (f y) = 0
      · simp [b, hz]
      · have w := (ha.support (subset_tsupport _ hz)).2
        rw [hl'] at w
        simp only [b, J, w, one_smul, mul_smul_comm, smul_mul_assoc]
    · intro y hy
      simp [b, image_eq_zero_of_notMem_tsupport hy]
  · intro z hz
    have za : a z = 0 := by
      by_contra h
      obtain ⟨p,q⟩ := ha.support (subset_tsupport _ h)
      exact hz ⟨g z, subset_tsupport _ (by rw [Function.mem_support, q]; exact one_ne_zero), p⟩
    rw [za, mul_zero, zero_mul]

/-! ### Horizontal level -/

open scoped FourierTransform in
theorem inversion {a : ℝ → ℂ} {s} (ha : Test a s) :
    a 0 = (2 * Real.pi)⁻¹ • ∫ t, ∫ r, wave t r * a r := by
  have hi : Integrable (𝓕 a) := by
    let A := ha.compact.toSchwartzMap ha.cd
    change Integrable (𝓕 (A : ℝ → ℂ))
    rw [← SchwartzMap.fourier_coe]
    exact SchwartzMap.integrable _
  refine (congrFun (ha.cd.continuous.fourier_fourierInv_eq ha.integrable hi).symm 0).trans ?_
  rw [Real.fourier_eq', ← abs_of_pos (inv_pos.mpr (mul_pos two_pos Real.pi_pos)),
    ← Measure.integral_comp_mul_left]
  simp only [inner_zero_right, mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero,
    one_mul, Real.fourierInv_eq', smul_eq_mul, wave, Real.inner_apply]
  simp only [Complex.ofReal_mul, mul_assoc, mul_left_comm, mul_comm]

theorem same_zero_complex {s} (hs : s ∈ 𝓝 x) (hw : ∀ y ∈ s, Weak u y)
    (h : ∀ a : E → ℂ, Test a s → pair u (fun y => ContinuousLinearMap.mul ℝ ℂ (a y)) = 0) :
    u =ᵈ[x] 0 := by
  let ev (z : ℂ) : (ℂ →L[ℝ] ℝ) →L[ℝ] ℂ :=
    Complex.ofRealCLM.comp (ContinuousLinearMap.apply ℝ ℝ z)
  let L := ev 1 - Complex.I • ev Complex.I
  refine .of_pair_eq_zero hs (hw x (mem_of_mem_nhds hs)) fun a ha => ?_
  have eq : (fun y => Complex.reCLM.comp (ContinuousLinearMap.mul ℝ ℂ (L (a y)))) = a := by
    ext y z
    change ((((a y 1 : ℝ) : ℂ) - Complex.I * (a y Complex.I : ℂ)) * z).re = a y z
    conv_rhs => rw [← Complex.re_add_im z]
    have e : (z.re : ℂ) + (z.im : ℂ) * Complex.I = z.re • (1:ℂ) + z.im • Complex.I := by
      rw [Complex.real_smul, Complex.real_smul, mul_one]
    rw [e, map_add, map_smul, map_smul]
    simp [mul_comm]
  rw [← eq, pair_post hw ((ha.clm L).clm (ContinuousLinearMap.mul ℝ ℂ)),
    h _ (ha.clm L), map_zero]

theorem Vanish.horizontal [Calculus] {v : Sq (E × ℝ → ℂ)}
    (h : Vanish v Prod.snd (x,0)) (ht : Transverse v (fun y => (y,0)) x) :
    (fun y => v (y,0)) =ᵈ[x] 0 := by
  obtain ⟨s,hs,h⟩ := h
  have tr : {p | Transverse v (fun y => (y,p.2)) p.1} ∈ 𝓝 (x,(0:ℝ)) :=
    eventually_iff_near.mpr fun p hp =>
      (ht.htransverse (cnear_id.prodMk (.const hp.snd))).ev hp.fst
  obtain ⟨U,V,ou,hx,ov,h0,m⟩ := mem_nhds_prod_iff'.mp (inter_mem hs tr)
  have slice {y r} (hy : y ∈ U) (hr : r ∈ V) : Transverse v (fun y => (y,r)) y :=
    (m (mk_mem_prod hy hr)).2
  obtain ⟨χ,hχ,eχ⟩ := exists_cutoff (K := {(0:ℝ)}) isCompact_singleton
    (s := V) (by simpa only [mem_singleton_iff, forall_eq] using ov.mem_nhds h0)
  refine same_zero_complex (ou.mem_nhds hx) (fun y hy => (slice hy h0).pull_weak) fun a ha => ?_
  let A (y) := ContinuousLinearMap.mul ℝ ℂ (a y)
  have ta : Test A U := ha.clm _
  let F (r) := pair (fun y => v (y,r)) A
  have tf : Test (fun r => χ r • F r) V :=
    hχ.smul_right fun _ hr => (ov.eventually_mem hr).mono fun _ hr =>
      (tends_slice_const ta (fun _ hy => slice hy hr)).contDiffAt
  let b (p : E × ℝ) := χ p.2 • a p.1
  have tb : Test b (U ×ˢ V) := ha.box hχ
  have eq (t) :
      pair v (ωtest b Prod.snd t) = ∫ r, wave t r * (χ r • F r) := by
    rw [(Calculus.pair_slice (test_ω tb (fun _ _ => .of_forall fun _ => contDiffAt_snd) t)
      (fun _ hp => slice hp.1 hp.2)).2]
    refine integral_congr_ae (.of_forall fun r => ?_)
    dsimp only
    let L := χ r • ContinuousLinearMap.mul ℝ ℂ (wave t r)
    rw [show (fun y => ωtest b Prod.snd t (y,r)) = fun y => L.comp (A y) from by
      ext y z
      change (wave t r * (χ r • a y)) * z = χ r • (wave t r * (a y * z))
      rw [mul_smul_comm, smul_mul_assoc, mul_assoc]]
    by_cases hr : r ∈ V
    · rw [mul_smul_comm]
      exact pair_post (fun _ hy => (slice hy hr).pull_weak) ta L
    · have zero : χ r = 0 :=
        image_eq_zero_of_notMem_tsupport (fun g => hr (hχ.support g))
      unfold L
      rw [zero, zero_smul, zero_smul, mul_zero]
      exact pair_zero _
  have inv := inversion tf
  simp only [← eq, (eχ _ rfl).self_of_nhds, Pi.one_apply, one_smul,
    h b (tb.mono fun _ hp => (m hp).1), smul_zero] at inv
  exact inv

/-! ### Straightening -/

omit [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)] in
/-- Smooth inverse function theorem, in germ form. -/
theorem sm_inverse {f : E → D} (hf : Sm f x) (hi : (fderiv ℝ f x).IsInvertible) :
    ∃ g : D → E, Sm g (f x) ∧
      (∀ᶠ y in 𝓝 x, g (f y) = y) ∧ ∀ᶠ z in 𝓝 (f x), f (g z) = z := by
  have hn : (∞ : ℕ∞ω) ≠ 0 := by simp
  have e : ∀ᶠ y in 𝓝 x, (fderiv ℝ f y).IsInvertible :=
    hf.fderiv.cd.continuousAt.eventually (ContinuousLinearEquiv.isOpen.mem_nhds hi)
  obtain ⟨L,hL⟩ := hi
  have d := hf.cd.hasStrictFDerivAt hn
  rw [← hL] at d
  refine ⟨_, ?_, d.eventually_left_inverse, d.eventually_right_inverse⟩
  rw [Sm, ← d.map_nhds_eq_of_equiv, eventually_map]
  filter_upwards [hf, e, d.eventually_left_inverse.eventually_nhds] with y fy iy ly
  obtain ⟨K,hK⟩ := iy
  have dy := fy.hasStrictFDerivAt hn
  rw [← hK] at dy
  exact (fy.to_localInverse dy.hasFDerivAt hn).congr_of_eventuallyEq (dy.localInverse_unique ly)

omit [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)] in
theorem invert {L : E →L[ℝ] E} (h : ∀ y, L y = 0 → y = 0) :
    L.det ≠ 0 ∧ L.IsInvertible := by
  have u : IsUnit (LinearMap.det L.toLinearMap) := LinearMap.isUnit_det _
    ((LinearMap.isUnit_iff_ker_eq_bot _).mpr (LinearMap.ker_eq_bot'.mpr h))
  exact ⟨u.ne_zero, (LinearMap.equivOfIsUnitDet u).toContinuousLinearEquiv,
    ContinuousLinearMap.ext (LinearMap.equivOfIsUnitDet_apply u)⟩

/-- Straighten the phase after adding a dummy variable. -/
theorem Vanish.straighten (h : Vanish u ψ x) (hu : Reps u x)
    (hψ : Sm ψ x) (hx : ψ x = 0) {d : E} (hd : fderiv ℝ ψ x d = 1) :
    ∃ H : E × ℝ → E, Sm H (x,0) ∧
      (∀ᶠ y in 𝓝 x, H (y,ψ y) = y) ∧
      Vanish (u ∘ H) Prod.snd (x,0) := by
  let L : E × ℝ →L[ℝ] E := .coprod (.id ℝ E) (.smulRight (.id ℝ ℝ) d)
  let f (p : E × ℝ) := (L p, ψ p.1)
  have eq (y) : f (y,0) = (y,ψ y) := by
    change (y+(0:ℝ) • d, _) = _
    rw [zero_smul, add_zero]
  have fix : f (x,0) = (x,0) := by rw [eq, hx]
  have hf : Sm f (x,0) := by
    filter_upwards [continuousAt_fst.eventually hψ] with p hp
    exact L.contDiff.contDiffAt.prodMk (hp.comp p contDiffAt_fst)
  have ker : ∀ p, fderiv ℝ f (x,0) p = 0 → p = 0 := by
    have der := L.hasFDerivAt.prodMk
      (((hψ.cd.differentiableAt (by simp)).hasFDerivAt).comp (x,(0:ℝ)) hasFDerivAt_fst)
    change HasFDerivAt f _ _ at der
    rw [der.fderiv]
    rintro ⟨y,t⟩ hp
    have hy : y + t • d = 0 := congrArg Prod.fst hp
    have ht : fderiv ℝ ψ x y = 0 := congrArg Prod.snd hp
    have w := congrArg (fderiv ℝ ψ x) hy
    rw [map_zero, map_add, map_smul, ht, hd, zero_add, smul_eq_mul, mul_one] at w
    subst t
    rw [zero_smul, add_zero] at hy
    subst y
    rfl
  obtain ⟨hn,hi⟩ := invert ker
  obtain ⟨g,hg,hl,hr⟩ := sm_inverse hf hi
  refine ⟨fun p => (g p).1, ?_, ?_, ?_⟩
  · rw [← fix]
    exact hg.mono fun _ hp => hp.fst
  · filter_upwards [(continuousAt_id.prodMk continuousAt_const).eventually hl] with y hy
    rw [← eq]
    exact congrArg Prod.fst hy
  · rw [← fix]
    exact (h.dummy hu hψ).coords hf hn hg.cd.continuousAt hl hr (.of_forall fun _ => rfl)

variable [MeasureSpace D] [FiniteDimensional ℝ D] [BorelSpace D]
  [Measure.IsAddHaarMeasure (volume : Measure D)]

/-- Restrict to a parametrization of the level. -/
theorem Vanish.delta [Calculus] {f : D → E} {z : D}
    (h : Vanish u ψ (f z)) (hf : Sm f z) (hψ : Sm ψ (f z))
    (hz : ∀ᶠ p in 𝓝 z, ψ (f p) = 0)
    (hs : ∀ y, fderiv ℝ ψ (f z) y = 0 → ∃ w, fderiv ℝ f z w = y)
    (hu : RF u (f z) (fderiv ℝ ψ (f z))) :
    u ∘ f =ᵈ[z] 0 := by
  let ξ := fderiv ℝ ψ (f z)
  obtain ⟨d,hd⟩ : ∃ d, ξ d = 1 := LinearMap.surjective_of_ne_zero (f := ξ.toLinearMap)
    (fun e => hu.ne (ContinuousLinearMap.coe_injective e)) 1
  obtain ⟨H, sm, fix, v⟩ := h.straighten hu.weak.reps hψ hz.self_of_nhds hd
  let i (y : E) := (y,(0:ℝ))
  have hi : Sm i (f z) := .of_forall fun _ => contDiffAt_id.prodMk contDiffAt_const
  have hh := sm.comp (f := i) hi
  have eq : (H ∘ i) ∘ f =ᶠ[𝓝 z] f := by
    filter_upwards [hf.cd.continuousAt.eventually fix, hz] with p hp zp
    rwa [zp] at hp
  have tr : Transverse u ((H ∘ i) ∘ f) z := by
    refine ⟨hh.comp hf, ?_, fun η hn he => ?_⟩
    · rw [eq.self_of_nhds]; exact hu.weak
    · -- Every nonzero vertical covector is in the span of ξ.
      rw [eq.fderiv_eq] at he
      have span : η = η d • ξ := by
        ext y
        obtain ⟨w,hw⟩ := hs (y - ξ y • d) (by
          change ξ _ = _
          rw [map_sub, map_smul, hd, smul_eq_mul, mul_one, sub_self])
        have o : η (y - ξ y • d) = 0 := by
          rw [← hw]
          exact DFunLike.congr_fun he w
        rw [map_sub, map_smul, sub_eq_zero] at o
        rw [o, smul_apply, smul_eq_mul, smul_eq_mul, mul_comm]
      rw [eq.self_of_nhds, span]
      exact hu.scale fun e => hn (span.trans (by rw [e, zero_smul]))
  have slice := (tr.factor₁ hh hf).factor₂ sm hi
  have zero : Transverse (F := ℂ) 0 f z := ⟨hf, .zero, fun _ hn _ => .zero hn⟩
  refine Same.trans (.of_eq ?_) ((tr.factor₂ hh hf).pull_same zero (v.horizontal slice))
  filter_upwards [eq] with p e _
  exact congrArg u e.symm

end Delta

/-- Operations for beats. -/
theorem operations_thm [Calculus] [Transport] : Operations where
  hasDerivAt_pair_slice := hasDerivAt_pair_slice_aux
  fourier_delta := fun hf hψ hz hs hu hn hv =>
    Delta.Vanish.delta ⟨_,hn,hv⟩ hf hψ hz hs hu
  pair_wave_rapid := pair_wave_rapid_aux
  db_transport := fun hb hs ht ht' hv hc =>
    db_transport' hb hs ht ht' hv
      (fun q h => (hc q h).cb.mono_budget (Budget.base_le _))
      (fun q h _ hy => bound_near ((hc q h).near hy).norm)

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Distr.transport_thm SmoothBranching.Distr.operations_thm

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Distr

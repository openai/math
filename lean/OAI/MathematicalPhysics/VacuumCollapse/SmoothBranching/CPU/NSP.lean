module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.CbDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances.FastInstances
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FilterAll
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Nonstationary
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow

/-!
# Isotropic stationary tests on CPU windows

A non-negligible compact oscillatory integral has to pass a stationary
gradient test at some point of the actual nonzero locus; see
`exists_stationary`. This consequence of nonstationary phase is used a
lot in microlocalising kernel compositions.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU

set_option autoImplicit false

noncomputable section

open scoped FilterAll Ultra.Grow

open MeasureTheory Ultra Param
open Micro (cis)
open scoped FastInstances FastInstances.Normed

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Scale]

/-- Admit large constant and linear parts. Bound the rest of the phase
on the differentiation scale `hh ^ p`. -/
@[expose] public def NSPHinge (p : Hy ℝ) (φ : Hy (E → ℝ)) (x : Hy E) : Prop :=
  (∀ k : Hy ℕ, Std YY k → Ev (ContDiffAt ℝ k φ x)) ∧
  (∀ j : Hy ℕ, Std YY j → Ev (2 ≤ j) →
    ‖iteratedFDeriv ℝ j φ x‖ ≲[sub] hh ^ (-(j * p)))

namespace StationProof

omit [Scale] in
-- Same argument as the crease smoothing jets.
theorem i_smul (f : E → F) {a : ℝ} (ha : a ≠ 0) (k : ℕ) (x : E) :
    iteratedFDeriv ℝ k (fun z => f (a • z)) x =
      a ^ k • iteratedFDeriv ℝ k f (a • x) := by
  let L := Units.mk0 a ha • ContinuousLinearEquiv.refl ℝ E
  have h := L.iteratedFDerivWithin_comp_right f uniqueDiffOn_univ
    (show L x ∈ Set.univ from Set.mem_univ _) k
  rw [Set.preimage_univ, iteratedFDerivWithin_univ, iteratedFDerivWithin_univ] at h
  refine h.trans (ContinuousMultilinearMap.ext fun v => ?_)
  have h' := (iteratedFDeriv ℝ k f (a • x)).map_smul_univ (fun _ => a) v
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h'
  exact h'

variable {p d n : Hy ℝ} {φ : Hy (E → ℝ)} {a : Hy (E → F)}
  {x : Hy E} {k : Hy ℕ}

theorem i_rescale (hok : Scale.Ok) (p : Hy ℝ) (a : Hy (E → F)) (x : Hy E) (k : Hy ℕ) :
    Ev (‖iteratedFDeriv ℝ k (fun y => a (hh ^ p • y)) x‖ =
      hh ^ (k * p) * ‖iteratedFDeriv ℝ k a (hh ^ p • x)‖) := by
  filter_upwards [hok.pos, hok.rpow_pos p] with i h hp
  rw [i_smul a hp.ne', norm_smul, Real.norm_of_nonneg (pow_nonneg hp.le _),
    ← Real.rpow_mul_natCast h.le, mul_comm p]

theorem cd_rescale (h : Ev (ContDiffAt ℝ k a (hh ^ p • x))) :
    Ev (ContDiffAt ℝ k (fun y => a (hh ^ p • y)) x) :=
  h.mono fun hx => hx.comp _ (contDiffAt_id.const_smul _)

theorem jet_amp (hok : Scale.Ok) (ha : Jet k p d a (hh ^ p • x)) :
    JetAt sub k (hh ^ d) (fun y => a (hh ^ p • y)) x :=
  JetAt.of_iter (cd_rescale ha.1) fun j hj => by
    ugrow [hok.pos, i_rescale hok p a x j, ha.2 j hj]

theorem jet_phase (hok : Scale.Ok) (hk : Std YY k) (hn : 1 ≲[sub] n)
    (hφ : NSPHinge p φ (hh ^ p • x))
    (hg : n ≲[sub] hh ^ p * ‖fderiv ℝ φ (hh ^ p • x)‖) :
    let f : Hy (E → ℝ) := fun y => n⁻¹ • φ (hh ^ p • y)
    Ev (ContDiffAt ℝ 1 f x) ∧
      JetAt sub k ‖fderiv ℝ f x‖ (fderiv ℝ f) x ∧
      1 ≲[sub] ‖fderiv ℝ f x‖ := by
  intro f
  have cd (j : Hy ℕ) (hj : Std YY j) := cd_rescale (hφ.1 j hj)
  have cf (j : Hy ℕ) (hj : Std YY j) : Ev (ContDiffAt ℝ j f x) :=
    (cd j hj).mono fun h => h.const_smul _
  have eq (j : Hy ℕ) (hj : Std YY j) : Ev (‖iteratedFDeriv ℝ j f x‖ =
      |n⁻¹| * (hh ^ (j * p) * ‖iteratedFDeriv ℝ j φ (hh ^ p • x)‖)) := by
    filter_upwards [cd j hj, i_rescale hok p φ x j] with i h e
    rw [iteratedFDeriv_const_smul_apply' h, norm_smul, Real.norm_eq_abs, e]
  have hlo : 1 ≲[sub] ‖fderiv ℝ f x‖ := by
    have e := eq 1 (.const _)
    simp only [norm_iteratedFDeriv_one, Nat.cast_one, one_mul] at e
    ugrow [e, hg, hn]
  refine ⟨by simpa using cf 1 (.const _), JetAt.of_iter ?_ (fun j hj => ?_), hlo⟩
  · exact (cf _ (hk.map (·+1))).mono fun h => h.fderiv_right (by simp)
  · by_cases hz : Ev (j = 0)
    · exact .of_le (.of_forall (norm_nonneg _)) (by
        filter_upwards [hz] with i e
        rw [e, norm_iteratedFDeriv_zero])
    have hp : Ev (2 ≤ j+1) := (ev_not.mpr hz).mono fun h => by omega
    have hj' := (hk.of_le hj).map (·+1)
    simp only [norm_iteratedFDeriv_fderiv]
    ugrow [eq _ hj', hlo, hφ.2 _ hj' hp, hn, hok.pos]

end StationProof

variable {p d n : Hy ℝ} {φ : Hy (E → ℝ)} {a : Hy (E → F)} {S : Hy (Set E)}
  {k : Hy ℕ}

section
variable [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
  [MeasureSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  [Measure.IsAddHaarMeasure (volume : Measure E)]

open scoped Pointwise

omit [Scale] [IsScalarTower ℝ ℂ F] in
theorem osc_rescale (φ : E → ℝ) (a : E → F) (r n : ℝ) (hn : n ≠ 0) :
    ‖∫ y, Complex.exp (Complex.I * n * ((n⁻¹ • φ (r • y) : ℝ) : ℂ)) • a (r • y)‖ =
      |(r ^ Module.finrank ℝ E)⁻¹| * ‖∫ x, cis (φ x) • a x‖ := by
  have e (z : ℝ) : Complex.exp (Complex.I * n * ((n⁻¹ • z : ℝ) : ℂ)) = cis z := by
    rw [smul_eq_mul, mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel_left₀ hn]
    rfl
  simp only [e]
  rw [Measure.integral_comp_smul volume (fun x => cis (φ x) • a x),
    norm_smul, Real.norm_eq_abs, abs_abs]

open StationProof in
/-- Rapid decay by repeated integration by parts at isotropic scale.
No standardness needed on `n p d`. -/
public theorem nsp_decay (hok : Scale.Ok) (hk : Std YY k)
    (hn : 1 ≲[sub] n)
    (hS : Ev (IsCompact S)) (hs : Ev (Function.support a ⊆ S))
    (h : ∀ x : Hy E, Ev (x ∈ tsupport a) →
      NSPHinge p φ x ∧
      n ≲[sub] hh ^ p * ‖fderiv ℝ φ x‖ ∧
      Typed p d a x) :
    ‖∫ x, cis (φ x) • a x‖ * |n|^k ≲[sub] hh ^ d * volume.real S := by
  let r : Hy ℝ := hh ^ p
  have hr : Ev (0 < r) := hok.rpow_pos p
  let T : Hy (Set E) := r⁻¹ • S
  let b : Hy (E → F) := fun x => a (r • x)
  let f : Hy (E → ℝ) := fun x => n⁻¹ • φ (r • x)
  have ht : Ev (Function.support b ⊆ T) := by
    filter_upwards [hs, hr] with i hs hr
    intro x hx
    change x ∈ r⁻¹ • S
    rw [← inv_smul_smul₀ hr.ne' x]
    exact Set.smul_mem_smul_set (hs hx)
  have h' : ‖∫ x, Complex.exp (Complex.I * n * (f x : ℂ)) • b x‖ * |n|^k
      ≲[sub] hh ^ d * volume.real T := by
    refine nonstationary_rel volume n (sub_powers hk) (hS.mono fun h => h.smul _) ht ?_
    intro x hx
    obtain ⟨hp, hg, ha⟩ := h (r • x) (hx.mono fun hx => by
      have hm : Set.MapsTo (r • ·) (Function.support b) (Function.support a) :=
        fun _ hy => hy
      exact hm.closure (continuous_id.const_smul _) hx)
    obtain ⟨hc, hj, hl⟩ := jet_phase hok hk hn hp hg
    exact ⟨hc, hj, hl, jet_amp hok (ha k hk)⟩
  let u : Hy ℝ := |(r ^ Module.finrank ℝ E)⁻¹|
  have he : Ev (‖∫ x, Complex.exp (Complex.I * n * (f x : ℂ)) • b x‖ =
      u * ‖∫ x, cis (φ x) • a x‖) := by
    have hn' : Ev (n ≠ 0) := by ugrow [hn]
    exact hn'.mono fun h => osc_rescale _ _ _ _ h
  have hu : Ev (0 < u) := hr.mono fun h => abs_pos.mpr (inv_pos.mpr (pow_pos h _)).ne'
  have hv : Ev (volume.real T = u * volume.real S) := by
    apply Filter.Eventually.of_forall
    intro i
    unfold T u
    rw [measureReal_def, Measure.addHaar_smul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (abs_nonneg _), inv_pow]
    rfl
  ugrow [h', he, hu, hv]

/-- Rapid decay in a large parameter implies negligible. -/
public theorem Scale.Ok.negligible_of_rapid (hok : Scale.Ok) {x y n : Hy ℝ}
    (hn : 1 ≺[sub] n)
    (hy : y ≲[powb] 1)
    (hx : ∀ k : Hy ℕ, Std YY k → x * |n| ^ k ≲[sub] y) :
    x ≺[powb] 1 := by
  obtain ⟨d, hd, hyd⟩ := hok.moderate_iff.mp hy
  have h : ¬ ∀ ε : Hy ℝ, Std YY ε → Ev (0 < ε) → Ev (|n| ≤ hh ^ (-ε)) :=
    fun h => hn (by
      simpa only [Real.rpow_zero] using
        (hok.bound_iff (a := 0)).mpr (by simpa only [zero_sub]))
  push Not at h
  obtain ⟨ε, hε, hp, hb⟩ := h
  refine hok.negl_iff.mpr fun a ha => ?_
  let k : Hy ℕ := ⌈(a-d)/ε⌉₊
  have hk : Std YY k := (ha.map₂ hd (· - ·)).map₂ hε (fun x y => ⌈x/y⌉₊)
  have he : Ev (a - k*ε ≤ d) := by
    filter_upwards [hp] with i hpos
    exact sub_le_comm.mp ((div_le_iff₀ hpos).mp (Nat.le_ceil _))
  have hpow : Ev (hh ^ (-(k*ε)) ≤ |n|^k) := by
    filter_upwards [hok.pos, ev_not.mpr hb] with i hhpos hlt
    rw [mul_comm _ ε, ← neg_mul, Real.rpow_mul_natCast hhpos.le]
    exact pow_le_pow_left₀ (Real.rpow_nonneg hhpos.le _) (le_of_not_ge hlt) k
  ugrow [hpow, hok.pos, hok.rpow_le he, hyd, hx k hk]

/-- If all points of an internal set are polynomially close to a centre,
there is a single compact ball of moderate volume enclosing the set. -/
public theorem compact_cover_moderate {X : Hy (Set E)} (z : Hy E)
    (h : ∀ x : Hy E, Ev (x ∈ X) → ‖x-z‖ ≲[powb] 1) :
    ∃ S : Hy (Set E), Ev (IsCompact S) ∧ Ev (X ⊆ S) ∧ volume.real S ≲[powb] 1 := by
  obtain ⟨r, hb, hp, hs⟩ := powb.uniform (fun x => x ∈ X) (fun x => ‖x-z‖) (fun _ => 1) h
  have hr : r ≲[powb] 1 := powb.bound_one.mpr hb
  refine ⟨Metric.closedBall z r, ?_, ?_, ?_⟩
  · exact filter_all _ => by apply isCompact_closedBall
  · filter_upwards [hs] with i hs
    intro x hx
    simpa only [abs_norm, abs_one, mul_one, Metric.mem_closedBall, dist_eq_norm] using hs x hx
  · have hv := hp.mono fun h => Measure.addHaar_real_closedBall volume z h.le
    refine (Budget.Bound.of_ev_eq hv).trans (.mul_right ?_ (.const _))
    exact Budget.PowClosed.const _ hr

/-- Stationarity in a compact set of moderate volume. -/
public theorem exists_stationary_compact (hok : Scale.Ok) (hd : Std YY d)
    (hS : Ev (IsCompact S)) (hs : Ev (Function.support a ⊆ S))
    (hv : volume.real S ≲[powb] 1)
    (h : ∀ x : Hy E, Ev (x ∈ tsupport a) → NSPHinge p φ x ∧ Typed p d a x)
    (hi : 1 ≲[powb] ‖∫ x, cis (φ x) • a x‖) :
    ∃ x : Hy E, Ev (a x ≠ 0) ∧ ‖fderiv ℝ φ x‖ ≲[sub] hh ^ (-p) := by
  have hn : Ev (tsupport a).Nonempty := by
    have hne : Ev (‖∫ x, cis (φ x) • a x‖ ≠ 0) := by ugrow [hi]
    filter_upwards [hne] with i hne
    by_contra he
    have hz (x : E) : a x = 0 := image_eq_zero_of_notMem_tsupport (fun h => he ⟨x, h⟩)
    apply hne
    simp only [hz, smul_zero, integral_zero, norm_zero]
  let g : Hy (E → ℝ) := fun x => hh ^ p * ‖fderiv ℝ φ x‖
  have hc : Ev (∀ x ∈ tsupport a, ContinuousAt g x) := by
    refine ev_forall.mpr (fun x => ev_imp.mpr fun hx => ?_)
    exact ((h x hx).1.1 1 (.const _)).mono fun h =>
      continuousAt_const.mul (h.continuousAt_fderiv (by simp)).norm
  have hmin : Ev (∃ x ∈ tsupport a, IsMinOn g (tsupport a) x) := by
    filter_upwards [hS, hs, hc, hn] with i hS hs hc hn
    exact (hS.of_isClosed_subset (isClosed_tsupport a) (closure_minimal hs hS.isClosed))
      |>.exists_isMinOn hn (fun y hy => (hc y hy).continuousWithinAt)
  obtain ⟨u, hu⟩ := ev_exists.mp hmin
  have hu0 (x : Hy E) : Ev (0 ≤ g x) :=
    (hok.rpow_pos p).mono fun h => mul_nonneg h.le (norm_nonneg _)
  have hb : g u ≲[sub] 1 := by
    by_contra hnb
    have hl : 1 ≺[sub] g u := hnb
    have hm : hh ^ d * volume.real S ≲[powb] 1 :=
      .mul_right (hok.powb_rpow hd).1 hv
    refine hok.negligible_of_rapid hl hm ?_ hi
    intro k hk
    refine nsp_decay hok hk hl.bound hS hs (fun x hx => ⟨(h x hx).1, ?_, (h x hx).2⟩)
    exact .of_le (hu0 u) (filter_all _ => (¡hu).2 ¡hx)
  have hdense : Ev (∃ x, a x ≠ 0 ∧ g x < g u + 1) := by
    filter_upwards [hu, hc] with i hu hc
    obtain ⟨x, hlt, hx⟩ := mem_closure_iff_nhds.mp hu.1 _
      ((hc u hu.1).eventually (gt_mem_nhds (show g u < g u + 1 from lt_add_one _)))
    exact ⟨x, hx, hlt⟩
  obtain ⟨x, hx⟩ := ev_exists.mp hdense
  obtain ⟨hne, hlt⟩ := ev_and.mp hx
  have hbx : hh ^ p * ‖fderiv ℝ φ x‖ ≲[sub] 1 := by
    change g x ≲[sub] 1
    ugrow [hu0 x, hlt, hb]
  exact ⟨x, hne, by ugrow [hbx, hok.pos]⟩

/-- Stationary test for isotropic compact oscillatory integrals.
Under scale bounds on the phase (second derivatives and higher)
and amplitude, a non-negligible integral forces the gradient norm
to be no larger than the differentiation rate somewhere.
The support hypothesis just puts the amplitude in a polynomial
ball, possibly far from the origin. -/
public theorem exists_stationary (hok : Scale.Ok) (hd : Std YY d) (z : Hy E)
    (hs : ∀ x : Hy E, Ev (a x ≠ 0) → ‖x-z‖ ≲[powb] 1)
    (h : ∀ x : Hy E, Ev (x ∈ tsupport a) → NSPHinge p φ x ∧ Typed p d a x)
    (hi : 1 ≲[powb] ‖∫ x, cis (φ x) • a x‖) :
    ∃ x : Hy E, Ev (a x ≠ 0) ∧ ‖fderiv ℝ φ x‖ ≲[sub] hh ^ (-p) := by
  obtain ⟨_, hc, hs, hv⟩ := compact_cover_moderate (X := Function.support a) z hs
  exact exists_stationary_compact hok hd hc hs hv h hi

end

/-! ### Combining phase pieces -/

public section

namespace NSPHinge

variable {x : Hy E} {q : Hy ℝ} {ψ : Hy (E → ℝ)}

theorem mono (h : NSPHinge p φ x) (hok : Scale.Ok) (hle : Ev (p ≤ q)) :
    NSPHinge q φ x :=
  ⟨h.1, fun j hj hj2 => (h.2 j hj hj2).trans (hok.rpow_le
    (hle.mono fun e => neg_le_neg (mul_le_mul_of_nonneg_left e (Nat.cast_nonneg _))))⟩

/-- Low jets separately; use a possibly coarser fixed cost for the high jets.
`J` is the first high order. -/
theorem of_typed_high (hok : Scale.Ok) (J : Hy ℕ)
    (h : Typed q d φ x)
    (hle : Ev (q ≤ p))
    (hJ : Ev (-d ≤ J * (p-q)))
    (hlow : ∀ j : Hy ℕ, Std YY j → Ev (2 ≤ j) → Ev (j < J) →
      ‖iteratedFDeriv ℝ j φ x‖ ≲[sub] hh ^ (-(j * p))) :
    NSPHinge p φ x := by
  refine ⟨fun k hk => (h k hk).1, fun j hj hj2 => ?_⟩
  by_cases e : Ev (j < J)
  · exact hlow j hj hj2 e
  refine ((h j hj).2 j (.of_forall le_rfl)).trans (hok.rpow_le ?_)
  filter_upwards [ev_not.mpr e, hle, hJ] with i he hle hJ
  have hd : -d ≤ j * (p-q) :=
    hJ.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (not_lt.mp he))
      (sub_nonneg.mpr hle))
  rw [mul_sub] at hd
  linarith only [hd]

theorem of_typed (hok : Scale.Ok)
    (h : Typed q d φ x) (hle : Ev (q ≤ p)) (hd : Ev (-d ≤ 2*(p-q))) :
    NSPHinge p φ x :=
  of_typed_high hok 2 h hle (by simpa using hd)
    (fun _ _ h1 h2 => (ev_not.mp (h2.mono fun h => not_le.mpr h) h1).elim)

theorem add (h : NSPHinge p φ x) (g : NSPHinge p ψ x) : NSPHinge p (fun y => φ y + ψ y) x := by
  change NSPHinge p (φ + ψ) x
  refine ⟨fun j hj => filter_all _ => (¡(h.1 j hj)).add ¡(g.1 j hj),
    fun j hj hj2 => ?_⟩
  refine Budget.Bound.trans ?_ ((h.2 j hj hj2).add (g.2 j hj hj2))
  refine .of_le (.of_forall (norm_nonneg _)) ?_
  filter_upwards [h.1 j hj, g.1 j hj] with i h g
  rw [iteratedFDeriv_add_apply h g]
  exact norm_add_le _ _

theorem neg (h : NSPHinge p φ x) : NSPHinge p (fun y => -φ y) x := by
  change NSPHinge p (-φ) x
  refine ⟨fun j hj => (h.1 j hj).mono fun h => h.neg, fun j hj hj2 => ?_⟩
  simp only [iteratedFDeriv_neg_apply, norm_neg]
  exact h.2 j hj hj2

theorem sub (h : NSPHinge p φ x) (g : NSPHinge p ψ x) : NSPHinge p (fun y => φ y - ψ y) x := by
  simp only [sub_eq_add_neg]
  exact h.add g.neg

theorem const (c : Hy ℝ) : NSPHinge p (fun _ => c) x := by
  refine ⟨fun _ _ => .of_forall contDiffAt_const, fun j _ hj2 => ?_⟩
  refine Budget.Bound.trans (.of_ev_eq ?_) .zero
  filter_upwards [hj2] with i hj
  rw [iteratedFDeriv_const_of_ne (by omega), Pi.zero_apply, norm_zero]

theorem clm (L : Hy (E →L[ℝ] ℝ)) : NSPHinge p (fun y => L y) x := by
  refine ⟨fun _ _ => .of_forall L.contDiff.contDiffAt, fun j _ hj2 => ?_⟩
  refine Budget.Bound.trans (.of_ev_eq ?_) .zero
  filter_upwards [hj2] with i hj
  rw [show j = (j-1)+1 by omega, ← norm_iteratedFDeriv_fderiv,
    show fderiv ℝ L = fun _ => L from funext (fun _ => L.fderiv),
    iteratedFDeriv_const_of_ne (by omega), Pi.zero_apply, norm_zero]

end NSPHinge

end

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU

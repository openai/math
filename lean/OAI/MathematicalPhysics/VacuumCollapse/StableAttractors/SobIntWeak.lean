module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobIntBasic
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPD -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcNorm2 -- internal
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff -- internal
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

-- internal

/-!
# Weak partial derivatives

Testing, integration by parts, uniqueness, and linearity.

`WTest` packages test hypotheses for weak derivatives on the interior. For
`IsWpd`, as usual we test against smooth functions of compact support even
though the field only needs to be locally integrable on the interior. Our
tests integrate over the whole space; we use global representatives, and
values outside the interior have no effect.

`WJet` builds `MemH` from an explicit family of weak derivatives:
show adjacent levels satisfy `IsWpd`; uniqueness per word identifies this
jet with `wpds` a.e. Useful e.g. to prove a sum of Sobolev fields is Sobolev
*and* have the sum formula for each weak derivative (needed to estimate the
norm). For induction in the order see `memH_succ`.

Because `wpd` is defined to prefer `pd`, when enough classical derivatives
exist on the interior, we get function equality of `wpds` and `pds` (classical
iterated partials of the given field). We have both a.e.-invariance of
membership (`MemH.congr`) and good interaction with the pointwise API
(`MemH.pds_eq`, `memH_iff_lp_pds`).
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false
open scoped Accelerate FastAdditive

open Filter MeasureTheory Set
open scoped ContDiff Topology

/-! ## L² preliminaries -/

section Lp

variable {α : Type*} {mα : MeasurableSpace α} {μ ν : Measure α} {p : ENNReal}
  {G : Type*} [NormedAddCommGroup G] {u v : α → G}

lemma mae_lp (h : u =ᵐ[μ] v) : lpNorm u p μ = lpNorm v p μ := /-impl-/ by
  rw [← toReal_eLpNorm, ← toReal_eLpNorm, eLpNorm_congr_ae h]

lemma mono_measure_lp (hu : MemLp u p μ) (h : ν ≤ μ) :
    lpNorm u p ν ≤ lpNorm u p μ := /-impl-/ by
  rw [← toReal_eLpNorm, ← toReal_eLpNorm]
  exact ENNReal.toReal_mono hu.eLpNorm_lt_top.ne (eLpNorm_mono_measure _ h)

end Lp

lemma mono_mul_lp {α G H : Type*} {mα : MeasurableSpace α} {μ : Measure α} {p : ENNReal}
    [NormedAddCommGroup G] [NormedAddCommGroup H] {u : α → G} {v : α → H} {c : ℝ}
    (hv : MemLp v p μ) (hc : 0 ≤ c) (h : ∀ᵐ x ∂μ, ‖u x‖ ≤ c * ‖v x‖) :
    lpNorm u p μ ≤ c * lpNorm v p μ := /-impl-/ by
  by_cases hu : AEStronglyMeasurable u μ
  · rw [← toReal_eLpNorm, ← toReal_eLpNorm,
      ← ENNReal.toReal_ofReal hc, ← ENNReal.toReal_mul]
    exact ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hv.eLpNorm_lt_top.ne)
      (eLpNorm_le_mul_eLpNorm_of_ae_le_mul hu h p)
  · rw [lpNorm_of_not_aestronglyMeasurable hu]
    exact mul_nonneg hc lpNorm_nonneg

section
variable {α G : Type*} [MeasurableSpace α] {μ : Measure α} [NormedAddCommGroup G]
  {p : ENNReal}

lemma norm_Lp (x : Lp G p μ) : ‖x‖ = lpNorm x p μ := /-impl-/ by
  rw [Lp.norm_def, toReal_eLpNorm]

lemma norm_toLp {f : α → G} (h : MemLp f p μ) : ‖h.toLp f‖ = lpNorm f p μ := /-impl-/ by
  rw [norm_Lp]
  exact mae_lp h.coeFn_toLp

end

lemma lpNorm_two_eq_sqrt {α G : Type*} [MeasurableSpace α] [NormedAddCommGroup G]
    {μ : Measure α} {g : α → G} (hg : MemLp g 2 μ) :
    lpNorm g 2 μ = Real.sqrt (∫ x, ‖g x‖^2 ∂μ) := /-impl-/
  (norm2_eq_lpNorm hg.aestronglyMeasurable).symm

lemma lpNorm_two_sq {α G : Type*} [MeasurableSpace α] [NormedAddCommGroup G]
    {μ : Measure α} {g : α → G} (hg : MemLp g 2 μ) :
    lpNorm g 2 μ ^ 2 = ∫ x, ‖g x‖^2 ∂μ := /-impl-/ by
  rw [← norm2_eq_lpNorm hg.aestronglyMeasurable, norm2_sq]

lemma integral_mul_norm_le_lp {α G H : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup G] [NormedAddCommGroup H] {f : α → G} {g : α → H}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    (∫ x, ‖f x‖ * ‖g x‖ ∂μ) ≤ lpNorm f 2 μ * lpNorm g 2 μ := /-impl-/ by
  rw [← norm2_eq_lpNorm hf.aestronglyMeasurable, ← norm2_eq_lpNorm hg.aestronglyMeasurable]
  exact integral_norm_mul_le_norm2 hf hg

/-! ## Testing -/

variable {d : ℕ} {E F : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {s t : Set (X d)} {f g f' g' : X d → E} {i : Fin d}

omit [NormedSpace ℝ E] in
lemma locallyIntegrableOn_of_lp (hf : MemLp f 2 (volIn s)) :
    LocallyIntegrableOn f (interior s) :=
  locallyIntegrableOn_of_locallyIntegrable_restrict (hf.locallyIntegrable (by norm_num))

lemma ae_volIn_interior : ∀ᵐ x ∂volIn s, x ∈ interior s :=
  ae_restrict_mem isOpen_interior.measurableSet

lemma ae_volIn : ∀ᵐ x ∂volIn s, x ∈ s :=
  ae_volIn_interior.mono fun _ hx => interior_subset hx

lemma ae_volIn_of_eqOn {G : Type*} {u v : X d → G} (he : EqOn u v s) : u =ᵐ[volIn s] v :=
  ae_volIn.mono fun _ hx => he hx

/-- Test function for `IsWpd`. -/
structure WTest (s : Set (X d)) (φ : X d → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ φ
  compact : HasCompactSupport φ
  supp : tsupport φ ⊆ interior s

variable {φ : X d → ℝ}

lemma WTest.cAt {φ} (h : WTest s φ) {k : ℕ∞} {x} :
    CAt k φ x := /-impl-/ h.smooth.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)

lemma wTest_zero : WTest s 0 := /-impl-/ by
  exact ⟨contDiff_const, by simp [HasCompactSupport], by simp⟩

lemma WTest.add {ψ} (h : WTest s φ) (h' : WTest s ψ) : WTest s (φ + ψ) := /-impl-/
  ⟨h.smooth.add h'.smooth, h.compact.add h'.compact,
    (tsupport_add _ _).trans (union_subset h.supp h'.supp)⟩

lemma WTest.smul (h : WTest s φ) (c : ℝ) : WTest s (c • φ) := /-impl-/
  ⟨h.smooth.const_smul c, h.compact.mul_left, tsupport_mul_subset_right.trans h.supp⟩

lemma WTest.lp (h : WTest s φ) : MemLp φ 2 volume := /-impl-/
  h.smooth.continuous.memLp_of_hasCompactSupport h.compact

lemma WTest.on (h : WTest s φ) (f : X d → E) :
    (∫ x, φ x • f x ∂volIn s) = ∫ x, φ x • f x := /-impl-/
  setIntegral_eq_integral_of_forall_compl_eq_zero fun _ hx => by
    rw [image_eq_zero_of_notMem_tsupport (fun hy => hx (h.supp hy)), zero_smul]

lemma WTest.bound (h : WTest s φ) (hf : MemLp f 2 (volIn s)) :
    ‖∫ x, φ x • f x‖ ≤ lpNorm φ 2 volume * lpNorm f 2 (volIn s) := /-impl-/ by
  rw [← h.on]
  refine (norm_integral_le_integral_norm _).trans ?_
  simp only [norm_smul]
  exact (integral_mul_norm_le_lp (h.lp.restrict _) hf).trans
    (mul_le_mul_of_nonneg_right (mono_measure_lp h.lp Measure.restrict_le_self) lpNorm_nonneg)

lemma WTest.pder (h : WTest s φ) (i : Fin d) : WTest s (pd i φ) := /-impl-/ by
  have hs : tsupport (pd i φ) ⊆ tsupport φ := tsupport_fderiv_apply_subset ℝ _
  exact ⟨(h.smooth.fderiv_right (by simp)).clm_apply contDiff_const,
    h.compact.of_isClosed_subset (isClosed_tsupport _) hs, hs.trans h.supp⟩

lemma WTest.integrable (h : WTest s φ) (hf : LocallyIntegrableOn f (interior s)) :
    Integrable (fun x => φ x • f x) := /-impl-/ by
  have hs : Function.support (fun x => φ x • f x) ⊆ tsupport φ :=
    (Function.support_smul_subset_left φ f).trans (subset_tsupport _)
  apply (integrableOn_iff_integrable_of_support_subset hs).mp
  exact (hf.integrableOn_compact_subset h.supp h.compact).continuousOn_smul
    h.smooth.continuous.continuousOn h.compact

lemma WTest.integrable_lp (h : WTest s φ) (hf : MemLp f 2 (volIn s)) :
    Integrable (fun x => φ x • f x) :=
  h.integrable (locallyIntegrableOn_of_lp hf)

lemma WTest.congr (h : WTest s φ) (he : f =ᵐ[volIn s] g) :
    (∫ x, φ x • f x) = ∫ x, φ x • g x := /-impl-/ by
  rw [← h.on, ← h.on]
  exact integral_congr_ae (EventuallyEq.rfl.smul he)

lemma ae_eq_of_wtest [CompleteSpace E]
    (hf : LocallyIntegrableOn f (interior s)) (hg : LocallyIntegrableOn g (interior s))
    (h : ∀ φ, WTest s φ → (∫ x, φ x • f x) = ∫ x, φ x • g x) :
    f =ᵐ[volIn s] g := /-impl-/ by
  have h' := isOpen_interior.ae_eq_zero_of_integral_contDiff_smul_eq_zero (hf.sub hg)
    (fun φ cp k sp => by
      have t : WTest s φ := ⟨cp, k, sp⟩
      simp_rw [Pi.sub_apply, smul_sub]
      rw [integral_sub (t.integrable hf) (t.integrable hg), h φ t, sub_self])
  exact (ae_restrict_iff' isOpen_interior.measurableSet).mpr
    (h'.mono fun x hx hx' => sub_eq_zero.mp (hx hx'))

lemma IsWpd.test (h : IsWpd s i f g) (t : WTest s φ) :
    (∫ x, φ x • g x) = -∫ x, pd i φ x • f x :=
  h.ibp _ t.smooth t.compact t.supp

lemma IsWpd.of_wtest (hg : MemLp g 2 (volIn s))
    (ht : ∀ φ, WTest s φ → (∫ x, φ x • g x) = -∫ x, pd i φ x • f x) :
    IsWpd s i f g :=
  ⟨hg, fun φ a b c => ht φ ⟨a, b, c⟩⟩

lemma IsWpd.unique [CompleteSpace E] (h : IsWpd s i f g) (h' : IsWpd s i f g') :
    g =ᵐ[volIn s] g' :=
  ae_eq_of_wtest (locallyIntegrableOn_of_lp h.lp) (locallyIntegrableOn_of_lp h'.lp)
    fun _ t => (h.test t).trans (h'.test t).symm

lemma IsWpd.congr (h : IsWpd s i f g)
    (ef : f =ᵐ[volIn s] f') (eg : g =ᵐ[volIn s] g') :
    IsWpd s i f' g' := by
  refine .of_wtest (h.lp.ae_eq eg) fun φ t => ?_
  rw [← t.congr eg, ← (t.pder i).congr ef]
  exact h.test t

lemma IsWpd.choose (h : IsWpd s i f g) : IsWpd s i f (wpd s i f) := by
  unfold wpd
  split
  · assumption
  · exact Classical.epsilon_spec ⟨g, h⟩

lemma IsWpd.ae [CompleteSpace E] (h : IsWpd s i f g) :
    wpd s i f =ᵐ[volIn s] g := h.choose.unique h

lemma IsWpd.mono_interior (h : IsWpd s i f g) (ht : interior t ⊆ interior s) :
    IsWpd t i f g :=
  ⟨h.lp.mono_measure (Measure.restrict_mono ht le_rfl),
    fun φ cp k sp => h.ibp φ cp k (sp.trans ht)⟩

lemma IsWpd.mono (h : IsWpd s i f g) (ht : t ⊆ s) : IsWpd t i f g :=
  h.mono_interior (interior_mono ht)

lemma isWpd_zero : IsWpd s i (0 : X d → E) 0 :=
  ⟨MemLp.zero, fun _ _ _ _ => by simp⟩

lemma IsWpd.add (hf : MemLp f 2 (volIn s)) (hf' : MemLp f' 2 (volIn s))
    (h : IsWpd s i f g) (h' : IsWpd s i f' g') :
    IsWpd s i (f + f') (g + g') := /-impl-/ by
  refine .of_wtest (h.lp.add h'.lp) fun φ t => ?_
  simp_rw [Pi.add_apply, smul_add]
  rw [integral_add (t.integrable_lp h.lp) (t.integrable_lp h'.lp),
    integral_add ((t.pder i).integrable_lp hf) ((t.pder i).integrable_lp hf'),
    h.test t, h'.test t, neg_add]

lemma IsWpd.clm [CompleteSpace E] [CompleteSpace F] (L : E →L[ℝ] F)
    (hf : MemLp f 2 (volIn s)) (h : IsWpd s i f g) :
    IsWpd s i (L ∘ f) (L ∘ g) := /-impl-/ by
  refine .of_wtest (L.comp_memLp' h.lp) fun φ t => ?_
  simp_rw [Function.comp_apply, ← map_smul]
  rw [L.integral_comp_comm (t.integrable_lp h.lp),
    L.integral_comp_comm ((t.pder i).integrable_lp hf),
    h.test t, map_neg]

lemma WTest.ibp (t : WTest s φ)
    (hf : LocallyIntegrableOn f (interior s))
    (hpd : LocallyIntegrableOn (pd i f) (interior s))
    (hd : ∀ x ∈ interior s, DifferentiableAt ℝ f x) :
    (∫ x, φ x • pd i f x) = -∫ x, pd i φ x • f x := /-impl-/
  integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable
    ((t.pder i).integrable hf) (t.integrable hpd) (t.integrable hf)
    (fun _ _ => t.smooth.differentiable (by simp) _) (fun _ hx => hd _ (t.supp hx))

lemma isWpd_pd (hd : ∀ x ∈ interior s, DifferentiableAt ℝ f x)
    (hp : MemLp (pd i f) 2 (volIn s)) :
    IsWpd s i f (pd i f) := /-impl-/ by
  have hc : ContinuousOn f (interior s) :=
    fun x hx => (hd x hx).continuousAt.continuousWithinAt
  exact .of_wtest hp fun _ t => t.ibp (hc.locallyIntegrableOn isOpen_interior.measurableSet)
    (locallyIntegrableOn_of_lp hp) hd

lemma IsWpd.ae_pd [CompleteSpace E] (h : IsWpd s i f g)
    (hd : ∀ x ∈ interior s, DifferentiableAt ℝ f x)
    (hp : LocallyIntegrableOn (pd i f) (interior s)) :
    g =ᵐ[volIn s] pd i f := /-impl-/ by
  have hc : ContinuousOn f (interior s) :=
    fun x hx => (hd x hx).continuousAt.continuousWithinAt
  exact ae_eq_of_wtest (locallyIntegrableOn_of_lp h.lp) hp fun _ t =>
    (h.test t).trans (t.ibp (hc.locallyIntegrableOn isOpen_interior.measurableSet) hp hd).symm

lemma IsWpd.choose_eq_pd (h : IsWpd s i f (pd i f)) :
    wpd s i f = pd i f := ite_eq_left h

lemma IsWpd.choose_eq_pd_of_COn [CompleteSpace E]
    (h : IsWpd s i f g) (hc : COn 1 f (interior s)) :
    wpd s i f = pd i f := /-impl-/ by
  have hd : ∀ x ∈ interior s, DifferentiableAt ℝ f x :=
    fun x hx => (hc x hx).diff1
  have hp := (hc.pd (l := 0) i (by simp)).continuousOn
  exact (h.congr .rfl
    (h.ae_pd hd (hp.locallyIntegrableOn isOpen_interior.measurableSet))).choose_eq_pd

/-! ## Recursion and linearity for `MemH` -/

variable {n m : ℕ}

lemma memH_zero_iff : MemH 0 f s ↔ MemLp f 2 (volIn s) :=
  ⟨MemH.lp, fun h => ⟨h, fun _ hw => False.elim (Nat.not_lt_zero _ hw)⟩⟩

lemma MemH.of_le (h : MemH n f s) (hm : m ≤ n) : MemH m f s :=
  ⟨h.lp, fun w hw => h.deriv w (lt_of_lt_of_le hw hm)⟩

lemma wpds_append (s : Set (X d)) (v w : List (Fin d)) (f : X d → E) :
    wpds s (v ++ w) f = wpds s v (wpds s w f) := List.foldr_append ..

lemma MemH.lp_wpds (h : MemH n f s) {w : List (Fin d)} (hw : w.length ≤ n) :
    MemLp (wpds s w f) 2 (volIn s) :=
  match w with
  | [] => h.lp
  | i :: v => (h.deriv v hw i).lp

lemma MemH.wpds' (h : MemH n f s) {w : List (Fin d)} (hw : m + w.length ≤ n) :
    MemH m (wpds s w f) s := by
  refine ⟨h.lp_wpds (by omega), fun v hv i => ?_⟩
  rw [← wpds_append, ← wpds_append]
  exact h.deriv (v ++ w) (by rw [List.length_append]; omega) i

lemma MemH.wpd' (h : MemH (n+1) f s) (i : Fin d) :
    MemH n (wpd s i f) s := h.wpds' (w := [i]) le_rfl

lemma MemH.wpd_deriv (h : MemH (n+1) f s) (i : Fin d) :
    IsWpd s i f (wpd s i f) := h.deriv [] (Nat.zero_lt_succ n) i

lemma memH_succ_iff :
    MemH (n+1) f s ↔ MemLp f 2 (volIn s) ∧
      ∀ i, IsWpd s i f (wpd s i f) ∧ MemH n (wpd s i f) s := /-impl-/ by
  refine ⟨fun h => ⟨h.lp, fun i => ⟨h.wpd_deriv i, h.wpd' i⟩⟩, fun ⟨hp, hg⟩ => ?_⟩
  refine ⟨hp, fun w hw i => ?_⟩
  induction w using List.reverseRecOn with
  | nil => exact (hg i).1
  | append_singleton v j =>
    rw [← List.cons_append, wpds_append, wpds_append]
    exact (hg j).2.deriv v (by simpa using hw) i

/-- `jet` supplies all the weak derivatives. -/
structure WJet (n : ℕ) (s : Set (X d)) (f : X d → E)
    (jet : List (Fin d) → X d → E) : Prop where
  root : jet [] =ᵐ[volIn s] f
  lp : MemLp (jet []) 2 (volIn s)
  deriv (w : List (Fin d)) : w.length < n → ∀ i, IsWpd s i (jet w) (jet (i :: w))

variable {jet : List (Fin d) → X d → E} {w : List (Fin d)}

lemma MemH.jet_wpds (h : MemH n f s) : WJet n s f (wpds s · f) :=
  ⟨.rfl, h.lp, h.deriv⟩

variable [CompleteSpace E] [CompleteSpace F]

lemma WJet.ae (h : WJet n s f jet) (hw : w.length ≤ n) :
    wpds s w f =ᵐ[volIn s] jet w := by
  induction w with
  | nil => exact h.root.symm
  | cons i w ih =>
    exact ((h.deriv w hw i).congr (ih (Nat.le_of_lt hw)).symm .rfl).ae

lemma WJet.mem (h : WJet n s f jet) : MemH n f s :=
  ⟨h.lp.ae_eq h.root, fun w hw i =>
    (h.deriv w hw i).congr (h.ae (Nat.le_of_lt hw)).symm (h.ae (w := i :: w) hw).symm⟩

omit [CompleteSpace E] in
lemma MemH.jet_congr (h : MemH n f s) (he : f =ᵐ[volIn s] g) :
    WJet n s g (wpds s · f) := ⟨he, h.lp, h.deriv⟩

lemma MemH.congr (h : MemH n f s) (he : f =ᵐ[volIn s] g) : MemH n g s :=
  (h.jet_congr he).mem

lemma memH_succ (hp : MemLp f 2 (volIn s))
    (h : ∀ i, ∃ g, IsWpd s i f g ∧ MemH n g s) : MemH (n+1) f s := by
  refine memH_succ_iff.mpr ⟨hp, fun i => ?_⟩
  obtain ⟨g, hd, hg⟩ := h i
  exact ⟨hd.choose, hg.congr hd.ae.symm⟩

omit [CompleteSpace E] in
lemma jet_zero : WJet n s (0 : X d → E) (fun _ => 0) :=
  ⟨.rfl, MemLp.zero, fun _ _ _ => isWpd_zero⟩

lemma memH_zero : MemH n (0 : X d → E) s := jet_zero.mem

omit [CompleteSpace E] in
lemma MemH.jet_add (hf : MemH n f s) (hg : MemH n g s) :
    WJet n s (f + g) (fun w => wpds s w f + wpds s w g) :=
  ⟨.rfl, hf.lp.add hg.lp, fun w hw i =>
    (hf.deriv w hw i).add (hf.lp_wpds hw.le) (hg.lp_wpds hw.le) (hg.deriv w hw i)⟩

lemma MemH.add (hf : MemH n f s) (hg : MemH n g s) : MemH n (f + g) s :=
  (hf.jet_add hg).mem

lemma MemH.jet_clm (hf : MemH n f s) (L : E →L[ℝ] F) :
    WJet n s (L ∘ f) (fun w => L ∘ wpds s w f) :=
  ⟨.rfl, L.comp_memLp' hf.lp, fun w hw i =>
    (hf.deriv w hw i).clm L (hf.lp_wpds hw.le)⟩

lemma MemH.clm (hf : MemH n f s) (L : E →L[ℝ] F) : MemH n (L ∘ f) s :=
  (hf.jet_clm L).mem

lemma MemH.jet_smul (hf : MemH n f s) (c : ℝ) :
    WJet n s (c • f) (fun w => c • wpds s w f) :=
  hf.jet_clm (c • ContinuousLinearMap.id ℝ E)

lemma MemH.smul (hf : MemH n f s) (c : ℝ) : MemH n (c • f) s :=
  (hf.jet_smul c).mem

lemma MemH.neg (hf : MemH n f s) : MemH n (-f) s := by simpa using hf.smul (-1)

lemma MemH.sub (hf : MemH n f s) (hg : MemH n g s) : MemH n (f - g) s := by
  rw [sub_eq_add_neg]
  exact hf.add hg.neg

omit [CompleteSpace E] in
lemma MemH.jet_mono (hf : MemH n f s) (ht : interior t ⊆ interior s) :
    WJet n t f (wpds s · f) :=
  ⟨.rfl, hf.lp.mono_measure (Measure.restrict_mono ht le_rfl),
    fun w hw i => (hf.deriv w hw i).mono_interior ht⟩

lemma MemH.mono_interior (hf : MemH n f s) (ht : interior t ⊆ interior s) : MemH n f t :=
  (hf.jet_mono ht).mem

lemma MemH.mono (hf : MemH n f s) (ht : t ⊆ s) : MemH n f t :=
  hf.mono_interior (interior_mono ht)

/-! ## Classical derivatives -/

lemma MemH.pd_eq (hf : MemH (n+1) f s) (hc : COn 1 f (interior s)) (i : Fin d) :
    wpd s i f = pd i f := (hf.wpd_deriv i).choose_eq_pd_of_COn hc

lemma MemH.pder (hf : MemH (n+1) f s) (hc : COn 1 f (interior s)) (i : Fin d) :
    MemH n (pd i f) s := hf.pd_eq hc i ▸ hf.wpd' i

omit [CompleteSpace E] in
lemma COn.partials_on (hc : COn n f s) (hw : m + w.length ≤ n) :
    COn m (pds w f) s := /-impl-/
  hc.pds w (by exact_mod_cast hw)

/-- Equality of the total representatives, not just a.e. -/
lemma MemH.pds_eq (hf : MemH n f s) (hw : w.length ≤ n)
    (hc : COn w.length f (interior s)) : wpds s w f = pds w f := /-impl-/ by
  induction w with
  | nil => rfl
  | cons i w ih =>
    have e := ih (Nat.le_of_lt hw) (hc.lower (by simp))
    have hp : COn 1 (wpds s w f) (interior s) := e.symm ▸ hc.pds w (by simp [add_comm])
    exact ((hf.deriv w hw i).choose_eq_pd_of_COn hp).trans (congrArg (pd i) e)

lemma memH_iff_lp_pds (hc : COn n f (interior s)) :
    MemH n f s ↔ ∀ w : List (Fin d), w.length ≤ n →
      MemLp (pds w f) 2 (volIn s) := /-impl-/ by
  constructor
  · intro hf w hw
    rw [← hf.pds_eq hw (hc.lower (by exact_mod_cast hw))]
    exact hf.lp_wpds hw
  · intro h
    refine WJet.mem (jet := (pds · f)) ⟨.rfl, h [] (Nat.zero_le _),
      fun w hw i => isWpd_pd ?_ (h (i :: w) hw)⟩
    exact fun x hx => (hc.pds w (by rw [add_comm]; exact_mod_cast hw) x hx).diff1

lemma memH_of_pd (hc : COn 1 f (interior s)) (hp : MemLp f 2 (volIn s))
    (h : ∀ i, MemH n (pd i f) s) : MemH (n+1) f s := /-impl-/
  memH_succ hp fun i =>
    ⟨_, isWpd_pd (fun x hx => (hc x hx).diff1) (h i).lp, h i⟩

lemma WTest.pders (h : WTest s φ) (w : List (Fin d)) :
    WTest s (pds w φ) := by
  induction w with
  | nil => exact h
  | cons i w ih => exact ih.pder i

omit [CompleteSpace E] in
lemma MemH.test (hf : MemH n f s) (hw : w.length ≤ n) (t : WTest s φ) :
    (∫ x, φ x • wpds s w f x) =
      ((-1 : ℝ) ^ w.length) • ∫ x, pds w.reverse φ x • f x := /-impl-/ by
  induction w generalizing φ with
  | nil => simp [wpds, pds]
  | cons i w ih =>
    rw [(hf.deriv w hw i).test t, ih (Nat.le_of_lt hw) (t.pder i),
      List.length_cons, pow_succ, mul_neg_one, neg_smul, List.reverse_cons, pds_append]
    rfl

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

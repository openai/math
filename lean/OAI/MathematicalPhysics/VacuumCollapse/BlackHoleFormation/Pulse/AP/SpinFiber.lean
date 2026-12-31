module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.SpinBasic
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.SpinMoreDefs
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.VRing
-- Private import with bodies to allow reducing complex products in vring.
import all Mathlib.Basic.Complex.Basic

/-! # Hopf fibers -/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching
open scoped SmoothBranching.VRing

open Filter
open Complex (I)
open scoped Topology ContDiff ComplexConjugate SmoothBranching.FastInstances

variable {u v : Q} {x : V 3} {c : ℂ} {m : ℕ∞ω}

/-! ### Norm and rotations -/

lemma spinContDiff_normSq : ContDiff ℝ m (fun z : ℂ => Complex.normSq z) := by
  have r := Complex.reCLM.contDiff (n := m)
  have i := Complex.imCLM.contDiff (n := m)
  exact (r.mul r).add (i.mul i)

lemma contDiff_qsq : ContDiff ℝ m qsq :=
  (spinContDiff_normSq.comp contDiff_fst).add (spinContDiff_normSq.comp contDiff_snd)

@[simp] lemma qsq_zero : qsq 0 = 0 := by simp [qsq]

lemma norm_qsq (u : Q) : ‖u‖ ^ 2 ≤ qsq u ∧ qsq u ≤ 2 * ‖u‖ ^ 2 := by
  rw [Prod.norm_def, qsq, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, two_mul]
  constructor
  · rcases max_choice ‖u.1‖ ‖u.2‖ with e|e <;> rw [e]
    · exact le_add_of_nonneg_right (sq_nonneg _)
    · exact le_add_of_nonneg_left (sq_nonneg _)
  · exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) (le_max_left ..) _)
      (pow_le_pow_left₀ (norm_nonneg _) (le_max_right ..) _)

lemma norm_qsq_one (hu : qsq u = 1) : ‖u‖ ∈ Set.Ioo (1/2 : ℝ) 2 := by
  obtain ⟨a, b⟩ := norm_qsq u
  rw [hu] at a b
  exact ⟨lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) (by linarith only [b]),
    lt_of_pow_lt_pow_left₀ 2 (by norm_num) (by linarith only [a])⟩

lemma qsq_pos (hu : u ≠ 0) : 0 < qsq u := by
  exact (sq_pos_of_pos (norm_pos_iff.mpr hu)).trans_le (norm_qsq u).1

lemma qsq_smul (c : ℂ) (u : Q) : qsq (c • u) = Complex.normSq c * qsq u := by simp [qsq, mul_add]

lemma ne_zero_of_qsq (hu : qsq u = 1) : u ≠ 0 := by rintro rfl; simp at hu

lemma exists_smul_qsq_real (hu : u ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ qsq ((r : ℂ) • u) = 1 := by
  have h := qsq_pos hu
  refine ⟨(Real.sqrt (qsq u))⁻¹, inv_pos.mpr (Real.sqrt_pos.2 h), ?_⟩
  rw [qsq_smul, Complex.ofReal_inv, map_inv₀, Complex.normSq_ofReal, ← sq, Real.sq_sqrt h.le,
    inv_mul_cancel₀ h.ne']

lemma exists_smul_qsq (hu : u ≠ 0) : ∃ c : ℂ, c ≠ 0 ∧ qsq (c • u) = 1 := by
  obtain ⟨r, hr, h⟩ := exists_smul_qsq_real hu
  exact ⟨r, Complex.ofReal_ne_zero.mpr hr.ne', h⟩

lemma compact_spin_ring (a b : ℝ) : IsCompact (qsq ⁻¹' Set.Icc a b) := by
  refine (isCompact_closedBall (0 : Q) (Real.sqrt b)).of_isClosed_subset
    (isClosed_Icc.preimage (contDiff_qsq (m := 0)).continuous) ?_
  intro u hu
  exact mem_closedBall_zero_iff.mpr (Real.le_sqrt_of_sq_le ((norm_qsq u).1.trans hu.2))

lemma isCompact_qsq : IsCompact {u | qsq u = 1} := by
  simpa only [Set.Icc_self] using! compact_spin_ring 1 1

/-- Unnormalized Hopf vector. -/
def hopfN (u : Q) : V 3 :=
  ![Complex.normSq u.1 - Complex.normSq u.2,
    2 * (conj u.1 * u.2).re, 2 * (conj u.1 * u.2).im]

lemma n_eq (u : Q) : n u = (qsq u)⁻¹ • hopfN u := rfl

lemma contDiff_hopfN : ContDiff ℝ m hopfN := by
  have h : ContDiff ℝ m (fun u : Q => conj u.1 * u.2) :=
    (Complex.conjCLE.contDiff.comp contDiff_fst).mul contDiff_snd
  rw [contDiff_pi]
  intro i
  fin_cases i
  · exact (spinContDiff_normSq.comp contDiff_fst).sub (spinContDiff_normSq.comp contDiff_snd)
  · exact (contDiff_const (c := (2:ℝ))).mul (Complex.reCLM.contDiff.comp h)
  · exact (contDiff_const (c := (2:ℝ))).mul (Complex.imCLM.contDiff.comp h)

lemma qsq_inv_mul (hu : u ≠ 0) : (qsq u)⁻¹ * qsq u = 1 :=
  inv_mul_cancel₀ (qsq_pos hu).ne'

lemma contDiffAt_n (hu : u ≠ 0) : ContDiffAt ℝ m n u := by
  exact (contDiff_qsq.contDiffAt.fun_inv (qsq_pos hu).ne').smul contDiff_hopfN.contDiffAt

lemma n_dot_n (hu : u ≠ 0) : n u ⬝ᵥ n u = 1 := by
  rw [dotProduct, Fin.sum_univ_three]
  vring_mod [qsq_inv_mul hu]

lemma rad_n (hu : u ≠ 0) : rad (n u) = 1 := rad_eq_one.mpr (n_dot_n hu)

lemma n_ne_zero (hu : u ≠ 0) : n u ≠ 0 := rad_pos_iff.mp (by rw [rad_n hu]; exact zero_lt_one)

lemma n_smul (hc : c ≠ 0) (u : Q) : n (c • u) = n u := by
  have h : hopfN (c • u) = Complex.normSq c • hopfN u := by vring
  rw [n_eq, qsq_smul, h, smul_smul, mul_inv_rev, mul_assoc,
    inv_mul_cancel₀ (Complex.normSq_pos.mpr hc).ne', mul_one, n_eq]

lemma spinZero_n : SpinZero n := fun _ _ hc _ => n_smul hc _

lemma spin_cext {x y : ℂ} (h : (x.re,x.im) = (y.re,y.im)) : x = y :=
  Complex.ext (congrArg Prod.fst h) (congrArg Prod.snd h)

lemma spin_qext {u v : Q}
    (h : ((u.1.re,u.1.im), (u.2.re,u.2.im)) = ((v.1.re,v.1.im), (v.2.re,v.2.im))) : u = v :=
  Prod.ext (spin_cext (congrArg Prod.fst h)) (spin_cext (congrArg Prod.snd h))

-- The Hermitian projector (1 + x·σ)/2.

private def projector (x : V 3) (v : Q) : Q :=
  let b : ℂ := ⟨x 1, x 2⟩
  (((1 + x 0 : ℂ)*v.1 + conj b*v.2)/2,
   (b*v.1 + (1 - x 0 : ℂ)*v.2)/2)

private lemma projector_eq (hu : u ≠ 0) (v : Q) :
    projector (n u) v = vertForm u v • u := by
  apply spin_qext
  vring_mod [qsq_inv_mul hu]

lemma vertForm_self (hu : u ≠ 0) : vertForm u u = 1 := by
  apply spin_cext
  vring_mod [qsq_inv_mul hu]

lemma fiber_eq (hu : u ≠ 0) (hv : v ≠ 0) (h : n v = n u) : v = vertForm u v • u := by
  rw [← projector_eq hu, ← h, projector_eq hv, vertForm_self hv, one_smul]

lemma n_eq_iff (hu : u ≠ 0) (hv : v ≠ 0) :
    n v = n u ↔ ∃ c : ℂ, c ≠ 0 ∧ v = c • u := by
  constructor
  · intro h
    refine ⟨_, ?_, fiber_eq hu hv h⟩
    exact fun hc => hv ((fiber_eq hu hv h).trans (by rw [hc, zero_smul]))
  · rintro ⟨c,hc,rfl⟩
    exact n_smul hc _

/-! ### Local sections -/

private def size (i : Bool) (x : V 3) : ℝ :=
  if i then 2 * (1 - x 0) else 2 * (1 + x 0)

/-- Unnormalized north (false) and south (true) local sections. -/
def rawSpinor (i : Bool) (x : V 3) : Q :=
  if i then (⟨x 1, -x 2⟩, (1:ℂ) - x 0)
  else ((1:ℂ) + x 0, ⟨x 1, x 2⟩)

private def unitLift (i : Bool) (x : V 3) : Q :=
  (√(size i (dir x)))⁻¹ • rawSpinor i (dir x)

private lemma size_cd (i : Bool) : ContDiff ℝ m (size i) := by
  unfold size
  cases i <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> fun_prop

lemma contDiff_rawSpinor (i : Bool) : ContDiff ℝ m (rawSpinor i) := by
  have c : ContDiff ℝ m (fun p : ℝ × ℝ => (⟨p.1,p.2⟩ : ℂ)) := by
    exact Complex.equivRealProdCLM.symm.contDiff
  have h (j : Fin 3) : ContDiff ℝ m (fun x : V 3 => x j) := contDiff_apply ..
  have z := Complex.ofRealCLM.contDiff.comp (h 0)
  have one : ContDiff ℝ m (fun _ : V 3 => (1:ℂ)) := contDiff_const
  cases i
  · exact (one.add z).prodMk (c.comp ((h 1).prodMk (h 2)))
  · exact (c.comp ((h 1).prodMk (h 2).neg)).prodMk (one.sub z)

private lemma raw_spec (i : Bool) {y : V 3} (hy : rad y = 1) :
    (qsq (rawSpinor i y), hopfN (rawSpinor i y)) = (size i y, size i y • y) := by
  rw [rad_eq_one, dotProduct, Fin.sum_univ_three] at hy
  cases i <;> vring_mod [hy]

lemma rawSpinor_spec (i : Bool) {x : V 3} (hx : rad x = 1)
    (hs : if i then x 0 < 1 else -1 < x 0) :
    rawSpinor i x ≠ 0 ∧ n (rawSpinor i x) = x := by
  have hp : 0 < size i x := by
    cases i
    · exact mul_pos (by norm_num) (neg_lt_iff_pos_add'.mp hs)
    · exact mul_pos (by norm_num) (sub_pos.mpr hs)
  have h := Prod.mk.inj (raw_spec i hx)
  constructor
  · intro hz
    exact hp.ne (by simpa [hz] using h.1)
  · rw [n_eq, h.1, h.2, smul_smul, inv_mul_cancel₀ hp.ne', one_smul]

private lemma lift_spec (hx : x ≠ 0) {i : Bool} (hs : 0 < size i (dir x)) :
    qsq (unitLift i x) = 1 ∧ n (unitLift i x) = dir x := by
  have h := Prod.mk.inj (raw_spec i (rad_dir hx))
  have hc : Complex.ofReal (√(size i (dir x)))⁻¹ ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (inv_ne_zero (Real.sqrt_pos.2 hs).ne')
  unfold unitLift
  rw [← Complex.coe_smul]
  constructor
  · rw [qsq_smul, h.1, Complex.normSq_ofReal, ← sq, inv_pow, Real.sq_sqrt hs.le,
      inv_mul_cancel₀ hs.ne']
  · rw [n_smul hc, n_eq, h.1, h.2, smul_smul, inv_mul_cancel₀ hs.ne', one_smul]

private lemma spinor_choice (x : V 3) :
    ∃ i, spinor x = unitLift i x ∧ 0 < size i (dir x) := by
  simp only [spinor]
  split
  · refine ⟨false,rfl,mul_pos (by norm_num) (add_pos_of_pos_of_nonneg zero_lt_one ‹_›)⟩
  · refine ⟨true,rfl,mul_pos (by norm_num) (sub_pos.mpr ((not_le.mp ‹_›).trans zero_lt_one))⟩

lemma qsq_spinor (hx : x ≠ 0) : qsq (spinor x) = 1 := by
  obtain ⟨i,he,hs⟩ := spinor_choice x
  exact he ▸ (lift_spec hx hs).1

lemma n_spinor (hx : x ≠ 0) : n (spinor x) = dir x := by
  obtain ⟨i,he,hs⟩ := spinor_choice x
  exact he ▸ (lift_spec hx hs).2

lemma spinor_ne_zero (hx : x ≠ 0) : spinor x ≠ 0 := ne_zero_of_qsq (qsq_spinor hx)

lemma exists_local_spinor (hx : x ≠ 0) :
    ∃ f : V 3 → Q, ContDiffAt ℝ ⊤ f x ∧
      ∀ᶠ y in 𝓝 x, qsq (f y) = 1 ∧ n (f y) = dir y := by
  obtain ⟨i,_,hs⟩ := spinor_choice x
  have hd := contDiffAt_dir (k := ⊤) hx
  have hs' := (size_cd i).contDiffAt.comp x hd
  refine ⟨unitLift i, ?_, ?_⟩
  · exact ((hs'.sqrt hs.ne').fun_inv (Real.sqrt_pos.2 hs).ne').smul
      ((contDiff_rawSpinor i).contDiffAt.comp x hd)
  · filter_upwards [eventually_ne_nhds hx, hs'.continuousAt.eventually (lt_mem_nhds hs)]
      with y hy hy'
    exact lift_spec hy hy'

lemma exists_local_spinor_through (hx : x ≠ 0) (hu : u ≠ 0) (hn : n u = dir x) :
    ∃ f : V 3 → Q, ContDiffAt ℝ ⊤ f x ∧ f x = u ∧
      ∀ᶠ y in 𝓝 x, qsq (f y) = qsq u ∧ n (f y) = dir y := by
  obtain ⟨f,hcd,hs⟩ := exists_local_spinor hx
  obtain ⟨hq,hn'⟩ := hs.self_of_nhds
  obtain ⟨c,hc,rfl⟩ := (n_eq_iff (ne_zero_of_qsq hq) hu).mp (hn.trans hn'.symm)
  refine ⟨fun x => c • f x, (contDiffAt_const (c := c)).smul hcd, rfl, ?_⟩
  filter_upwards [hs] with y hy
  simp only [qsq_smul, hq, hy.1, n_smul hc, hy.2, and_self]

lemma SpinZero.congr_n {α : Type*} {f : Q → α} (hf : SpinZero f) (hu : u ≠ 0) (hv : v ≠ 0)
    (h : n v = n u) : f v = f u := by
  obtain ⟨c,hc,rfl⟩ := (n_eq_iff hu hv).mp h
  exact hf c u hc hu

lemma SpinZero.spinor_n {α : Type*} {f : Q → α} (hf : SpinZero f) (hu : u ≠ 0) :
    f (spinor (n u)) = f u := by
  exact hf.congr_n hu (spinor_ne_zero (n_ne_zero hu))
    ((n_spinor (n_ne_zero hu)).trans (dir_eq (rad_n hu)))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP

module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcX
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcBasic
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcScale
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcHigher
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcRounding
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEvRW
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCompactDeriv
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcByParts
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPDCoord
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Interior gradient estimate by radial mollification

For ∆f bounded by a stripe inverse-quadratic profile plus a small
error. We also control second derivatives under a uniform bound on ∆f.
Assume some crude polynomial estimates as well; then allow subpower
losses.

Write T(q) for average of ∂ᵢf against a radial mollifier h at scale q.
Then T'(q) is average of ∆f against the kernel zᵢ h. If ∆f is a
derivative of a bounded function, or dominated by such a (nonnegative)
derivative, integrate by parts to bound q T'. Then T(0) is controlled by
the other endpoint at the cost of one log (using crude estimates for
microscopic q).
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Moll

set_option autoImplicit false

open scoped Accelerate FastAdditive

open scoped Dominance EvRW Price

open Filter MeasureTheory Topology Set

variable {n : ℕ}

@[expose] public def lap (f : X n → ℝ) (x : X n) : ℝ :=
  ∑ i, pd i (pd i f) x

section
variable {x : X n} {f : X n → ℝ}

lemma lap_smooth {k : ℕ∞} (h : CAt (k + 1 + 1) f x) : CAt k (lap f) x :=
  ContDiffAt.sum fun i _ => (h.pd i le_rfl).pd i le_rfl

lemma pd_lap (h : CAt 3 f x) (j : Fin n) : pd j (lap f) x = lap (pd j f) x := by
  unfold lap
  rw [pd_sum _ (fun i _ => ((h.pd i le_rfl).pd i le_rfl).diff1)]
  apply Finset.sum_congr rfl; intro i _
  rw [pd_comm _ _ (h.pd i le_rfl)]
  exact pd_congr _ (((h.lower (by decide : (2 : ℕ∞) ≤ 3)).ev (by decide)).mono
    fun _ hy => pd_comm _ _ hy)
end

/-! ## Test functions and integration by parts -/

def disk : Set (X n) := {z | ‖z‖ ≤ 1}

lemma compact : IsCompact (disk (n := n)) := by
  simpa [Metric.closedBall, disk] using isCompact_closedBall (0 : X n) 1

def test (k f : X n → ℝ) (q : ℝ) : ℝ := ∫ z in disk, k z * f (q • z)

structure Kernel (k : X n → ℝ) : Prop where
  sm z : CAt 1 k z
  off : ∀ z, z ∉ disk → k z = 0

section
variable {k f : X n → ℝ} {q : ℝ}

lemma Kernel.con (h : Kernel k) : ContinuousOn k disk :=
  fun z _ => (h.sm z).continuousAt.continuousWithinAt

lemma Kernel.con_pd (h : Kernel k) (i : Fin n) : ContinuousOn (pd i k) disk :=
  fun z _ => ((h.sm z).pd i (by decide : 0 + 1 ≤ (1 : ℕ∞))).continuousAt.continuousWithinAt

lemma con_scale {m : ℕ∞} (h : ∀ z ∈ disk, CAt m f (q • z)) :
    ContinuousOn (fun z => f (q • z)) disk :=
  fun z hz => ((h z hz).continuousAt.comp (by fun_prop)).continuousWithinAt

lemma Kernel.tsupp (hk : Kernel k) : tsupport k ⊆ disk :=
  closure_minimal (fun z hz => by_contra fun e => hz (hk.off z e)) compact.isClosed

lemma Kernel.ibp (hk : Kernel k) (i : Fin n) (hf : ∀ z ∈ disk, CAt 1 f (q • z)) :
    q * test k (pd i f) q = -test (pd i k) f q := by
  have g : COn 1 (fun z => f (q • z)) disk := fun z hz =>
    (hf z hz).comp _ (by fun_prop)
  unfold test
  simp_rw [← integral_const_mul, mul_left_comm q]
  refine Eq.trans ?_ (by_parts_on volume (.mul ℝ ℝ) i compact
    (inter_subset_left.trans hk.tsupp) (fun z _ => hk.sm z) g Subset.rfl)
  apply setIntegral_congr_fun compact.measurableSet; intro z hz
  apply congrArg (k z * ·)
  refine Eq.symm ((pd_of i ((hf z hz).diff1.hasFDerivAt.comp z
    ((hasFDerivAt_id z).const_smul q))).trans ?_)
  exact map_smul (fderiv ℝ f _) q _
end

def phi (z : X n) : ℝ := Real.smoothTransition (1 - ∑ i, z i * z i)
def dip (i : Fin n) (z : X n) : ℝ := phi z * z i

lemma phi_nonneg (z : X n) : 0 ≤ phi z := Real.smoothTransition.nonneg _

lemma phi_kernel : Kernel (phi (n := n)) where
  sm _ := Real.smoothTransition.contDiff.contDiffAt.comp _ (by fun_prop)
  off z hz := by
    apply Real.smoothTransition.zero_of_nonpos
    change ¬ ‖z‖ ≤ 1 at hz
    rw [pi_norm_le_iff_of_nonneg zero_le_one, not_forall] at hz
    obtain ⟨i, h⟩ := hz
    rw [sub_nonpos]
    exact le_trans (by price only [h] : 1 ≤ z i * z i)
      (Finset.single_le_sum (f := fun i => z i * z i)
        (fun _ _ => mul_self_nonneg _) (Finset.mem_univ i))

lemma dip_kernel (i : Fin n) : Kernel (dip i) where
  sm z := (phi_kernel.sm z).mul (by fun_prop)
  off z hz := by rw [dip, phi_kernel.off z hz, zero_mul]

lemma phi_mass : 0 < ∫ z in disk, phi (z : X n) := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero phi_kernel.off]
  have c : Continuous (phi (n := n)) :=
    continuous_iff_continuousAt.mpr fun z => (phi_kernel.sm z).continuousAt
  exact integral_pos_of_integrable_nonneg_nonzero (x := 0) c
    (c.integrable_of_hasCompactSupport
      (compact.of_isClosed_subset (isClosed_tsupport _) phi_kernel.tsupp))
    phi_nonneg (by simp [phi])

lemma dip_comm (i j : Fin n) : pd i (dip j) = pd j (dip i) := by
  ext z
  let w (z : X n) := ∑ i, z i * z i
  let d := deriv Real.smoothTransition (1 - w z)
  have coord j : DifferentiableAt ℝ (fun y => y j) z := by fun_prop
  have sq j := (coord j).fun_mul (coord j)
  have dw : DifferentiableAt ℝ w z := DifferentiableAt.fun_sum fun j _ => sq j
  have pw (i : Fin n) : pd i w z = z i + z i := by
    unfold w
    rw [pd_sum _ (fun j _ => sq j)]
    simp only [fun j => pd_mul i (coord j) (coord j), pd_proj_coord, Finset.sum_add_distrib,
      ite_mul, mul_ite, one_mul, zero_mul, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true]
  have aux (i j : Fin n) : pd i (dip j) z =
      d * (0 - (z i + z i)) * z j + phi z * (if j = i then 1 else 0) := by
    unfold dip
    rw [pd_mul _ (phi_kernel.sm z).diff1 (coord j), pd_proj_coord]
    have hd : HasDerivAt Real.smoothTransition d (1 - w z) :=
      (CAt.diff1 Real.smoothTransition.contDiff.contDiffAt).hasDerivAt
    change pd i (fun z => Real.smoothTransition (1 - w z)) z * _ + _ = _
    rw [pd_scalar _ (a := fun y => 1 - w y) hd (dw.const_sub 1),
      pd_sub _ (differentiableAt_const _) dw, pd_const, pw]
  simp only [aux, eq_comm (a := j) (b := i)]
  price only

/-! ## Scale derivative -/

section
variable {f : X n → ℝ} {q R : ℝ}

lemma small {z : X n} (hq : |q| ≤ R) (hz : z ∈ disk) : ‖q • z‖ ≤ R := by
  rw [norm_smul]
  price only [hq, show ‖z‖ ≤ 1 from hz]

lemma rad_diff (hf : ∀ x, ‖x‖ ≤ R → CAt 1 f x) (hq : |q| < R) :
    HasDerivAt (test phi f)
      (∫ z in disk, phi z * fderiv ℝ f (q • z) z) q := by
  let I := Icc (-R) R
  have mem : I ∈ 𝓝 q := Icc_mem_nhds (abs_lt.mp hq).1 (abs_lt.mp hq).2
  have hf' s (hs : s ∈ I) z (hz : z ∈ disk) : CAt 1 f (s • z) :=
    hf _ (small (abs_le.mpr hs) hz)
  let D (s : ℝ) (z : X n) := phi z * fderiv ℝ f (s • z) z
  have c : ContinuousOn (Function.uncurry D) (I ×ˢ disk) := by
    rintro ⟨s, z⟩ ⟨hs, hz⟩
    refine ContinuousAt.continuousWithinAt ?_
    exact ((phi_kernel.sm z).continuousAt.comp (x := (s, z)) (f := Prod.snd) continuousAt_snd).mul
      ((((hf' s hs z hz).fderiv_c (l := 0) le_rfl).continuousAt.comp
        (x := (s, z)) (f := fun y : ℝ × X n => y.1 • y.2)
        (continuousAt_fst.smul continuousAt_snd)).clm_apply continuousAt_snd)
  refine hasDerivAt_setIntegral_compact (f := fun s z => phi z * f (s • z))
    compact mem (fun s hs => phi_kernel.con.mul (con_scale (hf' s hs))) c ?_
  intro s hs z hz
  have d : HasDerivAt (fun s : ℝ => s • z) z s := by
    simpa only [one_smul] using (hasDerivAt_id' s).smul_const z
  exact ((hf' _ hs z hz).diff1.hasFDerivAt.comp_hasDerivAt s (f := fun s => s • z) d).const_mul _

lemma rotate (hf : ∀ x, ‖x‖ ≤ R → CAt 2 f x) (i : Fin n)
    (hq : |q| < R) (hne : q ≠ 0) :
    HasDerivAt (test phi (pd i f)) (test (dip i) (lap f) q) q := by
  have h z hz := hf _ (small hq.le (z := z) hz)
  have int (i j k : Fin n) :
      IntegrableOn (fun z => dip k z * pd i (pd j f) (q • z)) disk :=
    ((dip_kernel k).con.mul (con_scale (m := 0) fun z hz =>
      ((h z hz).pd j le_rfl).pd i le_rfl)).integrableOn_compact compact
  convert rad_diff (fun x hx => (hf x hx).pd i le_rfl) hq using 1
  unfold test lap
  simp_rw [fderiv_eq_sum, Axes.coord_pi, smul_eq_mul, Finset.mul_sum,
    ← mul_assoc (phi _) _ _, show ∀ (z : X n) i, phi z * z i = dip i z from fun _ _ => rfl]
  rw [integral_finsetSum _ (fun j _ => int j j i),
    integral_finsetSum _ (fun j _ => int j i j)]
  apply Finset.sum_congr rfl; intro j _
  calc
    test (dip i) (pd j (pd j f)) q = test (dip j) (pd i (pd j f)) q := by
      apply mul_left_cancel₀ hne
      have t z hz := (h z hz).pd j (l := 1) le_rfl
      rw [(dip_kernel i).ibp j t, (dip_kernel j).ibp i t, dip_comm]
    _ = _ := setIntegral_congr_fun compact.measurableSet
      (fun z hz => by rw [pd_comm _ _ (h z hz)])

lemma compare (hf : ∀ x, ‖x‖ ≤ R → CAt 2 f x) (i : Fin n)
    (hR : 0 < R) {d : ℝ} (hd : 0 < d) :
    ∃ q, 0 < q ∧ q ≤ R ∧
      (∫ z in disk, phi (z : X n)) * pd i f 0 =
        test phi (pd i f) (R / 2) -
        Real.log ((R / 2 + d) / d) * (q + d) * test (dip i) (lap f) q := by
  let T := test phi (pd i f)
  have c : ContinuousOn T (Icc 0 (R / 2)) := by
    intro q hq
    exact (rad_diff (fun x hx => (hf x hx).pd i le_rfl)
      (by price only [hq, hR])).continuousAt.continuousWithinAt
  have l q (hq : q ∈ Icc 0 (R / 2)) :
      HasDerivAt (fun q => Real.log (q + d)) (q + d)⁻¹ q := by
    simpa only [one_div] using ((hasDerivAt_id' q).add_const d).log (by price only [hq, hd])
  obtain ⟨q, hq, e⟩ := exists_ratio_hasDerivAt_eq_ratio_slope T _
    (half_pos hR) c (fun q hq => rotate hf i (by price only [hq, hR]) hq.1.ne')
    _ _ (fun q hq => (l q hq).continuousAt.continuousWithinAt)
    (fun q hq => l q (Ioo_subset_Icc_self hq))
  refine ⟨q, hq.1, by price only [hq, hR], ?_⟩
  rw [zero_add, ← Real.log_div (by positivity) hd.ne'] at e
  have z : T 0 = (∫ z in disk, phi (z : X n)) * pd i f 0 := by
    unfold T test; simp only [zero_smul, integral_mul_const]
  rw [← z, mul_right_comm _ (q + d), e, mul_assoc, inv_mul_cancel₀
    (by price only [hq, hd]), mul_one]
  unfold T; rw [sub_sub_cancel]
end

/-! ## Subpower estimates -/

variable {K : Scale} {f g : ℋ (X n → ℝ)} {k : X n → ℝ} {M R q : ℋ ℝ}

lemma avg_maj (c : Ev (ContinuousOn g disk))
    (p : ∀ z : ℋ (X n), Ev (z ∈ disk) →
          Ev (0 ≤ g z) ∧ K.g.Dom (f z) (g z)) :
    K.g.Dom (∫ z in disk, f z) (∫ z in disk, g z) := by
  intro ε hε
  have b : Ev (∀ z ∈ disk, ‖f z‖ ≤ K.val ^ ε * g z) := by
    simp only [Ev.forall_iff, Ev.imp_iff]
    intro z hz
    obtain ⟨pos, dom⟩ := p z hz
    evt [pos, dom ε hε] with pos h
    rwa [abs_of_nonneg pos] at h
  evt [c, b]
  refine (norm_integral_le_of_norm_le
    ((c.integrableOn_compact compact).const_mul _)
    ((ae_restrict_mem compact.measurableSet).mono b)).trans ?_
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (le_abs_self _) (Real.rpow_nonneg K.pos.le _)

lemma dom_k (h : ContinuousOn k disk) (z : ℋ (X n)) (hz : Ev (z ∈ disk)) :
    K.g.Dom (k z) 1 := by
  obtain ⟨C, c⟩ := compact.exists_bound_of_continuousOn h
  apply Gauge.Dom.of_const (C := C)
  evt [hz]
  simpa using c z hz

lemma dom_test (hk : ContinuousOn k disk) (hq : Ev (|q| ≤ R))
    (h : ∀ x : ℋ (X n), Ev (‖x‖ ≤ R) → K.g.Dom (f x) M) :
    K.g.Dom (test k f q) M := by
  refine (avg_maj (g := fun _ => |M|) (Ev.all continuousOn_const)
    (f := fun z => k z * f (q • z)) ?_).trans ?_
  · intro z hz
    have hx : Ev (‖q • z‖ ≤ R) := by evt [hq, hz]; exact small hq hz
    exact ⟨Ev.all (abs_nonneg _),
      by dominance only [dom_k (K := K) hk z hz, h _ hx]⟩
  · simp only [setIntegral_const, smul_eq_mul]
    dominance only

lemma dom_pd (hk : Kernel k) (hq : Ev (|q| ≤ R))
    (c : Ev (∀ x, ‖x‖ ≤ R → CAt 1 f x))
    (h : ∀ x : ℋ (X n), Ev (‖x‖ ≤ R) → K.g.Dom (f x) M)
    (j : Fin n) :
    K.g.Dom (q * test k (pd j f) q) M := by
  refine (dom_test (hk.con_pd j) hq h).neg.congr ?_
  evt [hq, c]
  exact (hk.ibp _ (fun z hz => c _ (small hq hz))).symm

lemma dom_dip (hq : Ev (|q| ≤ R)) (pos : Ev (0 ≤ M))
    (c : Ev (∀ x, ‖x‖ ≤ R → CAt 0 g x))
    (b : ∀ x : ℋ (X n), Ev (‖x‖ ≤ R) →
      Ev (0 ≤ g x) ∧ K.g.Dom (f x) (M + g x))
    (i : Fin n) :
    K.g.Dom (test (dip i) f q) (M + |test phi g q|) := by
  have c' : Ev (ContinuousOn (fun z => phi z * g (q • z)) disk) := by
    evt [c, hq]
    exact phi_kernel.con.mul (con_scale fun z hz => c _ (small hq hz))
  refine (avg_maj (g := fun z => M + phi z * g (q • z))
    (c'.mono fun h => continuousOn_const.add h)
    (f := fun z => dip i z * f (q • z)) ?_).trans ?_
  · intro z hz
    have hx : Ev (‖q • z‖ ≤ R) := by evt [hq, hz]; exact small hq hz
    obtain ⟨ng, bx⟩ := b _ hx
    have np : Ev (0 ≤ phi z) := Ev.all (phi_nonneg _)
    have bz : K.g.Dom (z i) 1 := dom_k (k := fun z => z i) (by fun_prop) z hz
    constructor
    · evt [pos, ng, np]; exact add_nonneg pos (mul_nonneg np ng)
    unfold dip
    dominance only [bx, bz, ng, np, pos, dom_k (K := K) phi_kernel.con z hz]
  · have e : Ev ((∫ z in disk, M + phi z * g (q • z)) =
          volume.real (disk (n := n)) * M + test phi g q) := by
      evt [c']
      rw [integral_add (continuousOn_const.integrableOn_compact compact)
        (c'.integrableOn_compact compact), setIntegral_const]
      rfl
    dominance only [e, pos]

variable {A : ℋ ℝ}

/-- Crude bounds. `A` may be any polynomial size. -/
public structure Crude (K : Scale) (f : ℋ (X n → ℝ)) (R M A : ℋ ℝ) : Prop where
  rad : Ev (0 < R)
  mod_rad : K.Modt R
  mod_crude : K.Modt A
  sm (x : ℋ (X n)) (hx : Ev (‖x‖ ≤ R)) : Ev (CAt 2 f x)
  body (x : ℋ (X n)) (hx : Ev (‖x‖ ≤ R)) : K.g.Dom (f x) (R * M)
  source (x : ℋ (X n)) (hx : Ev (‖x‖ ≤ R)) : K.g.Dom (lap f x) (A * M)

lemma Crude.grad (h : Crude K f R M A) (i : Fin n)
    (step : ∀ q : ℋ ℝ, Ev (|q| ≤ R) → K.g.Dom (q * test (dip i) (lap f) q) M) :
    K.g.Dom (pd i f 0) M := by
  have c : Ev (∀ x, ‖x‖ ≤ R → CAt 2 f x) := by
    simpa only [Ev.forall_iff, Ev.imp_iff] using h.sm
  let d : ℋ ℝ := (|A| + 1)⁻¹
  let L : ℋ ℝ := Real.log ((R / 2 + d) / d)
  have rad := h.rad
  have pd' : Ev (0 < d) := Ev.all (by intro; unfold d; positivity)
  have lg : K.Bd 0 L := Scale.Modt.log
    (by unfold d; dominance only [h.mod_rad, h.mod_crude])
    (by dominance only [rad, pd'])
  have ex : Ev (∃ q, |q| ≤ R ∧
      (∫ z in disk, phi (z : X n)) * pd i f 0 =
        test phi (pd i f) (R / 2) - L * (q + d) * test (dip i) (lap f) q) := by
    evt [rad, c, pd']
    obtain ⟨q, p, b, e⟩ := compare c i rad pd'
    exact ⟨q, by price only [p, b], e⟩
  simp only [Ev.exists_iff, Ev.and_iff] at ex
  obtain ⟨q, hq, e⟩ := ex
  have micro := dom_test (dip_kernel i).con hq h.source
  have endb := dom_pd phi_kernel (q := R / 2) (by evt [rad]; price)
    (c.mono fun c x hx => (c x hx).lower (by decide)) h.body i
  have normd : K.g.Dom (d * A) 1 := by unfold d; dominance only
  dominance only [phi_mass (n := n), e, step _ hq, endb, micro, rad, normd, lg]

/-- Gradient bound if the Laplacian is controlled by a stripe.
One may take `l` affine and `j` any good coordinate. -/
public lemma Crude.stripe (h : Crude K f R M A) (j : Fin n)
    {l : ℋ (X n → ℝ)} {b : ℋ ℝ}
    (hl : Ev (∀ x, CAt 1 l x ∧ pd j l x = b))
    (bound : ∀ x : ℋ (X n), Ev (‖x‖ ≤ R) →
      K.g.Dom (lap f x) (|M| / R + |M| * |b| / (1 + l x ^ 2)))
    (i : Fin n) :
    K.g.Dom (pd i f 0) M := by
  let m : ℋ ℝ := if 0 ≤ b then |M| else -|M|
  let p : ℋ (X n → ℝ) := fun x => m * Real.arctan (l x)
  have c : Ev (∀ x, ‖x‖ ≤ R → CAt 1 p x) := by
    evt [hl]; intro x _
    exact (CAt.const m).mul (Real.contDiff_arctan.contDiffAt.comp _ (hl x).1)
  refine h.grad i (fun q hq => ?_)
  have rad := h.rad
  have pos : Ev (0 ≤ |M| / R) := by evt [rad]; positivity
  have dipMaj (x : ℋ (X n)) (hx : Ev (‖x‖ ≤ R)) :
      Ev (0 ≤ pd j p x) ∧ K.g.Dom (lap f x) (|M| / R + pd j p x) := by
    have e : Ev (pd j p x = |M| * |b| / (1 + l x ^ 2)) := by
      evt [hl]
      have lx := (hl x).1.diff1
      unfold p
      rw [pd_mul _ (differentiableAt_const _)
        (by exact (Real.hasDerivAt_arctan _).differentiableAt.comp _ lx), pd_const,
        pd_scalar _ (Real.hasDerivAt_arctan _) lx, (hl x).2]
      unfold m; split <;> rename_i h <;> price only [h]
    evrw [e]
    exact ⟨Ev.all (by intro; positivity), bound x hx⟩
  have w := dom_dip hq pos (c.mono fun c x hx => (c x hx).pd j le_rfl) dipMaj i
  have bd (x : ℋ (X n)) (_ : Ev (‖x‖ ≤ R)) : K.g.Dom (p x) M := by
    refine Gauge.Dom.of_const (C := Real.pi / 2) (Ev.all ?_)
    intro; unfold p
    have e : |m| = |M| := by unfold m; split <;> simp
    price only [e, Real.arctan_lt_pi_div_two (l x), Real.neg_pi_div_two_lt_arctan (l x)]
  dominance only [hq, w, dom_pd phi_kernel hq c bd j, rad]

/-- Hessian estimate. -/
public lemma Crude.hessian {j : Fin n} (h : Crude K (pd j f) R M A)
    (smooth : ∀ x : ℋ (X n), Ev (‖x‖ ≤ R) → Ev (CAt 3 f x))
    (bound : ∀ x : ℋ (X n), Ev (‖x‖ ≤ R) → K.g.Dom (lap f x) M)
    (i : Fin n) :
    K.g.Dom (pd i (pd j f) 0) M := by
  refine h.grad i (fun q hq => ?_)
  have c : Ev (∀ x, ‖x‖ ≤ R → CAt 3 f x) := by
    simpa only [Ev.forall_iff, Ev.imp_iff] using smooth
  refine (dom_pd (dip_kernel i) hq (c.mono fun c x hx => lap_smooth (c x hx)) bound j).congr ?_
  evt [c, hq]
  exact congrArg _ (setIntegral_congr_fun compact.measurableSet
    (fun z hz => by rw [pd_lap (c _ (small hq hz))]))

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Moll

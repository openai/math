module

public import OAI.Analysis.Langlands.Age.Valid
public import OAI.Analysis.Langlands.Age.Fade
import OAI.Analysis.Langlands.Age.Score.Kernel
import OAI.Analysis.Langlands.Age.Convolve
import Mathlib.Analysis.InnerProductSpace.Continuous

/-!
# Extending from compact tests

If a datum represents pairing against compact tests by integration against kernels,
then it does so for all tests. Uses a diagonal approximation: convolution of
a shrinking pulse with a far enough truncation has pointwise approximation both
for the profile and (for test target) for the kernel. Compact tests are total.
-/

public section
noncomputable section

open MeasureTheory Filter Set
open scoped Topology RealInnerProductSpace

namespace OAI.Analysis.Langlands.Age

open NumberTheory.Langlands
open TimeGroup

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
  {f g : Age G}

theorem modulus_conv_prob (hf : f.Compact) (fp : 0 ≤ f.sig)
    (fn : (∫ z, f.sig z ∂kappa G) = 1) (hg : g.Compact)
    {P : Path G} {B : ℝ} (hm : Modulus g.sig P B) : Modulus (f.convolve g).sig P B := by
  rw [sig_convolve hf hg]
  intro t a s ht
  let F (z y : TimeGroup G) := f.sig y * g.sig (y⁻¹*z)
  let d z y := F (shift P t a s z) y - F z y
  obtain ⟨D,-,hd⟩ := g.regular.bounded
  have i (z) : Integrable (F z) (kappa G) :=
    conv_integrable f.regular.integrable g.regular.measurable hd z
  have md : Measurable (Function.uncurry d) := by
    unfold Function.uncurry d F
    have mf := f.regular.measurable
    have mg := g.regular.measurable
    have ms := (shift_preserving P t a s).measurable
    fun_prop
  have e (y z) : F z y = (f.sig y • (g.left y)).sig z := by simp [F]
  have b (y) : ∫ z, ‖d z y‖ ∂kappa G ≤ f.sig y * (B * |t|) := by
    simp only [d,F, ← mul_sub, norm_mul, Real.norm_of_nonneg (show 0 ≤ f.sig y from fp y),
      integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hm.left g.regular.integrable y⁻¹ t a s ht) (fp y)
  have id : Integrable (Function.uncurry d) ((kappa G).prod (kappa G)) := by
    rw [integrable_prod_iff' md.aestronglyMeasurable]
    refine ⟨ae_of_all _ fun y => ?_, ?_⟩
    · have j := (f.sig y • g.left y).regular.integrable
      simp only [Function.uncurry,d,e y]
      exact ((shift_preserving P t a s).integrable_comp_of_integrable j).sub j
    · refine (f.regular.integrable.mul_const (B * |t|)).mono' ?_
        (ae_of_all _ fun y => ?_)
      · exact (md.norm.comp measurable_swap).aestronglyMeasurable.integral_prod_right'
      · rw [Real.norm_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
        exact b y
  calc
    _ ≤ ∫ z, ∫ y, ‖d z y‖ ∂kappa G ∂kappa G := by
      refine integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
        id.norm.integral_prod_left (ae_of_all _ fun z => ?_)
      change ‖(∫ y, F _ y ∂kappa G) - ∫ y, F z y ∂kappa G‖ ≤ _
      rw [← integral_sub (i _) (i _)]
      exact norm_integral_le_integral_norm _
    _ ≤ ∫ y, f.sig y * (B * |t|) ∂kappa G := by
      rw [integral_integral_swap id.norm]
      exact integral_mono id.norm.integral_prod_right (f.regular.integrable.mul_const _) b
    _ = _ := by rw [integral_mul_const,fn,one_mul]


structure Shrinking (a : ℕ → Age G) : Prop where
  compact (n) : (a n).Compact
  pos (n) : 0 ≤ (a n).sig
  mass (n) : (∫ z, (a n).sig z ∂kappa G) = 1
  pitch (n z) : (a n).sig z ≠ 0 → |z.1.toAdd| ≤ 1
  small {s} : s ∈ 𝓝 (1 : TimeGroup G) → ∀ᶠ n in atTop, ∀ z, (a n).sig z ≠ 0 → z ∈ s

private theorem Rich.shrinking (h : Rich G) : ∃ a : ℕ → Age G, Shrinking a := by
  obtain ⟨s,hs⟩ := (𝓝 (1 : TimeGroup G)).exists_antitone_basis
  have pitch : {z : TimeGroup G | |z.1.toAdd| ≤ 1} ∈ 𝓝 1 :=
    continuous_fst.toAdd.abs.continuousAt (ge_mem_nhds (by simp))
  choose p pc cp pp one supp using fun n => h.bump 1 _ (inter_mem (hs.mem n) pitch)
  let m n := ∫ z, (p n).sig z ∂kappa G
  have mp n : 0 < m n :=
    integral_pos_of_integrable_nonneg_nonzero (continuous_rt.mul (cp n))
      (p n).regular.integrable (sig_nonneg.mpr (pp n)) (show (p n).sig 1 ≠ 0 from
      (mul_pos (rt_pos _) (one n)).ne')
  let a n := (m n)⁻¹ • p n
  have r n z (hne : (a n).sig z ≠ 0) : z ∈ s n ∧ |z.1.toAdd| ≤ 1 :=
    by_contra fun hz => hne (by simp [a,sig_apply,supp n z hz])
  refine ⟨a, fun n => (pc n).smul _, (fun n => sig_nonneg.mpr
    (smul_nonneg (inv_pos.mpr (mp n)).le (pp n))), fun n => ?_,
    fun n z h => (r n z h).2,fun hb => ?_⟩
  · simp only [a,sig_smul,Pi.smul_apply,smul_eq_mul,integral_const_mul]
    exact inv_mul_cancel₀ (mp n).ne'
  · obtain ⟨i,hi⟩ := hs.mem_iff.mp hb
    filter_upwards [eventually_ge_atTop i] with n hn z hz
    exact hi (hs.antitone hn (r n z hz).1)


namespace Shrinking

variable {a : ℕ → Age G} (h : Shrinking a)
include h

omit [SecondCountableTopology G] in
private theorem bound (n) (k : TimeGroup G → ℝ) {B : ℝ}
    (hb : ∀ z, (a n).sig z ≠ 0 → |k z| ≤ B) :
    |∫ z, (a n).sig z * k z ∂kappa G| ≤ B := by
  rw [← Real.norm_eq_abs]
  calc
    _ ≤ ∫ z, (a n).sig z * B ∂kappa G := by
      refine norm_integral_le_of_norm_le ((a n).regular.integrable.mul_const B) (ae_of_all _ fun z => ?_)
      have p : 0 ≤ (a n).sig z := h.pos n z
      rw [norm_mul,Real.norm_of_nonneg p]
      by_cases hz : (a n).sig z = 0
      · simp [hz]
      exact mul_le_mul_of_nonneg_left (hb z hz) p
    _ = _ := by rw [integral_mul_const,h.mass,one_mul]

omit [SecondCountableTopology G] in
private theorem approx (k : ℕ → TimeGroup G → ℝ) (t : ℝ)
    (i : ∀ n, Integrable (fun z => (a n).sig z * k n z) (kappa G))
    (ap : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ z, (a n).sig z ≠ 0 → |k n z - t| ≤ ε) :
    Tendsto (fun n => ∫ z, (a n).sig z * k n z ∂kappa G) atTop (𝓝 t) := by
  refine Metric.tendsto_nhds.mpr fun ε ep => ?_
  filter_upwards [ap _ (half_pos ep)] with n hn
  have l := h.bound n _ hn
  simp_rw [mul_sub] at l
  rw [integral_sub (i n) ((a n).regular.integrable.mul_const _),
    integral_mul_const,h.mass,one_mul] at l
  exact l.trans_lt (half_lt_self ep)

private theorem steady {u : ℕ → Age G} (uc : ∀ n, (u n).Compact) (us : Steady u) :
    Steady (fun n => (a n).convolve (u n)) where
  bounded := by
    obtain ⟨C,nc,b⟩ := us.envelope
    refine Steady.bounded_of_env (C := C * Real.exp 1) fun n z => ?_
    rw [sig_convolve (h.compact _) (uc _)]
    refine h.bound n _ (fun y hy => ?_)
    refine (b n _).trans ?_
    rw [mul_assoc, ← Real.exp_add]
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) nc
    change -|-y.1.toAdd + z.1.toAdd| ≤ _
    have := h.pitch n y hy
    grind
  modulus P :=
    (us.modulus P).imp fun _ m n => modulus_conv_prob (h.compact n) (h.pos n)
      (h.mass n) (uc n) (m n)

private theorem limit {M : Score G} (s : M.Sound) (g : Age G) {r : ℕ → ℝ}
    (hr : Tendsto r atTop atTop) :
    M.Converges (fun n => (a n).convolve (g.trunc (r n))) g := by
  have st := h.steady (fun n => compact_trunc g (r n)) ((steady_const g).cut _)
  refine s.converges_of_H _ _ st.bounded st.modulus (Fades.tendsto_H
    ⟨st.sub (steady_const g),g.regular.ae_cont.mono fun z cz => ?_⟩)
  have l : Tendsto (fun n => ((a n).convolve (g.trunc (r n))).sig z) atTop (𝓝 (g.sig z)) := by
    simp_rw [sig_convolve (h.compact _) (compact_trunc _ _)]
    refine h.approx _ _ (fun n => ?_) (fun ε ep => ?_)
    · obtain ⟨B,-,b⟩ := (g.trunc (r n)).regular.bounded
      exact conv_integrable (a n).regular.integrable (Age.regular _).measurable b _
    · have t : Tendsto (fun y => y⁻¹*z) (𝓝 1) (𝓝 z) := by
        simpa using (tendsto_id (x := 𝓝 (1 : TimeGroup G))).inv.mul_const z
      filter_upwards [h.small (Metric.tendsto_nhds.mp (cz.tendsto.comp t) ε ep),
        hr.eventually (eventually_ge_atTop (1+|z.1.toAdd|))] with n hn nr y hy
      have p := h.pitch n y hy
      have mem : (y⁻¹*z).1.toAdd ∈ Icc (-(r n)) (r n) :=
        abs_le.mp (by change |-y.1.toAdd + z.1.toAdd| ≤ _; grind)
      rw [trunc,sig_cut _ ordConnected_Icc,ite_eq_left mem]
      rw [← Real.dist_eq]
      exact (hn y hy).le
  simp only [sub_apply]
  apply tendsto_sub_nhds_zero_iff.mpr
  simp_rw [apply_eq _ z]
  exact l.const_mul _

end Shrinking

namespace Score.Sound

variable {M : Score G} (s : M.Sound) (rich : Rich G)

include s rich

theorem dense_compact_tests : Dense (M.vec '' {f | f.Compact ∧ M.Test f}) := by
  obtain ⟨a,h⟩ := rich.shrinking
  intro w
  refine s.dense.induction_on w isClosed_closure (fun g => ?_)
  exact mem_closure_of_tendsto
    (h.limit s g tendsto_natCast_atTop_atTop).vec
    (Eventually.of_forall fun n => ⟨_,⟨(h.compact n).convolve (compact_trunc _ _),
      s.test_convolve (h.compact n) (compact_trunc _ _)⟩,rfl⟩)

theorem ext_compact_tests (w v : M.Space)
    (h : ∀ g : Age G, g.Compact → M.Test g → ⟪w,M.vec g⟫ = ⟪v,M.vec g⟫) :
    w = v := by
  have hh : ∀ x : M.Space, ⟪w,x⟫ = ⟪v,x⟫ := by
    intro x
    refine closure_minimal (t := {x | ⟪w,x⟫ = ⟪v,x⟫}) ?_ (isClosed_eq (by fun_prop) (by fun_prop)) (s.dense_compact_tests rich x)
    rintro _ ⟨g,⟨hc,ht⟩,rfl⟩
    exact h _ hc ht
  exact ext_inner_right ℝ hh

omit s rich [SecondCountableTopology G] in
private theorem conv_kernel (f : Age G) (ht : M.Test g) (z) :
    ⟪M.vec (f.check.right z),M.vec g⟫ =
      ∫ y, f.sig y * M.K g (y⁻¹*z) ∂kappa G := by
  rw [ht.inner,
    ← int_mp (measurePreserving_inv_mul z) (ht.integrable_K _).aestronglyMeasurable]
  simp


theorem exists_conv_test_approx {g : Age G} (ht : M.Test g) :
    ∃ p : ℕ → Age G, (∀ n, ∃ f h : Age G, f.Compact ∧ h.Compact ∧ p n = f.convolve h) ∧
      M.Converges p g ∧
      (∀ z, Tendsto (fun n => M.K (p n) z) atTop (𝓝 (M.K g z))) ∧
      ∃ B, ∀ n z, |M.K (p n) z| ≤ B := by
  obtain ⟨a,h⟩ := rich.shrinking
  obtain ⟨e,m,ep,l⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  have ex (n : ℕ) : ∃ i : ℕ, n ≤ i ∧
      ‖M.vec (a n)‖ * ‖M.vec (g.trunc i) - M.vec g‖ ≤ e n := by
    have t := (tendsto_iff_norm_sub_tendsto_zero.mp (s.converges_trunc g).vec).const_mul
      ‖M.vec (a n)‖
    rw [mul_zero] at t
    exact ((eventually_ge_atTop n).and (t.eventually (ge_mem_nhds (ep n)))).exists
  choose i hi err using ex
  let p n := (a n).convolve (g.trunc (i n))
  obtain ⟨B,b⟩ := M.bounded_K g
  let k n z := ∫ y, (a n).sig y * M.K g (y⁻¹*z) ∂kappa G
  have bd n z : |M.K (p n) z - k n z| ≤ e n := by
    unfold p k
    rw [s.K_convolve (h.compact n) (compact_trunc _ _),
      ← conv_kernel _ ht, ← inner_sub_right]
    refine (abs_real_inner_le_norm ..).trans ?_
    rw [s.norm_right,s.norm_check]
    exact err n
  refine ⟨p,(fun n => ⟨_,_,h.compact n, compact_trunc _ _, rfl⟩),
    h.limit s g (tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono hi tendsto_id)),
    (fun z => ?_),e 0+B,(fun n z => ?_)⟩
  · have t : Tendsto (fun n => k n z) atTop (𝓝 (M.K g z)) := by
      refine h.approx (fun _ y => M.K g (y⁻¹*z)) _
        (fun n => conv_integrable (a n).regular.integrable (M.continuous_K g).measurable b z)
        (fun ε ep => ?_)
      have ty : Tendsto (fun y => M.K g (y⁻¹*z)) (𝓝 1) (𝓝 (M.K g z)) := by
        refine (M.continuous_K g).continuousAt.tendsto.comp ?_
        simpa using (tendsto_id (x := 𝓝 (1 : TimeGroup G))).inv.mul_const z
      filter_upwards [h.small (Metric.tendsto_nhds.mp ty ε ep)] with n hn y hy
      exact (hn y hy).le
    exact t.congr_dist (squeeze_zero (fun _ => dist_nonneg)
      (fun n => (dist_comm ..).trans_le (bd n z)) l)
  · have bk := h.bound n (fun y => M.K g (y⁻¹*z)) (fun _ _ => b _)
    rw [← sub_add_cancel (M.K (p n) z) (k n z)]
    exact (abs_add_le ..).trans (add_le_add ((bd n z).trans (m.antitone (Nat.zero_le _))) bk)


theorem exists_compact_test_approx {g : Age G} (ht : M.Test g) :
    ∃ p : ℕ → Age G, (∀ n, (p n).Compact ∧ M.Test (p n)) ∧
      M.Converges p g ∧
      (∀ z, Tendsto (fun n => M.K (p n) z) atTop (𝓝 (M.K g z))) ∧
      ∃ B, ∀ n z, |M.K (p n) z| ≤ B := by
  obtain ⟨p,hp,t⟩ := s.exists_conv_test_approx rich ht
  refine ⟨p,(fun n => ?_),t⟩
  obtain ⟨f,h,hf,hh,e⟩ := hp n
  rw [e]
  exact ⟨hf.convolve hh, s.test_convolve hf hh⟩


/-- Identify pairing with a fixed vector by integration against the kernel:
it suffices to test this identity for compact tests. -/
theorem extend_compact_tests (w : M.Space) (l : TimeGroup G → ℝ)
    (hl : Integrable l (kappa G))
    (h : ∀ g : Age G, g.Compact → M.Test g →
      ⟪w,M.vec g⟫ = ∫ z, l z * M.K g z ∂kappa G)
    (g : Age G) (ht : M.Test g) :
    ⟪w,M.vec g⟫ = ∫ z, l z * M.K g z ∂kappa G := by
  obtain ⟨p,c,t,k,B,b⟩ := s.exists_compact_test_approx rich ht
  have lim := (tendsto_const_nhds (x := w)).inner (𝕜 := ℝ) t.vec
  refine tendsto_nhds_unique (lim.congr (fun n => h _ (c n).1 (c n).2)) ?_
  refine tendsto_integral_of_dominated_convergence _
    (fun n => hl.aestronglyMeasurable.mul (M.continuous_K _).aestronglyMeasurable)
    (hl.abs.mul_const B) (fun n => ae_of_all _ fun z => ?_)
    (ae_of_all _ fun z => (k z).const_mul _)
  rw [Real.norm_eq_abs,abs_mul]
  exact mul_le_mul_of_nonneg_left (b n z) (abs_nonneg _)

end Score.Sound

end OAI.Analysis.Langlands.Age

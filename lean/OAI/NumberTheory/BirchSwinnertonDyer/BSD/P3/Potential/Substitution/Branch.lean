module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Potential.PullMass
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
public import Mathlib.Topology.LocallyClosed
import Mathlib.Analysis.SpecialFunctions.Pow.Complex


@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Filter MeasureTheory Metric Real Set
open scoped ENNReal Topology

noncomputable section

namespace BSD.P3.Potential


open TopologicalSpace Germ

namespace Substitution

variable {U : Opens ℂ} {g : ℂ → ℂ}

def mult (g : ℂ → ℂ) (z : ℂ) := analyticOrderNatAt (fun y ↦ g y - g z) z

theorem order_ne_top (hg : Substitution U g) (a : ℂ) {z} (hz : z ∈ U) :
    analyticOrderAt (fun y => g y - a) z ≠ ⊤ := by
  intro h
  have e : ∀ᶠ y in 𝓝 z, g y = a := (analyticOrderAt_eq_top.mp h).mono fun _ hy ↦ sub_eq_zero.mp hy
  exact hg.nonconst hz ((e.self_of_nhds) ▸ e)

variable {z : ℂ} {n : ℕ}

lemma order_ne_zero (hg : Substitution U g) (a : ℂ) (hz : z ∈ U) :
    analyticOrderNatAt (fun y => g y - a) z ≠ 0 ↔ g z = a := by
  rw [analyticOrderNatAt, ne_eq, ENat.toNat_eq_zero, or_iff_left (hg.order_ne_top a hz)]
  conv_rhs => rw [← sub_eq_zero]
  exact ((hg.analytic z hz).sub analyticAt_const).analyticOrderAt_ne_zero

lemma mult_pos (hg : Substitution U g) (hz : z ∈ U) : 0 < mult g z :=
  Nat.pos_of_ne_zero ((hg.order_ne_zero _ hz).mpr rfl)

private lemma local_inverse (hg : AnalyticAt ℂ g z) (hd : deriv g z ≠ 0) :
    ∃ h : ℂ → ℂ, AnalyticAt ℂ h (g z) ∧
      (∀ᶠ y in 𝓝 z, h (g y) = y) ∧ (∀ᶠ w in 𝓝 (g z), g (h w) = w) :=
  ⟨_, hg.analyticAt_localInverse hd,
    hg.hasStrictDerivAt.eventually_left_inverse hd, hg.hasStrictDerivAt.eventually_right_inverse hd⟩

private lemma der_pow (hn : 0 < n) (hz : z ≠ 0) : deriv (fun x ↦ x^n) z ≠ 0 := by
  rw [(hasDerivAt_pow n z).deriv]
  exact mul_ne_zero (by exact_mod_cast hn.ne') (pow_ne_zero _ hz)

private lemma root (hg : AnalyticAt ℂ g z) (hz : g z ≠ 0) (hn : 0 < n) :
    ∃ h : ℂ → ℂ, AnalyticAt ℂ h z ∧ ∀ᶠ y in 𝓝 z, h y ^ n = g y := by
  let a := Complex.exp (Complex.log (g z) / n)
  have ea : a ^ n = g z := by
    rw [← Complex.exp_log hz]
    change Complex.exp _ ^ n = _
    rw [← Complex.exp_nat_mul, mul_div_cancel₀ _ (by exact_mod_cast hn.ne')]
  obtain ⟨r,hr,-,e⟩ := local_inverse (analyticAt_id.pow n)
    (der_pow hn (show a ≠ 0 from Complex.exp_ne_zero _))
  change AnalyticAt ℂ r (a ^ n) at hr
  change ∀ᶠ y in 𝓝 (a^n), r y ^ n = y at e
  rw [ea] at hr e
  exact ⟨_, hr.comp hg, hg.continuousAt.eventually e⟩

lemma normal (hg : Substitution U g) (hz : z ∈ U) :
    ∃ φ : ℂ → ℂ, AnalyticAt ℂ φ z ∧ φ z = 0 ∧ deriv φ z ≠ 0 ∧
      ∀ᶠ y in 𝓝 z, g y = g z + φ y ^ mult g z := by
  have h : AnalyticAt ℂ (fun y ↦ g y - g z) z := (hg.analytic _ hz).sub analyticAt_const
  obtain ⟨f,hf,hfz,e⟩ :=
    (h.analyticOrderNatAt_eq_iff (n := mult g z) (hg.order_ne_top _ hz)).mp rfl
  have hp := hg.mult_pos hz
  obtain ⟨a,ha,ea⟩ := root hf hfz hp
  refine ⟨fun y ↦ (y-z) * a y, (analyticAt_id.sub analyticAt_const).mul ha, by simp, ?_, ?_⟩
  · rw [(((hasDerivAt_id' z).sub_const z).fun_mul ha.differentiableAt.hasDerivAt).deriv]
    have hn : a z ≠ 0 := fun hn ↦ hfz (by rw [← ea.self_of_nhds, hn, zero_pow hp.ne'])
    simpa using hn
  · filter_upwards [e, ea] with y hy hy'
    rw [mul_pow, hy', ← smul_eq_mul, ← hy]
    abel

/-- At z, an injective chart on a neighborhood of zero in which g has
normal form exponent `mult g z`. -/
lemma param (hg : Substitution U g) (hz : z ∈ U) :
    ∃ (ψ : ℂ → ℂ) (V : Opens ℂ), (0 : ℂ) ∈ V ∧ ψ 0 = z ∧ MapsTo ψ V U ∧
      AnalyticOnNhd ℂ ψ V ∧ InjOn ψ V ∧
      ∀ w ∈ V, g (ψ w) = g z + w ^ mult g z := by
  obtain ⟨φ,hφ,h0,hd,e⟩ := hg.normal hz
  obtain ⟨ψ,hψ,hl,hr⟩ := local_inverse hφ hd
  rw [h0] at hψ hr
  have e0 := hl.self_of_nhds
  rw [h0] at e0
  have ht : Tendsto ψ (𝓝 0) (𝓝 z) := e0 ▸ hψ.continuousAt
  obtain ⟨t,h,hopen,ht0⟩ := _root_.mem_nhds_iff.mp ((ht.eventually (U.2.mem_nhds hz)).and
    (hψ.eventually_analyticAt.and (hr.and (ht.eventually e))))
  refine ⟨ψ, ⟨t,hopen⟩, ht0, e0, fun _ hw ↦ (h hw).1, fun _ hw ↦ (h hw).2.1,
    LeftInvOn.injOn (show LeftInvOn φ ψ t from fun _ hw ↦ (h hw).2.2.1), fun w hw ↦ ?_⟩
  rw [(h hw).2.2.2, (h hw).2.2.1]

private lemma unity (n : ℕ) (hn : 2 ≤ n) : ∃ a : ℂ, a ≠ 1 ∧ a ^ n = 1 := by
  let t := 2 * π / n
  let z := ↑t * Complex.I
  have e : z.im = t := by simp [z]
  have h : (2:ℝ) ≤ n := by exact_mod_cast hn
  have h' : 0 < (n:ℝ) := by linarith
  have hp := Real.pi_pos
  have hp' : 0 < t := div_pos (by positivity) h'
  have hle : t ≤ π := (div_le_iff₀ h').mpr (by nlinarith)
  refine ⟨Complex.exp z, ?_, ?_⟩
  · rw [← Complex.exp_zero]
    intro E
    have h0 := Complex.exp_inj_of_neg_pi_lt_of_le_pi (by linarith) (by linarith)
      (by simpa) (by simpa using hp.le) E
    rw [h0, Complex.zero_im] at e
    exact hp'.ne e
  · have hmul : (n:ℂ) * z = 2 * π * Complex.I := by
      unfold z t; push_cast
      rw [← mul_assoc, mul_div_cancel₀ _ (by exact_mod_cast h'.ne')]
    rw [← Complex.exp_nat_mul, hmul, Complex.exp_two_pi_mul_I]

lemma mult_one (hg : Substitution U g) (hi : InjOn g U) (hz : z ∈ U) : mult g z = 1 := by
  have hp := hg.mult_pos hz
  by_contra hn
  obtain ⟨a,hne,he⟩ := unity (mult g z) (by omega)
  obtain ⟨ψ,V,h0,-,hm,-,hiψ,e⟩ := hg.param hz
  have ht : Tendsto (fun w ↦ a * w) (𝓝 0) (𝓝 0) := by
    simpa using (tendsto_id (x := 𝓝 (0:ℂ))).const_mul a
  have h : ∀ᶠ w : ℂ in 𝓝[≠] 0, w ∈ V ∧ a * w ∈ V ∧ w ≠ 0 := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (V.2.mem_nhds h0),
      (ht.eventually (V.2.mem_nhds h0)).filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin]
      with w hw haw hw' using ⟨hw,haw,hw'⟩
  obtain ⟨w,hw,haw,hw'⟩ := h.exists
  refine hne (mul_right_cancel₀ hw' ?_)
  rw [one_mul]
  exact hiψ haw hw (hi (hm haw) (hm hw) (by rw [e _ haw,e _ hw,mul_pow,he,one_mul]))

lemma deriv_ne (hg : Substitution U g) (hi : InjOn g U) (hz : z ∈ U) : deriv g z ≠ 0 := by
  obtain ⟨φ,-,-,hd,e⟩ := hg.normal hz
  have e' : g =ᶠ[𝓝 z] (fun y ↦ g z + φ y) := by
    simpa [EventuallyEq,hg.mult_one hi hz] using e
  rwa [e'.deriv_eq, deriv_const_add]

lemma restrict (hg : Substitution U g) {V : Opens ℂ} (h : V ≤ U) :
    Substitution V g :=
  ⟨hg.analytic.mono h, fun hz ↦ hg.nonconst (h hz)⟩

lemma of_inj (hg : AnalyticOnNhd ℂ g U) (hi : InjOn g U) : Substitution U g := by
  refine ⟨hg, fun {z} hz e ↦ ?_⟩
  obtain ⟨w,hw,h⟩ := ((e.and (U.2.mem_nhds hz)).filter_mono nhdsWithin_le_nhds |>.and
    (show ∀ᶠ w in 𝓝[≠] z, w ≠ z from self_mem_nhdsWithin)).exists
  exact h (hi hw.2 hz hw.1)

/-- A finite Borel partition into conformal chart domains and critical points. -/
inductive Partition (U : Opens ℂ) (g : ℂ → ℂ) : Set ℂ → Prop
  | chart {A : Set ℂ} (hA : IsLocallyClosed A) (V : Opens ℂ) (hv : V ≤ U) (hi : InjOn g V)
      (h : A ⊆ V) : Partition U g A
  | atom {z : ℂ} (hz : z ∈ U) (hd : deriv g z = 0) : Partition U g {z}
  | union {A B : Set ℂ} (hd : Disjoint A B) (ha : Partition U g A) (hb : Partition U g B) :
      Partition U g (A ∪ B)

private def Good (U : Opens ℂ) (g : ℂ → ℂ) (t : Set ℂ) :=
  ∀ ⦃A⦄, IsLocallyClosed A → A ⊆ t → Partition U g A

variable {s t : Set ℂ}

private lemma Good.mono (ht : Good U g t) (h : s ⊆ t) : Good U g s :=
  fun _ ha ha' ↦ ht ha (ha'.trans h)

private lemma Good.union (hs : Good U g s) (ht : Good U g t) (ho : IsOpen s) :
    Good U g (s ∪ t) := by
  intro A ha h
  rw [← inter_union_sdiff A s]
  exact .union (disjoint_left.mpr fun _ h₁ h₂ ↦ h₂.2 h₁.2)
    (hs (ha.inter ho.isLocallyClosed) inter_subset_right)
    (ht (ha.inter ho.isClosed_compl.isLocallyClosed)
      (fun _ h₁ ↦ (h h₁.1).resolve_left h₁.2))

private lemma good_empty : Good U g ∅ :=
  fun _ ha h ↦ .chart ha ⊥ bot_le (by simp) h

private lemma good_fin {ι : Type*} (t : ι → Set ℂ) (ho : ∀ i, IsOpen (t i))
    (h : ∀ i, Good U g (t i)) (I : Finset ι) : Good U g (⋃ i ∈ I, t i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using (good_empty (U := U) (g := g))
  | @insert i I _ ih => simpa using (h i).union ih (ho i)

private lemma exists_inj (hg : AnalyticAt ℂ g z) (hd : deriv g z ≠ 0) :
    ∃ t, IsOpen t ∧ z ∈ t ∧ InjOn g t := by
  obtain ⟨h,-,hl,-⟩ := local_inverse hg hd
  obtain ⟨t,ht,ho,hz⟩ := _root_.mem_nhds_iff.mp hl
  exact ⟨t,ho,hz,(show LeftInvOn h g t from ht).injOn⟩

private def dir (z : ℂ) := z / ‖z‖

private lemma sep {a b : ℂ} (hn : 0 < n) (ha : dir a ∈ s) (hb : dir b ∈ s)
    (hi : InjOn (· ^ n) s) (e : a ^ n = b ^ n) (hz : a ≠ 0) : a = b := by
  have en : ‖a‖ = ‖b‖ :=
    pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) hn.ne' |>.mp (by simpa using congrArg norm e)
  have : dir a = dir b := hi ha hb (by simp [dir, div_pow, en, e])
  simpa [dir, ← en, div_left_inj' (by simpa using hz : (‖a‖:ℂ) ≠ 0)] using this

/-- Finite cover of the punctured neighborhood by sectors of injectivity. -/
private lemma good_sector (ho : IsOpen s) (hs : s ⊆ U)
    {φ : ℂ → ℂ} (hc : ContinuousOn φ s) (hz : ∀ y ∈ s, φ y ≠ 0) (hi : InjOn φ s) (hn : 0 < n)
    (e : ∀ y ∈ s, g y = z + φ y ^ n) :
    Good U g s := by
  let K := sphere (0:ℂ) 1
  have hc' : ContinuousOn (dir ∘ φ) s :=
    hc.div (Complex.continuous_ofReal.comp_continuousOn hc.norm)
      (fun y hy ↦ by simpa using hz y hy)
  have ex (a : K) : ∃ t, IsOpen t ∧ (a:ℂ) ∈ t ∧ InjOn (· ^ n) t := by
    refine exists_inj (analyticAt_id.pow n) (der_pow hn ?_)
    intro ha
    simpa [K,ha] using a.prop
  choose t op mem inj using ex
  obtain ⟨I,hI⟩ := (isCompact_sphere ..).elim_finite_subcover t op
    (fun x hx ↦ mem_iUnion.mpr ⟨_,mem ⟨x,hx⟩⟩)
  let v a := s ∩ (dir ∘ φ) ⁻¹' t a
  have hv a : IsOpen (v a) := hc'.isOpen_inter_preimage ho (op a)
  refine (good_fin v hv ?_ I).mono ?_
  · intro a A hA h
    refine .chart hA ⟨v a,hv a⟩ (inter_subset_left.trans hs) ?_ h
    intro x hx y hy hxy
    rw [e _ hx.1, e _ hy.1, add_right_inj] at hxy
    exact hi hx.1 hy.1 (sep hn hx.2 hy.2 (inj a) hxy (hz _ hx.1))
  · intro y hy
    have hd : dir (φ y) ∈ K := by simp [K,dir,hz y hy]
    obtain ⟨a,ha,hya⟩ := mem_iUnion₂.mp (hI hd)
    exact mem_iUnion₂.mpr ⟨a,ha,hy,hya⟩

private lemma good_local (hg : Substitution U g) (hz : z ∈ U) :
    ∃ t, IsOpen t ∧ z ∈ t ∧ Good U g t := by
  by_cases hd : deriv g z ≠ 0
  · obtain ⟨s,ho,hzs,hi⟩ := exists_inj (hg.analytic _ hz) hd
    exact ⟨s ∩ U, ho.inter U.2, ⟨hzs,hz⟩, fun _ ha h ↦ .chart ha ⟨_,ho.inter U.2⟩
      inter_subset_right (hi.mono inter_subset_left) h⟩
  obtain ⟨φ,hφ,h0,hd',e⟩ := hg.normal hz
  obtain ⟨s,hs,hzs,hi⟩ := exists_inj hφ hd'
  have hev : ∀ᶠ w in 𝓝 z, w ∈ s ∩ U := (hs.inter U.2).mem_nhds ⟨hzs,hz⟩
  obtain ⟨t,h,ho,hzt⟩ := _root_.mem_nhds_iff.mp (hev.and (hφ.eventually_analyticAt.and e))
  have hp := ho.sdiff (isClosed_singleton (x := z))
  have hpg : Good U g (t \ {z}) := good_sector hp (fun _ hw ↦ (h hw.1).1.2)
    (fun _ hw ↦ (h hw.1).2.1.continuousAt.continuousWithinAt)
    (fun _ hw hzero ↦ hw.2 (hi (h hw.1).1.1 hzs (hzero.trans h0.symm)))
    (hi.mono fun _ hw ↦ (h hw.1).1.1)
    (hg.mult_pos hz) (fun _ hw ↦ (h hw.1).2.2)
  have ha : Good U g {z} := by
    intro A hA hAz
    rcases subset_singleton_iff_eq.mp hAz with rfl|rfl
    · exact good_empty hA (Subset.refl _)
    · exact .atom hz (not_not.mp hd)
  refine ⟨t,ho,hzt,(hpg.union ha hp).mono ?_⟩
  simp

lemma partition (hg : Substitution U g) (hc : IsCompact s) (hs : s ⊆ U) :
    Partition U g s := by
  choose t op mem good using (fun x : s ↦ good_local hg (hs x.prop))
  obtain ⟨I,hI⟩ := hc.elim_finite_subcover t op
    (fun x hx ↦ mem_iUnion.mpr ⟨_,mem ⟨x,hx⟩⟩)
  exact good_fin t op good I hc.isClosed.isLocallyClosed hI

end Substitution

end BSD.P3.Potential

end
end OAI.NumberTheory.BirchSwinnertonDyer

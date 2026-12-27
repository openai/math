module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.GF.Ell.Ell
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.QExpansion

/-!
# Uniformization, analytic input

Cubic relation, ODE, and surjectivity.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.GF.Ell.Unif

open UpperHalfPlane WeierstrassCurve Filter Topology
open EisensteinSeries ModularForm

variable {τ : ℍ} {z : ℂ}

private lemma G (τ : ℍ) {k : ℕ} (hk : 3 ≤ k) :
    (pair τ).G k = riemannZeta k * (2 * E hk τ) := by
  change _ = _ * (2 * ((1/2) * eisensteinSeries (N := 1) 0 k τ))
  rw [← mul_assoc (2:ℂ), show (2:ℂ) * (1/2) = 1 by norm_num, one_mul,
    ← tsum_eisSummand_eq_riemannZeta_mul_eisensteinSeries hk,
    PeriodPair.G, ← (finTwoArrowEquiv ℤ).symm.tsum_eq,
    ← (pair τ).latticeEquivProd.symm.toEquiv.tsum_eq]
  exact tsum_congr fun p ↦ by
    change (((↑((pair τ).latticeEquivProd.symm p) : ℂ))^k)⁻¹ = _
    rw [PeriodPair.latticeEquiv_symm_apply]
    simp [eisSummand,pair]

private lemma g₂ (τ : ℍ) : (pair τ).g₂ = -(4 * rho^4 * A τ) := by
  rw [PeriodPair.g₂,G _ (by decide), (A_spec τ).eq,e4_apply]
  norm_num [riemannZeta_four,E₄,rho,mul_pow]

  ring

private lemma g₃ (τ : ℍ) : (pair τ).g₃ = -(4 * rho^6 * B τ) := by
  have b : bernoulli 6 = 1/42 := by decide +kernel
  have h := riemannZeta_two_mul_nat (k := 3) (by decide)
  norm_num [b,Nat.factorial] at h
  rw [PeriodPair.g₃,G _ (by decide), (B_spec τ).eq,e6_apply]
  have ei : Complex.I ^ 6 = -1 := by rw [show 6 = 2*3 by rfl,pow_mul,Complex.I_sq]; norm_num
  norm_num [h,ei,E₆,rho,mul_pow]
  ring

lemma cubic (hz : z ∉ lattice τ) : y τ z ^ 2 = x τ z ^ 3 + A τ * x τ z + B τ := by
  rw [y,div_pow,PeriodPair.derivWeierstrassP_sq _ _ hz,g₂,g₃,x]
  field_simp [rho_ne]; ring

lemma mc {c : ℂ} : Meromorphic (fun _ : ℂ ↦ c) := fun _ ↦ analyticAt_const.meromorphicAt
lemma mx (τ) : Meromorphic (x τ) :=
  (pair τ).meromorphic_weierstrassP.fun_div mc
lemma my (τ) : Meromorphic (y τ) :=
  (pair τ).meromorphic_derivWeierstrassP.fun_div mc


lemma extend {f g : ℂ → ℂ} (hf : Meromorphic f) (hg : Meromorphic g)
    (e : f =ᶠ[𝓝[≠] z] g) (w : ℂ) : f =ᶠ[𝓝[≠] w] g := by
  have m : MeromorphicOn (f - g) Set.univ := fun v _ ↦ hf.sub hg v
  have : meromorphicOrderAt (f-g) w = ⊤ := by
    by_contra n
    exact m.meromorphicOrderAt_ne_top_of_isPreconnected isPreconnected_univ
      (Set.mem_univ w) (Set.mem_univ z) n
      (meromorphicOrderAt_eq_top_iff.mpr (e.mono fun v h ↦ sub_eq_zero.mpr h))
  exact (meromorphicOrderAt_eq_top_iff.mp this).mono fun _ h ↦ sub_eq_zero.mp h

lemma pole (hz : z ∈ lattice τ) : meromorphicOrderAt (x τ) z = -2 := by
  change meromorphicOrderAt ((pair τ).weierstrassP / fun _ ↦ rho^2) z = _
  rw [meromorphicOrderAt_div ((pair τ).meromorphic_weierstrassP z) (mc z),
    meromorphicOrderAt_const,_root_.ite_eq_right (pow_ne_zero _ rho_ne),
    PeriodPair.order_weierstrassP _ _ hz]
  simp

lemma neg_order : meromorphicOrderAt (x τ) z < 0 ↔ z ∈ lattice τ := by
  constructor
  · contrapose!; exact fun h ↦ (analytic_x h).meromorphicOrderAt_nonneg
  · intro h; rw [pole h]; decide

lemma open_off (hz : z ∉ lattice τ) : ∀ᶠ w in 𝓝 z, w ∉ lattice τ :=
  (pair τ).isClosed_lattice.isOpen_compl.mem_nhds hz

lemma off (τ z) : ∀ᶠ w in 𝓝[≠] z, w ∉ lattice τ := by
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    ((pair τ).compl_lattice_sdiff_singleton_mem_nhds z)]
  exact fun _ h k e ↦ k ⟨e,h⟩


lemma onto_x (τ : ℍ) (b : ℂ) : ∃ z, z ∉ lattice τ ∧ x τ z = b := by
  classical
  by_contra! hn
  let r := x τ + (fun _ ↦ -b)
  let f (z) := if z ∈ lattice τ then 0 else (r z)⁻¹
  have nr (z) (hz : z ∉ lattice τ) : r z ≠ 0 := sub_ne_zero.mpr (hn z hz)
  have d : Differentiable ℂ f := by
    intro z
    have e : r⁻¹ =ᶠ[𝓝[≠] z] f := (off τ z).mono fun w hw ↦ (_root_.ite_eq_right hw).symm
    refine (((((mx τ).add mc z).inv).congr e).analyticAt ?_).differentiableAt
    rw [← continuousWithinAt_compl_self]
    change Tendsto f (𝓝[≠] z) (𝓝 (f z))
    refine Tendsto.congr' e ?_
    by_cases hz : z ∈ lattice τ
    · rw [show f z = 0 from _root_.ite_eq_left hz]
      have n := neg_order.mpr hz
      refine tendsto_inv₀_cobounded.comp (g := _) (f := r)
        (tendsto_cobounded_of_meromorphicOrderAt_neg ?_)
      rw [meromorphicOrderAt_add_eq_left_of_lt (mc z)
        (lt_of_lt_of_le n analyticAt_const.meromorphicOrderAt_nonneg)]
      exact n
    · rw [show f z = (r z)⁻¹ from _root_.ite_eq_right hz]
      exact (((analytic_x hz).add analyticAt_const).inv (nr z hz)).continuousAt.continuousWithinAt
  have bnd := IsZLattice.isCompact_range_of_periodic (lattice τ) f d.continuous (by
    intro z w hw
    simp [f,r,add_mem_cancel_right hw,x_eq (show z+w-z ∈ lattice τ by simpa)])
  obtain ⟨z,hz⟩ := (off τ 0).exists
  exact inv_ne_zero (nr z hz)
    (((show f z = (r z)⁻¹ from _root_.ite_eq_right hz).symm.trans
      (d.apply_eq_apply_of_bounded bnd.isBounded z 0)).trans (_root_.ite_eq_left (zero_mem _)))

private lemma avoid {f : ℂ → ℂ} (hf : Meromorphic f) (b : ℂ)
    (h : ∃ w, ContinuousAt f w ∧ f w ≠ b) (z) :
    ∀ᶠ w in 𝓝[≠] z, f w ≠ b := by
  rcases ((hf.sub (mc (c := b))) z).eventually_eq_zero_or_eventually_ne_zero with e|e
  · obtain ⟨w,c,n⟩ := h
    exact (n (tendsto_nhds_unique_of_eventuallyEq
      (c.tendsto.mono_left nhdsWithin_le_nhds) tendsto_const_nhds
      (extend hf mc (z := z) (e.mono fun _ h ↦ sub_eq_zero.mp h) w))).elim
  · exact e.mono fun _ h ↦ sub_ne_zero.mp h

lemma avoid_x (τ z b) : ∀ᶠ w in 𝓝[≠] z, x τ w ≠ b := by
  obtain ⟨a,n⟩ := exists_ne b
  obtain ⟨w,h,rfl⟩ := onto_x τ a
  exact avoid (mx τ) _ ⟨w,(analytic_x h).continuousAt,n⟩ z

lemma avoid_y (τ z) : ∀ᶠ w in 𝓝[≠] z, y τ w ≠ 0 := by
  refine avoid (my τ) _ ?_ z
  by_contra! hn
  have h (a : ℂ) : 0 ^ 2 = a ^ 3 + A τ * a + B τ := by
    obtain ⟨w,e,rfl⟩ := onto_x τ a
    rw [← cubic e,hn w (analytic_y e).continuousAt]
  have : (0 : ℂ) = 6 := by linear_combination h 2 - 2 * h 1 + h 0
  norm_num at this

private lemma dy' (hz : z ∉ lattice τ) (hy : y τ z ≠ 0) :
    deriv (y τ) z = rho * (3 * x τ z ^ 2 + A τ) := by
  have d := deriv_x hz
  have e := (((analytic_y hz).differentiableAt.hasDerivAt.pow 2).congr_of_eventuallyEq
    ((open_off hz).mono fun w h ↦ (cubic h).symm)).unique
      (((d.pow 3).add (d.const_mul (A τ))).add_const (B τ))
  apply mul_left_cancel₀ hy
  norm_num at e
  linear_combination e / 2

lemma dy (hz : z ∉ lattice τ) :
    HasDerivAt (y τ) (rho * (3 * x τ z ^ 2 + A τ)) z := by
  have c : ContinuousAt (fun w ↦ rho * (3 * x τ w ^ 2 + A τ)) z := by
    have := (analytic_x hz).continuousAt
    fun_prop
  have e := tendsto_nhds_unique_of_eventuallyEq
    ((analytic_y hz).deriv.continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (s := {z}ᶜ)))
    (c.tendsto.mono_left nhdsWithin_le_nhds) (by
      filter_upwards [off τ z,avoid_y τ z] with w h k using dy' h k)
  rw [← e]
  exact (analytic_y hz).differentiableAt.hasDerivAt


lemma onto {u v : ℂ} (h : v ^ 2 = u ^ 3 + A τ * u + B τ) :
    ∃ z, z ∉ lattice τ ∧ x τ z = u ∧ y τ z = v := by
  obtain ⟨z,hz,rfl⟩ := onto_x τ u
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp ((cubic hz).trans h.symm) with e|e
  · exact ⟨_,hz,rfl,e⟩
  exact ⟨-z, by simpa, x_neg .., by rw [y_neg,e,neg_neg]⟩

def Ode (τ : ℍ) (X Y : ℂ → ℂ) (w : ℂ) : Prop :=
  HasDerivAt X (rho * 2 * Y w) w ∧ HasDerivAt Y (rho * (3 * X w ^ 2 + A τ)) w

variable {X Y U V : ℂ → ℂ}

private lemma an (h : ∀ᶠ w in 𝓝 z, Ode τ X Y w) :
    AnalyticAt ℂ X z ∧ AnalyticAt ℂ Y z :=
  ⟨DifferentiableOn.analyticAt (fun _ (e : Ode τ X Y _) ↦
    e.1.differentiableAt.differentiableWithinAt) h,
   DifferentiableOn.analyticAt (fun _ (e : Ode τ X Y _) ↦
    e.2.differentiableAt.differentiableWithinAt) h⟩

private lemma unique
    (h : ∀ᶠ w in 𝓝 z, Ode τ X Y w)
    (k : ∀ᶠ w in 𝓝 z, Ode τ U V w)
    (e : X z = U z) (f : Y z = V z) :
    X =ᶠ[𝓝 z] U := by
  obtain ⟨ax,ay⟩ := an h
  obtain ⟨au,av⟩ := an k
  have d : deriv (X-U) =ᶠ[𝓝 z] (Y-V) * fun _ ↦ rho * 2 := by
    filter_upwards [h,k] with w h k
    rw [(h.1.sub k.1).deriv]
    simp; ring
  have l : deriv (Y-V) =ᶠ[𝓝 z] (X-U) * ((X + U) * fun _ ↦ 3*rho) := by
    filter_upwards [h,k] with w h k
    rw [(h.2.sub k.2).deriv]
    simp; ring
  have s : AnalyticAt ℂ (X-U) z := ax.sub au
  have t : AnalyticAt ℂ (Y-V) z := ay.sub av
  have ord (n : ℕ) : n ≤ analyticOrderAt (X-U) z ∧ n ≤ analyticOrderAt (Y-V) z := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ,← analyticOrderAt_deriv_ge_iff s (sub_eq_zero.mpr e),
        ← analyticOrderAt_deriv_ge_iff t (sub_eq_zero.mpr f),
        analyticOrderAt_congr d, analyticOrderAt_congr l,
        analyticOrderAt_mul t analyticAt_const,
        analyticOrderAt_mul s ((ax.add au).mul analyticAt_const)]
      exact ⟨le_self_add.trans' ih.2,le_self_add.trans' ih.1⟩
  have top : analyticOrderAt (X-U) z = ⊤ := ENat.eq_top_iff_forall_ge.mpr fun n ↦ (ord n).1
  exact (analyticOrderAt_eq_top.mp top).mono fun _ h ↦ sub_eq_zero.mp h

lemma shift
    (h : ∀ᶠ w in 𝓝 z, Ode τ X Y w)
    (c : Y z ^ 2 = X z ^ 3 + A τ * X z + B τ) :
    ∃ d, z+d ∉ lattice τ ∧ Y z = y τ (z+d) ∧ X =ᶠ[𝓝 z] fun w ↦ x τ (w+d) := by
  obtain ⟨v,n,e,f⟩ := onto c
  obtain ⟨d,rfl⟩ : ∃ d, v = z+d := ⟨v-z,by abel⟩
  refine ⟨d,n,f.symm,unique (V := fun w ↦ y τ (w+d)) h ?_ e.symm f.symm⟩
  filter_upwards [(continuousAt_id.add continuousAt_const).tendsto.eventually (open_off n)]
    with w hw
  have dw := (hasDerivAt_id' w).add_const d
  exact ⟨by simpa using! (deriv_x hw).comp w dw,
    by simpa using! (dy hw).comp w dw⟩

lemma ms (τ d) : Meromorphic (fun w ↦ x τ (w+d)) :=
  fun _ ↦ (mx τ _).comp_analyticAt (analyticAt_id.add analyticAt_const)

open scoped MatrixGroups

theorem separate {τ τ' : ℍ} {s : ℂ}
    (ha : A τ' = s^4 * A τ) (hb : B τ' = s^6 * B τ) :
    ∃ γ : SL(2,ℤ), τ' = γ • τ ∧ s = den γ τ := by
  have hs : s ≠ 0 := by
    rintro rfl
    apply delta_nz τ'
    rw [← disc,Δ_of_isShortNF,a4,a6,ha,hb]
    norm_num
  let X := (fun _ ↦ s^2) * (x τ ∘ (s * ·))
  let Y := (fun _ ↦ s^3) * (y τ ∘ (s * ·))
  obtain ⟨z,n⟩ : ∃ z, s*z ∉ lattice τ := by
    obtain ⟨z,n⟩ := (off τ 0).exists
    exact ⟨z/s,by rwa [mul_div_cancel₀ _ hs]⟩
  have c : Y z ^ 2 = X z ^ 3 + A τ' * X z + B τ' := by
    simp [X,Y,ha,hb,mul_pow,cubic n]; ring
  have h : ∀ᶠ w in 𝓝 z, Ode τ' X Y w := by
    filter_upwards [(continuousAt_const.mul continuousAt_id).tendsto.eventually (open_off n)]
      with w hw
    change s*w ∉ lattice τ at hw
    have dw := (hasDerivAt_id' w).const_mul s
    constructor
    · convert! ((deriv_x hw).comp w dw).const_mul (s^2) using 1
      simp [Y]; ring
    · convert! ((dy hw).comp w dw).const_mul (s^3) using 1
      simp [X,ha]; ring
  obtain ⟨d,-,-,e⟩ := shift h c
  have an (w) : AnalyticAt ℂ (s * ·) w := analyticAt_const.mul analyticAt_id
  have m : Meromorphic (x τ ∘ (s * ·)) := fun w ↦ (mx τ _).comp_analyticAt (an w)
  have p (w) : s*w ∈ lattice τ ↔ w+d ∈ lattice τ' := by
    have q : meromorphicOrderAt X w = meromorphicOrderAt (x τ' ∘ (· + d)) w :=
      meromorphicOrderAt_congr (extend (mc.mul m) (ms τ' d)
        (e.filter_mono nhdsWithin_le_nhds) w)
    have ad : AnalyticAt ℂ (· + d) w := analyticAt_id.add analyticAt_const
    unfold X at q
    rw [meromorphicOrderAt_mul (mc w) (m w),
      meromorphicOrderAt_const,_root_.ite_eq_right (pow_ne_zero _ hs),zero_add,
      meromorphicOrderAt_comp_of_deriv_ne_zero (an w) (by simpa),
      meromorphicOrderAt_comp_of_deriv_ne_zero ad (by simp)] at q
    rw [← neg_order,← neg_order,q]
  have nd : d ∈ lattice τ' := by simpa using (p 0).mp (by simp)
  exact of_homothety hs fun w ↦ (p w).trans (add_mem_cancel_right nd)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.GF.Ell.Unif

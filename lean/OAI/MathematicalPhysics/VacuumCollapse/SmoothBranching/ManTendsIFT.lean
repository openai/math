module
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsOps
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsCompact
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# Inverse and implicit function with varying maps

Given `TendsCAt` of order at least one, invertibility of the limit derivative produces
local inverses on a common neighborhood, with the same order of convergence. The key
point is filter surjectivity (`TendsCAt.map_eq`): around the limit value, eventual
properties can be tested on images. We then bootstrap convergence of inverses from
convergence in order zero and the usual derivative formula.

See `TendsCAt.inverse` (for any germ left inverse), `TendsCAt.exists_inverse`, and
`TendsCAt.exists_implicit`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

@[expose] public section

open Filter
open scoped Topology ContDiff

variable {E F G H : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  {ι : Type*} {l : Filter ι} {n m : ℕ∞ω}
  {f : ι → E → F} {f₀ : E → F} {x : E}

open Set Metric
open scoped NNReal

section Inverse
open Extensions

private lemma TendsCAt.approx {c : ℝ≥0} (h : TendsCAt n l f f₀ x) (hn : 1 ≤ n)
    (hc : 0 < c) :
    ∃ s ∈ 𝓝 x, ∀ᶠ i in l, ApproximatesLinearOn (f i) (fderiv ℝ f₀ x) s c := by
  obtain ⟨r, hr, hr'⟩ := (h.of_le hn).approximatesLinear (NNReal.coe_pos.mpr hc)
  exact ⟨_, closedBall_mem_nhds x hr,
    hr'.mono fun _ hi _ hz _ hy => hi _ hy _ hz⟩

lemma TendsCAt.eventually_injOn (h : TendsCAt n l f f₀ x) (hn : 1 ≤ n)
    (hd : (fderiv ℝ f₀ x).IsInvertible) :
    ∃ s ∈ 𝓝 x, ∀ᶠ i in l, InjOn (f i) s := by
  obtain ⟨A, hA⟩ := hd
  rcases A.subsingleton_or_nnnorm_symm_pos with hs | hp
  · exact ⟨_, univ_mem, .of_forall fun _ _ _ _ _ _ => Subsingleton.elim ..⟩
  · obtain ⟨c, hc, hc'⟩ := exists_between (inv_pos.mpr hp)
    obtain ⟨s, hs, ha⟩ := h.approx hn hc
    rw [← hA] at ha
    exact ⟨s, hs, ha.mono fun _ hi => hi.injOn (.inr hc')⟩

variable [CompleteSpace E]

lemma TendsCAt.map_eq_of_surjective [CompleteSpace F]
    (h : TendsCAt n l f f₀ x) (hn : 1 ≤ n)
    (hd : Function.Surjective (fderiv ℝ f₀ x)) :
    map (fun z => (z.1, f z.1 z.2)) (l ×ˢ 𝓝 x) = l ×ˢ 𝓝 (f₀ x) := by
  let D := fderiv ℝ f₀ x
  have hrge : D.toLinearMap.range = ⊤ := LinearMap.range_eq_top.mpr hd
  let R := D.nonlinearRightInverseOfSurjective hrge
  have hp : 0 < R.nnnorm := D.nonlinearRightInverseOfSurjective_nnnorm_pos hrge
  obtain ⟨c, hc, hc'⟩ := exists_between (inv_pos.mpr hp)
  obtain ⟨s, hs, ha⟩ := h.approx hn hc
  refine le_antisymm (tendsto_fst.prodMk h.tendsto) (fun p hp => ?_)
  obtain ⟨u, hu, v, hv, huv⟩ := mem_prod_iff.mp (mem_map.mp hp)
  obtain ⟨r, hr, hr'⟩ := nhds_basis_closedBall.mem_iff.mp (inter_mem hs hv)
  let d := ((R.nnnorm : ℝ)⁻¹ - c) * r
  have hd : 0 < d := mul_pos (sub_pos.mpr (by
    rw [← NNReal.coe_inv]; exact NNReal.coe_lt_coe.mpr hc')) hr
  have ht : Tendsto (fun z => dist z.2 (f z.1 x)) (l ×ˢ 𝓝 (f₀ x)) (𝓝 0) := by
    simpa only [dist_self, Function.comp_apply] using (tendsto_snd (g := 𝓝 (f₀ x))).dist
      ((h.tendsto_apply tendsto_const_nhds).comp tendsto_fst)
  filter_upwards [tendsto_fst.eventually ha, tendsto_fst.eventually hu,
    ht.eventually (ge_mem_nhds hd)] with ⟨i, y⟩ ha hi hy
  dsimp only at ha
  obtain ⟨z, hz, rfl⟩ := ha.surjOn_closedBall_of_nonlinearRightInverse R hr.le
    (hr'.trans inter_subset_left) (show y ∈ closedBall (f i x) d from hy)
  exact huv (a := (i,z)) ⟨hi, (hr' hz).2⟩

/-- The image filter is the entire target filter. -/
lemma TendsCAt.map_eq (h : TendsCAt n l f f₀ x) (hn : 1 ≤ n)
    (hd : (fderiv ℝ f₀ x).IsInvertible) :
    map (fun z => (z.1, f z.1 z.2)) (l ×ˢ 𝓝 x) = l ×ˢ 𝓝 (f₀ x) := by
  obtain ⟨A, hA⟩ := hd
  let U : E ≃ᵤ F := ⟨A.toEquiv, A.toContinuousLinearMap.uniformContinuous,
    A.symm.toContinuousLinearMap.uniformContinuous⟩
  have : CompleteSpace F := U.completeSpace_iff.mp inferInstance
  apply h.map_eq_of_surjective hn
  rw [← hA]
  exact A.surjective

lemma TendsCAt.eventually_invertible (h : TendsCAt n l f f₀ x) (hn : 1 ≤ n)
    (hd : (fderiv ℝ f₀ x).IsInvertible) :
    ∀ᶠ z in l ×ˢ 𝓝 x, (fderiv ℝ (f z.1) z.2).IsInvertible :=
  (h.tendsto_fderiv hn).eventually (ContinuousLinearEquiv.isOpen.mem_nhds hd)

variable {g : ι → F → E} {g₀ : F → E}

private lemma inv_facts (h : ContDiffAt ℝ n f₀ x) (hn : 1 ≤ n)
    (hd : (fderiv ℝ f₀ x).IsInvertible)
    (hg : ∀ᶠ y in 𝓝 x, g₀ (f₀ y) = y) :
    ContDiffAt ℝ n g₀ (f₀ x) ∧
      HasFDerivAt g₀ (fderiv ℝ f₀ (g₀ (f₀ x))).inverse (f₀ x) := by
  obtain ⟨A, hA⟩ := hd
  have hp := ENat.one_le_iff_ne_zero_withTop.mp hn
  have hd := h.hasStrictFDerivAt hp
  rw [← hA] at hd
  rw [hg.self_of_nhds, ← hA, ContinuousLinearMap.inverse_equiv]
  exact ⟨(h.to_localInverse hd.hasFDerivAt hp).congr_of_eventuallyEq
    (hd.localInverse_unique hg), (hd.to_local_left_inverse hg).hasFDerivAt⟩

private lemma TendsCAt.eventually_inv_facts (h : TendsCAt n l f f₀ x) (hn : 1 ≤ n)
    (hd : (fderiv ℝ f₀ x).IsInvertible)
    (hg : ∀ᶠ z in l ×ˢ 𝓝 x, g z.1 (f z.1 z.2) = z.2) (hfin : n ≠ ∞) :
    ∀ᶠ z in l ×ˢ 𝓝 (f₀ x), ContDiffAt ℝ n (g z.1) z.2 ∧
      HasFDerivAt (g z.1) (fderiv ℝ (f z.1) (g z.1 z.2)).inverse z.2 := by
  rw [← h.map_eq hn hd, eventually_map]
  filter_upwards [h.eventually_contDiffAt le_rfl hfin, h.eventually_invertible hn hd,
    hg.eventually_snd] with z hc hi hg
  exact inv_facts hc hn hi hg

private lemma eventually_inv_deriv (h : ContDiffAt ℝ n f₀ x) (hn : 1 ≤ n)
    (hd : (fderiv ℝ f₀ x).IsInvertible)
    (hg : ∀ᶠ y in 𝓝 x, g₀ (f₀ y) = y) :
    ∀ᶠ y in 𝓝 (f₀ x), HasFDerivAt g₀ (fderiv ℝ f₀ (g₀ y)).inverse y := by
  have := ((h.of_le hn).tendsCAt (l := pure ())).eventually_inv_facts le_rfl hd
    (g := fun _ => g₀) (tendsto_snd.eventually hg) (by simp)
  exact ((tendsto_const_pure.prodMk tendsto_id).eventually this).mono fun _ h => h.2

/-- Convergence of local inverses; it suffices to assume left inverse identities
on a common neighborhood. -/
lemma TendsCAt.inverse (h : TendsCAt n l f f₀ x) (hn : 1 ≤ n)
    (hd : (fderiv ℝ f₀ x).IsInvertible)
    (hg : ∀ᶠ z in l ×ˢ 𝓝 x, g z.1 (f z.1 z.2) = z.2)
    (hg₀ : ∀ᶠ y in 𝓝 x, g₀ (f₀ y) = y) :
    TendsCAt n l g g₀ (f₀ x) := by
  have hx := hg₀.self_of_nhds
  have ht : Tendsto (fun z => g z.1 z.2) (l ×ˢ 𝓝 (f₀ x)) (𝓝 (g₀ (f₀ x))) := by
    rw [← h.map_eq hn hd, hx, tendsto_map'_iff]
    exact tendsto_snd.congr' (hg.mono fun _ hz => hz.symm)
  have hg' := (h.of_le hn).eventually_inv_facts le_rfl hd hg (by simp)
  have hg₀' := eventually_inv_deriv h.contDiffAt hn hd hg₀
  have fin (k : ℕ) (hk : k ≤ n) : TendsCAt k l g g₀ (f₀ x) := by
    induction k with
    | zero =>
      rw [Nat.cast_zero]
      exact .zero ht (hg'.mono fun _ h => h.1.continuousAt)
        (hg₀'.mono fun _ h => h.continuousAt)
    | succ k ih =>
      rw [Nat.cast_succ] at hk ⊢
      have ih := ih (le_self_add.trans hk)
      have ha := (h.fderiv_right hk).post hd.contDiffAt_map_inverse
      have hb := ih.andThen (hx.symm ▸ ha : TendsCAt _ _ _ _ (g₀ (f₀ x)))
      exact .succ_of_hasFDerivAt ht (hg'.mono fun _ h => h.2) hg₀' hb
  refine ⟨(inv_facts h.contDiffAt hn hd hg₀).1, ?_,
    fun k hk => (fin k hk).tendsto_jet k le_rfl⟩
  intro m hm hfin
  rcases le_total m 1 with hm' | hm'
  · exact hg'.mono fun _ h => h.1.of_le hm'
  · exact ((h.of_le hm).eventually_inv_facts hm' hd hg hfin).mono fun _ h => h.1

/-- Converging local inverse germs (common eventual neighborhoods). -/
lemma TendsCAt.exists_inverse (h : TendsCAt n l f f₀ x) (hn : 1 ≤ n)
    (hd : (fderiv ℝ f₀ x).IsInvertible) :
    ∃ g g₀, TendsCAt n l g g₀ (f₀ x) ∧
      (∀ᶠ z in l ×ˢ 𝓝 x, g z.1 (f z.1 z.2) = z.2) ∧
      (∀ᶠ y in 𝓝 x, g₀ (f₀ y) = y) ∧
      (∀ᶠ z in l ×ˢ 𝓝 (f₀ x), f z.1 (g z.1 z.2) = z.2) ∧
      (∀ᶠ y in 𝓝 (f₀ x), f₀ (g₀ y) = y) := by
  obtain ⟨s, hs, hi⟩ := h.eventually_injOn hn hd
  let g i := Function.invFunOn (f i) s
  have hg : ∀ᶠ z in l ×ˢ 𝓝 x, g z.1 (f z.1 z.2) = z.2 :=
    eventually_prod_iff.mpr ⟨_, hi, _, hs, fun {_} hi {_} hy => hi.leftInvOn_invFunOn hy⟩
  obtain ⟨A, hA⟩ := hd
  have hd := h.contDiffAt.hasStrictFDerivAt (ENat.one_le_iff_ne_zero_withTop.mp hn)
  rw [← hA] at hd
  have hg₀ := hd.eventually_left_inverse
  refine ⟨g, _, h.inverse hn ⟨_, hA⟩ hg hg₀, hg, hg₀, ?_, hd.eventually_right_inverse⟩
  rw [← h.map_eq hn ⟨_, hA⟩, eventually_map]
  exact hg.mono fun z hz => congrArg (f z.1) hz

end Inverse

section Implicit

lemma invertible_triangular {D : E × F →L[ℝ] G}
    (h : (D.comp (ContinuousLinearMap.inr ℝ E F)).IsInvertible) :
    ((ContinuousLinearMap.fst ℝ E F).prod D).IsInvertible := by
  obtain ⟨A, hA⟩ := h
  have hD (x : E) (y : F) : D (x, y) = A y + D (x, 0) := by
    change D (x, y) = A.toContinuousLinearMap y + _
    rw [hA]
    change D (x, y) = D (0, y) + D (x, 0)
    rw [← map_add]; simp
  let T := (ContinuousLinearMap.fst ℝ E F).prod D
  let u (z : E × G) := (z.1, A.symm (z.2 - D (z.1, 0)))
  have hu : Continuous u :=
    continuous_fst.prodMk (A.symm.continuous.comp (continuous_snd.sub
      (D.continuous.comp (continuous_fst.prodMk continuous_const))))
  refine ⟨{ T.toLinearMap with
    invFun := u, left_inv := ?_, right_inv := ?_,
    continuous_toFun := T.continuous, continuous_invFun := hu }, rfl⟩
  · rintro ⟨x, y⟩
    change (x, A.symm (D (x, y) - D (x, 0))) = (x, y)
    rw [hD, add_sub_cancel_right, A.symm_apply_apply]
  · rintro ⟨x, z⟩
    change (x, D (x, A.symm (z - D (x, 0)))) = (x, z)
    rw [hD, A.apply_symm_apply, sub_add_cancel]

variable [CompleteSpace E] [CompleteSpace F]
  {R : ι → E × F → G} {R₀ : E × F → G} {y : F}

/-- Converging implicit solutions to `R i (u,v) = 0` near a simple root of the limit.
Also includes uniqueness in a common neighborhood. -/
lemma TendsCAt.exists_implicit (h : TendsCAt n l R R₀ (x, y)) (hn : 1 ≤ n)
    (he : R₀ (x, y) = 0)
    (hd : (fderiv ℝ (fun v => R₀ (x, v)) y).IsInvertible) :
    ∃ g g₀, TendsCAt n l g g₀ x ∧ g₀ x = y ∧
      (∀ᶠ z in l ×ˢ 𝓝 x, R z.1 (z.2, g z.1 z.2) = 0) ∧
      (∀ᶠ u in 𝓝 x, R₀ (u, g₀ u) = 0) ∧
      (∀ᶠ z in l ×ˢ 𝓝 (x, y), R z.1 z.2 = 0 → z.2.2 = g z.1 z.2.1) ∧
      (∀ᶠ p in 𝓝 (x, y), R₀ p = 0 → p.2 = g₀ p.1) := by
  let lift (r : E × F → G) (p : E × F) := (p.1, r p)
  have hl : TendsCAt n l (fun i => lift (R i)) (lift R₀) (x, y) :=
    tendsCAt_fst.prodMk h
  have hd' : (fderiv ℝ (lift R₀) (x, y)).IsInvertible := by
    have hc := (h.contDiffAt.of_le hn).differentiableAt_one
    rw [show lift R₀ = fun p => (p.1, R₀ p) from rfl,
      differentiableAt_fst.fderiv_prodMk hc, fderiv_fst]
    apply invertible_triangular
    rw [← fderiv_slice2 hc]
    exact hd
  have he' : lift R₀ (x, y) = (x, 0) := Prod.ext rfl he
  obtain ⟨v, v₀, hv, hl, hl₀, hr, hr₀⟩ := hl.exists_inverse hn hd'
  rw [he'] at hv hr hr₀
  have hv₀ := hl₀.self_of_nhds
  rw [he'] at hv₀
  have ht : TendsCAt n l (fun _ u => (u, (0 : G))) (fun u => (u, 0)) x :=
    tendsCAt_id.prodMk tendsCAt_fixed
  have solve {r : E × F → G} {u} {p} (h : lift r p = (u, 0)) :
      r (u, p.2) = 0 := by
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
    rw [← h₁]; exact h₂
  have uniq {r : E × F → G} {v : E × G → E × F} {p}
      (h : v (lift r p) = p) (e : r p = 0) : p.2 = (v (p.1, 0)).2 := by
    rw [← e]
    exact congrArg Prod.snd h.symm
  exact ⟨_, _, (ht.andThen hv).snd, congrArg Prod.snd hv₀,
    ((tendsto_fst.prodMk ht.tendsto).eventually hr).mono fun _ h => solve h,
    (ht.contDiffAt.continuousAt.eventually hr₀).mono fun _ h => solve h,
    hl.mono fun _ h => uniq h, hl₀.mono fun _ h => uniq h⟩

/-- For given implicit solutions which already converge in order zero, higher convergence
is automatic. -/
lemma TendsCAt.implicit (h : TendsCAt n l R R₀ (x, f₀ x)) (hn : 1 ≤ n)
    (hd : (fderiv ℝ (fun v => R₀ (x, v)) (f₀ x)).IsInvertible)
    (ht : Tendsto (fun z => f z.1 z.2) (l ×ˢ 𝓝 x) (𝓝 (f₀ x)))
    (hc : ContinuousAt f₀ x)
    (hf : ∀ᶠ z in l ×ˢ 𝓝 x, R z.1 (z.2, f z.1 z.2) = 0)
    (hf₀ : ∀ᶠ u in 𝓝 x, R₀ (u, f₀ u) = 0) :
    TendsCAt n l f f₀ x := by
  obtain ⟨g, g₀, hg, -, -, -, hu, hu₀⟩ := h.exists_implicit hn hf₀.self_of_nhds hd
  refine hg.congr ?_ ?_
  · filter_upwards [hf, (tendsto_fst.prodMk (tendsto_snd.prodMk_nhds ht)).eventually hu]
      with _ hf hu
    exact (hu hf).symm
  · filter_upwards [hf₀, (tendsto_id.prodMk_nhds hc).eventually hu₀] with _ hf hu
    exact (hu hf).symm

end Implicit

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

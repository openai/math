module

public import OAI.MathematicalPhysics.NewtonianGravity.FastNormed.Basic
public import OAI.MathematicalPhysics.NewtonianGravity.Bound
public import OAI.MathematicalPhysics.NewtonianGravity.Convergence
public import OAI.MathematicalPhysics.NewtonianGravity.CAt

/-!
# Interval integration and secants: estimates and convergence

* `cBound_intervalIntegral`: integrate in one variable a jointly smooth family,
  transmitting spatial bounds in the other variable
* `cConv_intervalIntegral`: transmit convergence
* `CConv.secantL`, `.hdmd`, `.divLast`: secants and division (Hadamard's lemma)
* `CConv.slope`, `.slope_sq`: first and second order blow-ups
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity
open Set Filter
open scoped ContDiff Topology FastNormed

variable {E F G ι : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {n : ℕ} {m k : ℕ∞ω} {l : Filter ι} {x : E}

section Integral

/-- For a Banach-valued smooth family of paths it suffices to estimate pointwise. -/
theorem cBound_continuousMap {K : Type*} [TopologicalSpace K] [CompactSpace K]
    {g : E → C(K, F)} {M : ℝ} (hg : ContDiffAt ℝ n g x) (hM : 0 ≤ M)
    (hm : ∀ t, CBound n (fun y => g y t) x M) :
    CBound n g x M := by
  refine ⟨hg, fun i hi => ContinuousMultilinearMap.opNorm_le_bound hM fun v => ?_⟩
  have hv : 0 ≤ ∏ j, ‖v j‖ := Finset.prod_nonneg fun _ _ => norm_nonneg _
  refine (ContinuousMap.norm_le _ (mul_nonneg hM hv)).mpr fun t => ?_
  let L : C(K, F) →L[ℝ] F := ContinuousMap.evalCLM ℝ t
  have h : ‖iteratedFDeriv ℝ i (L ∘ g) x‖ ≤ M := (hm t).bound i hi
  have hv' := ((iteratedFDeriv ℝ i (L ∘ g) x).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right h hv)
  rw [L.iteratedFDeriv_comp_left hg (by exact_mod_cast hi)] at hv'
  exact hv'

variable [CompleteSpace F] {a b M : ℝ}

open scoped unitInterval

theorem cBound_intervalIntegral {f : E → ℝ → F}
    (hf : ∀ t ∈ uIcc a b, ContDiffAt ℝ n (Function.uncurry f) (x, t))
    (hm : ∀ t ∈ uIcc a b, CBound n (fun y => f y t) x M) :
    CBound n (fun y => ∫ t in a..b, f y t) x (|b - a| * M) := by
  -- Lift to continuous paths on the unit interval.
  let u : C(I, ℝ) := ⟨fun t => (b - a) * t + a,
    (continuous_const.mul continuous_subtype_val).add continuous_const⟩
  have hu (t : I) : u t ∈ uIcc a b := by
    have h : u t = (1 - t.val) • a + t.val • b := by
      change (b - a) * t.val + a = _
      simp only [smul_eq_mul]
      ring
    rw [h]
    exact convex_Icc _ _ left_mem_uIcc right_mem_uIcc
      (sub_nonneg.mpr t.prop.2) t.prop.1 (sub_add_cancel _ _)
  obtain ⟨g, hg, he⟩ := Superpose.exists_param (u := u) fun t => hf _ (hu t)
  have hM := (hm _ left_mem_uIcc).nonneg
  have hg' : CBound n g x M := cBound_continuousMap hg hM fun t =>
    (hm _ (hu t)).congr (he.mono fun _ h => h t)
  -- Integrate.
  let ev : C(I, F) →L[ℝ] F := ContinuousMap.evalCLM ℝ (1 : I)
  let L := ev.comp (primitiveL F)
  have hL : ‖L‖ ≤ 1 := (ev.opNorm_comp_le _).trans <| (mul_le_of_le_one_left (norm_nonneg _)
    (ev.opNorm_le_bound zero_le_one fun v => by rw [one_mul]; exact v.norm_coe_le_norm _)).trans
    norm_primitiveL_le
  refine (((hg'.clm L).mono (mul_le_of_le_one_left hM hL)).const_smul (b - a)).congr ?_
  filter_upwards [he] with y hy
  change _ = (b - a) • primitiveL F (g y) 1
  rw [primitiveL_congr (f := fun t => f y ((b - a) * t + a)) hy]
  simp

theorem cBound_intervalIntegral_joint {f : E × ℝ → F}
    (hf : ∀ t ∈ uIcc a b, CBound n f (x, t) M) :
    CBound n (fun y => ∫ t in a..b, f (y, t)) x (|b - a| * M) := by
  refine cBound_intervalIntegral (fun t ht => (hf t ht).contDiffAt) fun t ht => ?_
  let L := ContinuousLinearMap.inl ℝ E ℝ
  have hL : ‖L‖ ≤ 1 := L.opNorm_le_bound zero_le_one fun y => by simp [L]
  have e (y : E) : (0, t) + L y = (y, t) := by simp [L]
  have h : CBound n f ((0, t) + L x) M := (e x).symm ▸ hf t ht
  simpa only [e] using h.translate.comp_clm hL

theorem cConv_intervalIntegral {f : ι → E × ℝ → F} {p : E × ℝ → F}
    (hf : ∀ t ∈ uIcc a b, CConv k l (x, t) f p) :
    CConv k l x (fun i y => ∫ t in a..b, f i (y, t))
      (fun y => ∫ t in a..b, p (y, t)) := by
  have hs : CConvOn k l ({x} ×ˢ uIcc a b) f p := by
    rintro ⟨y, t⟩ ⟨rfl, ht⟩
    exact hf _ ht
  obtain ⟨U, ho, hsU, hp, hf', hc⟩ := hs.uniform (isCompact_singleton.prod isCompact_uIcc)
  let V : Set E := {y | ∀ t ∈ uIcc a b, (y, t) ∈ U}
  have hv (y : E) (hy : y ∈ V) : V ∈ 𝓝 y :=
    isCompact_uIcc.eventually_forall_of_forall_eventually fun t ht => ho.mem_nhds (hy t ht)
  refine ⟨V, hv x (fun t ht => hsU ⟨rfl, ht⟩), fun y hy =>
    contDiffAt_intervalIntegral fun t ht => hp _ (hy t ht), ?_, ?_⟩
  · exact hf'.mono fun i hi y hy => contDiffAt_intervalIntegral fun t ht => hi _ (hy t ht)
  intro j hj ε hε
  obtain ⟨δ, hδ, hδ'⟩ := exists_pos_mul_lt hε |b - a|
  filter_upwards [hf', hc j hj δ hδ] with i hi hi' y hy
  have h := cBound_intervalIntegral_joint fun t ht => hi' _ (hy t ht)
  refine (h.mono hδ'.le).congr ?_
  filter_upwards [hv y hy] with z hz
  have H {g : E × ℝ → F} (hg : ∀ v ∈ U, ContDiffAt ℝ k g v) :
      ContinuousOn (fun t => g (z, t)) (uIcc a b) :=
    fun t ht => ((hg _ (hz t ht)).continuousAt.comp
      (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt
  exact (intervalIntegral.integral_sub (H hi).intervalIntegrable (H hp).intervalIntegrable).symm

end Integral

section Secant

theorem secantL_symm (f : E → F) (x y : E) :
    secantL f x y = secantL f y x := by
  simpa only [secantL, AffineMap.lineMap_apply_one_sub, sub_self, sub_zero] using
    intervalIntegral.integral_comp_sub_left (a := 0) (b := 1)
      (fun t => fderiv ℝ f (AffineMap.lineMap y x t)) 1

-- A symmetric function on a square, restricted to a horizontal or vertical line,
-- sees half the derivative on the diagonal.
private theorem d_symm {S : E × E → F} {d : E → F} (hs : ∀ y z, S (y, z) = S (z, y))
    (hd : ∀ y, S (y, y) = d y) (hS : DifferentiableAt ℝ S (x, x)) (v : E) :
    fderiv ℝ S (x, x) (0, v) = (2 : ℝ)⁻¹ • fderiv ℝ d x v ∧
    fderiv ℝ (fun y => S (x, y)) x v = (2 : ℝ)⁻¹ • fderiv ℝ d x v := by
  let L := fderiv ℝ S (x, x)
  have hi := hasFDerivAt_id (𝕜 := ℝ) x
  have hc := hasFDerivAt_const (𝕜 := ℝ) x x
  have hV : fderiv ℝ (fun y => S (x, y)) x v = L (0, v) :=
    DFunLike.congr_fun (hS.hasFDerivAt.comp x (hc.prodMk hi)).fderiv v
  have hH : fderiv ℝ (fun y => S (y, x)) x v = L (v, 0) :=
    DFunLike.congr_fun (hS.hasFDerivAt.comp (f := fun y => (y, x)) x (hi.prodMk hc)).fderiv v
  rw [show (fun y => S (y, x)) = fun y => S (x, y) from funext (hs · x), hV] at hH
  have hD : fderiv ℝ (fun y => S (y, y)) x v = L (v, v) :=
    DFunLike.congr_fun (hS.hasFDerivAt.comp (f := fun y => (y, y)) x (hi.prodMk hi)).fderiv v
  rw [show (fun y => S (y, y)) = d from funext hd,
    show (v, v) = (v, 0) + (0, v) by simp, map_add, ← hH, ← two_smul ℝ] at hD
  rw [hD, inv_smul_smul₀ (by norm_num : (2 : ℝ) ≠ 0)]
  exact ⟨rfl, hV⟩

private theorem d_secant [CompleteSpace F] {f : E → F}
    (hf : ContDiffAt ℝ k f x) (hk : 2 ≤ k) (v : E) :
    fderiv ℝ (fun z : E × E => secantL f z.1 z.2) (x, x) (0, v)
      = (2 : ℝ)⁻¹ • fderiv ℝ (fderiv ℝ f) x v ∧
    fderiv ℝ (secantL f x) x v = (2 : ℝ)⁻¹ • fderiv ℝ (fderiv ℝ f) x v :=
  d_symm (secantL_symm f) (fun _ => secantL_self)
    ((ContDiffAt.secantL (m := 1) hf (by rwa [one_add_one_eq_two])).differentiableAt one_ne_zero) v

theorem fderiv_secantL_right_self [CompleteSpace F] {f : E → F}
    (hf : ContDiffAt ℝ k f x) (hk : 2 ≤ k) :
    fderiv ℝ (secantL f x) x = (2 : ℝ)⁻¹ • fderiv ℝ (fderiv ℝ f) x :=
  ContinuousLinearMap.ext fun v => (d_secant hf hk v).2

private theorem on_seg {P : E → Prop} (h : P x) : ∀ z ∈ segment ℝ x x, P z := by
  simpa only [segment_same, mem_singleton_iff, forall_eq] using h

variable [CompleteSpace F] {f : ι → E → F} {p : E → F}

theorem CConv.eventually_secantL_apply (hf : CConv k l x f p) (hk : k ≠ 0) :
    ∀ᶠ z in l ×ˢ 𝓝 (x, x), secantL (f z.1) z.2.1 z.2.2 (z.2.2 - z.2.1) =
      f z.1 z.2.2 - f z.1 z.2.1 := by
  obtain ⟨A, ha, B, hb, h⟩ := eventually_prod_iff.mp hf.eventually_contDiffAt
  exact eventually_prod_iff.mpr ⟨A, ha, _, eventually_segment (on_seg hb), fun {_} hi {_} hy =>
    secantL_apply (fun z hz => h hi (hy z hz)) hk⟩

open AffineMap

variable [FiniteDimensional ℝ E]

theorem cConv_secantL {y : E}
    (hf : ∀ z ∈ segment ℝ x y, CConv k l z f p) (hm : m + 1 ≤ k) :
    CConv m l (x, y) (fun i z => secantL (f i) z.1 z.2) (fun z => secantL p z.1 z.2) := by
  let g := fun z : (E × E) × ℝ => lineMap z.1.1 z.1.2 z.2
  refine cConv_intervalIntegral
    (f := fun i z => fderiv ℝ (f i) (g z)) (p := fun z => fderiv ℝ p (g z)) fun t ht => ?_
  have hg : CConv m l ((x, y), t) (fun _ => g) g := by
    simp only [g, lineMap_apply_module']
    exact (cConv_id.snd.smul (cConv_id.fst.snd.sub cConv_id.fst.fst)).add cConv_id.fst.fst
  refine hg.post ((hf _ ?_).fderiv hm)
  rw [segment_eq_image_lineMap]
  rw [uIcc_of_le zero_le_one] at ht
  exact ⟨t, ht, rfl⟩

protected theorem CConv.secantL (hf : CConv k l x f p) (hm : m + 1 ≤ k) :
    CConv m l (x, x) (fun i z => secantL (f i) z.1 z.2) (fun z => secantL p z.1 z.2) :=
  cConv_secantL (on_seg hf) hm

end Secant

section Division

private theorem pair_axis :
    CConv k l (x, (0 : F)) (fun _ z => ((z.1, (0 : F)), z)) (fun z => ((z.1, (0 : F)), z)) :=
  (cConv_id.fst.prodMk cConv_zero).prodMk cConv_id

variable [CompleteSpace G]

theorem CConv.eventually_hdmd_apply {f : ι → E × F → G} {p : E × F → G}
    (hf : CConv k l (x, 0) f p) (hk : k ≠ 0) :
    ∀ᶠ z in l ×ˢ 𝓝 (x, (0 : F)), hdmd (f z.1) z.2 z.2.2 = f z.1 z.2 - f z.1 (z.2.1, 0) := by
  filter_upwards [(pair_axis (k := k)).tendsto_nhds.eventually
    (hf.eventually_secantL_apply hk)] with z hz
  change secantL _ _ _ (0, z.2.2) = _
  rw [show (0, z.2.2) = z.2 - (z.2.1, 0) by ext <;> simp]
  exact hz

theorem CConv.eventually_smul_divLast {f : ι → E × ℝ → G} {p : E × ℝ → G}
    (hf : CConv k l (x, 0) f p) (hk : k ≠ 0) :
    ∀ᶠ z in l ×ˢ 𝓝 (x, (0 : ℝ)), z.2.2 • divLast (f z.1) z.2 =
      f z.1 z.2 - f z.1 (z.2.1, 0) := by
  filter_upwards [hf.eventually_hdmd_apply hk] with z hz
  rw [divLast, ← map_smul, smul_eq_mul, mul_one]
  exact hz

variable [FiniteDimensional ℝ E]

protected theorem CConv.hdmd [FiniteDimensional ℝ F] {f : ι → E × F → G} {p : E × F → G}
    (hf : CConv k l (x, 0) f p) (hm : m + 1 ≤ k) :
    CConv m l (x, 0) (fun i => hdmd (f i)) (hdmd p) := by
  let L := (ContinuousLinearMap.compL ℝ F (E × F) G).flip (.inr ℝ E F)
  exact (pair_axis.post (hf.secantL hm)).clm L

protected theorem CConv.divLast {f : ι → E × ℝ → G} {p : E × ℝ → G}
    (hf : CConv k l (x, 0) f p) (hm : m + 1 ≤ k) :
    CConv m l (x, 0) (fun i => divLast (f i)) (divLast p) :=
  (hf.hdmd hm).clm_apply (cConv_const (tendsto_const_nhds (x := 1)))

end Division

section Slope

variable [FiniteDimensional ℝ E] [CompleteSpace G]
  {a b : ι → E → F} {A B : E → F}
  {f : ι → F → G} {p : F → G} {r : ι → E → ℝ}

private theorem var_pair (ha : CConv m l x a A) (hb : CConv m l x b B)
    (hr : CConv m l x r (fun _ => 0)) :
    CConv m l x (fun i y => (a i y, a i y + r i y • b i y)) (fun y => (A y, A y)) := by
  simpa only [zero_smul, add_zero] using ha.prodMk (ha.add (hr.smul hb))

private theorem var_factor (hf : CConv k l (A x) f p) (hk : k ≠ 0)
    (ha : CConv m l x a A) (hb : CConv m l x b B)
    (hr : CConv m l x r (fun _ => 0)) :
    ∀ᶠ z in l ×ˢ 𝓝 x, let i := z.1; let y := z.2; let u := a i y + r i y • b i y
      f i u - f i (a i y) = r i y • secantL (f i) (a i y) u (b i y) := by
  filter_upwards [(var_pair ha hb hr).tendsto_nhds.eventually
    (hf.eventually_secantL_apply hk)] with z hz
  simpa only [add_sub_cancel_left, map_smul] using hz.symm

variable [FiniteDimensional ℝ F]

/-- First order variation with a scale tending smoothly to zero. -/
protected theorem CConv.slope (hf : CConv k l (A x) f p) (hm : m + 1 ≤ k)
    (ha : CConv m l x a A) (hb : CConv m l x b B)
    (hr : CConv m l x r (fun _ => 0)) (hne : ∀ᶠ z in l ×ˢ 𝓝 x, r z.1 z.2 ≠ 0) :
    CConv m l x (fun i y => (r i y)⁻¹ • (f i (a i y + r i y • b i y) - f i (a i y)))
      (fun y => fderiv ℝ p (A y) (B y)) := by
  have hk : 1 ≤ k := le_add_self.trans hm
  refine (((var_pair ha hb hr).post (hf.secantL hm)).clm_apply hb).congr ?_ ?_
  · filter_upwards [var_factor hf (zero_lt_one.trans_le hk).ne' ha hb hr, hne] with z hz h
    dsimp only at hz ⊢
    rw [hz, inv_smul_smul₀ h]
  · exact Eventually.of_forall fun y => by simp only [secantL_self]

/-- Second order variation with a scale tending smoothly to zero. -/
theorem CConv.slope_sq (hf : CConv k l (A x) f p) (hm : m + 2 ≤ k)
    (ha : CConv m l x a A) (hb : CConv m l x b B)
    (hr : CConv m l x r (fun _ => 0)) (hne : ∀ᶠ z in l ×ˢ 𝓝 x, r z.1 z.2 ≠ 0) :
    CConv m l x
      (fun i y => ((r i y) ^ 2)⁻¹ • (f i (a i y + r i y • b i y) - f i (a i y)
        - r i y • fderiv ℝ (f i) (a i y) (b i y)))
      (fun y => (2 : ℝ)⁻¹ • fderiv ℝ (fderiv ℝ p) (A y) (B y) (B y)) := by
  have hk : 2 ≤ k := le_add_self.trans hm
  have hk' : k ≠ 0 := ((by decide : (0 : ℕ∞ω) < 2).trans_le hk).ne'
  have hs := hf.secantL (m := m + 1) (by rwa [add_assoc, one_add_one_eq_two])
  -- Apply the first variation to the secant, varying its right argument.
  refine ((hs.slope (A := fun y => (A y, A y)) le_rfl
    (ha.prodMk ha) (cConv_zero.prodMk hb) hr hne).clm_apply hb).congr ?_ ?_
  · filter_upwards [var_factor hf hk' ha hb hr, hne] with z hz h
    dsimp only at hz ⊢
    rw [hz, ← smul_sub, pow_two, mul_inv_rev, mul_smul, inv_smul_smul₀ h]
    simp only [Prod.smul_mk, smul_zero, Prod.mk_add_mk, add_zero, secantL_self,
      smul_apply, sub_apply]
  · filter_upwards [ha.contDiffAt.continuousAt.eventually hf.eventually] with y hy
    rw [(d_secant hy.contDiffAt hk _).1, smul_apply]

end Slope

end OAI.MathematicalPhysics.NewtonianGravity

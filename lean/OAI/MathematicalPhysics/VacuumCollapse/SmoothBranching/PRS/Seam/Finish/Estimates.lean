module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsOps
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManJNormBounds
public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Two endpoint estimates for jets

* Jet convergence at a residual trapped point by a contraction.
* Interpolation of exponential rates.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Seam.Finish

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set Filter
open scoped Topology ContDiff

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-! ## Contraction -/

namespace Trap

variable {n : ℕ} {x : E}

/-- Scale the j-th jet by r^j. Used to make the composition cost depend
mostly on the *first* derivative. -/
def val (n : ℕ) (r : ℝ) (f : E → F) (x : E) : ℝ :=
  (Finset.Iic n).sup' Finset.nonempty_Iic fun j => r^j * ‖iteratedFDeriv ℝ j f x‖

variable {r : ℝ} {f : E → F}

theorem val_le {a} :
    val n r f x ≤ a ↔ ∀ j ≤ n, r^j * ‖iteratedFDeriv ℝ j f x‖ ≤ a := by
  simp only [val, Finset.sup'_le_iff, Finset.mem_Iic]

theorem val_nonneg : 0 ≤ val n r f x := by
  have := val_le.mp (show val n r f x ≤ _ from le_rfl) 0 n.zero_le
  rw [pow_zero, one_mul] at this
  exact le_trans (norm_nonneg _) this

theorem val_congr {g} (h : f =ᶠ[𝓝 x] g) : val n r f x = val n r g x := by
  unfold val
  simp_rw [fun j => (h.iteratedFDeriv ℝ j).eq_of_nhds]

lemma dilate (hr : 0 < r) (hf : ContDiffAt ℝ n f (r • x)) :
    ‖iteratedFDeriv ℝ n (fun z => f (r • z)) x‖ = r^n * ‖iteratedFDeriv ℝ n f (r • x)‖ := by
  have : (iteratedFDeriv ℝ n (fun z => f (r • z)) x) =
      r^n • iteratedFDeriv ℝ n f (r • x) := by
    refine (iteratedFDeriv_comp_clm (r • ContinuousLinearMap.id ℝ E) hf).trans ?_
    ext
    simp [ContinuousMultilinearMap.map_smul_univ]
  rw [this, norm_smul, norm_pow, Real.norm_of_nonneg hr.le]

theorem val_eq (hr : 0 < r) (hf : ContDiffAt ℝ n f (r • x)) :
    val n r f (r • x) = jnorm n (fun z => f (r • z)) x := by
  refine eq_of_forall_ge_iff fun a => ?_
  rw [val_le, jnorm_le_iff]
  exact forall₂_congr fun _ hj => by rw [dilate hr (hf.of_le (Nat.cast_le.mpr hj))]

lemma cd_dilate (hf : ContDiffAt ℝ n f (r • x)) :
    ContDiffAt ℝ n (fun z => f (r • z)) x :=
  hf.comp (f := (r • ·)) x (by fun_prop)

theorem val_mul (hr : 0 < r) {f g : E → ℝ}
    (hf : ContDiffAt ℝ n f x) (hg : ContDiffAt ℝ n g x) :
    val n r (fun x => f x * g x) x ≤ 2^n * val n r f x * val n r g x := by
  obtain ⟨x, rfl⟩ : ∃ y, r • y = x := ⟨_, smul_inv_smul₀ hr.ne' _⟩
  rw [val_eq hr (hf.mul hg), val_eq hr hf, val_eq hr hg]
  exact jnorm_mul (cd_dilate hf) (cd_dilate hg)

theorem val_comp (hr : 0 < r) {P : E → E} {D : ℝ}
    (hf : ContDiffAt ℝ n f (P x)) (hp : ContDiffAt ℝ n P x)
    (hD : 1 ≤ D)
    (h : ∀ j < n, r^j * ‖iteratedFDeriv ℝ (j+1) P x‖ ≤ D) :
    val n r (f ∘ P) x ≤ n.factorial * val n r f (P x) * D^n := by
  obtain ⟨x, rfl⟩ : ∃ y, r • y = x := ⟨_, smul_inv_smul₀ hr.ne' _⟩
  let p := r⁻¹ • (fun z => P (r • z))
  have e z : r • p z = P (r • z) := smul_inv_smul₀ hr.ne' _
  rw [val_eq hr (hf.comp _ hp)]
  simp only [Function.comp_apply]
  rw [← e] at hf ⊢
  rw [val_eq hr hf, show (fun z => f (P (r • z))) = (fun z => f (r • z)) ∘ p by ext; simp [e]]
  apply jnorm_comp' (cd_dilate hf) (contDiffAt_const.smul (cd_dilate hp)) hD
  rintro (_|j) hj hjn
  · cases hj
  have hp' := hp.of_le (Nat.cast_le.mpr hjn)
  rw [iteratedFDeriv_const_smul_apply (cd_dilate hp'), norm_smul, dilate hr hp',
    norm_inv, Real.norm_of_nonneg hr.le, pow_succ', mul_assoc, inv_mul_cancel_left₀ hr.ne']
  exact (h j hjn).trans (le_self_pow₀ hD (by omega))

section Limit

variable {ι : Type*} {l : Filter ι} {g : ι → E → F}

theorem tends_val (r : ℝ) (h : TendsCAt n l g f x) :
    Tendsto (fun z => val n r (g z.1) z.2) (l ×ˢ 𝓝 x) (𝓝 (val n r f x)) := by
  unfold val
  exact Tendsto.finset_sup'_nhds_apply _
    (f := fun j (z : ι × E) => r^j * ‖iteratedFDeriv ℝ j (g z.1) z.2‖)
    (fun _ hj => (h.tendsto_jet _ (Nat.cast_le.mpr (Finset.mem_Iic.mp hj))).norm.const_mul _)

theorem tends_val_zero (hr : 0 < r) (hf : ContDiffAt ℝ n f x)
    (hz : ∀ j ≤ n, iteratedFDeriv ℝ j f x = 0)
    (hcd : ∀ᶠ z in l ×ˢ 𝓝 x, ContDiffAt ℝ n (g z.1) z.2)
    (hg : Tendsto (fun z => val n r (g z.1) z.2) (l ×ˢ 𝓝 x) (𝓝 0)) : TendsCAt n l g f x where
  contDiffAt := hf
  eventually_contDiffAt h _ := hcd.mono fun _ hcd => hcd.of_le h
  tendsto_jet j hj := by
    rw [hz _ (Nat.cast_le.mp hj)]
    have hu := hg.const_mul (r^j)⁻¹
    rw [mul_zero] at hu
    refine squeeze_zero_norm (fun z => ?_) hu
    rw [le_inv_mul_iff₀ (pow_pos hr j)]
    exact val_le.mp le_rfl _ (Nat.cast_le.mp hj)

end Limit

variable {ι : Type*} {l : Filter ι} {a D : ℝ}

lemma eventually_weight {m : ι → ℝ} {M : ℝ} {b : ℝ}
    (h : Tendsto m l (𝓝 M)) (j : ℕ) (hb : 0 < b) (hj : j = 0 → M < b) :
    ∀ᶠ r : ℝ in 𝓝 0, ∀ᶠ i in l, r^j * m i ≤ b := by
  have h' := (tendsto_fst (g := l)).pow j |>.mul (h.comp tendsto_snd)
    (a := (0:ℝ)^j)
  exact (h'.eventually (ge_mem_nhds (by cases j with
    | zero => simpa using hj rfl
    | succ _ => simpa using hb))).curry

lemma m_width {M : ι → E → ℝ} {m : E → ℝ}
    (hm : TendsCAt n l M m x) (ha : |m x| < a) :
    ∀ᶠ r in 𝓝 (0:ℝ), ∀ᶠ z in l ×ˢ 𝓝 x, val n r (M z.1) z.2 ≤ a := by
  have h : ∀ᶠ r in 𝓝 (0:ℝ), ∀ j ∈ Finset.Iic n,
      ∀ᶠ z in l ×ˢ 𝓝 x, r^j * ‖iteratedFDeriv ℝ j (M z.1) z.2‖ ≤ a :=
    (eventually_all_finset _).mpr fun j hj =>
      eventually_weight (hm.tendsto_jet j (Nat.cast_le.mpr (Finset.mem_Iic.mp hj))).norm j
        ((abs_nonneg _).trans_lt ha) (by rintro rfl; simpa using ha)
  filter_upwards [h] with r hr
  exact ((eventually_all_finset _).mpr hr).mono fun z hz =>
    val_le.mpr fun j hj => hz j (Finset.mem_Iic.mpr hj)

lemma p_width {P : ι → E → E} {p : E → E}
    (hp : TendsCAt n l P p x) (ha : ‖fderiv ℝ p x‖ < D) :
    ∀ᶠ r in 𝓝 (0:ℝ), ∀ᶠ z in l ×ˢ 𝓝 x,
      ∀ j < n, r^j * ‖iteratedFDeriv ℝ (j+1) (P z.1) z.2‖ ≤ D := by
  simp_rw [← Finset.mem_range, eventually_all_finset]
  intro j hj
  exact eventually_weight (hp.tendsto_jet _ (Nat.cast_le.mpr (Finset.mem_range.mp hj))).norm j
    ((norm_nonneg _).trans_lt ha) (by rintro rfl; rwa [show Nat.succ 0 = 1 from rfl, norm_iteratedFDeriv_one])

section
omit [NormedSpace ℝ E]

/-- Spread a final bound across a compact set. -/
theorem across {K : Set E} (hK : IsCompact K)
    {R : ℝ → ι → E → Prop}
    (mono : ∀ ⦃a b : ℝ⦄, a ≤ b → ∀ ⦃i y⦄, R a i y → R b i y)
    (loc : ∀ x ∈ K, ∃ a, ∀ᶠ z in l ×ˢ 𝓝 x, R a z.1 z.2) :
    ∃ a, ∀ᶠ i in l, ∀ x ∈ K, R a i x := by
  refine hK.induction_on (p := fun U => ∃ a, ∀ᶠ i in l, ∀ x ∈ U, R a i x)
    ⟨0, by simp⟩ ?_ ?_ ?_
  · rintro S U h ⟨a, ha⟩
    exact ⟨a, ha.mono fun _ hi y hy => hi _ (h hy)⟩
  · rintro S U ⟨a, ha⟩ ⟨b, hb⟩
    refine ⟨max a b, ?_⟩
    filter_upwards [ha, hb] with i h k
    rintro y (hy|hy)
    · exact mono (le_max_left ..) (h y hy)
    · exact mono (le_max_right ..) (k y hy)
  · intro x hx
    obtain ⟨a, h⟩ := loc x hx
    obtain ⟨_, hI, U, hU, h⟩ := mem_prod_iff.mp h
    exact ⟨U, mem_nhdsWithin_of_mem_nhds hU, a, mem_of_superset hI fun i hi x hx => @h (i, x) ⟨hi, hx⟩⟩

/-- A local contraction feeding from time `s+T`. Need not return exactly to the
point. The images must belong to a compact section `K` with bounds elsewhere. -/
theorem vanishing {K : Set E} {b : ℝ → E → ℝ}
    (hK : IsCompact K)
    (nn : ∀ s y, 0 ≤ b s y)
    (cont : ContinuousOn (Function.uncurry b) (univ ×ˢ K))
    (outside : ∀ y ∈ K, y ≠ x → ∃ a, ∀ᶠ z in atBot ×ˢ 𝓝 y, b z.1 z.2 ≤ a)
    {T : ℝ} (hT : 0 < T)
    {P : ℝ → E → E}
    (home : Tendsto (Function.uncurry P) (atBot ×ˢ 𝓝 x) (𝓝 x))
    (step : ∀ᶠ z in atBot ×ˢ 𝓝 x, P z.1 z.2 ∈ K ∧
        b z.1 z.2 ≤ b (z.1+T) (P z.1 z.2) / 2) :
    Tendsto (Function.uncurry b) (atBot ×ˢ 𝓝 x) (𝓝 0) := by
  -- Uniformize the outside bound, except where we have a forward estimate.
  obtain ⟨a, ha⟩ := across (l := atBot) hK
    (R := fun a s y => b s y ≤ a ∨
      P s y ∈ K ∧ b s y ≤ b (s+T) (P s y) / 2)
    (fun _ _ h _ _ => Or.imp_left (fun h' => h'.trans h))
    (by
      intro y hy
      by_cases e : y = x
      · subst y; exact ⟨0, step.mono fun _ => Or.inr⟩
      obtain ⟨_, h⟩ := outside y hy e
      exact ⟨_, h.mono fun _ => Or.inl⟩)
  obtain ⟨S, hS⟩ := eventually_atBot.mp ha
  have ct (r : ℝ) := cont.mono (prod_mono (subset_univ (Icc r (S+T))) (Subset.rfl (s := K)))
  obtain ⟨d, hd⟩ := ((isCompact_Icc.prod hK).image_of_continuousOn (ct S)).bddAbove
  -- Hence even there we can bound: maxima are controlled from the future end.
  have glob (r : ℝ) (hr : r ≤ S) (y : E) (hy : y ∈ K) : b r y ≤ max a d := by
    have hmem : (r, y) ∈ Icc r (S+T) ×ˢ K := ⟨⟨le_rfl, by linarith⟩, hy⟩
    obtain ⟨⟨s, u⟩, ⟨⟨hr', hs⟩, hu⟩, high⟩ :=
      (isCompact_Icc.prod hK).exists_isMaxOn ⟨_, hmem⟩ (ct r)
    change r ≤ s at hr'
    apply le_trans (high hmem)
    by_cases h : S ≤ s
    · exact le_trans (hd (mem_image_of_mem _ (show
        (s, u) ∈ Icc S (S+T) ×ˢ K from ⟨⟨h, hs⟩, hu⟩))) (le_max_right ..)
    rcases hS s (le_of_not_ge h) u hu with g | ⟨pk, hp⟩
    · exact le_trans g (le_max_left ..)
    · have hf : b (s+T) (P s u) ≤ b s u :=
        high (show (s+T, P s u) ∈ Icc r (S+T) ×ˢ K from ⟨⟨by linarith, by linarith⟩, pk⟩)
      have hb : b S y ≤ d :=
        hd ⟨(S, y), ⟨⟨le_rfl, by linarith⟩, hy⟩, rfl⟩
      exact le_trans (by change b s u ≤ 0; linarith) (((nn S y).trans hb).trans (le_max_right ..))
  have late : Tendsto (fun z : ℝ × E => z.1+T) (atBot ×ˢ 𝓝 x) atBot :=
    (tendsto_atBot_add_const_right _ _ tendsto_id).comp tendsto_fst
  let M := max a d / 2
  -- At the point in question, any bound can be improved.
  have van (n : ℕ) : ∀ᶠ z in atBot ×ˢ 𝓝 x, b z.1 z.2 ≤ M / 2^n := by
    induction n with
    | zero =>
      rw [pow_zero, div_one]
      filter_upwards [step, late.eventually (eventually_le_atBot S)] with z hz h
      exact hz.2.trans (by unfold M; gcongr; exact glob _ h _ hz.1)
    | succ n ih =>
      rw [pow_succ, ← div_div]
      filter_upwards [step, (late.prodMk home).eventually ih] with z hz h
      exact hz.2.trans (by gcongr; exact h)
  refine tendsto_order.mpr ⟨fun _ h => .of_forall fun _ => h.trans_le (nn _ _),
    fun ε he => ?_⟩
  obtain ⟨n, hn⟩ := ((tendsto_const_nhds (x := M)).div_atTop
    (tendsto_pow_atTop_atTop_of_one_lt one_lt_two) |>.eventually (gt_mem_nhds he)).exists
  exact (van n).mono fun _ h => h.trans_lt hn

end

/-- At a singleton residual trapped phase, jet convergence to zero
follows from a finite-time contraction. The `identity` is asked
near the given point; `P` returns to a compact phase section `K`.
We test the multiplier and first derivative of `P` only in the limit:
sufficiently small fixed jet radius (scale for higher derivatives)
suffices for all higher order terms. -/
theorem close
    {K : Set E} {g : ℝ → E → ℝ} {f : E → ℝ}
    (hf : ContDiffAt ℝ n f x)
    (hz : ∀ j ≤ n, iteratedFDeriv ℝ j f x = 0)
    (reg : ∀ᶠ z in atBot ×ˢ 𝓝 x, ContDiffAt ℝ n (g z.1) z.2)
    (hK : IsCompact K)
    (cont : ∀ s, ∀ y ∈ K, TendsCAt n (𝓝 s) g (g s) y)
    (outside : ∀ y ∈ K, y ≠ x → TendsCAt n atBot g f y)
    {T : ℝ} (hT : 0 < T)
    {P : ℝ → E → E} {M : ℝ → E → ℝ} {p : E → E} {m : E → ℝ}
    (identity : ∀ᶠ z in atBot ×ˢ 𝓝 x,
       P z.1 z.2 ∈ K ∧
       g z.1 =ᶠ[𝓝 z.2] (fun y => M z.1 y * g (z.1 + T) (P z.1 y)))
    (hp : TendsCAt n atBot P p x)
    (hm : TendsCAt n atBot M m x)
    (fixed : p x = x)
    (hD : 1 ≤ D)
    (ha : |m x| < a)
    (hd : ‖fderiv ℝ p x‖ < D)
    (tiny : 2^n * a * (n.factorial * D^n) ≤ 1/2) :
    TendsCAt n atBot g f x := by
  obtain ⟨r, ⟨wm, wp⟩, hr⟩ :=
    ((((m_width hm ha).and (p_width hp hd)).filter_mono nhdsWithin_le_nhds).and
      (show ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r from self_mem_nhdsWithin)).exists
  have home := hp.tendsto
  rw [fixed] at home
  refine tends_val_zero hr hf hz reg (vanishing (b := fun s => val n r (g s))
    hK (fun _ _ => val_nonneg) ?_ ?_ hT home ?_)
  · rintro ⟨s, y⟩ ⟨-, hy⟩
    apply ContinuousAt.continuousWithinAt
    rw [ContinuousAt, nhds_prod_eq]
    exact tends_val r (cont s y hy)
  · intro y hy hne
    exact ⟨_, (tends_val r (outside y hy hne)).eventually
      (ge_mem_nhds (lt_add_one _))⟩
  filter_upwards [identity, wm, wp, hp.eventually_contDiffAt le_rfl (by simp),
    hm.eventually_contDiffAt le_rfl (by simp)] with z h wm wp hp hm
  have hg := (cont (z.1 + T) _ h.1).contDiffAt
  refine ⟨h.1, ?_⟩
  rw [val_congr h.2]
  refine (val_mul hr hm (hg.comp _ hp)).trans ?_
  set V := val n r (g (z.1+T)) (P z.1 z.2)
  calc
    _ ≤ 2^n * a * (n.factorial * V * D^n) :=
      mul_le_mul (by gcongr) (val_comp hr hg hp hD wp) val_nonneg
        (by have := (abs_nonneg _).trans ha.le; positivity)
    _ = V * (2^n * a * (n.factorial * D^n)) := by ring
    _ ≤ V / 2 := (mul_le_mul_of_nonneg_left tiny val_nonneg).trans (by rw [mul_one_div])

end Trap

/-! ## Exponential rates -/

open Real

def Fast (x : E) (A : ℝ → E → ℝ) : Prop :=
  ∀ᶠ σ in 𝓝[>] (0:ℝ), ∀ᶠ z in atBot ×ˢ 𝓝 x, A z.1 z.2 ≤ exp (σ*z.1)

namespace Fast

variable {x : E} {A : ℝ → E → ℝ}

omit [NormedSpace ℝ E] in
theorem get (h : Fast x A) :
    ∃ σ > (0:ℝ), ∀ᶠ z in atBot ×ˢ 𝓝 x, A z.1 z.2 ≤ exp (σ*z.1) :=
  ((show ∀ᶠ σ in 𝓝[>] (0:ℝ), 0 < σ from self_mem_nhdsWithin).and h).exists

lemma decays {σ : ℝ} (hσ : 0 < σ) :
    Tendsto (fun s => exp (σ*s)) atBot (𝓝 (0:ℝ)) :=
  Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot hσ)

omit [NormedSpace ℝ E] in
theorem mk {C σ : ℝ} (hσ : 0 < σ)
    (h : ∀ᶠ z in atBot ×ˢ 𝓝 x, A z.1 z.2 ≤ C * exp (σ*z.1)) :
    Fast x A := by
  filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hσ)] with r hr
  have := (decays (sub_pos.mpr hr)).const_mul C
  rw [mul_zero] at this
  filter_upwards [h, tendsto_fst.eventually (this.eventually (ge_mem_nhds zero_lt_one))]
    with z hz gz
  apply hz.trans
  rw [sub_mul, exp_sub, ← mul_div_assoc, div_le_one (exp_pos _)] at gz
  exact gz

omit [NormedSpace ℝ E] in
theorem uniform {K : Set E} (hk : IsCompact K) (h : ∀ x ∈ K, Fast x A) :
    ∀ᶠ σ in 𝓝[>] (0:ℝ), ∀ᶠ s in atBot, ∀ x ∈ K, A s x ≤ exp (σ*s) := by
  refine hk.induction_on (p := fun U =>
    ∀ᶠ σ in 𝓝[>] (0:ℝ), ∀ᶠ s in atBot, ∀ x ∈ U, A s x ≤ exp (σ*s))
    (by simp) ?_ ?_ ?_
  · intro S T h H
    exact H.mono fun _ h' => h'.mono fun _ hs x hx => hs _ (h hx)
  · intro _ _ h₁ h₂
    filter_upwards [h₁, h₂] with _ h₁ h₂
    filter_upwards [h₁, h₂] with _ h₁ h₂ using fun x hx => hx.elim (h₁ x) (h₂ x)
  · intro x hx
    obtain ⟨σ, pos, h⟩ := (h x hx).get
    obtain ⟨_, hs, t, ht, h⟩ := mem_prod_iff.mp h
    refine ⟨t, mem_nhdsWithin_of_mem_nhds ht, ?_⟩
    filter_upwards [mem_nhdsWithin_of_mem_nhds (ge_mem_nhds pos)] with r hr
    filter_upwards [hs, eventually_le_atBot 0] with s hs gs using fun y hy =>
      le_trans (@h (s, y) ⟨hs, hy⟩) (exp_le_exp.mpr (mul_le_mul_of_nonpos_right hr gs))

section
open Extensions

variable {n : ℕ} {g : ℝ → E → F}

def Controls (x : E) (n : ℕ) (g : ℝ → E → F) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ z in atBot ×ˢ 𝓝 x,
    ContDiffAt ℝ n (g z.1) z.2 ∧ jnorm n (g z.1) z.2 ≤ C

lemma Controls.of_le (h : Controls x n g) {m} (hm : m ≤ n) : Controls x m g := by
  obtain ⟨_, c, h⟩ := h
  exact ⟨_, c, h.mono fun _ ⟨cd, b⟩ => ⟨cd.of_le (Nat.cast_le.mpr hm), (jnorm_mono hm).trans b⟩⟩

lemma Controls.sub (h : Controls x n g) {f} (hf : Controls x n f) :
    Controls x n (fun s => g s - f s) := by
  obtain ⟨_, c, h⟩ := h
  obtain ⟨_, d, hf⟩ := hf
  refine ⟨_, add_nonneg c d, (h.and hf).mono ?_⟩
  rintro _ ⟨⟨cd, b⟩, cg, b'⟩
  exact ⟨cd.sub cg, (jnorm_sub cd cg).trans (add_le_add b b')⟩

lemma Controls.der (h : Controls x (n+1) g) : Controls x n (fun s => fderiv ℝ (g s)) := by
  obtain ⟨_, c, h⟩ := h
  refine ⟨_, c, h.mono ?_⟩
  rintro _ ⟨cd, b⟩
  rw [jnorm_succ', max_le_iff] at b
  exact ⟨cd.fderiv_right (by simp), b.2⟩

lemma Controls.of_tends {f} (h : TendsCAt n atBot g f x) : Controls x n g := by
  have hv := Trap.tends_val 1 h
  refine ⟨Trap.val n 1 f x+1, add_nonneg Trap.val_nonneg zero_le_one,
    (h.eventually_contDiffAt le_rfl (by simp)).and ?_⟩
  filter_upwards [hv.eventually (ge_mem_nhds (lt_add_one _))] with z hz
  rw [jnorm_le_iff]
  exact fun j hj => by simpa using Trap.val_le.mp hz j hj

open Metric

omit [NormedSpace ℝ E] in
lemma moves {σ : ℝ} (hs : 0 < σ) {R : ℝ × E → Prop} (h : ∀ᶠ z in atBot ×ˢ 𝓝 x, R z) :
    ∀ᶠ z in atBot ×ˢ 𝓝 x, ∀ y ∈ closedBall z.2 (exp (σ*z.1)), R (z.1, y) := by
  obtain ⟨_, hs', _, hy, h⟩ := mem_prod_iff.mp h
  obtain ⟨r, hr, hy⟩ := Metric.mem_nhds_iff.mp hy
  filter_upwards [tendsto_fst.eventually hs',
    tendsto_fst.eventually ((decays hs).eventually (gt_mem_nhds (half_pos hr))),
    tendsto_snd.eventually (ball_mem_nhds x (half_pos hr))]
    with z hz g k
  exact fun y yb => h ⟨hz, hy (closedBall_subset_ball'
    (by linarith [mem_ball.mp k]) yb)⟩

lemma slope (hi : Controls x 2 g)
    (h : Fast x (fun s y => ‖g s y‖)) :
    Fast x (fun s y => ‖fderiv ℝ (g s) y‖) := by
  obtain ⟨C, c, hi⟩ := hi
  obtain ⟨σ, pos, h⟩ := h.get
  refine mk (C := 2+C) (half_pos pos) ?_
  filter_upwards [moves (half_pos pos) (hi.and h)] with z h
  let r := exp (σ/2*z.1)
  have rp : 0 < r := exp_pos _
  have low y (hy : y ∈ closedBall z.2 r) : ‖g z.1 y‖ ≤ r*r := by
    dsimp [r]
    rw [← exp_add, show _+_ = σ*z.1 by ring]
    exact (h y hy).2
  have hz : z.2 ∈ closedBall z.2 r := mem_closedBall_self rp.le
  let D := fderiv ℝ (g z.1)
  have c1 y (hy : y ∈ closedBall z.2 r) : DifferentiableAt ℝ D y := by
    apply (ContDiffAt.differentiableAt (n := 1)) _ (by simp)
    exact (h y hy).1.1.fderiv_right (by norm_num)
  have c2 y (hy : y ∈ closedBall z.2 r) : ‖fderiv ℝ D y‖ ≤ C := by
    have hu := (h y hy).1.2
    rw [show 2 = 1+1 from rfl, jnorm_succ', max_le_iff] at hu
    exact (fderiv_le_jnorm (by decide)).trans hu.2
  have lip y (hy : y ∈ closedBall z.2 r) : ‖D y - D z.2‖ ≤ C*r :=
    ((convex_closedBall ..).norm_image_sub_le_of_norm_fderiv_le c1 c2 hz hy).trans
      (mul_le_mul_of_nonneg_left (by rwa [← dist_eq_norm]) c)
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
  intro v hv
  have q : ‖r • v‖ = r := by rw [norm_smul, Real.norm_of_nonneg rp.le, hv, mul_one]
  have hv' : z.2 + r • v ∈ closedBall z.2 r := by simp [q]
  have H := (convex_closedBall ..).norm_image_sub_le_of_norm_fderiv_le'
    (fun y hy => (h y hy).1.1.differentiableAt (by norm_num)) lip hz hv'
  rw [add_sub_cancel_left, q, map_smul] at H
  have := norm_sub_norm_le _ _ |>.trans ((le_of_eq (norm_sub_rev _ _)).trans H)
  rw [norm_smul, Real.norm_of_nonneg rp.le] at this
  change ‖D z.2 v‖ ≤ (2+C)*r
  apply le_of_mul_le_mul_left _ rp
  linarith only [this,
    (norm_sub_le _ _).trans (add_le_add (low _ hv') (low _ hz))]

lemma high (hi : Controls x (n+1) g)
    (h : Fast x (fun s y => ‖g s y‖)) :
    Fast x (fun s => jnorm n (g s)) := by
  induction n generalizing F with
  | zero => simpa [Fast, jnorm_zero] using h
  | succ n ih =>
    filter_upwards [h, ih hi.der (h.slope (hi.of_le (by omega)))] with r hr hs
    filter_upwards [hr, hs] with z hz hd
    rwa [jnorm_succ', max_le_iff, and_iff_right hz]

/-- Undo a power of the last coordinate, using a slope bound. -/
lemma unweight {x : E × ℝ} {g : ℝ → E × ℝ → F}
    (hi : Controls x 1 g)
    (h : Fast x (fun s y => |y.2| * ‖g s y‖)) :
    Fast x (fun s y => ‖g s y‖) := by
  obtain ⟨C, c, hi⟩ := hi
  obtain ⟨σ, pos, h⟩ := h.get
  refine mk (C := C+1) (half_pos pos) ?_
  filter_upwards [moves (half_pos pos) (hi.and h)] with z h
  let r := exp (σ/2*z.1)
  have rp : 0 < r := exp_pos _
  obtain ⟨e, he, far⟩ : ∃ e, |e| = r ∧ r ≤ |z.2.2 + e| := by
    rcases le_total 0 z.2.2 with hy|hy
    · exact ⟨r, abs_of_pos rp, (le_add_of_nonneg_left hy).trans (le_abs_self _)⟩
    · exact ⟨-r, by rw [abs_neg, abs_of_pos rp],
        (show r ≤ -(_ + -r) by linarith).trans (neg_le_abs _)⟩
  let y := (z.2.1, z.2.2 + e)
  have q : ‖y - z.2‖ = r := by simp [Prod.norm_def, y, he, rp.le]
  have hy : y ∈ closedBall z.2 r := by simpa [mem_closedBall, dist_eq_norm] using q.le
  have low : ‖g z.1 y‖ ≤ r := by
    apply le_of_mul_le_mul_left _ rp
    rw [show r*r=exp (σ*z.1) by dsimp [r]; rw [← exp_add]; congr 1; ring]
    exact (mul_le_mul_of_nonneg_right far (norm_nonneg _)).trans (h y hy).2
  have := (convex_closedBall ..).norm_image_sub_le_of_norm_fderiv_le
    (fun y hy => (h y hy).1.1.differentiableAt (by norm_num))
    (fun y hy => (fderiv_le_jnorm le_rfl).trans (h y hy).1.2)
    (mem_closedBall_self rp.le) hy
  rw [q, norm_sub_rev] at this
  change _ ≤ (C+1)*r
  linarith only [low, (norm_sub_norm_le _ _).trans this]

/-- With a spare bounded derivative, raw values control exponential
convergence of jets, and in particular give smooth convergence. -/
theorem jet {f : E → F} (hi : Controls x (n+1) g)
    (hf : ContDiffAt ℝ (n+1 : ℕ) f x)
    (h : Fast x (fun s y => ‖g s y - f y‖)) :
    ∀ᶠ σ in 𝓝[>] (0:ℝ), ∀ᶠ z in atBot ×ˢ 𝓝 x, ∀ j ≤ n,
      ‖iteratedFDeriv ℝ j (g z.1) z.2 - iteratedFDeriv ℝ j f z.2‖ ≤ exp (σ*z.1) := by
  have ct : Controls x (n+1) (fun _ => f) := Controls.of_tends hf.tendsCAt
  have q := high (hi.sub ct) h
  obtain ⟨_, _, hg⟩ := hi
  obtain ⟨_, _, hf⟩ := ct
  filter_upwards [q] with _ h
  filter_upwards [h, hg, hf] with z hz hg hf
  intro j hj
  have hj' := (Nat.cast_le (α := ℕ∞ω)).mpr (hj.trans n.le_succ)
  rw [← iteratedFDeriv_sub_apply (hg.1.of_le hj') (hf.1.of_le hj')]
  exact (iteratedFDeriv_le_jnorm hj).trans hz

theorem tends {f : E → F} (hi : Controls x (n+1) g)
    (hf : ContDiffAt ℝ (n+1 : ℕ) f x)
    (h : Fast x (fun s y => ‖g s y - f y‖)) :
    TendsCAt n atBot g f x where
  contDiffAt := hf.of_le (Nat.cast_le.mpr n.le_succ)
  eventually_contDiffAt h _ := by
    obtain ⟨_, _, k⟩ := hi
    exact k.mono fun _ h' => h'.1.of_le (h.trans (Nat.cast_le.mpr n.le_succ))
  tendsto_jet j hj := by
    obtain ⟨σ, hσ, h⟩ := ((show ∀ᶠ σ in 𝓝[>] (0:ℝ), 0 < σ from self_mem_nhdsWithin).and
      (jet hi hf h)).exists
    have q := (hf.continuousAt_iteratedFDeriv (hj.trans (Nat.cast_le.mpr n.le_succ))).tendsto
    simpa only [zero_add, sub_add_cancel, Function.comp_def] using
      (squeeze_zero_norm' (h.mono fun z hz => hz j (Nat.cast_le.mp hj))
        ((decays hσ).comp tendsto_fst)).add (q.comp tendsto_snd)

end
end Fast

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Seam.Finish

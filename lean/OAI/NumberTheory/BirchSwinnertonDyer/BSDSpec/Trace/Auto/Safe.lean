module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Auto.Auto

/-!
# Zero control by reciprocal certificates

Analytic preparation for reflection and Satake transfer.
Products, extra factors, functional equations.
We can work mostly with *identities far to the right*,
even on the inversion side.
-/

set_option autoImplicit false
set_option maxHeartbeats 30000

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Auto

@[expose] public noncomputable section

open Abelian Filter
open scoped Topology

def far : Filter ℂ := comap Complex.re atTop

lemma re_far : Tendsto Complex.re far atTop :=
  tendsto_comap

lemma far_gt (r : ℝ) : ∀ᶠ s in far, r < s.re :=
  re_far.eventually (eventually_gt_atTop _)

/-- Reciprocal certificate. If meromorphic on Re s > c/2, then
there are no zeros there. At c = 1 we'll also use n to lower-bound
the pole multiplicity at 1. -/
def Safe (c : ℝ) (n : ℕ) (f : ℂ → ℂ) : Prop :=
  ∃ g : ℂ → ℂ,
    (∀ s : ℂ, c/2 < s.re → AnalyticAt ℂ g s) ∧
    ∀ᶠ s in far, f s * g s * (s - 1)^n = 1

variable {c : ℝ} {n : ℕ} {f g : ℂ → ℂ}

lemma Safe.zero (an : ∀ s : ℂ, c/2 < s.re → AnalyticAt ℂ g s)
    (farEq : ∀ᶠ s in far, f s * g s = 1) :
    Safe c 0 f := by
  exact ⟨g, an, by simpa only [pow_zero, mul_one]⟩

lemma Safe.congr (h : Safe c n f) (e : f =ᶠ[far] g) : Safe c n g := by
  obtain ⟨u, an, eq⟩ := h
  refine ⟨u, an, ?_⟩
  filter_upwards [eq, e] with s hs es
  rw [← es, hs]

lemma Safe.mul (hf : Safe c 0 f) (hg : Safe c n g) : Safe c n (f * g) := by
  obtain ⟨u, ua, eu⟩ := hf
  obtain ⟨v, va, ev⟩ := hg
  refine ⟨u * v, fun s hs => (ua s hs).mul (va s hs), ?_⟩
  filter_upwards [eu, ev] with s hus hvs
  rw [pow_zero, mul_one] at hus
  rw [Pi.mul_apply, Pi.mul_apply, mul_mul_mul_comm (f s) _ (u s), hus, one_mul, hvs]

lemma Continues.safe (h : Continues f g) (hf : Safe c n f) : Safe c n g := by
  apply hf.congr
  obtain ⟨r, eq⟩ := h.2
  exact (far_gt r).mono fun s hs => (eq s hs).symm

lemma Safe.translate (r : ℝ) (h : Safe (2*r + 1) 0 f) :
    Safe 1 0 (fun s => f (r + s)) := by
  obtain ⟨u, ua, eq⟩ := h
  refine Safe.zero (g := fun s => u (r + s)) (fun s hs => ?_) ?_
  · have hr : (2*r + 1)/2 < ((r : ℂ) + s).re := by
      rw [Complex.add_re, Complex.ofReal_re]
      linarith
    exact (ua _ hr).comp (analyticAt_const.add analyticAt_id)
  simp only [pow_zero, mul_one] at eq
  have hr : Tendsto (fun s : ℂ => r + s) far far := by
    rw [far, tendsto_comap_iff]
    simp only [Function.comp_def, Complex.add_re, Complex.ofReal_re]
    exact tendsto_atTop_add_const_left _ _ re_far
  exact hr.eventually eq

/-! ## Continuing the reciprocal identity -/

private lemma zero_half {r : ℝ} (hf : MeromorphicOn f {s | r < s.re})
    (he : ∀ᶠ s in far, f s = 0) (z : ℂ) (hz : r < z.re) :
    ∀ᶠ s in 𝓝[≠] z, f s = 0 := by
  obtain ⟨a, ha⟩ := eventually_atTop.1 (eventually_comap.1 he)
  obtain ⟨b, hb⟩ := exists_gt (max a r)
  have hb₁ : a < (b : ℂ).re := by
    rw [Complex.ofReal_re]; exact lt_of_le_of_lt (le_max_left ..) hb
  have hb₂ : r < (b : ℂ).re := by
    rw [Complex.ofReal_re]; exact lt_of_le_of_lt (le_max_right ..) hb
  apply meromorphicOrderAt_eq_top_iff.mp
  by_contra ne
  have hp : IsPreconnected {s : ℂ | r < s.re} :=
    (convex_halfSpace_gt Complex.reCLM.isLinear r).isPreconnected
  apply hf.meromorphicOrderAt_ne_top_of_isPreconnected hp hz hb₂ ne
  apply meromorphicOrderAt_eq_top_iff.mpr
  apply eventually_nhdsWithin_of_eventually_nhds
  filter_upwards [Complex.continuous_re.continuousAt.eventually (lt_mem_nhds hb₁)] with s hs
  exact ha _ hs.le _ rfl

private lemma Safe.order (hf : Safe c n f) (hm : Meromorphic f)
    (z : ℂ) (hz : c/2 < z.re) :
    meromorphicOrderAt f z +
      meromorphicOrderAt ((fun s : ℂ => s - 1) ^ n) z ≤ 0 := by
  obtain ⟨u, ua, eq⟩ := hf
  let p : ℂ → ℂ := (fun s : ℂ => s - 1) ^ n
  have pa (s : ℂ) : AnalyticAt ℂ p s :=
    (analyticAt_id.sub analyticAt_const).pow _
  have e : f * u * p =ᶠ[𝓝[≠] z] (fun _ => 1) := by
    have mer : MeromorphicOn (f * u * p - (fun _ => 1)) {s | c/2 < s.re} := by
      intro s hs
      exact (((hm s).mul (ua s hs).meromorphicAt).mul (pa s).meromorphicAt).sub
        analyticAt_const.meromorphicAt
    have e := zero_half mer (eq.mono fun _ h => sub_eq_zero.mpr h) z hz
    exact e.mono fun _ h => sub_eq_zero.mp h
  have oe := meromorphicOrderAt_congr e
  have ma := (ua z hz).meromorphicAt
  rw [meromorphicOrderAt_mul ((hm z).mul ma) (pa z).meromorphicAt,
    meromorphicOrderAt_mul (hm z) ma, meromorphicOrderAt_const,
    _root_.ite_eq_right one_ne_zero] at oe
  exact le_trans (add_le_add_left (le_add_of_nonneg_right
    (ua z hz).meromorphicOrderAt_nonneg) _) oe.le

lemma Safe.order_le (hf : Safe c 0 f) (hm : Meromorphic f)
    (z : ℂ) (hz : c/2 < z.re) :
    meromorphicOrderAt f z ≤ 0 := by
  have h := hf.order hm z hz
  rw [pow_zero, Pi.one_def, meromorphicOrderAt_const, _root_.ite_eq_right one_ne_zero, add_zero] at h
  exact h

lemma Safe.simple (hf : Safe 1 n f) (hm : Meromorphic f)
    (h : -1 ≤ meromorphicOrderAt f 1) : n ≤ 1 := by
  have h₁ := hf.order hm 1 (by norm_num)
  rw [meromorphicOrderAt_pow_id_sub_const] at h₁
  have h₂ := (add_le_add_left h n).trans h₁
  have h₃ : (-1 : ℤ) + n ≤ 0 := WithTop.coe_le_coe.mp h₂
  omega

lemma FE.order (fe : FE c f g) (z : ℂ) :
    meromorphicOrderAt f z = meromorphicOrderAt g (c - z) := by
  obtain ⟨ε, d, nz, eq⟩ := fe
  let r := fun s : ℂ => c - s
  have e : f =ᶠ[𝓝[≠] z] ε * (g ∘ r) := eq z
  rw [meromorphicOrderAt_congr e, meromorphicOrderAt_mul_of_ne_zero
    (d.analyticAt z) (nz z)]
  have a : AnalyticAt ℂ r z := analyticAt_const.sub analyticAt_id
  exact meromorphicOrderAt_comp_of_deriv_ne_zero a (by simp [r])

lemma FE.rh (fe : FE c f g)
    (mf : Meromorphic f) (mg : Meromorphic g)
    (sf : Safe c 0 f) (sg : Safe c 0 g) : RH c f := by
  intro z hz
  have h₁ : z.re ≤ c/2 :=
    le_of_not_gt fun h => hz.not_ge (sf.order_le mf z h)
  rw [fe.order] at hz
  have h₂ : ((c : ℂ) - z).re ≤ c/2 :=
    le_of_not_gt fun h => hz.not_ge (sg.order_le mg _ h)
  rw [Complex.sub_re, Complex.ofReal_re] at h₂
  linarith

/-! ## Extra factors -/

private lemma Safe.of_inv (h : Differentiable ℂ (fun s => (f s)⁻¹))
    (he : ∀ᶠ s in far, f s ≠ 0) : Safe c 0 f :=
  Safe.zero (fun s _ => h.analyticAt s)
    (he.mono fun _ hs => mul_inv_cancel₀ hs)

private lemma safe_real (b : ℂ) :
    Safe c 0 (fun s => Complex.Gammaℝ (s + b)) := by
  apply Safe.of_inv
  · exact Complex.differentiable_Gammaℝ_inv.comp (differentiable_id.add_const b)
  filter_upwards [far_gt (-b.re)] with s hs
  apply Complex.Gammaℝ_ne_zero_of_re_pos
  rw [Complex.add_re]
  linarith

private lemma safe_finite (q : ℝ) (P : Polynomial ℂ)
    (gt : 1 < q) (one : P.coeff 0 = 1) :
    Safe c 0 (localL q P) := by
  have pos : 0 < q := lt_trans zero_lt_one gt
  let t (s : ℂ) := (q : ℂ)^(-s)
  apply Safe.zero (g := fun s => P.eval (t s))
  · have d : Differentiable ℂ t :=
      differentiable_id.neg.const_cpow (.inl (by exact_mod_cast pos.ne'))
    exact fun s _ => (P.differentiable.comp d).analyticAt s
  have ht : Tendsto t far (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simp only [t, Complex.norm_cpow_eq_rpow_re_of_pos pos, Complex.neg_re,
      Real.rpow_def_of_pos pos]
    exact Real.tendsto_exp_atBot.comp
      ((tendsto_neg_atTop_atBot.comp re_far).const_mul_atBot (Real.log_pos gt))
  have hp : P.eval 0 ≠ 0 := by
    rw [← Polynomial.coeff_zero_eq_eval_zero, one]
    exact one_ne_zero
  filter_upwards [(P.continuous.continuousAt.tendsto.comp ht).eventually_ne hp] with s hs
  exact inv_mul_cancel₀ hs

lemma Extra.safe (h : Extra f) : Safe c 0 f := by
  induction h with
  | exp a b =>
    apply Safe.of_inv
    · exact ((differentiable_id.const_mul a).add_const b).cexp.inv
        (fun _ => Complex.exp_ne_zero _)
    · exact Eventually.of_forall fun _ => Complex.exp_ne_zero _
  | real b => exact safe_real b
  | complex b =>
    apply ((safe_real b).mul (safe_real (b+1))).congr
    refine Eventually.of_forall fun s => ?_
    rw [Pi.mul_apply, ← add_assoc s b 1, Complex.Gammaℝ_mul_Gammaℝ_add_one]
  | gamma a b pos =>
    apply Safe.of_inv
    · exact Complex.differentiable_one_div_Gamma.comp
        ((differentiable_id.const_mul _).add_const b)
    filter_upwards [far_gt (-b.re/a)] with s hs
    apply Complex.Gamma_ne_zero_of_re_pos
    rw [Complex.add_re, Complex.re_ofReal_mul]
    rw [div_lt_iff₀ pos] at hs
    linarith
  | finite q P gt one => exact safe_finite _ _ gt one
  | mul _ _ ih jh => exact ih.mul jh

/-! ## Euler products -/

private lemma Extra.finprod {ι : Type} (l : ι → ℂ → ℂ)
    (hl : ∀ i, Extra (l i)) (S : Finset ι) :
    Extra (∏ i ∈ S, l i) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty]
    convert Extra.exp 0 0 using 1
    ext x
    simp
  | @insert i S hi ih =>
    rw [Finset.prod_insert hi]
    exact (hl i).mul ih

/-- Restore finitely many omitted Euler factors. -/
lemma Safe.restore {ι : Type} (S : Finset ι) (l l' : ι → ℂ → ℂ)
    (hl : ∀ i, Extra (l i)) (omitOn : ∀ i ∈ S, l' i = 1)
    (good : ∀ i ∉ S, l i = l' i)
    (hf : Safe c n f)
    (prod : ∀ᶠ s in far, HasProd (fun i => l' i s) (f s)) :
    Safe c n (fun s => ∏' i, l i s) := by
  classical
  apply ((Extra.finprod l hl S).safe.mul hf).congr
  filter_upwards [prod] with s hs
  rw [Pi.mul_apply, Finset.prod_apply]
  symm
  apply HasProd.tprod_eq
  let j i := if i ∈ S then l i s else 1
  have e : ∏ i ∈ S, l i s = ∏ i ∈ S, j i :=
    Finset.prod_congr rfl fun i hi => (_root_.ite_eq_left hi).symm
  have p : HasProd j (∏ i ∈ S, j i) :=
    hasProd_prod_of_ne_finset_one fun i hi => _root_.ite_eq_right hi
  rw [e]
  apply (p.mul hs).congr_fun
  intro i
  by_cases hi : i ∈ S
  · simp [j, hi, omitOn i hi]
  · simp [j, hi, good i hi]

variable {K : Type} [Field K] [NumberField K]

/-- Zero control for arbitrary choice of finitely many factors. -/
def Controls (F : Frame K) (c : ℝ) (n : ℕ) (a : Params F) : Prop :=
  ∀ D, Factors F a D → Safe c n (euler F D)

variable {F : Frame K} {a b : Params F}

lemma Completion.mer (h : Completion F a f) : Meromorphic f := by
  obtain ⟨_, _, _, _, m, _⟩ := h
  exact m

lemma Completion.safe (h : Completion F a f) (ca : Controls F c n a) :
    Safe c n f := by
  obtain ⟨_, _, e, x, m⟩ := h
  exact m.safe (x.safe.mul (ca _ e))

lemma Completion.rh (hf : Completion F a f) (hg : Completion F b g)
    (fe : FE c f g) (ca : Controls F c 0 a) (cb : Controls F c 0 b) :
    RH c f :=
  fe.rh hf.mer hg.mer (hf.safe ca) (hg.safe cb)

/-! ## Pole input shape -/

private lemma far_ne (a : ℂ) : ∀ᶠ s in far, s - a ≠ 0 := by
  filter_upwards [far_gt a.re] with s hs
  exact sub_ne_zero.mpr (ne_of_apply_ne Complex.re hs.ne')

lemma Safe.pole (u : ℂ → ℂ)
    (hu : ∀ s : ℂ, c/2 < s.re → AnalyticAt ℂ u s ∧ u s ≠ 0)
    (z : ℂ) (m : ℕ) (hn : n = 0 ∨ (n = m ∧ z = 1)) :
    Safe c n (fun s => u s / (s - z)^m) := by
  have eu : ∀ᶠ s in far, u s ≠ 0 :=
    (far_gt (c/2)).mono fun s hs => (hu s hs).2
  rcases hn with rfl|⟨rfl, rfl⟩
  · apply Safe.zero (g := fun s => (s - z)^m / u s)
    · intro s hs
      obtain ⟨a, b⟩ := hu s hs
      exact ((analyticAt_id.sub analyticAt_const).pow _).div a b
    filter_upwards [far_ne z, eu] with s hs ne
    rw [div_mul_div_cancel₀ (pow_ne_zero _ hs), div_self ne]
  · refine ⟨u⁻¹, fun s hs => (hu s hs).1.inv (hu s hs).2, ?_⟩
    filter_upwards [far_ne 1, eu] with s hs ne
    rw [mul_right_comm, div_mul_cancel₀ _ (pow_ne_zero _ hs), Pi.inv_apply, mul_inv_cancel₀ ne]

end

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Auto

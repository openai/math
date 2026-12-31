module

public import OAI.NumberTheory.Langlands.EulerData.Clear
public import OAI.NumberTheory.Langlands.EulerData.ZetaReg.ShiftFamily

/-!
# Regularization arithmetic

`Reg` lets us keep track of the residue at one, value at zero and determinant
while adding/subtracting continued series. We only initially ask for agreement
on `Re u > 2` because we want the Mellin test to be Lipschitz. For spectral
zeta functions of exponent ≤ 1 we still get agreement on `Re u > 1` via
`SequenceHyp.hasZeta`.

For finitely many spectral parameters we already have the determinant
(`finite_isDeterminant`), given by a characteristic polynomial.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.EulerData

open Set Filter Complex
open scoped Topology Real

namespace ZetaReg

/-- Regularization `zeta g` of `f` with prescribed residue, value and det. -/
structure Reg (f g : ℂ → ℂ) (r v d : ℂ) : Prop where
  diff : Differentiable ℂ g
  agrees (u : ℂ) : 2 < u.re → zeta g u = f u
  residue : g 1 = r
  value : zeta g 0 = v
  determinant : det g = d

variable {f f' g g' : ℂ → ℂ} {r r' v v' d d' : ℂ}

lemma Reg.congr (h : Reg f g r v d) (e : ∀ u : ℂ, 2 < u.re → f u = f' u) :
    Reg f' g r v d := by
  exact { h with agrees := fun u hu ↦ (h.agrees u hu).trans (e u hu) }

lemma Reg.add (h : Reg f g r v d) (h' : Reg f' g' r' v' d') :
    Reg (fun u ↦ f u + f' u) (g+g') (r+r') (v+v') (d*d') := by
  obtain ⟨hg, he, rfl, rfl, rfl⟩ := h
  obtain ⟨hg', he', rfl, rfl, rfl⟩ := h'
  have e : zeta (g+g') = zeta g + zeta g' := by ext; simp [zeta, add_div]
  refine ⟨hg.add hg', ?_, rfl, by rw [e]; rfl, ?_⟩
  · intro u hu
    rw [e, Pi.add_apply, he u hu, he' u hu]
  · rw [det, e, deriv_add (diff_zeta_zero hg) (diff_zeta_zero hg'), neg_add, exp_add]
    rfl

lemma Reg.neg (h : Reg f g r v d) : Reg (fun u ↦ -f u) (-g) (-r) (-v) d⁻¹ := by
  obtain ⟨hg, he, rfl, rfl, rfl⟩ := h
  have e : zeta (-g) = -(zeta g) := by ext; simp [zeta, neg_div]
  refine ⟨hg.neg, ?_, rfl, by rw [e]; rfl, ?_⟩
  · intro u hu
    rw [e, Pi.neg_apply, he u hu]
  · simp [det, e, exp_neg]

lemma Reg.sub (h : Reg f g r v d) (h' : Reg f' g' r' v' d') :
    Reg (fun u ↦ f u - f' u) (g-g') (r-r') (v-v') (d/d') := by
  simpa only [sub_eq_add_neg, div_eq_mul_inv] using h.add h'.neg

def entireNum (f : ℂ → ℂ) (u : ℂ) : ℂ := (u-1) * f u

lemma reg_entire (h : Differentiable ℂ f) : Reg f (entireNum f) 0 (f 0) (exp (-deriv f 0)) := by
  let g (u : ℂ) := (u-1) * f u
  have e (u : ℂ) (hu : u ≠ 1) : zeta g u = f u :=
    mul_div_cancel_left₀ _ (sub_ne_zero.mpr hu)
  have ee : zeta g =ᶠ[𝓝 0] f :=
    (eventually_ne_nhds zero_ne_one).mono (fun u hu ↦ e u hu)
  exact (show Reg f g _ _ _ from ⟨(differentiable_id.sub_const _).mul h,
    fun u hu ↦ e u (by rintro rfl; norm_num at hu),
    by simp [g], ee.self_of_nhds, by rw [det, ee.deriv_eq]⟩)

lemma reg_zero : Reg (fun _ ↦ 0) (fun _ ↦ 0) 0 0 1 := by
  nth_rw 2 [show (fun _ : ℂ ↦ (0 : ℂ)) = entireNum (fun _ ↦ 0) by ext; simp [entireNum]]
  simpa using reg_entire (f := fun _ ↦ 0) (by fun_prop)

variable {ι : Type}

lemma reg_multiset {M : Multiset ι} {f g : ι → ℂ → ℂ} {r v d : ι → ℂ}
    (h : ∀ i ∈ M, Reg (f i) (g i) (r i) (v i) (d i)) :
    Reg (fun u ↦ (M.map (fun i ↦ f i u)).sum) (fun u ↦ (M.map (fun i ↦ g i u)).sum)
      (M.map r).sum (M.map v).sum (M.map d).prod := by
  induction M using Multiset.induction with
  | empty => simpa using reg_zero
  | @cons i M ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.prod_cons]
    exact (h i (by simp)).add (ih (fun j hj ↦ h j (by simp [hj])))

lemma reg_finset {M : Finset ι} {f g : ι → ℂ → ℂ} {r v d : ι → ℂ}
    (h : ∀ i ∈ M, Reg (f i) (g i) (r i) (v i) (d i)) :
    Reg (fun u ↦ ∑ i ∈ M, f i u) (fun u ↦ ∑ i ∈ M, g i u)
      (∑ i ∈ M, r i) (∑ i ∈ M, v i) (∏ i ∈ M, d i) :=
  reg_multiset (M := M.val) h

def zseries (m : ι → ℕ) (x : ι → ℂ) (u : ℂ) : ℂ :=
  ∑' i, m i * x i ^ (-u)

variable {m : ι → ℕ} {x : ι → ℂ}

lemma HasZeta.reg (h : HasZeta m x g) :
    Reg (zseries m x) g (g 1) (zeta g 0) (det g) :=
  ⟨h.diff, fun u hu ↦ (h.hasSum u (by linarith)).tsum_eq.symm, rfl, rfl, rfl⟩

lemma SequenceHyp.hasZeta (h : SequenceHyp m x) (hr : Reg (zseries m x) g r v d) :
    HasZeta m x g := by
  obtain ⟨hg, he, _⟩ := hr
  let U := {u : ℂ | 1 < u.re}
  have hc : Convex ℝ U := convex_halfSpace_gt reLm.isLinear _
  have ha : AnalyticOnNhd ℂ (zeta g) U :=
    fun u hu ↦ (hg.analyticAt u).div (analyticAt_id.sub analyticAt_const) (one_sub_ne hu)
  have hb : AnalyticOnNhd ℂ (zseries m x) U :=
    fun _ hu ↦ (h.series hu).analytic
  have ee : zeta g =ᶠ[𝓝 3] zseries m x :=
    ((isOpen_lt continuous_const continuous_re).eventually_mem
      (show 2 < (3:ℂ).re by norm_num)).mono (fun u hu ↦ he u hu)
  refine ⟨hg, fun u hu ↦ ?_⟩
  rw [ha.eqOn_of_preconnected_of_eventuallyEq hb hc.isPreconnected
    (by norm_num [U]) ee (show u ∈ U from hu)]
  exact (h.series hu).hasSum

lemma reg_power (n : ℕ) {z : ℂ} (hz : z ≠ 0) :
    Reg (fun u ↦ n * z ^ (-u)) (entireNum (fun u ↦ n * z ^ (-u))) 0 n (z^n) := by
  simp_rw [cpow_def_of_ne_zero hz]
  have hd := ((((hasDerivAt_id' (0:ℂ)).neg).const_mul (log z)).cexp.const_mul
    (n : ℂ)).deriv
  have hr := reg_entire
    (f := fun u ↦ n * exp (log z * -u)) (by fun_prop)
  change deriv (fun u ↦ n * exp (log z * -u)) 0 = _ at hd
  rw [hd] at hr
  simpa [exp_nat_mul, exp_log hz] using hr

def mass (m : ι → ℕ) : ℕ := ∑' i, m i

lemma reg_finite (hm : (Function.support m).Finite) (hx : ∀ i, m i ≠ 0 → x i ≠ 0) :
    Reg (zseries m x) (entireNum (zseries m x)) 0 (mass m) (∏ i ∈ hm.toFinset, x i ^ m i) := by
  have H := reg_finset (M := hm.toFinset)
    (f := fun i u ↦ m i * x i ^ (-u)) (r := fun _ ↦ 0)
    (fun i hi ↦ reg_power _ (hx i (by simpa using hi)))
  rw [mass, tsum_eq_sum (s := hm.toFinset)]
  · push_cast
    rw [Finset.sum_const_zero] at H
    have e : zseries m x = fun u ↦ ∑ i ∈ hm.toFinset, m i * x i ^ (-u) :=
      funext (fun _ ↦ tsum_eq_sum (fun i hi ↦ by simp at hi; simp [hi]))
    rw [e]
    convert! H using 1
    ext u : 1
    rw [entireNum, Finset.mul_sum]
    rfl
  · simp

open MerUnits

/-- The normalization unit. -/
def tauUnit : ℂˣ :=
  Units.mk0 (2*π) (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero))

lemma tau_ne : (2*π : ℂ) ≠ 0 := Units.ne_zero tauUnit

/-- Normalized spectral parameter at `s`. -/
def freq (s z : ℂ) : ℂ := (s-z)/(2*π)

lemma freq_shift (s z s₀ : ℂ) :
    freq s₀ z + freq s s₀ = freq s z := by
  unfold freq
  rw [← add_div]
  ring

lemma freq_re (s z : ℂ) : (freq s z).re = (s.re - z.re) / (2*π) := by
  rw [freq, ← ofReal_ofNat, ← ofReal_mul, div_ofReal_re, sub_re]

lemma freq_re_pos {s z : ℂ} (h : z.re < s.re) : 0 < (freq s z).re :=
  freq_re s z ▸ div_pos (sub_pos.mpr h) (by positivity)

lemma freq_ne {s z : ℂ} (h : s ≠ z) : freq s z ≠ 0 :=
  div_ne_zero (sub_ne_zero.mpr h) tau_ne

lemma CountOne.seq_freq (hc : CountOne m x) {s : ℂ} (hx : ∀ i, m i ≠ 0 → (x i).re < s.re) :
    SequenceHyp m (fun i ↦ freq s (x i)) where
  count := hc.of_le (A := ‖s‖) (B := ‖(2*π:ℂ)‖) (fun i _ ↦ by
    rw [freq, norm_div, mul_div_cancel₀ _ (norm_ne_zero_iff.mpr tau_ne)]
    calc
      _ = ‖s - (s - x i)‖ := by rw [sub_sub_cancel]
      _ ≤ _ := norm_sub_le ..)
  ne i hi := freq_ne (by intro e; exact (hx i hi).ne (congrArg re e.symm))
  re i hi := (freq_re_pos (hx i hi)).le

lemma of_reg (s : ℂ) (h : SequenceHyp m (fun i ↦ freq s (x i)))
    (hr : Reg (zseries m (fun i ↦ freq s (x i))) g r v d) :
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧
      (∀ u : ℂ, 1 < u.re →
        HasSum (fun i ↦ (m i : ℂ) * (((s - x i) / (2 * π)) ^ (-u))) (g u / (u - 1))) ∧
      d = exp (-deriv (fun u ↦ g u / (u - 1)) 0) := by
  exact ⟨g, hr.diff, (h.hasZeta hr).hasSum, hr.determinant.symm⟩

lemma countOne_finite (hm : (Function.support m).Finite) (x : ι → ℂ) :
    CountOne m x :=
  fun _ _ ↦ summable_of_hasFiniteSupport
    (hm.subset (by intro i hi; exact fun e ↦ hi (by simp [e])))

lemma reg_finite_freq (hm : (Function.support m).Finite) {s : ℂ}
    (hne : ∀ i, m i ≠ 0 → s ≠ x i) :
    Reg (zseries m (fun i ↦ freq s (x i))) (entireNum (zseries m (fun i ↦ freq s (x i))))
      0 (mass m) (finitePoly hm x tauUnit s) := by
  rw [finitePoly_apply]
  exact reg_finite hm (x := fun i ↦ freq s (x i)) (fun i hi ↦ freq_ne (hne i hi))

lemma finite_isDeterminant (hm : (Function.support m).Finite) (hx : ∀ i, m i ≠ 0 → (x i).re ≤ 1) :
    IsDeterminant m x (finitePoly hm x tauUnit) where
  entire := (finitePoly_entire ..).analyticAt
  regularized s hs := of_reg s
    ((countOne_finite hm x).seq_freq (fun i hi ↦ (hx i hi).trans_lt hs))
    (reg_finite_freq hm (fun i hi e ↦ by rw [e] at hs; exact hs.not_ge (hx i hi)))

end ZetaReg
end OAI.NumberTheory.Langlands.EulerData

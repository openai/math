module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.TwistMoment.Euler
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

/-!
# Archimedean weights
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.TwistMoment

open Filter
open scoped Topology Real Complex

open MeasureTheory ContDiff

/-- Holomorphic with rapid vertical decay. -/
structure Loft (a b : ℝ) (f : ℂ → ℂ) : Prop where
  diff : ∀ z, a ≤ z.re → z.re ≤ b → DifferentiableAt ℂ f z
  rapid : ∀ r : ℝ, ∃ C : ℝ, ∀ z, a ≤ z.re → z.re ≤ b → Tab (f z) (C - r * wind z.im)

namespace Loft
variable {a b : ℝ} {f : ℂ → ℂ}

lemma float (h : Loft a b f) : FloatOn a b f := ⟨h.diff,h.rapid _⟩

lemma shrink (h : Loft a b f) {l r : ℝ} (hl : a ≤ l) (hr : r ≤ b) : Loft l r f :=
  ⟨fun z u v => h.diff z (hl.trans u) (v.trans hr), fun R =>
    let ⟨C,hC⟩ := h.rapid R
    ⟨C,fun z u v => hC z (hl.trans u) (v.trans hr)⟩⟩

lemma mul_poly (h : Loft a b f) (g : ℂ → ℂ)
    (diff : ∀ z, a ≤ z.re → z.re ≤ b → DifferentiableAt ℂ g z)
    (C R : ℝ) (tab : ∀ z, a ≤ z.re → z.re ≤ b → Tab (g z) (C + R * wind z.im)) :
    Loft a b (fun z => f z * g z) :=
  ⟨fun z u v => (h.diff z u v).mul (diff z u v), fun r =>
    let ⟨D,hD⟩ := h.rapid (r+R)
    ⟨C+D,fun z u v => ((hD z u v).mul (tab z u v)).mono (by linarith)⟩⟩

lemma step (h : Loft a b f) : Loft a b (fun z => f z * (-z)) := by
  refine h.mul_poly _ (fun _ _ _ => by fun_prop) (|a|+|b|) 1 fun z u v =>
    (tab_pylon z).neg.mono ?_
  have l : |z.re| ≤ |a| + |b| :=
    abs_le.mpr ⟨by linarith [neg_abs_le a,abs_nonneg b],
      by linarith [le_abs_self b, abs_nonneg a]⟩
  linarith [wind_le z.re]

end Loft

def damp (f : ℂ → ℂ) (t : ℝ) (z : ℂ) :=
  f z * cexp (-(t : ℂ) * z)

/-- Inverse Mellin on the line x with denominator z^(1+j); t is log of argument. -/
def kindle (x : ℝ) (j : ℕ) (f : ℂ → ℂ) (t : ℝ) :=
  scan x (pole j (damp f t))

variable {f : ℂ → ℂ} {a b x : ℝ} {j : ℕ}

lemma Loft.damp_loft (h : Loft a b f) (t : ℝ) :
    Loft a b (damp f t) := by
  refine h.mul_poly _ (fun _ _ _ => by fun_prop) (max (-t*a) (-t*b)) 0 fun z u v =>
    (tab_exp _).mono ?_
  simp only [Complex.mul_re,Complex.neg_re,Complex.ofReal_re,Complex.neg_im,
    Complex.ofReal_im,neg_zero,zero_mul,sub_zero,add_zero]
  rcases le_total 0 t with ht|ht
  · exact le_max_of_le_left (by nlinarith)
  · exact le_max_of_le_right (by nlinarith)

lemma Loft.line (h : Loft x x f) (hx : x ≠ 0) (t : ℝ) :
    Line x (pole j (damp f t)) (kindle x j f t) :=
  (h.damp_loft t).float.line_pole le_rfl le_rfl hx

lemma Loft.cost (h : Loft x x f) (hx : x ≠ 0) (j : ℕ) :
    ∃ C, ∀ (t : ℝ) (z : ℂ), z.re = x →
      Tab (pole j (damp f t) z) (C - x*t - 2 * wind z.im) := by
  obtain ⟨C,g⟩ := h.rapid 2
  refine ⟨(|x|^(1+j))⁻¹ + C, fun t z hz => ?_⟩
  rw [add_sub_assoc,add_sub_assoc]
  apply Tab.pole _ (abs_pos.mpr hx) (by rw [hz])
  refine ((g z hz.ge hz.le).mul (tab_exp _)).mono ?_
  simp [Complex.mul_re,hz]
  linarith

lemma Loft.deriv (h : Loft x x f) (hx : x ≠ 0) (t : ℝ) :
    HasDerivAt (kindle x j f)
      (kindle x j (fun z => f z * (-z)) t) t := by
  obtain ⟨C,g⟩ := h.step.cost hx j
  let l (f : ℂ → ℂ) (t y : ℝ) := pole j (damp f t) (yard x y)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := l f) (F' := l (fun z => f z * (-z)))
    (s := {r : ℝ | -x*r < -x*t+1}) (by
      exact ((continuous_const (y := -x)).mul continuous_id').continuousAt.preimage_mem_nhds
        (gt_mem_nhds (lt_add_one _)))
    (Eventually.of_forall fun r => (h.line hx r).1.aestronglyMeasurable)
    (h.line hx t).1 (h.step.line hx t).1.aestronglyMeasurable ?_
    (wind_integrable (C-x*t+1)) ?_).2.div_const _
  · refine Eventually.of_forall fun y r (hr : -x*r < _) => ?_
    exact ((g r (yard x y) (yard_re ..)).mono (by rw [yard_im];linarith)).le
  · refine Eventually.of_forall fun y r _ => ?_
    unfold l pole damp
    convert! (((Complex.ofRealCLM.hasDerivAt.neg.mul_const _).cexp).const_mul _).div_const _
      using 1
    simp
    ring

lemma Loft.smooth (h : Loft x x f) (hx : x ≠ 0) : ContDiff ℝ ∞ (kindle x j f) := by
  rw [contDiff_infty]
  intro n
  have d {f : ℂ → ℂ} (hf : Loft x x f) : Differentiable ℝ (kindle x j f) :=
    fun t => (hf.deriv hx t).differentiableAt
  induction n generalizing f with
  | zero =>
      rw [Nat.cast_zero,contDiff_zero]
      exact (d h).continuous
  | succ n ih =>
      rw [Nat.cast_succ,contDiff_succ_iff_deriv, funext (fun t => (h.deriv (j:=j) hx t).deriv)]
      exact ⟨d h,by simp,ih h.step⟩

lemma Loft.decay (h : Loft x x f) (hx : x ≠ 0) (j k : ℕ) :
    ∃ C, ∀ t, Tab (iteratedDeriv k (kindle x j f) t) (C - x*t) := by
  induction k generalizing f with
  | zero =>
      rw [iteratedDeriv_zero]
      obtain ⟨C,g⟩ := h.cost hx j
      exact ⟨C,fun t => (h.line hx t).tab _ (g t)⟩
  | succ k ih =>
      rw [iteratedDeriv_succ', funext (fun t => (h.deriv (j:=j) hx t).deriv)]
      exact ih h.step

lemma Loft.slide (h : Loft a b f) (ha : 0 < a) (hab : a ≤ b) :
    kindle a j f = kindle b j f :=
  funext fun t => ((h.damp_loft t).float.pole_pos ha).slide hab

def dawn (j : ℕ) (f : ℂ → ℂ) (t : ℝ) : ℂ :=
  f 0 * (-(t : ℂ))^j + (if j = 0 then 0 else deriv f 0)

lemma Loft.cross (h : Loft a b f) (ha : a < 0) (hb : 0 < b) (hj : j = 0 ∨ j = 1) :
    kindle b j f - dawn j f = kindle a j f := by
  funext t
  rw [Pi.sub_apply, sub_eq_iff_eq_add, add_comm, ← sub_eq_iff_eq_add]
  rw [kindle,kindle,(h.damp_loft t).float.cross ha hb hj]
  have hd := (h.diff 0 ha.le hb.le).hasDerivAt.mul
    (((hasDerivAt_id' (0 : ℂ)).const_mul (-(t : ℂ))).cexp)
  change HasDerivAt (damp f t) _ _ at hd
  rw [hd.deriv]
  rcases hj with rfl|rfl <;> simp [dawn,damp]
  ring

namespace Setup

variable (s : Setup)

/-- Γ(1+z) P(z) B^z. -/
def loom (z : ℂ) :=
  Complex.Gamma (1+z) * s.front z * cexp (scale s.N * z)

lemma loom_zero : s.loom 0 = s.front 0 := by simp [loom]

lemma loom_loft (ha : -1/2 < a) : Loft a b s.loom := by
  have g : Loft a b (fun z => Complex.Gamma (1+z)) :=
    ⟨fun z zl _ => (gamma_diff (by simp;linarith)).comp z (by fun_prop), fun r =>
      let ⟨C,h⟩ := gamma_rapid (1+a) (1+b) (by linarith) r
      ⟨C,fun z u v => by
        simpa using h (1+z) (by simpa) (by simpa)⟩⟩
  obtain ⟨C,hC⟩ := s.front_tab ha
  have k := g.mul_poly s.front
    (fun z u _ => s.front_diff (ha.trans_le u)) C 0
    (fun z u _ => by simpa using hC z u)
  have d := k.damp_loft (-scale s.N)
  unfold damp at d
  simp only [Complex.ofReal_neg,neg_neg] at d
  exact d

def W := kindle 2 s.j s.loom

lemma W_smooth : ContDiff ℝ ∞ s.W :=
  (s.loom_loft (by norm_num)).smooth (by norm_num)

lemma W_any (hx : 0 < x) : s.W = kindle x s.j s.loom := by
  rcases le_total x 2 with h|h
  · exact ((s.loom_loft (by linarith)).slide hx h).symm
  · exact (s.loom_loft (by norm_num)).slide (by norm_num) h

lemma W_decay (hx : 0 < x) (k : ℕ) :
    ∃ C, ∀ t, Tab (iteratedDeriv k s.W t) (C - x*t) := by
  rw [s.W_any hx]
  exact (s.loom_loft (by linarith)).decay hx.ne' s.j k

lemma W_expansion (hx : -1/2 < x) (hn : x < 0) (k : ℕ) :
    ∃ C, ∀ t, Tab (iteratedDeriv k (s.W - dawn s.j s.loom) t) (C - x*t) := by
  rw [W,(s.loom_loft hx).cross hn (by norm_num) s.cases_j]
  exact (s.loom_loft hx).decay hn.ne s.j k

private lemma linear (m c : ℂ) (k : ℕ) :
    ∃ C, ∀ t, Tab (iteratedDeriv k (fun x : ℝ => m * (-(x : ℂ)) + c) t) (C + wind t) := by
  cases k with
  | zero =>
      rw [iteratedDeriv_zero]
      refine ⟨‖m‖+‖c‖,fun t => tab_of_mul ?_⟩
      rw [exp_wind]
      apply (norm_add_le _ _).trans
      rw [norm_mul,norm_neg,Complex.norm_real,Real.norm_eq_abs]
      nlinarith [norm_nonneg m,norm_nonneg c,abs_nonneg t]
  | succ k =>
      rw [iteratedDeriv_succ', show
        deriv (fun x : ℝ => m * (-(x : ℂ)) + c) = fun _ => m * (-Complex.ofRealCLM 1)
        from funext fun _ => ((Complex.ofRealCLM.hasDerivAt.neg.const_mul m).add_const c).deriv]
      simp only [iteratedDeriv_const]
      exact ⟨_,fun _ => (tab_self _).mono (le_add_of_nonneg_right (wind_nonneg _))⟩

lemma W_log (k : ℕ) : ∃ C, ∀ t, Tab (iteratedDeriv k s.W t) (C + wind t) := by
  have a : ∃ C, ∀ t, Tab (iteratedDeriv k (dawn s.j s.loom) t) (C + wind t) := by
    rcases s.cases_j with hj|hj
    · rw [hj, show dawn 0 s.loom = fun t : ℝ => (0 : ℂ) * (-(t : ℂ)) + s.loom 0 from
        funext fun _ => by simp [dawn]]
      exact linear ..
    · unfold dawn
      simp only [hj,pow_one]
      exact linear ..
  obtain ⟨C,c⟩ := a
  obtain ⟨D,d⟩ := s.W_expansion (x := -0.1) (by norm_num) (by norm_num) k
  obtain ⟨E,e⟩ := s.W_decay zero_lt_one k
  refine ⟨max E (Real.log 2 + max C D),fun t => ?_⟩
  rcases le_total 0 t with p|p
  · exact (e t).mono ((show E - 1*t ≤ E + wind t by linarith [wind_nonneg t]).trans (by gcongr; simp))
  have ds : ContDiff ℝ ∞ (dawn s.j s.loom) := by
    unfold dawn
    change ContDiff ℝ ∞ (fun t : ℝ => s.loom 0 * (-Complex.ofRealCLM t)^s.j + _)
    fun_prop
  have u := d t
  rw [iteratedDeriv_sub ((contDiff_infty.mp s.W_smooth k).contDiffAt)
    ((contDiff_infty.mp ds k).contDiffAt)] at u
  have v := (u.mono (show D - -0.1*t ≤ max C D + wind t by
    linarith [le_max_right C D,wind_nonneg t])).add
      ((c t).mono (by linarith [le_max_left C D]))
  rw [sub_add_cancel,← add_assoc] at v
  exact v.mono (by gcongr; simp)

lemma W_cost (hx : 0 < x) : ∃ C, ∀ t, Tab (s.W t) (C - x*t) := by
  simpa only [iteratedDeriv_zero] using s.W_decay hx 0

lemma W_line (hx : 0 < x) (t : ℝ) :
    Line x (pole s.j (damp s.loom t)) (s.W t) := by
  rw [s.W_any hx]
  exact (s.loom_loft (by linarith)).line hx.ne' t

end Setup
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.TwistMoment

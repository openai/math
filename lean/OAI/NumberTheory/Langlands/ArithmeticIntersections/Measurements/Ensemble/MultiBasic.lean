module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Ensemble.Multi
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Slab
import OAI.NumberTheory.Langlands.Tensor.Support

/-!
# Box supports
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements

open Classical Filter MeasureTheory Reading Tensor
open scoped ENNReal RealInnerProductSpace

namespace Ensemble

variable {p : ℕ} [Fact p.Prime] {ι X : Type}
variable {b : Pack p ι X} {s : Finset Plane} {P Q : Pattern p ι} {t : ℝ}

lemma site_axis {N : Type} (a : Apt N) (t : ℝ) : a.site (axis t) = (0,t) := by
  simp [Apt.site, axis]

lemma atTime_sub {N : Type} (a : Apt N) (t) (v : Plane) :
    a.atTime t (v - axis t) = a.site v := by
  simp [Apt.atTime, Apt.site, axis]

lemma inner_axis (t) (q : Plane) : ⟪axis t,q⟫ = t*q.im := by
  simp [Complex.inner, axis, mul_comm]

lemma continuous_g (s) (t) : Continuous (g s t) :=
  (continuous_suppFun s).sub (by fun_prop)

lemma inner_le {v} (hv : v ∈ s) (t) (q : Plane) :
    ⟪v - axis t,q⟫ ≤ g s t q := by
  rw [inner_sub_left, inner_axis, g, real_inner_comm]
  gcongr
  exact le_suppFun hv _

lemma g_nonneg (h : axis t ∈ s) (q) : 0 ≤ g s t q := by
  simpa using inner_le h t q

lemma g_mono (hs : s.Nonempty) {s'} (h : s ⊆ s') (t q) :
    g s t q ≤ g s' t q :=
  sub_le_sub (suppFun_mono hs h _) le_rfl

lemma g_attain (hs : s.Nonempty) (t q) :
    ∃ v ∈ s, g s t q = ⟪v - axis t,q⟫ := by
  obtain ⟨v,hv,e⟩ := suppFun_attain hs q
  exact ⟨v,hv, by rw [g,e,inner_sub_left,inner_axis,real_inner_comm]⟩

namespace Pack
variable (b)

lemma open_shell : IsOpen b.shell := isOpen_slab

lemma ae_shell : ∀ᵐ q ∂b.μ, q ∈ b.shell := ae_restrict_mem b.open_shell.measurableSet

lemma integrable_im (t : ℝ) : Integrable (fun q : Plane => t*q.im) b.μ := by
  simp_rw [← inner_axis]
  exact integrableOn_inner_slab b.hu b.ha _

lemma integrable_g (s t) : Integrable (g s t) b.μ :=
  (integrableOn_supp_slab b.hu b.ha s).integrable.sub (b.integrable_im _)

lemma integral_g (s t) : ∫ q, g s t q ∂b.μ = Real.log p * meanWidth s := by
  have hp : b.a ≤ p*b.a := le_mul_of_one_le_left b.ha.le
    (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)
  unfold g μ shell
  simp_rw [← inner_axis]
  rw [integral_sub (integrableOn_supp_slab b.hu b.ha _)
      (integrableOn_inner_slab b.hu b.ha _),
    integral_slab_supp b.hu b.ha hp, integral_slab_inner b.hu b.ha hp,
    sub_zero, mul_div_cancel_right₀ _ b.ha.ne']

def rate (i : ι) := Real.log (b.B i) / Real.log p

lemma log_pos : 0 < Real.log p :=
  Real.log_pos (by exact_mod_cast (Fact.out : p.Prime).one_lt)

lemma rate_nonneg (i) : 0 ≤ b.rate i :=
  div_nonneg (Real.log_nonneg (by exact_mod_cast b.pos i)) log_pos.le

lemma η_nonneg [Finite ι] : 0 ≤ b.η := by
  let _ := Fintype.ofFinite ι
  rw [η,finsum_eq_sum_of_fintype]
  exact Finset.sum_nonneg (fun i _ => b.rate_nonneg i)

def size (i : ι) := p^b.m * b.B i

lemma size_pos (i) : 0 < b.size i :=
  mul_pos (pow_pos (Fact.out : p.Prime).pos _) (b.pos _)

lemma size_rate (i) : Real.log (b.size i) / Real.log p = b.rate i + b.m := by
  rw [size,rate,Nat.cast_mul,Nat.cast_pow,
    Real.log_mul (pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero))
      (by exact_mod_cast (b.pos i).ne'),
    Real.log_pow,add_div,mul_div_cancel_right₀ _ log_pos.ne',add_comm]

def dm : ℝ := Nat.card ι * b.m

lemma dm_nonneg : 0 ≤ b.dm := by unfold dm; positivity

lemma add_dm [Finite ι] : b.η + b.dm = Real.log (Nat.card X) / Real.log p := by
  let _ := Fintype.ofFinite ι
  rw [b.card,finprod_eq_prod_of_fintype]
  change _ = Real.log ↑(∏ i, b.size i) / _
  rw [Nat.cast_prod,Real.log_prod (fun i _ => by exact_mod_cast (b.size_pos i).ne'),
    Finset.sum_div]
  simp_rw [b.size_rate]
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
    dm,η,finsum_eq_sum_of_fintype,Nat.card_eq_fintype_card]
  rfl

lemma valid_basic [Finite ι] [ProfileAPI] (i) : (b.basic i).Valid :=
  valid_branch ..

end Pack

variable [Finite ι]

namespace Admissible

variable {l : Line p ι}

lemma mono (h : Admissible b s l) {s'} (hs : s ⊆ s') :
    Admissible b s' l where
  allowed := h.allowed
  site := hs h.site
  lsc := h.lsc
  finite := h.finite
  off := h.off.mono fun _ hq hn => (hq hn).trans
    (ENNReal.ofReal_le_ofReal (g_mono ⟨_,h.site⟩ hs _ _))

lemma ae_lt (h : Admissible b s l) : ∀ᵐ q ∂b.μ, l.f q < ∞ :=
  ae_lt_top h.lsc.measurable h.finite.ne

lemma measurable_d (h : Admissible b s l) (t) : Measurable (l.d t) :=
  h.lsc.measurable.ennreal_toReal.add (by fun_prop)

lemma integrable_d (h : Admissible b s l) (t) : Integrable (l.d t) b.μ :=
  (integrable_toReal_of_lintegral_ne_top h.lsc.measurable.aemeasurable h.finite.ne).add
    (b.integrable_im _)

end Admissible

namespace Pattern

lemma Valid.nonempty (h : P.Valid b t) : P.sites.Nonempty := ⟨_,h.center⟩

lemma Valid.read [ProfileAPI] (h : P.Valid b t) : ∀ i, (P.read b i).Valid
  | .inl i => b.valid_basic i
  | .inr l => (h.rows _ l.2).allowed.1

lemma Valid.measurable_levels (h : P.Valid b t) : Measurable (P.levels t) := by
  refine Measurable.of_eval ?_
  rintro (i | l)
  · exact (continuous_g _ _).measurable
  · exact (h.rows _ l.2).measurable_d t

lemma mem_joint (P : Pattern p ι) (t q) (x) :
    x ∈ P.joint b t q ↔
    (∀ i, x ∈ (b.basic i).ball (g P.sites t q)) ∧
      ∀ l ∈ P.rows, x ∈ l.read.ball (l.d t q) := by
  simp [joint,balls,read,levels,Index]

lemma Valid.joint_anti [ProfileAPI] (h : P.Valid b t) (hle : P ≤ Q) (q) :
    Q.joint b t q ≤ P.joint b t q := by
  intro x
  rw [mem_joint,mem_joint]
  exact fun hx => ⟨fun i => (b.valid_basic i).anti (g_mono h.nonempty hle.1 _ _) (hx.1 i),
    fun l hl => hx.2 l (hle.2 hl)⟩

end Pattern

end Ensemble

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements

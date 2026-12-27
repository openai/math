module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.CFT.Scaling
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Frob
public import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne
public import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Euler.Analytic

/-!
# Finite order characters of the idele class group

And their Euler product and completion parameters.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.CFT

open Topology Filter RestrictedProduct

open Common
open scoped ComplexConjugate

structure Ray (K : Type) [Field K] [NumberField K] [Places K] where
  χ : Classes K →* ℂ
  small : ∀ᶠ x in 𝓝 1, χ x = 1
  finite : ∃ n : ℕ, 0 < n ∧ ∀ x, χ x ^ n = 1

variable {K : Type} [Field K] [NumberField K] [Places K]

namespace Ray
variable (m : Ray K)

instance : One (Ray K) := ⟨⟨1,Eventually.of_forall (fun _ => rfl), 1, Nat.one_pos,
  fun _ => one_pow _⟩⟩

@[simp] lemma one_χ : (1 : Ray K).χ = 1 := rfl

lemma norm_χ (x) : ‖m.χ x‖ = 1 := by
  obtain ⟨n,p,h⟩ := m.finite
  exact (pow_left_inj₀ (norm_nonneg _) zero_le_one p.ne').mp (by rw [← norm_pow,h,norm_one,one_pow])

lemma cont : Continuous m.χ := by
  refine continuous_iff_continuousAt.mpr (fun x => tendsto_const_nhds.congr' ?_)
  have t : Tendsto (fun y => y/x) (𝓝 x) (𝓝 1) := by simpa using (tendsto_id (α:=Classes K) (x:=𝓝 x)).div_const x
  filter_upwards [t.eventually m.small] with y h
  exact (congrArg m.χ (div_mul_cancel y x)).symm.trans (by rw [map_mul,h,one_mul]) |>.symm

def atV (v : Place K) : v.Completionˣ →* ℂ := m.χ.comp (q.comp (inject v))

lemma norm_at (v) (x) : ‖m.atV v x‖ = 1 := m.norm_χ _

lemma cont_at (v) : Continuous (m.atV v) :=
  m.cont.comp (open_q.continuous.comp (continuous_inject _))

lemma small_at (v) : ∀ᶠ x in 𝓝 1, m.atV v x = 1 := by
  have t : Tendsto (q.comp (inject v)) (𝓝 1) (𝓝 1) := by
    rw [← map_one (q.comp (inject v))]
    exact (open_q.continuous.comp (continuous_inject _)).continuousAt
  exact t.eventually m.small

lemma tail : ∀ᶠ v in cofinite, ∀ x ∈ U v, m.atV v x = 1 := by
  have t : Tendsto (q (K:=K)) (𝓝 1) (𝓝 1) := by
    simpa only [map_one] using open_q.continuous.tendsto (1 : Ide K)
  obtain ⟨B,⟨b,e⟩,h⟩ := (RP.basis U_open _).mem_iff.mp (t.eventually m.small)
  filter_upwards [e] with v hv x hx
  refine h (show inject v x ∈ _ from fun w => ?_)
  by_cases j : w = v
  · subst w; rw [inject_same,hv]; exact hx
  · rw [inject_ne _ _ _ j]
    exact mem_of_mem_nhds (b w)

lemma tail_one (x : Ide K) : Function.HasFiniteMulSupport (fun v => m.atV v (x v)) := by
  change ∀ᶠ v in cofinite, _
  filter_upwards [m.tail,x.2] with v h hx
  exact h _ hx

lemma product (x : Ide K) : ∏ᶠ v, m.atV v (x v) = m.χ (q x) := by
  rw [← tprod_eq_finprod (L:=SummationFilter.unconditional _) (m.tail_one x)]
  exact (((hasProd_inject x).map q open_q.continuous).map _ m.cont).tprod_eq

section finite

variable (v : FPlace K)

def Unr := ∀ x ∈ U (.finite v), m.atV (.finite v) x = 1

lemma unr_tail : ∀ᶠ v in cofinite, m.Unr v :=
  Place.eventually_cofinite_iff.mp m.tail

def Kills (n : ℕ) := ∀ x ∈ U (.finite v),
  ‖(x:v.Completion) - 1‖ ≤ ‖(DVR.π v:v.Completion)‖ ^ n → m.atV (.finite v) x = 1

lemma kills_zero : m.Kills v 0 ↔ m.Unr v := by
  refine ⟨fun h x hx => h x hx ?_, fun h x hx _ => h x hx⟩
  rw [pow_zero]
  exact (O (.finite v)).sub_mem hx.1 (O _).one_mem

lemma kills : ∃ n, m.Kills v n := by
  obtain ⟨S,hS,s⟩ := (Units.isOpenEmbedding_val.isInducing.nhds_eq_comap (1:v.Completionˣ)).ge
    (m.small_at (.finite v))
  obtain ⟨r,hr,b⟩ := Metric.mem_nhds_iff.mp hS
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one hr (DVR.pi_lt v)
  exact ⟨n,fun _ _ h => s (b (Metric.mem_ball.mpr (by rw [dist_eq_norm]; exact h.trans_lt hn)))⟩

open Classical in
def exponent : ℕ := Nat.find (m.kills v)

lemma kills_iff (n) : m.Kills v n ↔ m.exponent v ≤ n := by
  classical
  exact ⟨Nat.find_min' _,fun h x hx e => Nat.find_spec (m.kills v) x hx (e.trans
    (pow_le_pow_of_le_one (norm_nonneg _) (DVR.pi_lt v).le h))⟩

lemma exp_zero : m.exponent v = 0 ↔ m.Unr v := by
  rw [← m.kills_zero,m.kills_iff,Nat.le_zero]

end finite

lemma exp_congr (m' : Ray K) (h : ∀ x, m.χ x = 1 ↔ m'.χ x = 1) (v) :
    m.exponent v = m'.exponent v := by
  have e (n) : m.exponent v ≤ n ↔ m'.exponent v ≤ n := by
    rw [← kills_iff,← kills_iff]
    exact forall_congr' (fun _ => forall_congr' (fun _ => forall_congr' (fun _ => h _)))
  exact le_antisymm ((e _).mpr le_rfl) ((e _).mp le_rfl)

open Polynomial
open Classical in
def euler : Euler (FPlace K) :=
  fun v => if m.Unr v then X - C (m.atV (.finite v) (DVR.π v)) else 1

lemma euler_unr {v} (h : m.Unr v) :
    m.euler v = X - C (m.atV (.finite v) (DVR.π v)) := _root_.ite_eq_left h
lemma euler_ram {v} (h : ¬ m.Unr v) : m.euler v = 1 := _root_.ite_eq_right h

lemma good : m.euler.Good 0 where
  monic v := by unfold euler; split; exact monic_X_sub_C _; exact monic_one
  root_le v x := by
    unfold euler
    split
    · rw [roots_X_sub_C,Multiset.mem_singleton]
      rintro rfl; rw [m.norm_at,Real.rpow_zero]
    · simp
  degree_bdd := ⟨1,fun v => by unfold euler; split <;> simp⟩

lemma tr_unr {v} (h : m.Unr v) (n) :
    m.euler.tr v n = m.atV (.finite v) (DVR.π v) ^ n := by
  rw [Euler.tr,m.euler_unr h,roots_X_sub_C,Multiset.map_singleton,Multiset.sum_singleton]

lemma D_unr {v} (h : m.Unr v) (s) :
    m.euler.D v s = 1 - m.atV (.finite v) (DVR.π v) * (v.q:ℂ)^(-s) := by
  rw [Euler.D,m.euler_unr h,reverse,natDegree_X_sub_C,reflect_sub,reflect_C,
    reflect_one_X,pow_one,eval_sub,eval_one,eval_mul,eval_C,eval_X]
  rfl

lemma D_ram {v} (h : ¬ m.Unr v) (s) : m.euler.D v s = 1 := by
  simp [Euler.D,m.euler_ram h,reverse,reflect_one]

def logConductor : ℝ :=
  Real.log |(NumberField.discr K : ℝ)| + ∑ᶠ v : FPlace K, m.exponent v * Real.log v.q

lemma logConductor_congr (m' : Ray K) (h : ∀ x, m.χ x = 1 ↔ m'.χ x = 1) :
    m.logConductor = m'.logConductor := by
  simp [logConductor,m.exp_congr m' h]

lemma logConductor_one : (1 : Ray K).logConductor = Real.log |(NumberField.discr K : ℝ)| := by
  have h (v) : (1 : Ray K).exponent v = 0 := (exp_zero _ _).mpr (fun _ _ => rfl)
  simp [logConductor,h]

open Classical in
def pos (v : IPlace K) : ℕ :=
  if v.localDegree = 1 ∧ m.atV (.infinite v) (-1) ≠ 1 then 0 else 1

open Classical in
def neg (v : IPlace K) : ℕ :=
  if v.localDegree = 1 ∧ m.atV (.infinite v) (-1) = 1 then 0 else 1

def plus := ∑ᶠ v, m.pos v
def minus := ∑ᶠ v, m.neg v

def factor : Place K → ℂ → ℂ
  | .finite v, s => (m.euler.D v s)⁻¹
  | .infinite v, s => Complex.Gammaℝ s ^ m.pos v * Complex.Gammaℝ (s+1) ^ m.neg v

lemma hasProd_place {G : Type*} [CommMonoid G] [TopologicalSpace G] [ContinuousMul G]
    (f : Place K → G) (a b : G)
    (hi : HasProd (fun v => f (.infinite v)) a)
    (hf : HasProd (fun v => f (.finite v)) b) : HasProd f (a*b) := by
  let e : IPlace K ⊕ FPlace K ≃ Place K :=
    ⟨Sum.elim Place.infinite Place.finite, Place.rec Sum.inr Sum.inl,
      by rintro (_|_) <;> rfl, by rintro (_|_) <;> rfl⟩
  exact e.hasProd_iff.mp (.sum hi hf)

def unscaled (s : ℂ) :=
  Complex.Gammaℝ s ^ m.plus * Complex.Gammaℝ (s+1) ^ m.minus * m.euler.L s

lemma hasProd {s : ℂ} (h : 1 < s.re) :
    HasProd (fun v => m.factor v s) (m.unscaled s) := by
  refine hasProd_place _ _ _ ?_ (m.good.hasProd_L (by simpa))
  let := Fintype.ofFinite (IPlace K)
  simpa only [factor,Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum,plus,minus,
    finsum_eq_sum_of_fintype] using hasProd_fintype (fun v => m.factor (.infinite v) s)

lemma unscaled_ne {s : ℂ} (h : 1 < s.re) : m.unscaled s ≠ 0 :=
  mul_ne_zero (mul_ne_zero
    (pow_ne_zero _ (Complex.Gammaℝ_ne_zero_of_re_pos (by linarith)))
    (pow_ne_zero _ (Complex.Gammaℝ_ne_zero_of_re_pos (by simp; linarith))))
    (m.good.L_ne_zero (by simpa))

def completed (s : ℂ) := Complex.exp (s * m.logConductor / 2) * m.unscaled s

open Classical in
def pole : ℕ := if m.χ = 1 then 1 else 0

/-- Properties of the analytic continuation after clearing poles. -/
structure Continued (f : ℂ → ℂ) : Prop where
  right : ∀ s : ℂ, 1 < s.re → f s = (s * (s-1)) ^ m.pole * m.completed s
  at_one : m.χ = 1 → f 1 ≠ 0
  diff : Differentiable ℂ f
  growth : ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, z.re ∈ Set.Icc (-1) 2 → ‖f z‖ ≤ C * (1 + ‖z‖)^2
  fe : ∃ ε : ℂ, ‖ε‖ = 1 ∧ (m.χ = 1 → ε = 1) ∧
        ∀ z : ℂ, conj (f (1 - conj z)) = ε * f z

end Ray
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.CFT

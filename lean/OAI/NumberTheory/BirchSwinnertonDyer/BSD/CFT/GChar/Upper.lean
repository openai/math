module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.CFT.First
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Degree
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Euler.Analytic
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.CFT.Ray.Tate
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Euler.Induce
import Mathlib.GroupTheory.FiniteAbelian.Duality

/-!
# Second inequality

Euler product comparison, using continuation of finite-order L-functions
at one from Tate. Deduce exact index and Hasse norm in the cyclic case.
-/
@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.CFT

open Topology Filter RestrictedProduct

open Common Finset

namespace GChar

private lemma orth {G : Type} [Group G] [Fintype G] (f : G →* ℂ) (n : ℕ) :
    0 ≤ ∑ x, (f x ^ n).re := by
  by_cases h : ∀ x, f x ^ n = 1
  · simp [h]
  push Not at h
  obtain ⟨x,hx⟩ := h
  have : ∑ y, f y ^ n = 0 := by
    by_contra hz
    apply hx
    rw [← mul_left_inj' hz, mul_sum, one_mul]
    exact Fintype.sum_equiv (Equiv.mulLeft x) _ _ (fun y => by simp [mul_pow])
  rw [← Complex.re_sum, this, Complex.zero_re]

private lemma local_log (a : ℂ) {z : ℝ} (h : ‖a * z‖ < 1) :
    HasSum (fun n : ℕ => (a ^ n).re * z ^ n / n) (Real.log ‖(1 - a * z)⁻¹‖) := by
  simpa [norm_inv, Complex.log_re, mul_pow, ← Complex.ofReal_pow] using
    Complex.hasSum_re (Complex.hasSum_taylorSeries_neg_log h)

private lemma local_le {G : Type} [Group G] [Fintype G] (f : G →* ℂ) {d : ℕ} (p : 0 < d)
    (h : ∀ x, f x ^ d = 1) {z : ℝ} (p0 : 0 < z) (p1 : z < 1) :
    ‖(1 - ((z ^ d : ℝ) : ℂ))⁻¹‖ ^ Fintype.card G ≤
    (∏ x, ‖(1 - f x * z)⁻¹‖) ^ d := by
  have sd : ‖((z ^ d : ℝ):ℂ)‖ < 1 := by
    rwa [Complex.norm_of_nonneg (by positivity), pow_lt_one_iff_of_nonneg p0.le p.ne']
  have sm x : ‖f x * z‖ < 1 := by
    rwa [norm_mul, Complex.norm_of_nonneg p0.le,
      pow_left_inj₀ (norm_nonneg _) zero_le_one p.ne' |>.mp (by rw [← norm_pow, h, norm_one, one_pow]),
      one_mul]
  have pos (w : ℂ) (hw : ‖w‖ < 1) : 0 < ‖(1 - w)⁻¹‖ :=
    norm_pos_iff.mpr (inv_ne_zero (sub_ne_zero.mpr (by rintro rfl; simp at hw)))
  rw [← Real.log_le_log_iff (pow_pos (pos _ sd) _)
      (pow_pos (prod_pos (fun x _ => pos _ (sm x))) _),
    Real.log_pow, Real.log_pow, Real.log_prod (fun x _ => (pos _ (sm x)).ne')]
  have l := local_log 1 (z := z ^ d) (by rwa [one_mul])
  simp only [one_pow, Complex.one_re, one_mul] at l
  refine hasSum_le_inj (d * ·) (mul_right_injective₀ p.ne') ?_ ?_
    (l.mul_left _) ((hasSum_sum (fun x _ => local_log _ (sm x))).mul_left _)
  · intro c _
    rw [← sum_div, ← sum_mul]
    have := orth f c
    positivity
  · intro i
    simp [pow_mul, h]
    apply le_of_eq; field_simp

variable {K : Type} [Field K] [NumberField K] [Places K]
variable {L : Type} [Field L] [NumberField L] [Places L] [Algebra K L]

variable (m : GChar K)

local instance : m.classNorm.Normal := ⟨fun n h g => by rwa [mul_comm g, mul_inv_cancel_right]⟩
/-- Characters of the norm quotient. -/
private abbrev Dual := (Classes K ⧸ m.classNorm) →* ℂˣ

private lemma pos_index : 0 < m.classNorm.index := m.pos.trans_le m.first

private lemma card_dual : Nat.card m.Dual = m.classNorm.index := by
  have : Finite (Classes K ⧸ m.classNorm) := Nat.finite_of_card_ne_zero m.pos_index.ne'
  let : CommGroup (Classes K ⧸ m.classNorm) := { (inferInstance : Group _) with
    mul_comm := fun a b => QuotientGroup.induction_on a fun a =>
      QuotientGroup.induction_on b fun b => congrArg (QuotientGroup.mk' _) (mul_comm a b) }
  exact CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity (Classes K ⧸ m.classNorm) ℂ

private abbrev duals : Fintype m.Dual :=
  haveI : Finite m.Dual := Nat.finite_of_card_ne_zero (m.card_dual ▸ m.pos_index.ne')
  Fintype.ofFinite _

attribute [local instance] duals

variable {m}
private def ray (x : m.Dual) : Ray K where
  χ := (Units.coeHom ℂ).comp (x.comp (QuotientGroup.mk' _))
  small := by
    filter_upwards [m.classNorm_open.mem_nhds m.classNorm.one_mem] with y hy
    simp [(QuotientGroup.eq_one_iff y).mpr hy]
  finite := by
    refine ⟨_, m.pos_index, fun y => ?_⟩
    rw [MonoidHom.comp_apply, MonoidHom.comp_apply, ← map_pow, ← map_pow,
      Subgroup.index, pow_card_eq_one', map_one, map_one]

private lemma kills (x : m.Dual) (v : Place K) {z} (h : z ∈ m.N v) :
    (ray x).atV v z = 1 := by
  have := (QuotientGroup.eq_one_iff _).mpr (m.inject_N v h)
  change ((x ((q (inject v z) : Classes K) : Classes K ⧸ m.classNorm)) : ℂ) = 1
  rw [this, map_one, Units.val_one]

private lemma pole (x : m.Dual) [Decidable (x = 1)] :
    (ray x).pole = if x = 1 then 1 else 0 := by
  have : (ray x).χ = 1 ↔ x = 1 := by
    refine ⟨fun h => ?_, by rintro rfl; rfl⟩
    refine MonoidHom.ext (fun y => Units.ext ?_)
    induction y using QuotientGroup.induction_on with
    | _ y => exact DFunLike.congr_fun h y
  unfold Ray.pole; simp only [this]

variable [IsGalois K L] (t : m.Cuts L)

include t in
private lemma place_le {v : FPlace K} (hv : m.unr v) {s : ℝ} (hs : 1 < s) :
    ‖(((1 : Ray L).euler.induce K).D v s)⁻¹‖ ^ Fintype.card m.Dual ≤
    (∏ x : m.Dual, ‖((ray x).euler.D v s)⁻¹‖) ^ m.order := by
  rw [Euler.D_induce, ← t.degree, ← v.sum_relDegree L, ← prod_inv_distrib, _root_.norm_prod,
    ← prod_pow, ← prod_pow_eq_pow_sum]
  refine Finset.prod_le_prod₀ (fun _ _ => by positivity) ?_
  rintro ⟨w, hw⟩ _
  let d := (m.atV (.finite v)).order
  let : NormedAlgebra (Place.finite v).Completion (Place.finite w).Completion := w.completionAlg hw
  have ed : w.relDegree K = d := t.relDegree (w.isCompletionTower hw)
  dsimp only
  rw [ed]
  let f : m.Dual →* ℂ := {
    toFun := fun x => (ray x).atV (.finite v) (DVR.π v)
    map_one' := rfl
    map_mul' := fun _ _ => rfl }
  have hf (x) : f x ^ d = 1 := by
    change (ray x).atV _ _ ^ _ = _
    rw [← map_pow]
    exact kills x _ ((m.atV _).pow_norm _)
  have hx (x : m.Dual) : (ray x).Unr v := fun _ h => kills x _ (m.U_le_N hv h)
  let z := (v.q:ℝ)^(-s)
  have q0 : 0 < (v.q:ℝ) := Euler.q_pos v
  have cp (n : ℕ) : (n:ℂ)^(-(s:ℂ)) = (((n:ℝ)^(-s) : ℝ):ℂ) := by
    rw [Complex.ofReal_cpow (by positivity), Complex.ofReal_natCast, Complex.ofReal_neg]
  have cw : (w.q:ℝ)^(-s) = z^d := by
    rw [t.q hv hw, Nat.cast_pow, ← Real.rpow_natCast_mul q0.le, mul_comm, Real.rpow_mul_natCast q0.le]
  have hw1 : (1 : Ray L).atV (.finite w) (DVR.π w) = 1 := rfl
  simp only [Ray.D_unr _ (hx _), Ray.D_unr (1 : Ray L) (v := w) (fun _ _ => rfl),
    cp, hw1, one_mul, cw]
  exact local_le f (m.atV _).pos hf (Real.rpow_pos_of_pos q0 _)
    (Real.rpow_lt_one_of_one_lt_of_neg (Euler.one_lt_q v) (by linarith))

private def incomplete (E : Euler (FPlace K)) (S : Finset (FPlace K)) (s : ℝ) : ℝ :=
  ‖(E.without S).L s‖

include t in
private lemma comparison {S : Finset (FPlace K)} (h : ∀ v ∉ S, m.unr v)
    {s : ℝ} (hs : 1 < s) :
    incomplete ((1 : Ray L).euler.induce K) S s ^ Fintype.card m.Dual ≤
    (∏ x : m.Dual, incomplete (ray x).euler S s) ^ m.order := by
  classical
  have prod {E : Euler (FPlace K)} (g : E.Good 0) :
      HasProd (fun v => ‖((E.without S).D v s)⁻¹‖) (incomplete E S s) :=
    ((g.without _).hasProd_L (by simpa)).map normHom continuous_norm
  refine le_of_tendsto_of_tendsto' ((prod ((1 : Ray L).good.induce K)).pow _)
    ((hasProd_prod (fun x _ => prod (ray x).good)).pow _) (fun _ => ?_)
  refine Finset.prod_le_prod₀ (fun _ _ => by positivity) (fun v _ => ?_)
  by_cases hv : v ∈ S
  · simp [Euler.D_without, hv]
  · simp only [Euler.D_without, mem_coe, hv, _root_.ite_false]
    exact place_le t (h _ hv) hs

private def c (s : ℝ) := ‖(s : ℂ) * (s - 1)‖

omit [Algebra K L] [IsGalois K L] in
private lemma lead (M : Ray L) {E : Euler (FPlace K)} (g : E.Good 0)
    (h : ∀ s : ℂ, 0 + 1 < s.re → E.L s = M.euler.L s) (S : Finset (FPlace K)) :
    ∃ a, Tendsto (fun s => c s ^ M.pole * incomplete E S s) (𝓝[>] 1) (𝓝 a) ∧
      (M.χ = 1 → 0 < a) := by
  obtain ⟨f, hf⟩ := M.continuation
  let F (s : ℂ) := f s * E.DS S s * Complex.exp (-(s * M.logConductor / 2)) *
    ((Complex.Gammaℝ s)⁻¹ ^ M.plus * (Complex.Gammaℝ (s+1))⁻¹ ^ M.minus)
  have ct : ContinuousAt F 1 := by
    have := Complex.differentiable_Gammaℝ_inv.continuous
    refine (((hf.diff.continuous.continuousAt.mul
      (E.analyticAt_DS S _).continuousAt).mul (by fun_prop)).mul ?_)
    exact (this.continuousAt.pow _).mul ((this.continuousAt.comp (by fun_prop)).pow _)
  refine ⟨‖F 1‖, ?_, ?_⟩
  · have t0 : Tendsto (fun s : ℝ => (s:ℂ)) (𝓝[>] 1) (𝓝 1) :=
      Complex.ofReal_one ▸ Complex.continuous_ofReal.continuousAt.continuousWithinAt
    apply ((ct.tendsto.comp t0).norm).congr'
    filter_upwards [self_mem_nhdsWithin] with s hs
    change 1 < s at hs
    have hs' : 0 + 1 < (s:ℂ).re := by simpa
    rw [c, incomplete, ← norm_pow, ← norm_mul, g.L_without hs', h _ hs']
    apply congrArg
    simp only [Function.comp_apply, F, hf.right _ (show 1 < (s:ℂ).re from hs),
      Ray.completed, Ray.unscaled, Complex.exp_neg, inv_pow]
    have g0 : Complex.Gammaℝ s ≠ 0 := Complex.Gammaℝ_ne_zero_of_re_pos (by linarith)
    have g1 : Complex.Gammaℝ (s+1) ≠ 0 := Complex.Gammaℝ_ne_zero_of_re_pos (by simp; linarith)
    field_simp
  · intro hm
    exact norm_pos_iff.mpr (mul_ne_zero
      (mul_ne_zero (mul_ne_zero (hf.at_one hm) (g.DS_ne_zero (by simp) S)) (Complex.exp_ne_zero _))
      (mul_ne_zero
        (pow_ne_zero _ (inv_ne_zero (Complex.Gammaℝ_ne_zero_of_re_pos (by simp))))
        (pow_ne_zero _ (inv_ne_zero (Complex.Gammaℝ_ne_zero_of_re_pos (by simp))))))

variable (m)

theorem classNorm_index : m.classNorm.index = m.order := by
  classical
  refine le_antisymm ?_ m.first
  rw [← m.card_dual, Nat.card_eq_fintype_card]
  by_contra! lt
  apply m.with_extension
  intro L _ _ _ _ _ t
  have fin : {v | ¬ m.unr v}.Finite := m.tail
  let S := fin.toFinset
  have h : ∀ v ∉ S, m.unr v := by simp [S]
  obtain ⟨a, la, pa⟩ := lead (1 : Ray L) ((1 : Ray L).good.induce K)
    (fun s => (1 : Ray L).good.L_induce K) S
  choose b lb _ using fun x : m.Dual => lead (ray x) (ray x).good (fun _ _ => rfl) S
  have lc : Tendsto c (𝓝[>] 1) (𝓝 0) := by
    rw [← show c 1 = 0 by simp [c]]
    exact (show Continuous c by unfold c; fun_prop).continuousAt.continuousWithinAt
  apply not_le.mpr (pow_pos (pa rfl) (Fintype.card m.Dual))
  have rhs := (lc.pow (Fintype.card m.Dual - m.order)).mul
    ((tendsto_finsetProd univ (fun x _ => lb x)).pow m.order)
  rw [zero_pow (Nat.sub_pos_of_lt lt).ne', zero_mul] at rhs
  refine le_of_tendsto_of_tendsto (la.pow _) rhs ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have sum : ∑ x : m.Dual, (ray x).pole = 1 := by simp [pole]
  rw [show (1 : Ray L).pole = 1 by simp [Ray.pole], pow_one, mul_pow,
    prod_mul_distrib, prod_pow_eq_pow_sum, sum, pow_one, mul_pow,
    ← mul_assoc, ← pow_add, Nat.sub_add_cancel lt.le]
  exact mul_le_mul_of_nonneg_left (comparison t h hs) (pow_nonneg (norm_nonneg _) _)

theorem hasse (x : Kˣ) : x ∈ m.norms ↔ ∀ v, atPlace v x ∈ m.N v :=
  m.hasse_of_upper m.classNorm_index.le x

end GChar
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.CFT

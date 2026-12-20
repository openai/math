module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.SelmerFiltrations.Package
public import OAI.AlgebraicGeometry.FunctionFieldBSD.NeronModels.Spec
import OAI.AlgebraicGeometry.FunctionFieldBSD.SelmerFiltrations.Volume
import OAI.AlgebraicGeometry.FunctionFieldBSD.SelmerFiltrations.Sound
import OAI.AlgebraicGeometry.FunctionFieldBSD.SelmerFiltrations.Global
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-! # Package of deep Selmer properties -/

open Filter AddCommGroup

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Depth

variable {p : ℕ} [Fact p.Prime]

lemma room (C c N : ℕ) (hC : 0 < C) :
    ∀ᶠ m : ℕ in atTop, 3*c < C*m^2 ∧
      ∃ r, r+N ≤ m.sqrt ∧ C*m^2+c ≤ 2^r := by
  let K := (C+c) * 2^(N+1)
  have ev : ∀ᶠ n : ℕ in atTop, K * n^4 ≤ 2^n := by
    filter_upwards [((isLittleO_pow_const_const_pow_of_one_lt (R := ℝ) 4
      (by norm_num : (1:ℝ) < 2)).const_mul_left (K : ℝ)).eventuallyLE] with n h
    rw [Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (by positivity)] at h
    exact_mod_cast h
  obtain ⟨n,hn⟩ := eventually_atTop.mp ev
  filter_upwards [eventually_gt_atTop (3*c), eventually_ge_atTop ((n+N)^2)] with m hm h
  have hs : n+N ≤ m.sqrt := Nat.le_sqrt'.mpr h
  refine ⟨hm.trans_le ((Nat.le_self_pow (by decide : 2 ≠ 0) _).trans
    (Nat.le_mul_of_pos_left _ hC)),m.sqrt-N,by omega,?_⟩
  apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < 2^(N+1))
  rw [← pow_add,show m.sqrt-N+(N+1) = m.sqrt.succ by omega]
  refine le_trans ?_ (hn _ (by omega))
  have m2 := Nat.lt_succ_sqrt' m
  unfold K
  rw [mul_right_comm (C+c),add_mul C,show 4=2*2 from rfl,pow_mul]
  gcongr
  exact Nat.le_mul_of_pos_right _ (by positivity)

lemma kill {ℓ : ℕ} [Fact ℓ.Prime] {X : Type} [AddCommGroup X] {x : X}
    (hx : x ∈ primaryComponent X ℓ)
    {r N m : ℕ} (hN : N ≠ 0) (h : (p^r * N) • x = 0) (le : r + padicValNat ℓ N ≤ m) :
    ℓ ^ m • x = 0 := by
  have pn : p ^ r ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  have e : padicValNat ℓ (p ^ r) ≤ r := by
    by_cases eq : ℓ = p
    · rw [eq,padicValNat.prime_pow]
    · rw [padicValNat.pow,padicValNat.eq_zero_of_not_dvd, mul_zero]
      · exact Nat.zero_le _
      · exact mt (Nat.prime_dvd_prime_iff_eq Fact.out Fact.out).mp eq
  obtain ⟨a,ha⟩ := mem_primaryComponent_iff_addOrderOf.mp hx
  rw [← addOrderOf_dvd_iff_nsmul_eq_zero,ha] at h ⊢
  rw [padicValNat_dvd_iff_le (mul_ne_zero pn hN), padicValNat.mul pn hN] at h
  exact pow_dvd_pow _ (by omega)

attribute [local instance] Family.depth_sep

lemma killed_end [Neron] (f : Family (Line.win p)) {d : ℕ} (b : f.A.TanBasis (Fin d))
    (ℓ : ℕ) [Fact ℓ.Prime] (C : ℕ) (hC : 0 < C) (v : Bool) :
    ∀ᶠ m : ℕ in atTop, ∀ x ∈ primaryComponent (f.deep b (C*m^2)).Q ℓ,
      ℓ ^ m.sqrt • x v = 0 := by
  let U := level f.N.G (ar p v).s
  let N := (U 1).index
  filter_upwards [room C (f.slack b v) (padicValNat ℓ N) hC] with m h x hx
  obtain ⟨hj,r,hs,hr⟩ := h
  obtain ⟨i,hi⟩ := hx
  refine kill (p := p) ⟨i,congrFun hi v⟩ (level_finite zero_lt_one) ?_ hs
  obtain ⟨y,hy⟩ := QuotientAddGroup.mk'_surjective _ (x v)
  rw [← hy, ← map_nsmul]
  obtain ⟨z,rfl⟩ := (f.along_ar v).surjective y
  rw [← map_nsmul]
  refine (QuotientAddGroup.eq_zero_iff _).mpr ⟨_,
    (f.slack_spec b v).1.level_le_cell hj (level_dec hr ?_), rfl⟩
  clear hs hr
  induction r with
  | zero =>
    rw [pow_zero,pow_zero,one_mul]
    exact (U 1).nsmul_index_mem z
  | succ r ih =>
    rw [pow_succ' p,mul_assoc,mul_smul,pow_succ' 2,two_mul]
    exact level_double (by positivity) ih p (ZMod.natCast_self p)

public instance [Neron] : Package where
  eventual f _ b fg := by
    filter_upwards [f.deep_volume b, f.deep_torsFree b fg,
      eventually_all.mpr (fun v => eventually_gt_atTop (3*f.slack b v))] with j vol tor hj
    exact ⟨f.deep_sound b hj,f.deep_near b hj,tor,vol.1,vol.2,
      fun v => f.deep_geo_bij b v (hj v)⟩
  kills f _ b ℓ _ C hC := by
    filter_upwards [eventually_all.mpr (killed_end f b ℓ C hC)] with m h x hx
    exact funext fun v => h v x hx

end OAI.AlgebraicGeometry.FunctionFieldBSD.Depth

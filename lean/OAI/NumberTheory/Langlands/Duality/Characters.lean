module

public import OAI.NumberTheory.Langlands.QZ
public import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.NumberTheory.Padics.ProperSpace

/-! Additive characters of ℚp into ℚ/ℤ and other targets, with open kernel. -/

public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.Duality

open Filter Topology

variable {p : ℕ} [Fact p.Prime] {A : Type} [AddCommGroup A]


theorem tendsto_p : Tendsto (fun n : ℕ => (p : ℚ_[p])^n) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simp only [norm_pow]
  apply tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _)
  rw [Padic.norm_p]
  exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt)

theorem small_p (x : ℚ_[p]) : ∀ᶠ n : ℕ in atTop, ‖(p : ℚ_[p])^n * x‖ ≤ 1 := by
  have t := tendsto_p.mul_const x
  rw [zero_mul] at t
  simpa [mem_closedBall_zero_iff] using
    t.eventually (Metric.closedBall_mem_nhds _ one_pos)

variable (p)

@[expose] def gen (n : ℕ) : ℚ_[p] := ((p : ℚ_[p])^n)⁻¹

theorem gen_succ (n : ℕ) : p • gen p (n+1) = gen p n := by
  unfold gen
  rw [nsmul_eq_mul, pow_succ, mul_inv_rev, ← mul_assoc, mul_inv_cancel₀, one_mul]
  exact_mod_cast (Fact.out : p.Prime).ne_zero

variable {p}

theorem exists_gen_mul (x : ℚ_[p]) :
    ∀ᶠ n in atTop, ∃ y : ℤ_[p], x = gen p n * y := by
  filter_upwards [small_p x] with n hn
  exact ⟨⟨_,hn⟩, (inv_mul_cancel_left₀ (pow_ne_zero _ (by simp [NeZero.ne p])) _).symm⟩

theorem norm_gen_mul (n : ℕ) (x : ℤ_[p]) :
    ‖gen p n * (x : ℚ_[p])‖ ≤ 1 ↔ PadicInt.toZModPow n x = 0 := by
  rw [← RingHom.mem_ker, PadicInt.ker_toZModPow, ← PadicInt.norm_le_pow_iff_mem_span_pow]
  have : 0 < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  rw [norm_mul, gen, norm_inv, norm_pow, Padic.norm_p,
    inv_mul_le_iff₀ (by positivity), mul_one, zpow_neg, zpow_natCast, inv_pow]
  rfl

theorem approx_gen_mul (n : ℕ) (x : ℤ_[p]) (k : ℤ) :
    ‖gen p n * (x : ℚ_[p]) - k • gen p n‖ ≤ 1 ↔ PadicInt.toZModPow n x = k := by
  rw [zsmul_eq_mul, mul_comm (k : ℚ_[p]), ← mul_sub,
    show (x : ℚ_[p]) - k = ↑(x - k) from by simp, norm_gen_mul,
    map_sub, map_intCast, sub_eq_zero]

theorem approx_gen (x : ℚ_[p]) : ∃ n, ∃ k : ℤ, ‖x - k • gen p n‖ ≤ 1 := by
  obtain ⟨n,y,rfl⟩ := (exists_gen_mul x).exists
  obtain ⟨k,hk⟩ := ZMod.intCast_surjective (PadicInt.toZModPow n y)
  exact ⟨n,k,(approx_gen_mul ..).mpr hk.symm⟩

theorem char_ext (f g : ℚ_[p] →+ A)
    (small : ∀ x, ‖x‖ ≤ 1 → f x = g x)
    (h : ∀ n, f (gen p n) = g (gen p n)) : f = g := by
  ext x
  obtain ⟨n,k,hk⟩ := approx_gen x
  simpa only [map_sub, map_zsmul, h, sub_left_inj] using small _ hk

theorem char_zp (f : ℚ_[p] →+ A) (small : ∀ x, ‖x‖ ≤ 1 → f x = 0)
    (n : ℕ) (x : ℤ_[p]) :
    f (gen p n * x) = (PadicInt.toZModPow n x).val • f (gen p n) := by
  have h := small _ ((approx_gen_mul n x ↑(PadicInt.toZModPow n x).val).mpr (by simp))
  simpa only [map_sub, map_nsmul, natCast_zsmul, sub_eq_zero] using h

theorem exists_char (z : ℕ → A)
    (step : ∀ n, p • z (n+1) = z n) (ord : ∀ n, addOrderOf (z n) = p ^ n) :
    ∃ f : ℚ_[p] →+ A, (∀ n, f (gen p n) = z n) ∧ ∀ x, f x = 0 ↔ ‖x‖ ≤ 1 := by
  let R x y n := ∃ k : ℤ, ‖x - k • gen p n‖ ≤ 1 ∧ k • z n = y
  have mono (x y) : Monotone (R x y) := by
    apply monotone_nat_of_le_succ
    rintro n ⟨k,h,e⟩
    refine ⟨k*p, ?_⟩
    rw [mul_smul, natCast_zsmul, gen_succ, mul_smul, natCast_zsmul, step]
    exact ⟨h,e⟩
  have normadd {x y : ℚ_[p]} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : ‖x + y‖ ≤ 1 :=
    (Padic.nonarchimedean _ _).trans (max_le hx hy)
  let S x y := ∃ n, R x y n
  have sub {x x' y y'} (h : S x y) (h' : S x' y') : S (x-x') (y-y') := by
    obtain ⟨n,h⟩ := h
    obtain ⟨m,h'⟩ := h'
    obtain ⟨k,h1,rfl⟩ := mono _ _ (le_max_left n m) h
    obtain ⟨l,h2,rfl⟩ := mono _ _ (le_max_right n m) h'
    refine ⟨_,k-l,?_, sub_smul ..⟩
    rw [sub_smul, sub_sub_sub_comm, sub_eq_add_neg (x-_)]
    exact normadd h1 ((norm_neg _).trans_le h2)
  have zero {x y} (h : S x y) : y = 0 ↔ ‖x‖ ≤ 1 := by
    obtain ⟨n,k,h,rfl⟩ := h
    rw [← addOrderOf_dvd_iff_zsmul_eq_zero, ord,
      ← ZMod.intCast_zmod_eq_zero_iff_dvd,
      ← map_intCast (PadicInt.toZModPow n), ← norm_gen_mul, PadicInt.coe_intCast,
      mul_comm, ← zsmul_eq_mul]
    exact ⟨fun h' => by simpa using normadd h h',
      fun hx => by simpa using normadd hx (show ‖-(x - _)‖ ≤ 1 from (norm_neg _).trans_le h)⟩
  choose f hf using show ∀ x, ∃ y, S x y from fun x => by
    obtain ⟨n,k,h⟩ := approx_gen x
    exact ⟨_,n,k,h,rfl⟩
  have eq {x y} (h : S x y) : f x = y :=
    sub_eq_zero.mp ((zero (sub (hf x) h)).mpr (by simp))
  have add x y : f (x+y) = f x + f y := by
    rw [← sub_eq_iff_eq_add]
    exact (by simpa using (eq (sub (hf (x + y)) (hf y))).symm)
  refine ⟨AddMonoidHom.mk' f add, fun n => eq ?_, fun x => zero (hf x)⟩
  exact ⟨n,1,by simp⟩

variable (p)

private theorem exists_fraction :
    ∃ f : ℚ_[p] →+ QZ, (∀ n, f (gen p n) = QZ.frac (p^n)) ∧
      ∀ x, f x = 0 ↔ ‖x‖ ≤ 1 :=
  exists_char _ (fun n => by rw [pow_succ', QZ.nsmul_frac_mul _ _ (NeZero.ne p)])
    (fun n => QZ.addOrderOf_frac _ (pow_ne_zero _ (NeZero.ne p)))

/-- Principal additive character to ℚ/ℤ. -/
def fract : ℚ_[p] →+ QZ := (exists_fraction p).choose

theorem fract_gen (n) : fract p (gen p n) = QZ.frac (p ^ n) :=
  (exists_fraction p).choose_spec.1 n

theorem fract_zero (x) : fract p x = 0 ↔ ‖x‖ ≤ 1 :=
  (exists_fraction p).choose_spec.2 x

variable {p}

theorem fract_inj {a b : ℚ_[p]} (h : ∀ x, fract p (x*a) = fract p (x*b)) :
    a = b := by
  by_contra hn
  obtain ⟨y,hy⟩ := NormedField.exists_lt_norm ℚ_[p] 1
  have := h (y / (a - b))
  rw [← sub_eq_zero, ← map_sub, ← mul_sub, div_mul_cancel₀ _ (sub_ne_zero.mpr hn),
    fract_zero] at this
  exact hy.not_ge this

private theorem principal_small (f : ℚ_[p] →+ QZ)
    (hf : ∀ x, ‖x‖ ≤ 1 → f x = 0) :
    ∃ a : ℚ_[p], ∀ x, fract p (x * a) = f x := by
  let t (n : ℕ) := {a : ℤ_[p] | fract p (gen p n * a) = f (gen p n)}
  have step (n) : t (n+1) ⊆ t n := by
    intro a ha
    simpa only [t, Set.mem_ofPred, ← map_nsmul, ← smul_mul_assoc, gen_succ] using congrArg (p • ·) ha
  have ne (n) : (t n).Nonempty := by
    have hk : p^n • f (gen p n) = 0 := by
      rw [← map_nsmul]
      apply hf
      simp [gen,NeZero.ne p]
    obtain ⟨k,hk⟩ := QZ.eq_zsmul_frac (pow_ne_zero _ (NeZero.ne p)) hk
    refine ⟨k,?_⟩
    simp only [t, Set.mem_ofPred]
    rw [ PadicInt.coe_intCast, mul_comm,
      ← zsmul_eq_mul, map_zsmul, fract_gen, hk]
  have cl n : IsClosed (t n) := by
    obtain ⟨b,hb⟩ := ne n
    rw [show t n = {a : ℤ_[p] | ‖gen p n*a - gen p n*b‖ ≤ 1} from by
      ext a
      change _ = _ ↔ ‖_‖ ≤ _
      rw [← fract_zero, map_sub, hb, sub_eq_zero]]
    exact isClosed_le (by fun_prop) continuous_const
  obtain ⟨a,ha⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    _ step ne (cl 0).isCompact cl
  have e : (fract p).comp (AddMonoidHom.mulRight (a : ℚ_[p])) = f := by
    refine char_ext _ _ (fun x hx => ?_) (Set.mem_iInter.mp ha)
    change fract p (x * _) = _
    rw [hf x hx, fract_zero, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hx).trans a.prop
  exact ⟨a, fun x => DFunLike.congr_fun e x⟩

/-- Open-kernel additive characters of ℚp into ℚ/ℤ are all principal, uniquely. -/
theorem principal (f : ℚ_[p] →+ QZ) (h : ∀ᶠ x in 𝓝 0, f x = 0) :
    ∃! a : ℚ_[p], ∀ x, fract p (x * a) = f x := by
  obtain ⟨r,hr,h⟩ := Metric.mem_nhds_iff.mp h
  obtain ⟨s,hs,hsr⟩ := NormedField.exists_norm_lt ℚ_[p] hr
  let g := f.comp (AddMonoidHom.mulRight s)
  have hg x (hx : ‖x‖ ≤ 1) : g x = 0 := by
    refine @h (x * s) ?_
    rw [mem_ball_zero_iff, norm_mul]
    exact (mul_le_of_le_one_left hs.le hx).trans_lt hsr
  obtain ⟨a,ha⟩ := principal_small g hg
  have e x : fract p (x * (s⁻¹ * a)) = f x := by
    rw [← mul_assoc, ha]
    change f (x * s⁻¹ * s) = _
    rw [inv_mul_cancel_right₀ (norm_pos_iff.mp hs)]
  exact ⟨_,e,fun _ h => fract_inj fun x => (h x).trans (e x).symm⟩

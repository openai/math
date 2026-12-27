module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.TiltModel
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalInt.AdicLocal
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.QuotClosed
import Mathlib.RingTheory.Perfectoid.Untilt

/-!
# Existence of the tilt model

We use Mathlib's PreTilt (perfection of the mod-p quotient) and its
untilt function. We extend the coordinates multiplicatively to the
fraction field, verify that they classify compatible systems and that
the addition is given by the usual limit formula. This gives the
absolute value. Completeness uses stabilization of truncated coordinates;
algebraic closedness uses transfer through the truncated valuation
ring. Galois acts on coordinates.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.TiltImpl
open Filter Topology

variable (p : Nat.Primes)

private abbrev O := LocalInt (Cp p)

private local instance : Fact (¬ IsUnit (p.val : O p)) :=
  ⟨fun h => (LocalInt.norm_p_lt_one (Cp p) p).ne (LocalInt.isUnit_iff.mp h)⟩

private local instance : IsAdicComplete (Ideal.span {(p.val : O p)}) (O p) :=
  LocalInt.isAdicComplete_p (Cp p) p

private abbrev R := PreTilt (O p) p

private abbrev red : O p →+* ModP (O p) p := Ideal.Quotient.mk _

private lemma red_zero (x : O p) :
    red p x = 0 ↔ ‖x.val‖ ≤ ‖(p.val : Cp p)‖ := by
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, LocalInt.dvd_iff]
  rfl

variable {p}

private def q (n : ℕ) : R p →*₀ O p where
  __ := PreTilt.untilt.comp (((frobeniusEquiv (R p) p).symm ^ n).toMonoidHom)
  map_zero' := by
    change PreTilt.untilt (((frobeniusEquiv (R p) p).symm ^ n) 0) = _
    rw [map_zero]
    exact Perfection.teichmuller_zero

private lemma q_apply (x : R p) (n : ℕ) :
    q n x = PreTilt.untilt ((frobeniusEquiv (R p) p).symm^[n] x) := by
  rw [← RingAut.coe_pow]
  rfl

private lemma q_red (x : R p) (n : ℕ) : red p (q n x) = PreTilt.coeff n x := by
  rw [q_apply]
  unfold red
  rw [PreTilt.mk_untilt_eq_coeff_zero, PreTilt.coeff_iterate_frobeniusEquiv_symm, zero_add]

private lemma q_compat (x : R p) (n : ℕ) : q (n+1) x ^ p.val = q n x := by
  rw [q_apply, q_apply, ← map_pow, Function.iterate_succ_apply']
  simp

private lemma q_ext {x y : R p} (h : ∀ n, q n x = q n y) : x = y := by
  apply Perfection.ext
  intro n
  change PreTilt.coeff n x = PreTilt.coeff n y
  rw [← q_red, ← q_red, h]

private lemma move {M : Type*} [Monoid M] (p : Nat.Primes) {f : ℕ → M}
    (h : ∀ i, f (i+1)^p.val = f i) (n m : ℕ) :
    f (n+m) ^ (p.val^m) = f n := by
  induction m with
  | zero => simp
  | succ m ih => rw [← add_assoc, pow_succ', pow_mul, h, ih]

private lemma back {M : Type*} [Monoid M] (p : Nat.Primes) {f : ℕ → M}
    (h : ∀ i, f (i+1)^p.val = f i) (m : ℕ) :
    f m ^ (p.val^m) = f 0 := by simpa using move p h 0 m

private lemma limit_of_red (x : R p) (f : ℕ → O p)
    (hf : ∀ n, red p (f n) = PreTilt.coeff n x) (n : ℕ) :
    Tendsto (fun m : ℕ => (f (n+m)).val ^ (p.val^m)) atTop (𝓝 (q n x).val) := by
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _) ?_
    ((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) (LocalInt.norm_p_lt_one (Cp p) p)).comp
      (tendsto_add_atTop_nat 1)))
  intro m
  rw [← move p (f := fun i => q i x) (q_compat x) n m]
  refine LocalInt.pow_gain (f (n+m)).property (q (n+m) x).property ?_ m
  exact (red_zero _ (_ - _)).mp (by rw [map_sub, hf, q_red, sub_self])

private lemma q_surj (f : ℕ → O p) (hf : ∀ n, f (n+1)^p.val = f n) :
    ∃ x : R p, ∀ n, q n x = f n := by
  let x : R p := ⟨fun n => red p (f n), fun n => by rw [← map_pow, hf]⟩
  refine ⟨x, fun n => Subtype.ext (tendsto_nhds_unique
    (limit_of_red x f (fun _ => rfl) n) ?_)⟩
  exact tendsto_const_nhds.congr (fun m => congrArg Subtype.val (move p hf n m).symm)

private lemma q_zero (n : ℕ) (x : R p) : q n x = 0 ↔ x = 0 := by
  refine ⟨fun h => q_ext (fun m => ?_), fun h => h.symm ▸ map_zero _⟩
  have hmove := back p (f := fun i => q i x) (q_compat x)
  rw [map_zero]
  apply (pow_eq_zero_iff (pow_ne_zero m p.2.ne_zero)).mp
  rw [hmove m, ← hmove n, h, zero_pow (pow_ne_zero _ p.2.ne_zero)]

private local instance : IsDomain (R p) := by
  let : Nontrivial (R p) := CharP.nontrivial_of_char_ne_one p.2.ne_one
  let : NoZeroDivisors (R p) := ⟨fun {x y} h => by
    rw [← q_zero 0, ← q_zero 0 y, ← mul_eq_zero, ← map_mul, h, map_zero]⟩
  exact NoZeroDivisors.to_isDomain _

section frac
variable (p) (F : Type) [Field F] [Algebra (R p) F] [IsFractionRing (R p) F]

private lemma extend (n : ℕ) :
    ∃ f : F →*₀ Cp p, ∀ x : R p, f (algebraMap _ _ x) = (q n x).val := by
  let L := IsLocalization.toLocalizationMap (nonZeroDivisors (R p)) F
  let a : R p →* Cp p := (localSubring _).subtype.toMonoidHom.comp (q n).toMonoidHom
  have h (x : nonZeroDivisors (R p)) : IsUnit (a x.val) :=
    isUnit_iff_ne_zero.mpr (fun he => nonZeroDivisors.ne_zero x.property
      ((q_zero n _).mp (Subtype.ext he)))
  let f := L.lift h
  have hf (x) : f (algebraMap (R p) F x) = (q n x).val := L.lift_eq h x
  exact ⟨{ f with map_zero' := by simpa using hf 0 }, hf⟩

private def c (n : ℕ) : F →*₀ Cp p := (extend p F n).choose

private lemma c_q (n : ℕ) (x : R p) :
    c p F n (algebraMap _ _ x) = (q n x).val := (extend p F n).choose_spec x

private lemma compat (x : F) (n : ℕ) : c p F (n+1) x ^ p.val = c p F n x := by
  obtain ⟨⟨a, b⟩, h⟩ := IsLocalization.surj (nonZeroDivisors (R p)) x
  have hb : algebraMap (R p) F b.val ≠ 0 := (IsLocalization.map_units F b).ne_zero
  replace h : x = algebraMap _ _ a / algebraMap _ _ b.val := (eq_div_iff hb).mpr h
  rw [h, map_div₀, map_div₀, div_pow]
  simp only [c_q]
  congr 1 <;> exact congrArg Subtype.val (q_compat _ _)

private lemma ext_coord {x y : F} (h : ∀ n, c p F n x = c p F n y) : x = y := by
  obtain ⟨a, b, s, ha, hb⟩ := IsLocalization.surj₂ (nonZeroDivisors (R p)) F x y
  apply mul_right_cancel₀ (IsLocalization.map_units F s).ne_zero
  rw [ha, hb]
  refine congrArg _ (q_ext (fun n => Subtype.ext ?_))
  rw [← c_q p F, ← c_q p F, ← ha, ← hb, map_mul, map_mul, h]

private lemma integral_coord (f : ℕ → Cp p) (hf : ∀ n, f (n+1)^p.val = f n)
    (h : ‖f 0‖ ≤ 1) : ∃ x : R p, ∀ n, c p F n (algebraMap _ _ x) = f n := by
  have hn (n) : ‖f n‖ ≤ 1 := by
    rw [← pow_le_one_iff_of_nonneg (norm_nonneg _) (pow_ne_zero n p.2.ne_zero),
      ← norm_pow, back p hf]
    exact h
  obtain ⟨x, hx⟩ := q_surj (fun n => ⟨f n, hn n⟩) (fun n => Subtype.ext (hf n))
  exact ⟨x, fun n => by rw [c_q, hx]⟩

private lemma classify (f : ℕ → Cp p) (hf : ∀ n, f (n+1)^p.val = f n) :
    ∃! x, ∀ n, c p F n x = f n := by
  refine existsUnique_of_exists_of_unique ?_ (fun x y hx hy =>
    ext_coord p F (fun n => (hx n).trans (hy n).symm))
  rcases le_total (‖f 0‖) 1 with h|h
  · obtain ⟨_, hx⟩ := integral_coord p F f hf h
    exact ⟨_, hx⟩
  · obtain ⟨x, hx⟩ := integral_coord p F (fun n => (f n)⁻¹)
      (fun n => by rw [inv_pow, hf]) (by rw [norm_inv]; exact inv_le_one_of_one_le₀ h)
    exact ⟨(algebraMap _ F x)⁻¹, fun n => by rw [map_inv₀, hx, inv_inv]⟩

private lemma c_surj : Function.Surjective (c p F 0) := by
  intro a
  choose root hroot using fun b : Cp p => IsAlgClosed.exists_pow_nat_eq b p.2.pos
  obtain ⟨x, hx, -⟩ := classify p F (fun n => root^[n] a)
    (fun n => by rw [Function.iterate_succ_apply', hroot])
  exact ⟨x, hx 0⟩

private lemma add_spec (x y : F) (n : ℕ) :
    Tendsto (fun m => (c p F (n+m) x + c p F (n+m) y) ^ (p.val^m))
      atTop (𝓝 (c p F n (x+y))) := by
  obtain ⟨a, b, s, ha, hb⟩ := IsLocalization.surj₂ (nonZeroDivisors (R p)) F x y
  let t := algebraMap (R p) F s.val
  have h : c p F n t ≠ 0 := (map_ne_zero _).mpr (IsLocalization.map_units F s).ne_zero
  suffices ht : Tendsto
      (fun m => (c p F (n+m) x + c p F (n+m) y) ^ (p.val^m) * c p F n t)
      atTop (𝓝 (c p F n (x+y) * c p F n t)) by
    simpa [h] using ht.div_const (c p F n t)
  rw [← map_mul, add_mul, ha, hb, ← map_add, c_q _ _ _ (a+b)]
  refine (limit_of_red (a+b) (fun i => q i a + q i b)
    (fun i => by rw [map_add, q_red, q_red, map_add]) n).congr (fun m => ?_)
  rw [← move p (f := fun i => c p F i t) (compat p F t) n m, ← mul_pow, add_mul,
    ← map_mul, ← map_mul, ha, hb, c_q, c_q]
  rfl

private lemma norm_add (x y : F) :
    ‖c p F 0 (x+y)‖ ≤ max ‖c p F 0 x‖ ‖c p F 0 y‖ := by
  refine le_of_tendsto (add_spec p F x y 0).norm (Eventually.of_forall fun m => ?_)
  rw [zero_add, norm_pow]
  refine (pow_le_pow_left₀ (norm_nonneg _) (IsUltrametricDist.norm_add_le_max _ _) _).trans ?_
  have h (z) : ‖c p F m z‖ ^ (p.val^m) = ‖c p F 0 z‖ :=
    (norm_pow ..).symm.trans (congrArg _ (back p (f := fun i => c p F i z) (compat p F z) _))
  rcases max_choice (‖c p F m x‖) (‖c p F m y‖) with he|he
  · rw [he, h]; exact le_max_left ..
  · rw [he, h]; exact le_max_right ..

private def ab : AbsoluteValue F ℝ where
  toFun x := ‖c p F 0 x‖
  map_mul' _ _ := by rw [map_mul, norm_mul]
  add_le' x y := (norm_add p F x y).trans (max_le
    (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _)))
  nonneg' _ := norm_nonneg _
  eq_zero' x := norm_eq_zero.trans (map_eq_zero _)

private lemma g_act (g : Gp p) (x : F) :
    ∃ y, ∀ n, c p F n y = g • c p F n x :=
  (classify p F _ (fun n => by rw [← smul_pow', compat])).exists

private def act (g : Gp p) (x : F) := (g_act p F g x).choose

private lemma c_act (g : Gp p) (x : F) (n : ℕ) :
    c p F n (act p F g x) = g • c p F n x := (g_act p F g x).choose_spec n

private abbrev action : MulSemiringAction (Gp p) F where
  smul := act p F
  smul_zero g := ext_coord p F (fun n => by change c p F n (act _ _ g _) = _; simp [c_act])
  smul_one g := ext_coord p F (fun n => by change c p F n (act _ _ g _) = _; simp [c_act])
  smul_mul g x y := show act p F g _ = act p F g x * act p F g y from
    ext_coord p F (fun n => by simp only [c_act, map_mul, smul_mul'])
  mul_smul g h x := show act p F (g*h) _ = act p F g (act p F h x) from
    ext_coord p F (fun n => by rw [c_act, c_act, c_act, mul_smul])
  one_smul x := show act p F _ _ = x from
    ext_coord p F (fun n => by rw [c_act, one_smul])
  smul_add g x y := by
    change act p F g _ = act p F g x + act p F g y
    apply ext_coord p F
    intro n
    rw [c_act]
    refine tendsto_nhds_unique ((add_spec p F x y n).const_smul g) ?_
    refine (add_spec p F _ _ n).congr (fun m => ?_)
    rw [c_act, c_act, smul_pow', smul_add]

end frac

section norm
variable (p) (F : Type) [NontriviallyNormedField F]
  [Algebra (R p) F] [IsFractionRing (R p) F]
  (hn : ∀ x, ‖c p F 0 x‖ = ‖x‖)
include hn

private lemma integral (x : F) :
    (∃ a : R p, algebraMap _ _ a = x) ↔ ‖x‖ ≤ 1 := by
  rw [← hn]
  constructor
  · rintro ⟨a, rfl⟩
    rw [c_q]
    exact (q 0 a).property
  · intro h
    obtain ⟨a, ha⟩ := integral_coord p F (fun i => c p F i x) (compat p F x) h
    exact ⟨a, ext_coord p F ha⟩

private lemma coeff_zero (a : R p) (n : ℕ) :
    PreTilt.coeff n a = 0 ↔
      ‖algebraMap _ F a‖ ≤ ‖(p.val : Cp p)‖ ^ (p.val^n) := by
  rw [← hn, ← back p (f := fun i => c p F i (algebraMap _ F a)) (compat p F _) n,
    norm_pow, c_q, ← q_red, red_zero,
    pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) (pow_ne_zero _ p.2.ne_zero)]

private lemma complete : CompleteSpace F := by
  let b := fun n : ℕ => ‖(p.val : Cp p)‖ ^ (p.val^n)
  have hlt := LocalInt.norm_p_lt_one (Cp p) p
  have ht : Tendsto b atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hlt).comp
      (tendsto_pow_atTop_atTop_of_one_lt p.2.one_lt)
  refine Metric.complete_of_convergent_controlled_sequences b
    (fun _ => pow_pos (LocalInt.norm_p_pos _ _) _) ?_
  intro u hu
  have hi (n) : ‖u n - u 0‖ ≤ 1 :=
    (dist_eq_norm ..).symm.trans_le
      ((hu 0 n 0 (Nat.zero_le _) le_rfl).le.trans (pow_le_one₀ (norm_nonneg _) hlt.le))
  choose a ha using fun n => (integral p F hn _).mpr (hi n)
  have he (n) : PreTilt.coeff n (a (n+1)) = PreTilt.coeff n (a n) := by
    rw [← sub_eq_zero, ← map_sub, coeff_zero p F hn, map_sub, ha, ha,
      sub_sub_sub_cancel_right, ← dist_eq_norm]
    exact (hu n (n+1) n (Nat.le_succ _) le_rfl).le
  let x : R p := ⟨fun n => PreTilt.coeff n (a n),
    fun n => by rw [PreTilt.coeff_pow_p, he]⟩
  refine ⟨algebraMap _ _ x + u 0,
    tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _) ?_ ht)⟩
  intro n
  rw [add_comm, ← sub_sub, ← ha, ← map_sub]
  exact (coeff_zero p F hn _ _).mp (by rw [map_sub]; exact sub_self _)

private lemma closed [IsUltrametricDist F] : IsAlgClosed F := by
  have := complete p F hn
  let i := RingHom.codRestrict (algebraMap (R p) F) (localSubring F)
    (fun a => (integral p F hn _).mp ⟨a, rfl⟩)
  let e : R p ≃+* LocalInt F := RingEquiv.ofBijective i ⟨
    fun _ _ h => IsFractionRing.injective _ F (congrArg Subtype.val h),
    fun x =>
      let ⟨a, ha⟩ := (integral p F hn _).mpr x.property
      ⟨a, Subtype.ext ha⟩⟩
  let f := (PreTilt.coeff 0).comp e.symm.toRingHom
  have hf (a) : f (e a) = PreTilt.coeff 0 a :=
    congrArg (PreTilt.coeff 0) (e.symm_apply_apply a)
  refine BSD.isAlgClosed_of_prec (LocalInt.norm_p_pos _ _) (LocalInt.norm_p_lt_one _ _)
    f (red p) ?_ ?_ (red_zero p)
  · ext r
    constructor
    · rintro ⟨x, rfl⟩
      obtain ⟨a, rfl⟩ := e.surjective x
      exact ⟨q 0 a, by rw [hf, q_red]⟩
    · rintro ⟨x, rfl⟩
      obtain ⟨z, hz⟩ := c_surj p F x.val
      obtain ⟨a, rfl⟩ := (integral p F hn z).mpr (by rw [← hn, hz]; exact x.property)
      rw [c_q] at hz
      exact ⟨e a, by rw [hf, ← q_red, Subtype.ext hz]⟩
  · intro x
    obtain ⟨a, rfl⟩ := e.surjective x
    rw [hf, coeff_zero p F hn, pow_zero, pow_one]
    rfl

private lemma build : Nonempty (TiltModel p) := by
  have : IsUltrametricDist F :=
    .isUltrametricDist_of_forall_norm_add_le_max_norm (fun x y => by
      simpa only [hn] using norm_add p F x y)
  have : CharP F p := by
    constructor
    intro n
    rw [← map_natCast (algebraMap (R p) F), ← map_zero (algebraMap (R p) F),
      (IsFractionRing.injective _ _).eq_iff, CharP.cast_eq_zero_iff _ p]
  exact ⟨{
    carrier := F
    complete := complete p F hn
    algClosed := closed p F hn
    action := action p F
    coord := c p F
    compat := compat p F
    classify := classify p F
    norm_spec := hn
    add_spec := add_spec p F
    smul_spec := c_act p F
  }⟩

end norm

private lemma of_frac (p : Nat.Primes) (F : Type) [Field F]
    [Algebra (R p) F] [IsFractionRing (R p) F] : Nonempty (TiltModel p) := by
  let : NontriviallyNormedField F := {
    (ab p F).toNormedField with
    non_trivial := by
      obtain ⟨a, ha⟩ := NontriviallyNormedField.non_trivial (α := Cp p)
      obtain ⟨x, rfl⟩ := c_surj p F a
      exact ⟨x, ha⟩
  }
  exact build p F (fun _ => rfl)

public theorem model (p : Nat.Primes) : Nonempty (TiltModel p) :=
  of_frac p (FractionRing (R p))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.TiltImpl

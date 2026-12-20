module
public import OAI.NumberTheory.BSD.C02.Tape.Table

/-!
# Table action between tapes
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C02

open NumberField Filter Topology

namespace NF

lemma ib_integral (F : NF) (i : F.Ix) : IsIntegral ℤ (F.ib i) := by
  rw [ib, integralBasis_apply]
  exact (RingOfIntegers.basis F i).property

lemma isIntegral_coe (F : NF) (x : F) :
    IsIntegral ℤ (x : ℂ) ↔ IsIntegral ℤ x :=
  isIntegral_algHom_iff (F.field.val.restrictScalars ℤ) ((F.field.val.restrictScalars ℤ).injective)

@[no_expose] def coords (F : NF) (x : ℂ) : F.Ix → ℤ :=
  Classical.epsilon fun c => ∑ i, (c i : ℂ) * F.ib i = x

lemma coords_spec (F : NF) {x : ℂ} (hx : x ∈ F.field) (hi : IsIntegral ℤ x) :
    ∑ i, (F.coords x i : ℂ) * F.ib i = x := by
  let y : F := ⟨x,hx⟩
  let z : 𝓞 F := ⟨y,(F.isIntegral_coe y).mp hi⟩
  suffices ∃ c : F.Ix → ℤ, ∑ i, (c i : ℂ) * F.ib i = x from Classical.epsilon_spec this
  refine ⟨(RingOfIntegers.basis F).repr z, ?_⟩
  have h := congrArg ((F.field.val.restrictScalars ℤ).toRingHom.comp (algebraMap (𝓞 F) F))
    ((RingOfIntegers.basis F).sum_repr z)
  simp only [zsmul_eq_mul, map_sum, map_mul, map_intCast] at h
  simp only [ib, integralBasis_apply]
  exact h

end NF

variable {s : Scale} {X Y : Coord s}

namespace Tbl

/-- Integer matrix of a linear combination over integral elements of `K` with input
vectors over `F`, in flattened coordinates. -/
def expand (K F : NF) (a : Tbl X Y ℂ) : Tbl (X.base K) (Y.base F) ℤ :=
  fun n => Matrix.of fun i j => K.coords (a n i.1 j.1 * F.ib j.2) i.2

lemma expand_spec_apply {K F : NF} (h : F ≤ K) (a : Tbl X Y ℂ)
    {n : ℕ+} {i : X n} {j : Y n} (l : F.Ix) (hm : a n i j ∈ K.field) (hi : IsIntegral ℤ (a n i j)) :
    ∑ k, (a.expand K F n (i,k) (j,l) : ℂ) * K.ib k = a n i j * F.ib l :=
  K.coords_spec (mul_mem hm (h (F.ib l).property)) (hi.mul
    ((F.isIntegral_coe _).mpr (F.ib_integral l)))

lemma expand_spec {K F : NF} (h : F ≤ K) {a : Tbl X Y ℂ} (ha : a.Intg K) :
    ∀ᶠ n in divF, ∀ i j l,
      ∑ k, (a.expand K F n (i,k) (j,l) : ℂ) * K.ib k = a n i j * F.ib l := by
  filter_upwards [ha.based, ha.isIntegral] with n hm hi i j l
  exact a.expand_spec_apply h l (hm i j) (hi i j)

end Tbl

namespace Modulus

open Real

/-- One standard modulus per nonnegative width. -/
def standard (w : ℝ) : Modulus where
  val n := ⌈Real.exp (max w 0 * n)⌉₊
  pos _ := by positivity
  w := max w 0
  tendsto := by
    let t := max w 0
    have h : Tendsto (fun n : ℕ+ => t + Real.log 2 / n) divF (𝓝 t) := by
      simpa using tendsto_const_nhds (x := t) |>.add
        (tendsto_const_nhds (x := Real.log 2) |>.div_atTop tendsto_real)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun n => ?_) (fun n => ?_)
    · rw [le_div_iff₀ (by positivity)]
      exact (le_log_iff_exp_le (by positivity)).mpr (Nat.le_ceil _)
    · have hn : (0 : ℝ) < n := by positivity
      rw [div_le_iff₀ hn, add_mul, div_mul_cancel₀ _ hn.ne',
        log_le_iff_le_exp (by positivity), exp_add, exp_log (by norm_num)]
      have : 1 ≤ exp (t * n) := one_le_exp_iff.mpr (mul_nonneg (le_max_right _ _) hn.le)
      apply (Nat.ceil_lt_add_one (by positivity)).le.trans
      change exp (t * n) + 1 ≤ _
      linarith

@[simp] lemma standard_w (w : ℝ) : (standard w).w = max w 0 := rfl

end Modulus

open HeckeWeil.Ent (Reg Value)

namespace Coord

/-- Standard-width tape over K. -/
abbrev tape (X : Coord s) (K : NF) (w : ℝ) :=
  (X.base K).lab (.standard w)

lemma tape_rate (X : Coord s) (K : NF) (w : ℝ) :
    (X.tape K w).rate = X.mult * K.deg * max w 0 := by
  rw [tape, lab_rate, mult_base, Modulus.standard_w]

/-- Digit register over K. -/
abbrev digit (X : Coord s) (K : NF) (p : Nat.Primes) (k : ℕ) :=
  (X.base K).lab (.digit p k)

end Coord

namespace Tbl

/-- Integer action across moduli. Contravariant in emitter orientation. -/
def run (A B : Modulus) (a : Tbl X Y ℤ) :
    Value (Y.lab B) (X.lab A) :=
  fun n y => a.dmap A n (Y.read B A n y)

/-- Action of a matrix on tapes over K. Contravariant in emitter orientation. -/
def write (K : NF) (w w' : ℝ) (a : Tbl X Y ℂ) :
    Value (Y.tape K w') (X.tape K w) :=
  (a.expand K K).run _ _

end Tbl

end OAI.NumberTheory.BSD.C02

module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Bearings.Gauss
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.CycloVal
import Mathlib.RingTheory.WittVector.Compare
import Mathlib.RingTheory.WittVector.Teichmuller
import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Data.Nat.Prime.Factorial

/-!
# Prime-field Stickelberger formula

Binomial expansion in ζ−1. We compute the residual moments by
the falling factorial recurrence.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Bearings

open Common.Hodge
variable {q : Nat.Primes}

/-! ### Teichmüller lifts -/

private def red (q : Nat.Primes) : ℤ_[q] →+* ZMod q :=
  WittVector.constantCoeff.comp (WittVector.equiv q).symm.toRingHom

private def L (q : Nat.Primes) : ZMod q →* ℤ_[q] :=
  (WittVector.equiv q).toMonoidHom.comp (WittVector.teichmuller q)

private lemma red_L (x : ZMod q) : red q (L q x) = x := by
  change ((WittVector.equiv q).symm (WittVector.equiv q _)).coeff 0 = _
  rw [RingEquiv.symm_apply_apply]
  rfl

private def incl (q : Nat.Primes) : ℤ_[q] →+* Cp q :=
  (algebraMap ℚ_[q] (Cp q)).comp (algebraMap ℤ_[q] ℚ_[q])

private lemma norm_incl (x : ℤ_[q]) : ‖incl q x‖ = ‖x‖ := by
  rw [incl,RingHom.comp_apply,norm_algebraMap']
  rfl

private lemma base (x : ℤ_[q]) : 0 ≤ valp q (incl q x) := by
  rw [valp_nonneg,norm_incl]
  exact x.2

private lemma lo {x} (h : red q x ≠ 0) : valp q (incl q x) = 0 := by
  rw [← (valp q).map_one (R := Cp q),valp_eq_valp_iff,norm_incl,norm_one]
  by_contra ne
  obtain ⟨y,rfl⟩ := (PadicInt.norm_lt_one_iff_dvd x).mp (lt_of_le_of_ne x.2 ne)
  exact h (by rw [map_mul,map_natCast,ZMod.natCast_self,zero_mul])

private lemma hi {x} (h : red q x = 0) : 1 ≤ valp q (incl q x) := by
  have ne : ‖x‖ ≠ 1 := fun e => ((PadicInt.isUnit_iff.mpr e).map (red q)).ne_zero h
  obtain ⟨y,rfl⟩ := (PadicInt.norm_lt_one_iff_dvd x).mp (lt_of_le_of_ne x.2 ne)
  rw [map_mul,map_natCast,AddValuation.map_mul,valp_p]
  exact le_add_of_nonneg_right (base y)

@[no_expose] def teich (q : Nat.Primes) : ZMod q →* Cp q :=
  (incl q).toMonoidHom.comp (L q)

lemma teich_inj : Function.Injective (teich q) := by
  have hi : Function.Injective (incl q) := by
    intro x y e
    rw [← sub_eq_zero, ← norm_eq_zero, ← norm_incl,map_sub,e,sub_self,norm_zero]
  intro x y e
  rw [← red_L x, ← red_L y, show L q x = L q y from hi e]

/-! ### Moment calculation -/

private def falling (q : Nat.Primes) (r k : ℕ) :=
  ∑ x : (ZMod q)ˣ, (x : ZMod q)⁻¹ ^ r * (descPochhammer (ZMod q) k).eval x.val

private lemma fall {r k} (hk : k ≤ r) (hr : r < q.val - 1) :
    falling q r k = if k = r then -1 else 0 := by
  induction k generalizing r with
  | zero =>
    calc
      falling q r 0 = ∑ x : (ZMod q)ˣ, (x : ZMod q) ^ r :=
        Fintype.sum_equiv (Equiv.inv _) _ _ (by intro x; rw [descPochhammer_zero,Polynomial.eval_one,mul_one]; rw [Equiv.inv_apply,Units.val_inv_eq_inv_val])
      _ = _ := by
        rw [FiniteField.sum_pow_units,ZMod.card]
        congr 1
        exact propext (by
          rcases r with _|r
          · simp
          simp [Nat.not_dvd_of_pos_of_lt (Nat.succ_pos _) hr])
  | succ k ih =>
    obtain _|r := r
    · omega
    calc
      _ = falling q r k - k * falling q (r+1) k := by
        simp only [falling,Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [descPochhammer_succ_eval,pow_succ]
        generalize (descPochhammer _ k).eval x.val = c
        have e := inv_mul_cancel₀ x.ne_zero
        generalize x.val = z at *
        linear_combination z⁻¹^r * c * e
      _ = _ := by
        rw [ih (show k ≤ r by omega) (by omega), ih (by omega) hr, _root_.ite_eq_right (show k ≠ r+1 by omega)]
        simp

private def c (q : Nat.Primes) (r k : ℕ) : ℤ_[q] :=
  ∑ x : (ZMod q)ˣ, L q (x : ZMod q)⁻¹ ^ r * x.val.val.choose k

private lemma moment {r k} (hk : k ≤ r) (hr : r < q.val - 1) :
    red q (c q r k) ≠ 0 ↔ k = r := by
  have fac : (k.factorial : ZMod q) ≠ 0 := by
    rw [Ne,ZMod.natCast_eq_zero_iff]
    exact (Nat.Prime.dvd_factorial q.2).not.mpr (by omega)
  have e : k.factorial * red q (c q r k) = falling q r k := by
    rw [c,map_sum,Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [map_mul,map_pow,red_L,map_natCast,mul_left_comm,← Nat.cast_mul,
      ← Nat.descFactorial_eq_factorial_mul_choose, ← descPochhammer_eval_eq_descFactorial,
      ZMod.natCast_zmod_val]
  rw [← mul_ne_zero_iff_left fac,e,fall hk hr]
  split <;> simp_all only [ne_eq,neg_eq_zero,one_ne_zero,not_false_eq_true,
    not_true_eq_false]

/-! ### λ-adic expansion -/

variable (i : ℂ ≃+* Cp q)

private def lam := i (ZMod.stdAddChar (1 : ZMod q)) - 1

private lemma lam_val (k : ℕ) :
    valp q (lam i ^ k) = ((k / (q.val - 1) : ℝ) : WithTop ℝ) := by
  have h : IsPrimitiveRoot (ZMod.stdAddChar (1 : ZMod q)) q.val := by
    have test (n : ℕ) : ZMod.stdAddChar (1 : ZMod q) ^ n = 1 ↔ q.val ∣ n := by
      rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul,mul_one,
        ← ZMod.stdAddChar.map_zero_eq_one (A := ZMod q),
        ZMod.injective_stdAddChar.eq_iff, ZMod.natCast_eq_zero_iff]
    exact ⟨(test _).mpr dvd_rfl, fun n => (test n).mp⟩
  rw [AddValuation.map_pow,lam,valp_cyclo' q (n := 0), ← WithTop.coe_nsmul,
    WithTop.coe_eq_coe,nsmul_eq_mul,pow_zero, one_mul]
  · ring
  · simpa using h.map_of_injective i.injective

private lemma binomial (x : ZMod q) :
    i (ZMod.stdAddChar x) =
      ∑ k ∈ Finset.range q.val, lam i ^ k * x.val.choose k := by
  have : i (ZMod.stdAddChar x) = (lam i + 1) ^ x.val := by
    rw [lam,sub_add_cancel, ← map_pow, ← AddChar.map_nsmul_eq_pow,
      nsmul_eq_mul,mul_one,ZMod.natCast_zmod_val]
  rw [this,add_pow]
  simp only [one_pow,mul_one]
  refine Finset.sum_subset (Finset.range_mono (ZMod.val_lt _)) fun k _ hk => ?_
  rw [Nat.choose_eq_zero_of_lt (by simp at hk; omega),Nat.cast_zero,mul_zero]

variable (χ : DirichletCharacter ℂ q) (r : ℕ)

private lemma expansion (h : ∀ x, x ≠ 0 → i (χ x) = teich q x⁻¹ ^ r) :
    i (G χ) = ∑ k ∈ Finset.range q.val, incl q (c q r k) * lam i ^ k := by
  have ex : G χ = ∑ x : (ZMod q)ˣ, χ x * ZMod.stdAddChar (x : ZMod q) := by
    rw [G,gaussSum,Fintype.sum_eq_add_sum_subtype_ne _ 0, MulChar.map_zero,
      zero_mul, zero_add]
    exact (Fintype.sum_equiv unitsEquivNeZero _ _ (fun _ => rfl)).symm
  rw [ex,map_sum]
  simp only [c,map_sum,map_mul,map_pow,map_natCast,binomial,Finset.mul_sum,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun x _ => ?_
  rw [h _ x.ne_zero,mul_assoc, mul_comm (lam i ^ k)]
  rfl

private lemma stick (hr : r < q.val - 1)
    (h : ∀ x, x ≠ 0 → i (χ x) = teich q x⁻¹ ^ r) :
    valp q (i (G χ)) = ((r / (q.val - 1) : ℝ) : WithTop ℝ) := by
  have lead : valp q (incl q (c q r r) * lam i ^ r) =
      ((r / (q.val - 1) : ℝ) : WithTop ℝ) := by
    rw [AddValuation.map_mul,lo ((moment le_rfl hr).mpr rfl),lam_val,zero_add]
  rw [expansion i χ r h, ← lead]
  refine (valp q).toValuation.map_sum_eq_of_lt (Finset.mem_range.mpr (show r < q.val by omega)) ?_
  intro k hk
  have ne : k ≠ r := fun e => (Finset.mem_sdiff.mp hk).2 (Finset.mem_singleton.mpr e)
  change valp q (incl q (c q r r) * lam i ^ r) <
    valp q (incl q (c q r k) * lam i ^ k)
  have qp : 0 < (q.val : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast q.2.one_lt)
  rw [lead, AddValuation.map_mul,lam_val]
  rcases lt_or_gt_of_ne ne with lt|gt
  · apply lt_of_lt_of_le _ (le_add_of_nonneg_right
      (WithTop.coe_nonneg.mpr (by positivity)))
    apply lt_of_lt_of_le _ (hi (not_ne_iff.mp (mt (moment lt.le hr).mp ne)))
    rw [← WithTop.coe_one, WithTop.coe_lt_coe, div_lt_one qp]
    rw [lt_sub_iff_add_lt]; exact_mod_cast (show r+1 < q.val by omega)
  · apply lt_of_lt_of_le _ (le_add_of_nonneg_left (base _))
    rw [WithTop.coe_lt_coe]
    gcongr

theorem stickelberger (hc : χ ≠ 1) (hr : r < q.val - 1)
    (h : ∀ x, x ≠ 0 → i (χ x) = teich q x⁻¹ ^ r) :
    order q i (ang (U χ)) = 2 * (r / (q.val - 1 : ℝ)) - 1 := by
  have ne : i (G χ) ≠ 0 := (map_ne_zero i).mpr (G_ne hc)
  have e := stick i χ r hr h
  rw [valp_of_ne_zero q ne,WithTop.coe_eq_coe] at e
  rw [order_ang _ _ (unit hc),U,map_div₀,map_pow,map_natCast,norm_div,norm_pow,
    ← e]
  have norm : ‖(q.val : Cp q)‖ = (q.val:ℝ)⁻¹ := by
    rw [← map_natCast (algebraMap ℚ_[q] (Cp q)),norm_algebraMap',Padic.norm_p]
  have pos : (1 : ℝ) < q.val := by exact_mod_cast q.2.one_lt
  rw [norm,Real.log_div (by positivity) (by positivity),
    Real.log_pow, Real.log_inv]
  have := Real.log_pos pos
  push_cast; field_simp; ring

/-! ### Fractional-part criterion -/

variable {m : ℕ} [NeZero m]

def center (j : ZMod m) : ℚ :=
  if j = 0 then 0 else j.val / m - 1/2

def column (j : ZMod m) (a : (ZMod m)ˣ) := center (a.val * j)

namespace Dial

variable (D : Dial q m)

/-- Angle assignment as calculated from functional equations. -/
structure Reads (g : ℕ) (θ : ZMod m → Angle) : Prop where
  zero : θ 0 = 0
  reads {j} : j ≠ 0 → (2:ℚ) • θ j = g • ang (U (D.twist j))

variable {D} {g : ℕ} {θ : ZMod m → Angle}

namespace Reads

lemma supported (h : D.Reads g θ) (j : ZMod m) : θ j ∈ shore q := by
  rcases eq_or_ne j 0 with rfl|ne
  · rw [h.zero]
    exact zero_mem _
  rw [← inv_smul_smul₀ (by norm_num : (2:ℚ) ≠ 0) (θ j), h.reads ne]
  exact (shore q).smul_mem _ ((shore q).smul_of_tower_mem g (home (D.non ne)))

variable {i}

lemma face_value (h : D.Reads g θ) {a} (f : D.Faces (teich q) i a) (j) :
    order q i (θ j) = g * (column j a : ℝ) := by
  rcases eq_or_ne j 0 with rfl|ne
  · simp [h.zero,column,center]
  have nz : (a.val * j) ≠ 0 := by
    intro e
    exact ne (a.isUnit.mul_right_eq_zero.mp e)
  have e := stickelberger i _ _ (D.non ne) (D.bound _) (fun _ hx =>
    D.face_twist (teich q) f j hx)
  have c : (q.val : ℝ) - 1 = (D.step:ℝ) * m := by
    rw [sub_eq_iff_eq_add]
    exact_mod_cast (show q.val = D.step * m + 1 from
      (by rw [D.stride,Nat.sub_add_cancel q.2.one_lt.le]))
  have sp : (D.step : ℝ) ≠ 0 := by exact_mod_cast D.step_pos.ne'
  rw [c,tooth,Nat.cast_mul,mul_div_mul_left _ _ sp] at e
  rw [← inv_smul_smul₀ (by norm_num : (2:ℚ) ≠ 0) (θ j), h.reads ne,map_smul,
    map_nsmul,e,Rat.smul_def,nsmul_eq_mul,column,center,_root_.ite_eq_right nz]
  push_cast; ring

private lemma sum_face (h : D.Reads g θ) (v : ZMod m → ℚ)
    {a} (f : D.Faces (teich q) i a) :
    order q i (∑ j, v j • θ j) = g * ((∑ j, v j * column j a : ℚ) : ℝ) := by
  push_cast
  rw [map_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul,h.face_value f,Rat.smul_def,mul_left_comm]

theorem criterion (h : D.Reads g θ) (pos : 0 < g) (v : ZMod m → ℚ) :
    ∑ j, v j • θ j = 0 ↔ ∀ a, ∑ j, v j * column j a = 0 := by
  constructor
  · intro hv a
    obtain ⟨i,f⟩ := D.exists_place _ teich_inj a
    have e := h.sum_face v f
    rw [hv,map_zero] at e
    have t := (mul_eq_zero.mp e.symm).resolve_left (by positivity)
    exact_mod_cast t
  · intro hv
    apply (test (p := q) ((shore q).sum_mem fun j _ =>
      (shore q).smul_mem _ (h.supported j))).mpr
    intro i
    obtain ⟨a,f⟩ := D.exists_face _ teich_inj i
    rw [h.sum_face v f,hv,Rat.cast_zero,mul_zero]

end Reads
end Dial

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Bearings

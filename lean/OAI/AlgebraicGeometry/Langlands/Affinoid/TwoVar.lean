module

public import OAI.AlgebraicGeometry.Langlands.Affinoid.Generates

import OAI.AlgebraicGeometry.Langlands.AffinoidQuotients

import Mathlib.Topology.Algebra.InfiniteSum.Nonarchimedean

/-!
# Positive and negative Tate series
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.Affinoid

open TateAlg

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  {A : Type} [NormedCommRing A] [NormedAlgebra K A] [IsUltrametricDist A]
    [CompleteSpace A] [Affinoid K A]
  {B : Type} [NormedCommRing B] [NormedAlgebra K B] [IsUltrametricDist B]
    [CompleteSpace B] [Affinoid K B]
  {C : Type} [NormedCommRing C] [NormedAlgebra K C] [IsUltrametricDist C]
    [CompleteSpace C] [Affinoid K C]

variable (K A)

/-- One-variable series in one of two variables. -/
def side (i : Bool) : TateAlg Unit A →ₐ[K] TateAlg Bool A :=
  aeval (IsScalarTower.toAlgHom K A _) (fun _ => X i) (bound _) (fun _ => powerBounded_X _)

@[simp] lemma side_X (i) : side K A i (X ()) = X i := aeval_X ..
@[simp] lemma side_algebraMap (i) (a : A) :
    side K A i (algebraMap A _ a) = algebraMap A _ a := aeval_algebraMap ..

variable {A}

omit [CompleteSpace A] in
private lemma mon_single {σ : Type} (i : σ) (n : ℕ) (a : A) :
    monomial (Finsupp.single i n) a = algebraMap A _ a * X i ^ n := by
  rw [X_pow_eq_monomial, ← Algebra.smul_def, ← map_smul, smul_eq_mul, mul_one]

lemma side_monomial (i : Bool) (d : Unit →₀ ℕ) (a : A) :
    side K A i (monomial d a) = monomial (Finsupp.single i (d ())) a := by
  conv_lhs => rw [show d = Finsupp.single () (d ()) by ext; simp]
  simp [mon_single]

lemma coeff_side (i : Bool) (p : TateAlg Unit A) (d : Bool →₀ ℕ) :
    coeff d (side K A i p) =
      if d (!i) = 0 then coeff (Finsupp.single () (d i)) p else 0 := by
  let e := Finsupp.single () (d i)
  refine (((p.hasSum_monomial.map _ (continuous (side K A i))).map _ (continuous_coeff d))
    |>.unique ?_)
  have h (m : Unit →₀ ℕ) :
      Finsupp.single i (m ()) = d ↔ d (!i) = 0 ∧ m = e := by
    subst e
    simp only [Finsupp.ext_iff]
    cases i <;> simp [eq_comm, and_comm,
      show ∀ P : Unit → Prop, (∀ a, P a) ↔ P () from fun P => ⟨fun h => h (), fun h _ => h⟩]
  simp only [Function.comp_def, side_monomial, coeff_monomial, h]
  split
  · simp [*]
    convert hasSum_ite_eq e (coeff e p) using 1
    ext x; split <;> simp_all
  · simp [*]


omit [CompleteSpace A] in
private lemma mon_pair (d : Bool →₀ ℕ) (a : A) :
    monomial d a = algebraMap A _ a * (X true ^ d true * X false ^ d false) := by
  conv_lhs => rw [show d = Finsupp.single true (d true) + Finsupp.single false (d false) by
    ext i; cases i <;> simp]
  rw [← mul_assoc, ← mon_single, X_pow_eq_monomial,
    ← ofPoly_monomial, ← ofPoly_monomial, ← ofPoly_monomial, ← map_mul,
    MvPolynomial.monomial_mul_monomial, mul_one]

private def delta : Bool →₀ ℕ := Finsupp.single true 1 + Finsupp.single false 1

private lemma delta_apply (i) : delta i = 1 := by cases i <;> simp [delta]

omit [CompleteSpace A] in
private lemma shift (u : TateAlg Bool A) (d : Bool →₀ ℕ) :
    coeff (d + delta) (X true * X false * u) = coeff d u := by
  rw [show X true * X false = monomial delta (1 : A) by simp [mon_pair,delta_apply]]
  rw [← coeff_series, map_mul, ← ofPoly_monomial, series_ofPoly, MvPolynomial.coe_monomial,
    MvPowerSeries.coeff_monomial_mul]
  simp

open Filter


lemma side_unique (p m : TateAlg Unit A)
    (h : X true * X false - 1 ∣ side K A true p - side K A false m) :
    ∃ a : A, p = algebraMap A _ a ∧ m = algebraMap A _ a := by
  obtain ⟨u,hu⟩ := h
  rw [sub_mul, one_mul] at hu
  have he (d) : coeff d u = coeff (d + delta) u := by
    simpa [coeff_side, delta_apply, shift, sub_eq_zero] using
      (congrArg (coeff (d + delta)) hu.symm)
  have : u = 0 := by
    ext d
    let f (n : ℕ) := d + n • delta
    have hf : Function.Injective f := fun n m e => by
      simpa [f,delta_apply] using DFunLike.congr_fun e true
    have hc (n) : coeff (f n) u = coeff d u := by
      induction n with
      | zero => simp [f]
      | succ n ih =>
        rw [show f (n+1) = f n + delta by simp [f,add_smul,add_assoc], ← he, ih]
    simpa [Function.comp_def,hc] using u.tendsto_coeff.comp hf.tendsto_cofinite
  rw [this, mul_zero, sub_zero, sub_eq_zero] at hu
  have h0 : coeff 0 p = coeff 0 m := by
    simpa [coeff_side] using congrArg (coeff 0) hu
  have hz (d : Unit →₀ ℕ) : d () = 0 ↔ d = 0 := ⟨fun h => by ext; exact h, by simp +contextual⟩
  have hd (d : Unit →₀ ℕ) : Finsupp.single () (d ()) = d := by ext; simp
  refine ⟨coeff 0 m, ?_, ?_⟩ <;> ext d
  · simpa [coeff_side,hd,hz,coeff_algebraMap] using congrArg (coeff (Finsupp.single true (d ()))) hu
  · simpa [coeff_side,hd,hz,h0,coeff_algebraMap] using
      congrArg (coeff (Finsupp.single false (d ()))) hu.symm

omit [IsUltrametricDist B] [CompleteSpace B] [Affinoid K B] in
private lemma side_term (π : TateAlg Bool A →ₐ[K] B)
    (he : π (X true) * π (X false) = 1) (d : Bool →₀ ℕ) (a : A) :
    ∃ p m : TateAlg Unit A, ‖p‖ ≤ ‖a‖ ∧ ‖m‖ ≤ ‖a‖ ∧
      π (side K A true p) + π (X false) * π (side K A false m) = π (monomial d a) := by
  rw [mon_pair]
  rcases le_or_gt (d false) (d true) with h|h
  · obtain ⟨n,hn⟩ := exists_add_of_le h
    refine ⟨monomial (Finsupp.single () n) a,0,by simp,by simp,?_⟩
    rw [mon_single, hn, add_comm (d false)]
    simp [pow_add, mul_assoc, ← mul_pow, he]
  · obtain ⟨n,hn⟩ := Nat.exists_eq_add_of_lt h
    refine ⟨0,monomial (Finsupp.single () n) a,by simp,by simp,?_⟩
    rw [mon_single, hn]
    simp only [map_zero, map_mul, map_pow, side_algebraMap, side_X, zero_add]
    rw [pow_succ,pow_add,mul_assoc (π _ ^ _) _ (π _), ← mul_assoc (π _ ^ _),
      ← mul_pow, he, one_pow, one_mul]
    ac_rfl


lemma side_sum (π : TateAlg Bool A →ₐ[K] B)
    (he : π (X true) * π (X false) = 1) (u : TateAlg Bool A) :
    ∃ p m, π (side K A true p) + π (X false) * π (side K A false m) = π u := by
  choose p m hp hm h using fun d => side_term K π he d (coeff d u)
  have ht : Tendsto (fun d => ‖coeff d u‖) cofinite (nhds 0) := by
    simpa using u.tendsto_coeff.norm
  obtain ⟨b,hb⟩ := (NonarchimedeanAddGroup.summable_iff_tendsto_cofinite_zero p).mpr
    (squeeze_zero_norm hp ht)
  obtain ⟨c,hc⟩ := (NonarchimedeanAddGroup.summable_iff_tendsto_cofinite_zero m).mpr
    (squeeze_zero_norm hm ht)
  refine ⟨b,c,HasSum.unique (((hb.map (π.comp (side K A true)) (continuous _)).add
      ((hc.map (π.comp (side K A false)) (continuous _)).mul_left _))) ?_⟩
  simpa [Function.comp_def,h] using u.hasSum_monomial.map π (continuous π)


include K in
lemma side_glue (a : A) (p m : TateAlg Unit A)
    (h : side K A true p - side K A false m ∈ Ideal.span
      {X true - algebraMap A _ a, X false * algebraMap A _ a - 1}) :
    ∃ b : A,
      X () - algebraMap A _ a ∣ p - algebraMap A _ b ∧
      X () * algebraMap A _ a - 1 ∣ m - algebraMap A _ b := by
  let I := Ideal.span {X (A := A) true * X false - 1}
  have := isClosed K I
  let π := Ideal.Quotient.mkₐ K I
  let x := π (X true)
  let y := π (X false)
  let t := π (algebraMap A _ a)
  have he : x * y = 1 := by
    have : π (X true * X false - 1) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
    simpa [x,y,sub_eq_zero] using this
  have he' : (x - t) * y = -(y * t - 1) := by linear_combination he
  obtain ⟨r,s,h⟩ := Ideal.mem_span_pair.mp h
  obtain ⟨u,v,hu⟩ := side_sum K π he (r - X false * s)
  let p' := p - (X () - algebraMap A _ a) * u
  let m' := m - (X () * algebraMap A _ a - 1) * v
  have h' : π (side K A true p' - side K A false m') = 0 := by
    have hh := congrArg π h
    simp only [p', m', map_sub, map_mul, map_add, map_one, side_X, side_algebraMap] at hh hu ⊢
    linear_combination -hh - (x - t) * hu + (π (side K A false v) + π s) * he'
  obtain ⟨b,hb,hb'⟩ := side_unique K p' m' (Ideal.mem_span_singleton.mp
    (show _ ∈ I from Ideal.Quotient.eq_zero_iff_mem.mp h'))
  exact ⟨b, ⟨u, sub_eq_iff_eq_add'.mpr (sub_eq_iff_eq_add.mp hb)⟩,
    ⟨v, sub_eq_iff_eq_add'.mpr (sub_eq_iff_eq_add.mp hb')⟩⟩

end OAI.AlgebraicGeometry.Langlands.Affinoid

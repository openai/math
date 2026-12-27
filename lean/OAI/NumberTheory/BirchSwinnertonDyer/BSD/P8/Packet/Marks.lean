module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Conductor.Character.Hue
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.Packet.Examples
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic.Cusp
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Conductor.Character.Basic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.NOSGlobal


public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Packet

open Common Quintic BSDSpec.Conductor
open Complex

structure Marks (V : EC ℚ) where
  mark : ℚ → ℤ
  path (a : ℤ) (c d : ℕ) (hd : d < c) (he : a*d ≡ 1 [ZMOD c]) :
    mark (a/c) = Table.path c d
  augmentation (q : Nat.Primes) : V.entireL 1 = 0 →
    ∑ u : (ZMod q.val)ˣ, mark (1/4 + u.val.val/q.val) = 0
  coeff (q : Nat.Primes) :
    Character.Coefficients V (q := q) (fun u => mark (1/4 + u.val.val/q.val))

variable {E U V : EC ℚ}

open Chromatic

private theorem no_two {q : Nat.Primes} {ψ : DirichletCharacter ℂ q.val}
    (hp : ψ.IsPrimitive) : Nat.Coprime 4 q.val := by
  by_cases h : q.val = 2
  · exfalso
    suffices ψ = 1 by
      have := DirichletCharacter.eq_one_iff_conductor_eq_one.mp this
      exact q.property.ne_one ((show ψ.conductor = q.val from hp).symm.trans this)
    have e (a : (ZMod q.val)ˣ) : a = 1 := by
      clear hp ψ
      revert a; rw [show q = ⟨2,Nat.prime_two⟩ from Subtype.ext h]; decide
    ext a
    rw [e a]; simp
  exact (Nat.coprime_pow_left_iff (by decide : 0 < 2) 2 q.val).mpr
    ((Nat.coprime_primes Nat.prime_two q.property).mpr (Ne.symm h))

private theorem painting (h : Triple E U V) {q : Nat.Primes} (f : ℚ → ℤ)
    (hf : ∀ x, ink E x = (f x:ℂ) * (2 * I * V.period)) :
    Character.Coefficients V (q:=q) (fun u => (f (1/4 + slot u.val):ℂ)) := by
  intro ψ hp he
  have hc := no_two hp
  have z := h.odd_sum ψ hc hp he
  rw [quarter _ _ hc he,gauss_join _ _ hc,gauss_garnet,brush_units] at z
  simp_rw [hf,← mul_assoc _ _ (2*I*_),← Finset.sum_mul] at z
  have tn := turn_ne garnet ψ hc
  apply mul_left_cancel₀ (show 4*I*turn garnet ψ ≠ 0 by simp [tn])
  linear_combination -z


private theorem quarters (he : ink E (1/4) = 0) (k : ℕ) :
    ink E (k/4) = 0 := by
  have pk : (k:ℚ) / 4 = ((k%4:ℕ):ℚ)/4 + (k/4:ℕ) • (1:ℚ) := by
    have p := congrArg (Nat.cast (R:=ℚ)) (Nat.mod_add_div k 4)
    rw [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at p
    rw [nsmul_eq_mul]
    linear_combination -p/4
  rw [pk,(period_ink E).nsmul]
  have two : ink E (2/4) = 0 := by
    have z := period_ink E (-(2/4))
    rw [ink_neg, show -(2/4:ℚ)+1 = 2/4 by norm_num] at z
    linear_combination z/2
  have three : ink E (3/4) = 0 := by
    rw [show (3/4:ℚ) = -(1/4)+1 by norm_num, period_ink, ink_neg,he,neg_zero]
  have := Nat.mod_lt k (by decide : 0<4)
  generalize k % 4 = i at *
  interval_cases i <;> push_cast
  · simp [ink]
  · exact he
  · exact two
  · exact three

open scoped ComplexConjugate in
private theorem aug (q : Nat.Primes) (he : ink E (1/4) = 0) :
    ∑ u : (ZMod q.val)ˣ, ink E (1/4 + slot u.val) = 0 := by
  have real k : conj (E.bob ((k:ℕ)/4:ℚ)) = E.bob ((k:ℕ)/4:ℚ) := by
    rw [← E.bob_reflect]
    exact (sub_eq_zero.mp (quarters he k)).symm
  have g : (∑ a : ZMod q.val, ink E (1/4 + slot a)) =
      ∑ u : (ZMod q.val)ˣ, ink E (1/4 + slot u.val) :=
    (Fintype.sum_of_injective Units.val Units.val_injective _ _ (fun a ha => by
      rw [show a = 0 from not_ne_iff.mp (mt isUnit_iff_ne_zero.mpr ha)]
      simpa [slot] using he) (fun _ => rfl)).symm
  have z := E.bob_hecke q.val q.property.pos (q.val/4)
  rw [Nat.sum_divisorsAntidiagonal (fun u v => if v.Coprime E.conductor then
    ∑ j ∈ Finset.range u, E.bob ((v*(q.val/4)+j)/u:ℚ) else 0),
    q.property.divisors,Finset.sum_pair q.property.ne_one.symm,Nat.div_self q.property.pos] at z
  have frac (j : ℕ) : ((q.val:ℚ)/4+j)/q.val = 1/4 + j/q.val := by
    have h : (q.val:ℚ) ≠ 0 := by exact_mod_cast q.property.ne_zero
    field_simp
  simp [frac,-one_div] at z
  rw [show (q.val:ℚ)*(q.val/4) = ((q.val*q.val:ℕ):ℚ)/4 by push_cast; ring] at z
  rw [← g]
  simp_rw [ink,E.bob_reflect,slot]
  rw [Finset.sum_sub_distrib, ← map_sum, EC.sum_zmod_range (fun j => E.bob (1/4+j/q.val:ℚ)),
    eq_sub_of_add_eq' z,map_sub,map_mul,real]
  simp only [map_intCast]
  split
  · rw [real,sub_self]
  · rw [map_zero,sub_self]

/-- Obtain the integral symbol from the calibration and the Manin table. -/
theorem marks (h : Triple E U V) (hv : U.entireL 1 = (Real.sqrt 2 : ℂ) * V.period) :
    Nonempty (Marks V) := by
  choose f hf using h.symbols.integral
  refine ⟨⟨f, fun a c d hd he => ?_, fun q h₀ => ?_,
    fun _ => painting h f (by rw [← h.eighth hv]; exact hf)⟩⟩
  · exact_mod_cast mul_right_cancel₀ h.eighth_ne ((hf _).symm.trans (h.symbols.path_value _ _ _ hd he))
  · have z := aug q (h.quarter_zero h₀)
    have r : (∑ u : (ZMod q.val)ˣ, (f (1/4 + slot u.val):ℂ)) * ink E (1/8) = 0 := by
      simpa only [Finset.sum_mul,← hf] using z
    exact_mod_cast (mul_eq_zero.mp r).resolve_right h.eighth_ne

namespace Marks

variable (m : Marks V) {q : Nat.Primes}

include m in
theorem integral {n : ℕ} (χ : Character q n) (hg : V.GoodAt (ratPlace q))
    (h : V.entireL 1 = 0) : ∃ Θ, χ.IsTheta V.spec Θ :=
  ⟨_, (m.coeff q).isTheta χ hg (m.augmentation q h)⟩


private def top (p s i j : ℕ) := p + 4 * (s^(i+5*j) % p)

private def invGuess (p a : ℕ) := a^(p-2) % (4*p)

/-- Sum at a fixed residue of the exponent. -/
private def read (p s i : ℕ) : ℕ → ℤ :=
  Nat.rec 0 (fun j c => c + Table.path (4*p) (invGuess p (top p s i j)))

/-- Here s is a generator, g its inverse; a is the coefficient vector. -/
private abbrev Valid (p d s g : ℕ) (a : Fin 5 → ℤ) :=
  5*d = p-1 ∧
  s*g ≡ 1 [MOD p] ∧
  (∀ k : Fin (p-1), s^k.val ≡ 1 [MOD p] → k.val = 0) ∧
  (∀ (i : Fin 5) (j : Fin d), top p s i j * invGuess p (top p s i j) ≡ 1 [MOD 4*p]) ∧
  (∀ i : Fin 5, read p s i d = a i)

private def list241 (i : Fin 5) : ℤ :=
  match i.val with
  | 0 => 16
  | 1 => 2
  | 2 => -2
  | 3 => -16
  | _ => 0

private theorem valid241 : Valid 241 48 69 7 list241 := by
  decide +kernel

private theorem valid191 : Valid 191 38 181 19 0 := by
  decide +kernel

open Finset

variable {d s g : ℕ} {a : Fin 5 → ℤ}

private theorem enum (ok : Valid q.val d s g a) :
    ∃ u : (ZMod q.val)ˣ, u.val = s ∧ u⁻¹.val = g ∧
      Function.Bijective (fun t : Fin 5 × Fin d => u^(t.1.val + 5*t.2.val)) := by
  obtain ⟨hd,hg,hmin,-⟩ := ok
  have he : (s : ZMod q.val) * g = 1 := by
    simpa using (ZMod.natCast_eq_natCast_iff ..).mpr hg
  let u : (ZMod q.val)ˣ := ⟨_,_,he,(mul_comm ..).trans he⟩
  refine ⟨u,rfl,rfl,(Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, ?_⟩⟩
  · have le : q.val-1 ≤ orderOf u := by
      by_contra! hlo
      have e : (s : ZMod q.val)^orderOf u = 1 :=
        (Units.val_pow_eq_pow_val ..).symm.trans (congrArg Units.val (pow_orderOf_eq_one u))
      have t := hmin ⟨_,hlo⟩ ((ZMod.natCast_eq_natCast_iff ..).mp (by push_cast; exact e))
      exact (orderOf_pos u).ne' t
    intro x y h
    have e := pow_injOn_Iio_orderOf (Set.mem_Iio.mpr (by omega)) (Set.mem_Iio.mpr (by omega)) h
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  · rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, hd,
      ← Nat.card_eq_fintype_card, Nat.card_units, Nat.card_zmod]

private theorem read_eq_sum (p s i n : ℕ) :
    read p s i n = ∑ j : Fin n, Table.path (4*p) (invGuess p (top p s i j)) := by
  rw [Fin.sum_univ_eq_sum_range (fun j => Table.path _ (invGuess p (top p s i j)))]
  induction n with
  | zero => rw [range_zero, sum_empty]; rfl
  | succ n ih => rw [sum_range_succ, ← ih]; rfl

private theorem mark_sum (ok : Valid q.val d s g a) (u : (ZMod q.val)ˣ) (hu : u.val = s)
    (i : Fin 5) :
    ∑ j : Fin d, m.mark (1/4 + (u^(i.val+5*j.val)).val.val/q.val) = a i := by
  obtain ⟨-, -, -, h, e⟩ := ok
  rw [← e, read_eq_sum]
  refine sum_congr rfl fun j _ => ?_
  have he := Int.natCast_modEq_iff.mpr (h i j)
  rw [Nat.cast_mul (top ..), Nat.cast_one] at he
  have := q.prop.pos
  rw [← m.path _ _ _ (by exact Nat.mod_lt _ (by positivity)) he, Units.val_pow_eq_pow_val, hu,
      ← Nat.cast_pow, ZMod.val_natCast]
  congr 1
  rw [Int.cast_natCast, top, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat]
  field_simp

private theorem pow_prod (f : ℂ → ℂ) {ζ : ℂ} (h : IsPrimitiveRoot ζ 5) :
    ∏ z ∈ primitiveRoots 5 ℂ, f z =
      ∏ i ∈ Icc 1 4, f (ζ^i) := by
  symm
  refine prod_bij (fun i _ => ζ^i) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro i hi
    obtain ⟨hi1,hi2⟩ := mem_Icc.mp hi
    exact (mem_primitiveRoots (by decide)).mpr
      (h.pow_of_coprime _ (by interval_cases i <;> decide))
  · intro i hi j hj
    rw [mem_Icc] at hi hj
    exact h.pow_inj (by omega) (by omega)
  · intro z hz
    rw [mem_primitiveRoots (by decide)] at hz
    obtain ⟨i,hi,rfl⟩ := h.eq_pow_of_pow_eq_one hz.pow_eq_one
    have : i ≠ 0 := fun e => hz.ne_one (by decide) (by simp [e])
    exact ⟨i, mem_Icc.mpr (by omega), rfl⟩

include m

private theorem eval_row (ok : Valid q.val d s g a) (f : ℂ → ℂ) (N : ℂ)
    (hf : ∀ x, ∑ i : Fin 5, x^i.val * (a i:ℂ) = f x)
    (hN : ∀ x : ℂ, x^5 = 1 → x ≠ 1 →
      f x * f (x^2) * f (x^3) * f (x^4) = N)
    (hg : V.GoodAt (ratPlace q)) (χ : Character q 5) :
    χ.V V.spec = N ∧ ∀ z : ℂ, IsPrimitiveRoot z 5 → χ.theta V.spec z = f (χ.dir z g) := by
  obtain ⟨u,hu,hi,he⟩ := enum ok
  let w z := χ.dir z g
  let k := (χ u⁻¹).val
  have e (z : ℂ) (hz : IsPrimitiveRoot z 5) : w z = z^k := by
    unfold w
    rw [← hi]
    exact χ.dir_pow (by decide) hz.pow_eq_one _
  have p (z : ℂ) (hz : IsPrimitiveRoot z 5) : w z ^ 5 = 1 := by
    rw [e z hz, pow_right_comm, hz.pow_eq_one, one_pow]
  have e' (z : ℂ) (r : ℕ) : (χ.dir z)⁻¹ (u^r).val = w z ^ r := by
    rw [Units.val_pow_eq_pow_val, map_pow, MulChar.inv_apply, Ring.inverse_unit, hi]
  have hθ (z : ℂ) (hz : IsPrimitiveRoot z 5) : χ.theta V.spec z = f (w z) := by
    rw [(m.coeff q).theta χ hg hz.pow_eq_one (hz.ne_one (by decide)),
      ← he.sum_comp, Fintype.sum_prod_type, ← hf]
    refine sum_congr rfl fun i _ => ?_
    rw [← m.mark_sum ok u hu, Int.cast_sum, mul_sum]
    exact sum_congr rfl fun j _ => by rw [e', pow_add, pow_mul, p z hz, one_pow, mul_one]
  refine ⟨?_, hθ⟩
  obtain ⟨ζ,hζ⟩ : ∃ ζ : ℂ, IsPrimitiveRoot ζ 5 := ⟨_,isPrimitiveRoot_exp _ (by decide)⟩
  have hn : w ζ ≠ 1 := by
    intro hz
    refine inv_ne_one.mpr (χ.dir_ne hζ.pow_eq_one (hζ.ne_one (by decide))) ?_
    ext v
    rw [MulChar.one_apply v.isUnit]
    obtain ⟨i,rfl⟩ := he.2 v
    rw [e', hz, one_pow]
  rw [← χ.prod_theta V.toAV (by decide) V.dim_eq_one, pow_prod _ hζ]
  trans ∏ i ∈ Icc 1 4, f (w ζ ^ i)
  · refine prod_congr rfl fun i hi' => ?_
    obtain ⟨hi1,hi2⟩ := mem_Icc.mp hi'
    have hz := hζ.pow_of_coprime i (by interval_cases i <;> decide)
    rw [hθ _ hz, e _ hz, e _ hζ, pow_right_comm]
  · rw [show Icc 1 4 = ({1,2,3,4} : Finset ℕ) by decide]
    simpa [mul_assoc] using hN _ (p _ hζ) hn

private def R (x : ℂ) := 16 + 2*x - 2*x^2 - 16*x^3

omit m in
private theorem Rprod (x : ℂ) (h : x^5 = 1) (hn : x ≠ 1) :
    R x * R (x^2) * R (x^3) * R (x^4) = 2^4 * 5^3 * 11^2 := by
  unfold R
  grind

theorem examples (good : ∀ q : Nat.Primes, q.val = 191 ∨ q.val = 241 →
      V.GoodAt (ratPlace q)) : BSDSpec.P8.Packet.Examples V.spec where
  vanishing q e := by
    have hg := good q (.inl e)
    have ok := e.symm ▸ valid191
    refine ⟨Character.nonempty q 5 (by rw [e]; decide), fun χ => ?_⟩
    obtain ⟨v,t⟩ := m.eval_row ok (fun _ => 0) 0 (by simp) (by simp) hg χ
    exact ⟨χ.sound_ec V hg, v, fun z hz =>
      ⟨(χ.theta_eq_zero _ hz.pow_eq_one (hz.ne_one (by decide))).mp (t z hz), t z hz⟩⟩
  three q e := by
    have hg := good q (.inr e)
    have ok := e.symm ▸ valid241
    refine ⟨Character.nonempty q 5 (by rw [e]; decide), fun χ => ?_⟩
    have pol (x : ℂ) : ∑ i : Fin 5, x^i.val * (list241 i:ℂ) = R x := by
      simp [Fin.sum_univ_five, list241, R]
      ring
    obtain ⟨v,t⟩ := m.eval_row ok R _ pol Rprod hg χ
    exact ⟨χ.sound_ec V hg, v, fun z hz =>
      ⟨(χ.V_ne_iff _).mp (by rw [v]; norm_num) z hz, by simpa [R] using t z hz⟩⟩

theorem examples389 (cond : V.conductor = 389 * 4^2) :
    BSDSpec.P8.Packet.Examples V.spec := by
  refine m.examples fun q eq => ?_
  rw [V.goodAt_iff_degree, V.dim_eq_one, mul_one]
  change V.degree q = 2
  rw [V.degree_two, cond]
  rcases eq with h|h <;> rw [h] <;> decide

end Marks
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Packet

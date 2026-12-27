module
public import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.RingTheory.ZMod.UnitsCyclic

/-! p-power primitive character facts. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Rohrlich

open DirichletCharacter

variable (p : ℕ) [Fact p.Prime]

lemma primitive_iff (k : ℕ) (χ : DirichletCharacter ℂ (p^(k+1))) :
    χ.IsPrimitive ↔ ¬ χ.FactorsThrough (p^k) := by
  have hp := Fact.out (p := p.Prime)
  constructor
  · intro h h'
    have : χ.conductor ≤ p^k := Nat.sInf_le h'
    rw [h] at this
    exact this.not_gt (pow_lt_pow_right₀ hp.one_lt (Nat.lt_succ_self k))
  · intro h
    obtain ⟨j, hj, e⟩ := (Nat.dvd_prime_pow hp).mp χ.conductor_dvd_level
    rcases hj.eq_or_lt with rfl'|hl
    · rw [isPrimitive_def, e, rfl']
    · exact (h (χ.factorsThrough_conductor.mono χ
        (by rw [e]; exact pow_dvd_pow _ (by omega)) (pow_dvd_pow _ (by omega)))).elim

private theorem generator_order (j : ℕ) :
    orderOf (1 + (p : ZMod (p^(j+2)))^2) = p^j := by
  have hp := Fact.out (p := p.Prime)
  simpa using ZMod.orderOf_one_add_mul_prime_pow hp 2 (by decide) (by have := hp.two_le; omega)
    1 (by exact_mod_cast hp.not_dvd_one) j

private theorem generator_unit (j : ℕ) : IsUnit (1 + (p : ZMod (p^(j+2)))^2) :=
  IsOfFinOrder.isUnit (orderOf_pos_iff.mp (by rw [generator_order]; exact pow_pos (Fact.out (p := p.Prime)).pos _))

private def gen (j : ℕ) := (generator_unit p j).unit

private lemma gen_order (j : ℕ) : orderOf (gen p j) = p^j := by
  rw [← orderOf_units]
  exact generator_order p j

private def last (j : ℕ) : (ZMod (p^(j+3)))ˣ := gen p (j+1) ^ p^j

private def fall (j : ℕ) : (ZMod (p^(j+3)))ˣ →* (ZMod (p^(j+2)))ˣ :=
  ZMod.unitsMap (pow_dvd_pow p (by omega))

private lemma last_order (j : ℕ) : orderOf (last p j) = p := by
  rw [last, orderOf_pow_of_dvd (NeZero.ne _) (by rw [gen_order]; exact pow_dvd_pow _ (by omega)),
    gen_order, pow_succ, Nat.mul_div_cancel_left _ (NeZero.pos _)]

private lemma last_fall (j : ℕ) : fall p j (last p j) = 1 := by
  have : fall p j (gen p (j+1)) = gen p j := by
    ext
    change ZMod.castHom (pow_dvd_pow p (by omega : j+2 ≤ j+3)) _ (1+p^2) = 1+(p : ZMod (p^(j+2)))^2
    rw [map_add, map_one, map_pow, map_natCast]
  rw [last, map_pow, this, ← gen_order p j]
  exact pow_orderOf_eq_one _

private lemma last_generates (j : ℕ) : Subgroup.zpowers (last p j) = (fall p j).ker := by
  refine Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr (last_fall p j)) ?_
  rw [Nat.card_zpowers, last_order]
  refine Nat.le_of_mul_le_mul_right ?_ (Nat.card_pos (α := (fall p j).range))
  rw [← Subgroup.index_ker, Subgroup.card_mul_index, Subgroup.index_ker,
    fall, MonoidHom.range_eq_top.mpr (ZMod.unitsMap_surjective _), Subgroup.card_top]
  simp only [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient,
    Nat.totient_prime_pow_succ (Fact.out (p := p.Prime))]
  exact le_of_eq (by ring)

private lemma last_detect (j : ℕ) (χ : DirichletCharacter ℂ (p^(j+3))) :
    χ.IsPrimitive ↔ χ (last p j) ≠ 1 := by
  rw [primitive_iff p (j+2), factorsThrough_iff_ker_unitsMap (pow_dvd_pow _ (by omega))]
  change (¬ (fall p j).ker ≤ _) ↔ _
  rw [← last_generates, Subgroup.zpowers_le, MonoidHom.mem_ker, Units.ext_iff]
  rfl

lemma exists_primitive (k : ℕ) (hk : 3 ≤ k) (s : ℂ) (hs : s^2=1) :
    ∃ χ : DirichletCharacter ℂ (p^k), χ.IsPrimitive ∧ χ (-1) = s := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hp := Fact.out (p := p.Prime)
  have enough (n : ℕ) [NeZero n] : HasEnoughRootsOfUnity ℂ n :=
    ⟨⟨_, Complex.isPrimitiveRoot_exp n (NeZero.ne _)⟩, inferInstance⟩
  have gl : (last p j).val ≠ 1 := by
    intro h
    have h1 : last p j = 1 := Units.ext h
    have := last_order p j
    rw [h1, orderOf_one] at this
    exact hp.ne_one this.symm
  obtain ⟨χ,hχ⟩ := exists_apply_ne_one_of_hasEnoughRootsOfUnity ℂ gl
  by_cases e : χ (-1) = s
  · exact ⟨χ, (last_detect p j χ).mpr hχ, e⟩
  have low : (-1 : ZMod (p^(j+2))) ≠ 1 := by
    have ge : 2^2 ≤ p^(j+2) := by have := hp.two_le; gcongr <;> omega
    intro h
    have dvd : p^(j+2) ∣ 2 := by
      rw [← ZMod.natCast_eq_zero_iff]
      push_cast
      linear_combination -h
    have := Nat.le_of_dvd (by decide) dvd
    omega
  obtain ⟨η,hη⟩ := exists_apply_ne_one_of_hasEnoughRootsOfUnity ℂ low
  have en : χ (-1) = -s :=
    (sq_eq_sq_iff_eq_or_eq_neg.mp (by rw [hs, ← map_pow]; simp)).resolve_left e
  have hn : η (-1) = -1 :=
    (sq_eq_sq_iff_eq_or_eq_neg.mp (by rw [← map_pow]; simp)).resolve_left hη
  have d : p^(j+2) ∣ p^(j+3) := pow_dvd_pow _ (by omega)
  have atUnit (u : (ZMod (p^(j+3)))ˣ) : changeLevel d η u = η (fall p j u) := by
    change ((changeLevel d η).toUnitHom u).val = _
    rw [changeLevel_toUnitHom]
    rfl
  refine ⟨χ * changeLevel d η, (last_detect ..).mpr ?_, ?_⟩
  · rwa [MulChar.mul_apply, atUnit, last_fall, Units.val_one, map_one, mul_one]
  · have nf : (fall p j (-1)).val = -1 := by
      change ZMod.castHom d _ (-1) = _
      simp only [map_neg,map_one]
    have hm := atUnit (-1)
    rw [nf, hn] at hm
    rw [MulChar.mul_apply, en, show changeLevel d η (-1) = -1 from hm]
    ring

def band {q : ℕ} (χ : DirichletCharacter ℂ q) (B : ℕ) : Subgroup (ZMod q)ˣ :=
  (χ.toUnitHom ^ B).ker

lemma mem_band {q : ℕ} (χ : DirichletCharacter ℂ q) (B : ℕ) (u : (ZMod q)ˣ) :
    u ∈ band χ B ↔ χ u ^ B = 1 := by
  rw [band, MonoidHom.mem_ker, MonoidHom.pow_apply, Units.ext_iff, Units.val_pow_eq_pow_val]
  rfl

lemma card_band (k : ℕ) (hk : 3 ≤ k) (χ : DirichletCharacter ℂ (p^k)) (hχ : χ.IsPrimitive)
    (B : ℕ) (hB : 0 < B) :
    Nat.card (band χ B) ≤ p^2 * B := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
  let u := gen p (j+1)
  have ord : orderOf (χ.toUnitHom u) = p^(j+1) := by
    apply orderOf_eq_prime_pow
    · rw [← map_pow, Units.ext_iff]
      exact (last_detect ..).mp hχ
    · rw [← map_pow, show u^p^(j+1) = 1 by
        simpa only [u, gen_order] using pow_orderOf_eq_one u, map_one]
  have div : orderOf (χ.toUnitHom u) ∣ B * (band χ B).index := by
    rw [orderOf_dvd_iff_pow_eq_one, mul_comm, pow_mul, ← map_pow]
    have mem := (band χ B).pow_index_mem u
    rw [band, MonoidHom.mem_ker, MonoidHom.pow_apply] at mem
    exact mem
  have ip : 0 < (band χ B).index := by rw [band, Subgroup.index_ker]; exact Nat.card_pos
  refine Nat.le_of_mul_le_mul_right ?_ ip
  rw [Subgroup.card_mul_index, Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, mul_assoc]
  refine (Nat.totient_le _).trans ?_
  rw [ord] at div
  calc
    _ = p^2 * p^(j+1) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.le_of_dvd (Nat.mul_pos hB ip) div)

lemma band_regular (k : ℕ) (hk : 3 ≤ k) (χ : DirichletCharacter ℂ (p^k)) (hχ : χ.IsPrimitive)
    (B : ℕ) (hB : p ∣ B) (a : ZMod (p^k)) (ha : ¬ IsUnit a) :
    ∃ u ∈ band χ B, χ u.val ≠ 1 ∧ u.val * a = a := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
  refine ⟨last p j, (mem_band ..).mpr ?_, (last_detect ..).mp hχ, ?_⟩
  · have : last p j ^ B = 1 := orderOf_dvd_iff_pow_eq_one.mp (by rwa [last_order])
    rw [← map_pow, ← Units.val_pow_eq_pow_val, this, Units.val_one, map_one]
  rw [← ZMod.natCast_zmod_val a, ZMod.isUnit_natCast_iff_not_dvd_pow Fact.out (by omega),
    not_not] at ha
  let x := (last p j).val - 1
  have : p^(j+2) ∣ x.val := by
    rw [← ZMod.natCast_eq_zero_iff]
    let r := ZMod.castHom (pow_dvd_pow p (by omega : j+2 ≤ j+3)) (ZMod (p^(j+2)))
    rw [← map_natCast r, ZMod.natCast_zmod_val]
    unfold x
    rw [map_sub, map_one]
    change (fall p j (last p j)).val - 1 = 0
    rw [last_fall, Units.val_one, sub_self]
  rw [← sub_eq_zero, ← sub_one_mul]
  change x * a = 0
  rw [← ZMod.natCast_zmod_val x, ← ZMod.natCast_zmod_val a, ← Nat.cast_mul,
    ZMod.natCast_eq_zero_iff]
  exact mul_dvd_mul this ha

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Rohrlich

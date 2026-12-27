module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Auto.Hecke
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Auto.LevelAPI

/-!
# The Iwahori and standard neighbors

* `iwRep` and its `Reps`
* `weylLocal` and local Iwahori calculation
* `neighborLocal`; criterion for matching an arbitrary local matrix
* global `neighbor` (`hecke_eq_sum`), permutation at spherical level
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Auto

variable {q r : Nat.Primes}

/-! ## The compact modulo Iwahori -/

/-- Representatives for K/I. -/
def iwRep (q : Nat.Primes) : Option (ZMod q) → GL2 ℤ_[q]
  | none => 1
  | some i => GL2.upper (i.val : ℤ_[q]) * GL2.swap

@[simp] lemma iwRep_none : iwRep q none = 1 := rfl

@[simp] lemma iwRep_some (i : ZMod q) :
    iwRep q (some i) = GL2.upper (i.val : ℤ_[q]) * GL2.swap := rfl

open scoped OnePoint

lemma iw_coset (g h : GL2 ℤ_[q]) :
    g⁻¹ * h ∈ (iw q).sub ↔
      reduceK q g • (∞ : OnePoint (ZMod q)) = reduceK q h • (∞ : OnePoint (ZMod q)) := by
  rw [mem_iw, ← GL2.smul_infty_eq, map_mul, map_inv, mul_smul, inv_smul_eq_iff, eq_comm]

lemma iwRep_infty (i : Option (ZMod q)) :
    reduceK q (iwRep q i) • (∞ : OnePoint (ZMod q)) = i := by
  cases i with
  | none => change _ = ∞; simp
  | some i =>
    change _ = (↑i : OnePoint (ZMod q))
    simp [GL2.smul_infty, GL2.mul_apply]

lemma iw_reps (q : Nat.Primes) : Reps (iw q).sub ⊤ (iwRep q) where
  mem _ := Subgroup.mem_top _
  inj h := by
    rw [iw_coset, iwRep_infty, iwRep_infty] at h
    exact h
  cover x _ := by
    refine ⟨reduceK q x • (∞ : OnePoint (ZMod q)), ?_⟩
    rw [iw_coset, iwRep_infty]

lemma Level.iw_reps {K : Level} (h : K q = ⊤) :
    Reps (K.update q (iw q)).sub K.sub (fun i => hereK q (iwRep q i)) := by
  have hr : Reps (iw q).sub (⊤ : LocalLevel q).sub (iwRep q) := Auto.iw_reps q
  simpa [Level.update_eq h] using Level.reps_update K hr

lemma trK_eq_sum {V : Type*} [AddCommGroup V] [DistribMulAction G V]
    (q : Nat.Primes) (x : V) :
    trK q x = ∑ i, hereK q (iwRep q i) • x := by
  simp [Fintype.sum_option, trK_apply, unip]

/-! ## Weyl element -/

lemma norm_uniformizer (q : Nat.Primes) :
    ‖(uniformizer q : ℚ_[q])‖ = ((q : ℕ) : ℝ)⁻¹ :=
  Padic.norm_p

def weylLocal (q : Nat.Primes) : GL2 ℚ_[q] :=
  GL2.swap * GL2.diag (uniformizer q) 1

lemma weylLocal_eq (q : Nat.Primes) :
    weylLocal q = GL2.diag 1 (uniformizer q) * GL2.swap :=
  GL2.swap_diag ..

lemma weylLocal_mul (q : Nat.Primes) :
    weylLocal q * weylLocal q = GL2.scalar (uniformizer q) := by
  nth_rw 1 [weylLocal_eq]
  rw [weylLocal, mul_assoc, ← mul_assoc GL2.swap, GL2.swap_mul_swap,
      one_mul, GL2.diag_mul, mul_one, one_mul, GL2.diag_self]

open scoped Matrix

@[simp] lemma mat_weylLocal :
    (weylLocal q).mat = !![0, 1; ((q : ℕ) : ℚ_[q]), 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [weylLocal, GL2.mul_apply]

lemma weylLocal_conj (g : GL2 ℚ_[q]) :
    ((weylLocal q)⁻¹ * g * weylLocal q).mat =
      !![g 1 1, ((q : ℕ) : ℚ_[q])⁻¹ * g 1 0; g 0 1 * (q : ℕ), g 0 0] := by
  have hq : ((q : ℕ) : ℚ_[q]) ≠ 0 := by exact_mod_cast q.property.ne_zero
  rw [weylLocal, mul_inv_rev, GL2.inv_diag, GL2.inv_swap]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [GL2.mul_apply]
  rw [mul_right_comm, inv_mul_cancel₀ hq, one_mul]

lemma weylLocal_conj_double (g : GL2 ℚ_[q]) :
    (weylLocal q)⁻¹ * ((weylLocal q)⁻¹ * g * weylLocal q) * weylLocal q = g := by
  let w := weylLocal q
  calc
    _ = (w*w)⁻¹ * g * (w*w) := by simp [w, mul_assoc]
    _ = g := by rw [weylLocal_mul, mul_assoc, ← (GL2.scalar_commute _ g).eq,
                      inv_mul_cancel_left]

lemma norm_div_uniformizer (x : ℚ_[q]) :
    ‖((q : ℕ) : ℚ_[q])⁻¹ * x‖ ≤ 1 ↔ ‖x‖ ≤ ((q : ℕ) : ℝ)⁻¹ := by
  have hq := q.property.pos
  rw [norm_mul, norm_inv, Padic.norm_p, inv_mul_le_iff₀ (by positivity), mul_one]

lemma mem_iw_iff_conj (k : GL2 ℤ_[q]) :
    k ∈ (iw q).sub ↔
      (weylLocal q)⁻¹ * includeK q k * weylLocal q ∈ (includeK q).range := by
  rw [mem_iw, reduceK_apply, mod_eq_zero_norm, mem_range_includeK',
      weylLocal_conj]
  constructor
  · intro h
    constructor
    · intro i j
      fin_cases i <;> fin_cases j
      · exact (k 1 1).2
      · exact (norm_div_uniformizer _).mpr h
      · change ‖_ * ((q : ℕ) : ℚ_[q])‖ ≤ 1
        rw [norm_mul, Padic.norm_p]
        refine (mul_le_of_le_one_right (norm_nonneg _) ?_).trans (k 0 1).2
        exact inv_le_one_of_one_le₀ (by exact_mod_cast q.property.one_lt.le)
      · exact (k 0 0).2
    · rw [map_mul, map_mul, map_inv, mul_right_comm, inv_mul_cancel,
          one_mul, det_includeK]
      exact (mem_range_includeUnit _).mp ⟨_, rfl⟩
  · exact fun h => (norm_div_uniformizer _).mp (h.1 0 1)

lemma mem_iw_image (g : GL2 ℚ_[q]) :
    g ∈ (iw q).image ↔
      g ∈ (includeK q).range ∧
      (weylLocal q)⁻¹ * g * weylLocal q ∈ (includeK q).range := by
  constructor
  · rintro ⟨k, hk, rfl⟩
    exact ⟨⟨_, rfl⟩, (mem_iw_iff_conj _).mp hk⟩
  · rintro ⟨⟨k, rfl⟩, h⟩
    exact ⟨k,(mem_iw_iff_conj _).mpr h, rfl⟩

lemma weylLocal_normalizer (q : Nat.Primes) :
    weylLocal q ∈ Subgroup.normalizer (iw q).image := by
  rw [Subgroup.mem_normalizer_iff'']
  intro g
  rw [mem_iw_image, mem_iw_image, weylLocal_conj_double, and_comm]

lemma here_weylLocal (q : Nat.Primes) : here q (weylLocal q) = weyl q := by
  simp [weylLocal, weyl, hereK, diagL]

@[simp] lemma weyl_self (q : Nat.Primes) : weyl q q = weylLocal q := by
  simp [← here_weylLocal]

@[simp] lemma weyl_ne (h : r ≠ q) : weyl q r = 1 := by
  simp [← here_weylLocal, h]

lemma weyl_eq (q : Nat.Primes) :
    weyl q = diagR q * hereK q GL2.swap := by
  rw [← here_weylLocal, weylLocal_eq]
  simp [diagR, hereK]

lemma weyl_mul (q : Nat.Primes) :
    weyl q * weyl q = here q (GL2.scalar (uniformizer q)) := by
  rw [← here_weylLocal, ← map_mul, weylLocal_mul]

lemma weyl_mul_mem_center (q : Nat.Primes) :
    weyl q * weyl q ∈ Subgroup.center G := by
  rw [weyl_mul]
  exact here_scalar_mem_center _

lemma Level.weyl_normalizer {K : Level} (h : K q = iw q) :
    weyl q ∈ Subgroup.normalizer K.sub := by
  rw [← here_weylLocal, here_normalizer, h]
  exact weylLocal_normalizer q

/-! ## Local neighbors -/

def neighborLocal (q : Nat.Primes) : Option (ZMod q) → GL2 ℚ_[q]
  | none => GL2.diag 1 (uniformizer q)
  | some i => GL2.upper (i.val : ℚ_[q]) * GL2.diag (uniformizer q) 1

@[simp] lemma neighborLocal_none :
    neighborLocal q none = GL2.diag 1 (uniformizer q) := rfl

@[simp] lemma neighborLocal_some (i : ZMod q) :
    neighborLocal q (some i) = GL2.upper (i.val : ℚ_[q]) * GL2.diag (uniformizer q) 1 := rfl

@[simp] lemma det_neighborLocal (i : Option (ZMod q)) :
    (neighborLocal q i).det = uniformizer q := by
  cases i <;> simp

lemma neighborLocal_coset (i : Option (ZMod q)) :
    (neighborLocal q i)⁻¹ * (includeK q (iwRep q i) * weylLocal q) ∈
      (includeK q).range := by
  cases i with
  | none =>
    refine ⟨GL2.swap, ?_⟩
    simp [weylLocal_eq, -GL2.inv_diag]
  | some i =>
    rw [iwRep_some, map_mul, includeK_upper, includeK_swap, weylLocal,
        mul_assoc (GL2.upper _), ← mul_assoc GL2.swap, GL2.swap_mul_swap, one_mul,
        neighborLocal_some, PadicInt.coe_natCast, inv_mul_cancel]
    exact Subgroup.one_mem _

lemma neighborLocal_act (k : GL2 ℤ_[q]) (i j : Option (ZMod q)) :
    (neighborLocal q j)⁻¹ * (includeK q k * neighborLocal q i) ∈ (includeK q).range ↔
      (iwRep q j)⁻¹ * (k * iwRep q i) ∈ (iw q).sub := by
  let r (i) := includeK q (iwRep q i) * weylLocal q
  have e :
      (r j)⁻¹ * (includeK q k * r i) ∈ (includeK q).range ↔
      (iwRep q j)⁻¹ * (k * iwRep q i) ∈ (iw q).sub := by
    rw [mem_iw_iff_conj]
    simp only [r, map_mul, map_inv, mul_inv_rev, mul_assoc]
  rw [← e]
  have hi := coset_left (neighborLocal_coset i) (includeK q k)
  have hj := neighborLocal_coset j
  exact ⟨fun h => coset_trans (coset_symm hj) (coset_trans h hi),
         fun h => coset_trans hj (coset_trans h (coset_symm hi))⟩

lemma neighborLocal_act_cusp (k : GL2 ℤ_[q]) (i j : OnePoint (ZMod q)) :
    (neighborLocal q j)⁻¹ * (includeK q k * neighborLocal q i) ∈ (includeK q).range ↔
      reduceK q k • i = j := by
  rw [neighborLocal_act, iw_coset, iwRep_infty, map_mul, mul_smul, iwRep_infty, eq_comm]

lemma neighborLocal_inj {i j : Option (ZMod q)}
    (h : (neighborLocal q i)⁻¹ * neighborLocal q j ∈ (includeK q).range) :
    i = j := by
  have hij := (neighborLocal_act 1 j i).mp (by simpa using h)
  exact (iw_reps q).inj (by simpa using hij)

lemma neighborLocal_perm {x : GL2 ℚ_[q]} (hx : x ∈ (includeK q).range) :
    ∃ e : Equiv.Perm (Option (ZMod q)), ∀ i,
      (neighborLocal q (e i))⁻¹ * (x * neighborLocal q i) ∈ (includeK q).range := by
  obtain ⟨k, rfl⟩ := hx
  obtain ⟨e, he⟩ := (iw_reps q).perm (Subgroup.mem_top k)
  exact ⟨e, fun i => (neighborLocal_act k _ _).mpr (he i)⟩

/-! ## Local double coset criterion -/

/-- Integral entries and determinant q times unit. -/
structure IsNeighbor (g : GL2 ℚ_[q]) : Prop where
  integral (i j : Fin 2) : ‖g i j‖ ≤ 1
  det : ‖(g.det : ℚ_[q])‖ = ((q : ℕ) : ℝ)⁻¹

lemma neighborLocal_isNeighbor (i : Option (ZMod q)) :
    IsNeighbor (neighborLocal q i) where
  integral j k := by
    have hnat (n : ℕ) : ‖(n : ℚ_[q])‖ ≤ 1 := by
      simpa using (n : ℤ_[q]).property
    have hq : ((q : ℕ) : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀
      (by exact_mod_cast q.property.one_lt.le)
    cases i <;> fin_cases j <;> fin_cases k <;>
      simp [GL2.mul_apply, -ZMod.natCast_val, hnat, hq]
  det := by rw [det_neighborLocal, norm_uniformizer]

lemma integral_mul {g h : GL2 ℚ_[q]} (hg : ∀ i j, ‖g i j‖ ≤ 1)
    (hh : ∀ i j, ‖h i j‖ ≤ 1) (i j : Fin 2) :
    ‖(g * h) i j‖ ≤ 1 := by
  rw [GL2.mul_apply]
  refine (Padic.nonarchimedean _ _).trans (max_le ?_ ?_) <;>
    rw [norm_mul] <;> exact _root_.le_trans (_root_.mul_le_of_le_one_left (norm_nonneg _) (hg _ _)) (hh _ _)

namespace IsNeighbor

variable {g k : GL2 ℚ_[q]}

lemma right (hg : IsNeighbor g) (hk : k ∈ (includeK q).range) : IsNeighbor (g * k) := by
  rw [mem_range_includeK'] at hk
  exact ⟨integral_mul hg.integral hk.1, by simp [hg.det, hk.2]⟩

lemma left (hg : IsNeighbor g) (hk : k ∈ (includeK q).range) : IsNeighbor (k * g) := by
  rw [mem_range_includeK'] at hk
  exact ⟨integral_mul hk.1 hg.integral, by simp [hg.det, hk.2]⟩

def entry (hg : IsNeighbor g) (i j : Fin 2) : ℤ_[q] :=
  ⟨g i j, hg.integral i j⟩

@[simp] lemma coe_entry (hg : IsNeighbor g) (i j : Fin 2) :
    (hg.entry i j : ℚ_[q]) = g i j := rfl

def modQ (hg : IsNeighbor g) (i j : Fin 2) : ZMod q :=
  PadicInt.toZMod (hg.entry i j)

lemma det_modQ (hg : IsNeighbor g) :
    hg.modQ 0 0 * hg.modQ 1 1 = hg.modQ 0 1 * hg.modQ 1 0 := by
  rw [← sub_eq_zero]
  simp only [modQ, ← map_mul, ← map_sub, mod_eq_zero_norm, PadicInt.coe_sub,
    PadicInt.coe_mul, coe_entry, ← GL2.det_eq, hg.det, le_refl]

private lemma coset_iff (hg : IsNeighbor g) (i : Option (ZMod q)) :
    (neighborLocal q i)⁻¹ * g ∈ (includeK q).range ↔
      ∀ a b, ‖((neighborLocal q i)⁻¹ * g) a b‖ ≤ 1 := by
  rw [mem_range_includeK', map_mul, map_inv, det_neighborLocal,
      Units.val_mul, norm_mul, Units.val_inv_eq_inv_val, norm_inv,
      norm_uniformizer, hg.det, inv_mul_cancel₀ _, and_iff_left rfl]
  have hq := q.property.pos
  positivity

lemma coset_none (hg : IsNeighbor g) :
    (neighborLocal q none)⁻¹ * g ∈ (includeK q).range ↔
      ∀ j, hg.modQ 1 j = 0 := by
  rw [hg.coset_iff, Fin.forall_fin_two]
  simp [GL2.mul_apply, hg.integral, modQ, mod_eq_zero_norm, norm_div_uniformizer,
        -norm_mul]

lemma coset_some (hg : IsNeighbor g) (i : ZMod q) :
    (neighborLocal q (some i))⁻¹ * g ∈ (includeK q).range ↔
      ∀ j, hg.modQ 0 j = i * hg.modQ 1 j := by
  rw [hg.coset_iff, Fin.forall_fin_two, neighborLocal_some, mul_inv_rev, mul_assoc]
  simp [GL2.mul_apply, hg.integral, norm_div_uniformizer,
        -norm_mul, -ZMod.natCast_val, -Fin.forall_fin_two]
  refine forall_congr' fun j => ?_
  simpa [modQ, sub_eq_zero, ← sub_eq_add_neg, -ZMod.natCast_val, ZMod.natCast_zmod_val] using
    (mod_eq_zero_norm (hg.entry 0 j - (i.val : ℤ_[q]) * hg.entry 1 j)).symm

lemma cover (hg : IsNeighbor g) :
    ∃ i, (neighborLocal q i)⁻¹ * g ∈ (includeK q).range := by
  by_cases h : ∀ j, hg.modQ 1 j = 0
  · exact ⟨none, hg.coset_none.mpr h⟩
  obtain ⟨k, hk⟩ := not_forall.mp h
  refine ⟨some (hg.modQ 0 k / hg.modQ 1 k), (hg.coset_some _).mpr fun j => ?_⟩
  rw [div_mul_eq_mul_div, eq_div_iff hk]
  fin_cases k <;> fin_cases j
  · rfl
  · exact hg.det_modQ.symm
  · exact hg.det_modQ
  · rfl

end IsNeighbor

lemma isNeighbor_iff (g : GL2 ℚ_[q]) :
    IsNeighbor g ↔ ∃ i, (neighborLocal q i)⁻¹ * g ∈ (includeK q).range := by
  refine ⟨IsNeighbor.cover, ?_⟩
  rintro ⟨i, hi⟩
  simpa using (neighborLocal_isNeighbor i).right hi

lemma neighborLocal_upper_coset (x : ℤ_[q]) :
    (neighborLocal q (some (PadicInt.toZMod x)))⁻¹ *
      (GL2.upper (x : ℚ_[q]) * GL2.diag (uniformizer q) 1) ∈
      (includeK q).range := by
  have h : (reduceK q (GL2.upper x)) • (↑(0 : ZMod q) : OnePoint (ZMod q)) =
      (↑(PadicInt.toZMod x) : OnePoint (ZMod q)) := by
    simp [GL2.smul_zero]
  have h' := (neighborLocal_act_cusp (GL2.upper x) _ _).mpr h
  change (neighborLocal q (some (PadicInt.toZMod x)))⁻¹ *
    (_ * neighborLocal q (some 0)) ∈ _ at h'
  simpa using h'

/-! ## Global neighbors -/

def neighbor (q : Nat.Primes) (i : Option (ZMod q)) : G :=
  here q (neighborLocal q i)

lemma neighbor_none : neighbor q none = diagR q := rfl

lemma neighbor_some (i : ZMod q) :
    neighbor q (some i) = unip q i * diagL q := by
  simp [neighbor, unip, hereK, diagL, -ZMod.natCast_val]

@[simp] lemma neighbor_self (i : Option (ZMod q)) :
    neighbor q i q = neighborLocal q i :=
  here_self _

@[simp] lemma neighbor_ne (i : Option (ZMod q)) (h : r ≠ q) :
    neighbor q i r = 1 :=
  here_ne _ h

lemma hecke_eq_sum {V : Type*} [AddCommGroup V] [DistribMulAction G V]
    (q : Nat.Primes) (x : V) :
    hecke q x = ∑ i, neighbor q i • x := by
  rw [hecke_apply, add_comm, up_apply, Fintype.sum_option, neighbor_none]
  simp only [neighbor_some]

lemma neighbor_inj {K : Level} {i j : Option (ZMod q)}
    (h : (neighbor q i)⁻¹ * neighbor q j ∈ K.sub) :
    i = j := by
  apply neighborLocal_inj
  simpa using LocalLevel.le_image (h q)

lemma neighbor_perm {K : Level} (hK : K q = ⊤) {g : G} (hg : g ∈ K.sub) :
    ∃ e : Equiv.Perm (Option (ZMod q)), ∀ i,
      (neighbor q (e i))⁻¹ * (g * neighbor q i) ∈ K.sub := by
  obtain ⟨e, he⟩ := neighborLocal_perm (LocalLevel.le_image (hg q))
  refine ⟨e, fun i r => ?_⟩
  by_cases h : r = q
  · subst r; simpa [hK] using he i
  · simpa [h] using hg r

lemma neighbor_cover {K : Level} (hK : K q = ⊤) {g : G}
    (hg : IsNeighbor (g q)) (ho : ∀ r ≠ q, g r ∈ (K r).image) :
    ∃! i, (neighbor q i)⁻¹ * g ∈ K.sub := by
  refine existsUnique_of_exists_of_unique ?_ (fun _ _ hx hy =>
    neighbor_inj (coset_trans hx (coset_symm hy)))
  obtain ⟨i, hi⟩ := hg.cover
  refine ⟨i, fun r => ?_⟩
  by_cases h : r = q
  · subst r; simpa [hK] using hi
  · simpa [h] using ho r h

lemma Level.mem_update_iw {K : Level} (hK : K q = ⊤) (g : G) :
    g ∈ (K.update q (iw q)).sub ↔
      g ∈ K.sub ∧ (weyl q)⁻¹ * g * weyl q ∈ K.sub := by
  rw [mem_sub, mem_sub, mem_sub, ← forall_and]
  refine forall_congr' fun r => ?_
  by_cases h : r = q
  · subst r; simpa [hK] using mem_iw_image (g q)
  · simp [h]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Auto

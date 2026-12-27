module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Auto.HeckeAPI

/-!
# Local and global Fricke operators

`fricke q n`: [[0,1],[q^n,0]] at q. Local calculation generalizes
`Neighbors` (same proofs; we separately prove degree 1 there to
minimize upstream API changes).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Auto

variable {q r : Nat.Primes} {n : ℕ}

def frickeLocal (q : Nat.Primes) (n : ℕ) : GL2 ℚ_[q] :=
  GL2.swap * GL2.diag (uniformizer q ^ n) 1

lemma frickeLocal_eq (q : Nat.Primes) (n : ℕ) :
    frickeLocal q n = GL2.diag 1 (uniformizer q ^ n) * GL2.swap :=
  GL2.swap_diag ..

lemma frickeLocal_mul (q : Nat.Primes) (n : ℕ) :
    frickeLocal q n * frickeLocal q n = GL2.scalar (uniformizer q ^ n) := by
  nth_rw 1 [frickeLocal_eq]
  rw [frickeLocal, mul_assoc, ← mul_assoc GL2.swap, GL2.swap_mul_swap,
      one_mul, GL2.diag_mul, mul_one, one_mul, GL2.diag_self]

open scoped Matrix

@[simp] lemma mat_frickeLocal :
    (frickeLocal q n).mat = !![0, 1; (((q : ℕ) : ℚ_[q]) ^ n), 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [frickeLocal, GL2.mul_apply]

lemma frickeLocal_conj (g : GL2 ℚ_[q]) :
    ((frickeLocal q n)⁻¹ * g * frickeLocal q n).mat =
      !![g 1 1, (((q : ℕ) : ℚ_[q]) ^ n)⁻¹ * g 1 0; g 0 1 * ((q : ℕ):ℚ_[q]) ^ n, g 0 0] := by
  have hq : (((q : ℕ) : ℚ_[q]) ^ n) ≠ 0 := pow_ne_zero _ (by exact_mod_cast q.property.ne_zero)
  rw [frickeLocal, mul_inv_rev, GL2.inv_diag, GL2.inv_swap]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [GL2.mul_apply]
  rw [mul_right_comm, inv_mul_cancel₀ hq, one_mul]

lemma frickeLocal_conj_double (g : GL2 ℚ_[q]) :
    (frickeLocal q n)⁻¹ * ((frickeLocal q n)⁻¹ * g * frickeLocal q n) * frickeLocal q n = g := by
  let w := frickeLocal q n
  calc
    _ = (w*w)⁻¹ * g * (w*w) := by simp [w, mul_assoc]
    _ = g := by rw [frickeLocal_mul, mul_assoc, ← (GL2.scalar_commute _ g).eq,
                      inv_mul_cancel_left]

lemma norm_div_unif_pow (x : ℚ_[q]) :
    ‖(((q : ℕ) : ℚ_[q]) ^ n)⁻¹ * x‖ ≤ 1 ↔ ‖x‖ ≤ (((q : ℕ) : ℝ)⁻¹)^n := by
  have hq := q.property.pos
  rw [norm_mul, norm_inv, norm_pow, Padic.norm_p, inv_mul_le_iff₀ (by positivity), mul_one]

lemma mem_borel_iff_conj (k : GL2 ℤ_[q]) :
    k ∈ (LocalLevel.borel q n).sub ↔
      (frickeLocal q n)⁻¹ * includeK q k * frickeLocal q n ∈ (includeK q).range := by
  rw [LocalLevel.mem_borel, mod_pow_eq_zero_norm, mem_range_includeK',
      frickeLocal_conj]
  constructor
  · intro h
    constructor
    · intro i j
      fin_cases i <;> fin_cases j
      · exact (k 1 1).2
      · exact (norm_div_unif_pow _).mpr h
      · change ‖_ * (((q : ℕ) : ℚ_[q]) ^ n)‖ ≤ 1
        rw [norm_mul, norm_pow, Padic.norm_p]
        exact le_trans (mul_le_of_le_one_left (by positivity) (k 0 1).2)
          (pow_le_one₀ (by positivity)
            (inv_le_one_of_one_le₀ (by exact_mod_cast q.property.one_lt.le)))
      · exact (k 0 0).2
    · rw [map_mul, map_mul, map_inv, mul_right_comm, inv_mul_cancel,
          one_mul, det_includeK]
      exact (mem_range_includeUnit _).mp ⟨_, rfl⟩
  · exact fun h => (norm_div_unif_pow _).mp (h.1 0 1)

lemma mem_borel_image (g : GL2 ℚ_[q]) :
    g ∈ (LocalLevel.borel q n).image ↔
      g ∈ (includeK q).range ∧
      (frickeLocal q n)⁻¹ * g * frickeLocal q n ∈ (includeK q).range := by
  constructor
  · rintro ⟨k, hk, rfl⟩
    exact ⟨⟨_, rfl⟩, (mem_borel_iff_conj _).mp hk⟩
  · rintro ⟨⟨k, rfl⟩, h⟩
    exact ⟨k,(mem_borel_iff_conj _).mpr h, rfl⟩

lemma frickeLocal_normalizer (q : Nat.Primes) (n : ℕ) :
    frickeLocal q n ∈ Subgroup.normalizer (LocalLevel.borel q n).image := by
  rw [Subgroup.mem_normalizer_iff'']
  intro g
  rw [mem_borel_image, mem_borel_image, frickeLocal_conj_double, and_comm]

def fricke (q : Nat.Primes) (n : ℕ) : G :=
  here q (frickeLocal q n)

lemma fricke_zero (q : Nat.Primes) :
    fricke q 0 = hereK q GL2.swap := by
  simp [fricke, frickeLocal, hereK]

lemma fricke_one (q : Nat.Primes) :
    fricke q 1 = weyl q := by
  simp [fricke, frickeLocal, ← here_weylLocal, weylLocal]

@[simp] lemma fricke_self (q : Nat.Primes) (n : ℕ) :
    fricke q n q = frickeLocal q n := by simp [fricke]

@[simp] lemma fricke_ne (n : ℕ) (h : r ≠ q) :
    fricke q n r = 1 := by simp [fricke, h]

lemma fricke_mul_mem_center (q : Nat.Primes) (n : ℕ) :
    fricke q n * fricke q n ∈ Subgroup.center G := by
  rw [fricke, ← map_mul, frickeLocal_mul]
  exact here_scalar_mem_center _

lemma Level.fricke_normalizer {K : Level} (h : K q = LocalLevel.borel q n) :
    fricke q n ∈ Subgroup.normalizer K.sub := by
  rw [fricke, here_normalizer, h]
  exact frickeLocal_normalizer q n

variable {V : Type*} [AddCommGroup V] [DistribMulAction G V] {x : V}

lemma Central.fricke_fricke (hx : Central x) (q : Nat.Primes) (n : ℕ) :
    fricke q n • fricke q n • x = x := by
  rw [← mul_smul, hx _ (fricke_mul_mem_center ..)]

lemma Fixed.fricke {K : Level} (hx : Fixed K x)
    (h : K q = LocalLevel.borel q n) :
    Fixed K (fricke q n • x) :=
  hx.translate (Level.fricke_normalizer h)

lemma FixedAt.fricke (hx : FixedAt q (LocalLevel.borel q n) x) :
    FixedAt q (LocalLevel.borel q n) (fricke q n • x) :=
  hx.translate (by rw [fricke_self]; exact frickeLocal_normalizer q n)

lemma localOp_fricke (q : Nat.Primes) (n : ℕ) :
    LocalOp q (act (V := V) (fricke q n)) := .translate _

/-! ## Global Fricke -/

def frickeQ (N : ℕ) [NeZero N] : GQ :=
  GQ.of 0 (-1) N 0 (by simpa using (NeZero.pos N))

-- Local unit after removing q-part.

lemma exists_ordCompl_unit (N : ℕ) [NeZero N] (q : Nat.Primes) :
    ∃ u : ℤ_[q]ˣ, (q : ℕ) ^ N.factorization q * (u : ℤ_[q]) = (N : ℤ_[q]) := by
  have : IsUnit (((N / q.val ^ N.factorization q : ℕ)) : ℤ_[q]) :=
    PadicInt.isUnit_iff.mpr <| PadicInt.norm_natCast_eq_one_iff.mpr <|
      Nat.coprime_ordCompl q.property (NeZero.ne N)
  refine ⟨this.unit, ?_⟩
  rw [IsUnit.unit_spec]
  exact_mod_cast Nat.ordProj_mul_ordCompl_eq_self N q

lemma frickeQ_mem_local (N : ℕ) [NeZero N] (q : Nat.Primes) :
    (frickeLocal q (N.factorization q))⁻¹ * ratAt q (frickeQ N) ∈
      (Level.kZero N q).image := by
  obtain ⟨u, hu⟩ := exists_ordCompl_unit N q
  refine ⟨GL2.diag u (-1), by simp [Level.kZero_apply, LocalLevel.mem_borel], ?_⟩
  rw [eq_inv_mul_iff_mul_eq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [GL2.mul_apply, frickeLocal, frickeQ]
  simpa using congrArg (fun z : ℤ_[q] => (z : ℚ_[q])) hu

open Filter

lemma Smooth.induction_smul (hx : Smooth x) {P : G → Prop}
    (mul : ∀ {g h}, P g → P h → P (g*h))
    (stab : ∀ g : G, g • x = x → P g) {g : G} (h : ∀ q, P (here q (g q))) : P g := by
  obtain ⟨K, hk⟩ := hx
  have he : ∀ᶠ q in cofinite, g q ∈ (K q).image := by
    filter_upwards [K.full, g.integral] with q hK hg
    simpa [hK]
  let S := {q | g q ∉ (K q).image}
  rw [← G.cut_mul_cut_compl S g]
  apply mul
  · exact G.cut_induction (stab _ (one_smul ..)) mul he (fun q _ => h q)
  · apply stab
    apply hk
    rw [Level.mem_sub]
    intro q
    by_cases hq : q ∈ Sᶜ
    · rw [G.cut_mem _ hq]
      simpa [S] using hq
    · rw [G.cut_notMem _ hq]; exact one_mem _

lemma Fixed.frickeQ_sign {N : ℕ} [NeZero N] (hx : Fixed (Level.kZero N) x)
    (h : ∀ q, Auto.fricke q (N.factorization q) • x ∈ ({x, -x} : Set V)) :
    ratG (frickeQ N) • x ∈ ({x, -x} : Set V) := by
  refine hx.smooth.induction_smul (P := fun g => g • x = x ∨ g • x = -x)
    ?_ (fun _ => Or.inl) (fun q => ?_)
  · rintro g g' (h|h) (h'|h') <;> simp [mul_smul, h', h]
  rw [ratG_apply, ← (hx.here q).smul_eq (frickeQ_mem_local N q)]
  exact h q

/-! ## Level lowering -/

variable {N : ℕ}

lemma dvd_of_factor_pos (h : 0 < N.factorization q) : (q : ℕ) ∣ N :=
  of_not_not fun hn => h.ne' (Nat.factorization_eq_zero_of_not_dvd hn)

lemma Level.kZero_div (h : (q : ℕ) ∣ N) :
    kZero (N / q) = (kZero N).update q (LocalLevel.borel q (N.factorization q - 1)) := by
  apply ext
  intro r
  rw [kZero_apply, Nat.factorization_div h, q.property.factorization]
  by_cases hr : r = q
  · subst r; simp
  · have ee : (q : ℕ) ≠ (r : ℕ) := fun e => hr (Subtype.ext e.symm)
    simp [hr, kZero_apply, ee]

lemma Level.kZero_iw (h : N.factorization q = 1) :
    kZero N q = iw q := by
  rw [kZero_apply,h]; rfl

lemma Fixed.lower_trK (hx : Fixed (Level.kZero N) x) (h : N.factorization q = 1) :
    Fixed (Level.kZero (N / q)) (Auto.trK q x) := by
  rw [Level.kZero_div (dvd_of_factor_pos (by omega)), h, Nat.sub_self, LocalLevel.borel_zero]
  exact hx.trK_update (Level.kZero_iw h).ge

lemma Fixed.lower_up (hx : Fixed (Level.kZero N) x) (h : 2 ≤ N.factorization q) :
    Fixed (Level.kZero (N / q)) (Auto.up q x) := by
  rw [Level.kZero_div (dvd_of_factor_pos (by omega))]
  refine (localOp_up q).fixed_update hx (FixedAt.up_borel ?_ (by omega))
  rw [Nat.sub_add_cancel (by omega)]
  exact hx.here q

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Auto

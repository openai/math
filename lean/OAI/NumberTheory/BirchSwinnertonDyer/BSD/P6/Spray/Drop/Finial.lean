module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Drop.Mists
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Kite

/-!
# Switching the label under change of roots
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD.Common.Hodge BSD.Modular.Geo Filter Topology
open scoped LaurentSeries PowerSeries

namespace BSD.P6.Spray.Drop

variable {p : Nat.Primes}

open Esis Polar
open BSD.Modular hiding Cp
open GF
open scoped Matrix MatrixGroups

variable (Φ : Sea p ≃+* ℂ) {D : ℕ} [NeZero D]

lemma exists_thru {x : ℂ} (h : IsAlgebraic ℚ x) : ∃ y, thru Φ y = x := by
  let : Algebra (Cp p) ℂ := (thru Φ).toAlgebra
  change x ∈ (⊥ : IntermediateField (Cp p) ℂ)
  rw [← (algebraicClosure (Cp p) ℂ).eq_bot_of_isAlgClosed_of_isAlgebraic]
  exact mem_algebraicClosure_iff.mpr (h.tower_top _)

private lemma zeta_exists (a : ZMod D) : ∃ y, thru Φ y = root D a := by
  refine exists_thru Φ (isAlgebraic_iff_isIntegral.mpr (IsIntegral.of_pow (NeZero.pos D) ?_))
  rw [root, pow_right_comm, (qp_primitive D).pow_eq_one, one_pow]
  exact isIntegral_one

@[no_expose] def zeta (a : ZMod D) : Cp p := (zeta_exists Φ a).choose

lemma thru_zeta (a : ZMod D) : thru Φ (zeta Φ a) = root D a := (zeta_exists Φ a).choose_spec

lemma zeta_injective : Function.Injective (zeta Φ (D:=D)) := by
  intro a b h
  apply root_injective D
  rw [← thru_zeta Φ, ← thru_zeta Φ, h]

lemma zeta_add (a b : ZMod D) : zeta Φ (a+b) = zeta Φ a * zeta Φ b := by
  apply (thru Φ).injective
  rw [map_mul, thru_zeta, thru_zeta, thru_zeta, root_add]

@[simp] lemma zeta_zero : zeta Φ (0 : ZMod D) = 1 := by
  apply (thru Φ).injective
  rw [thru_zeta, map_one, root_zero]

lemma zeta_pow (a : ZMod D) (n : ℕ) :
    zeta Φ a ^ n = zeta Φ ((n:ZMod D) * a) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, ih, ← zeta_add, Nat.cast_succ, add_mul, one_mul]

lemma zeta_power (a : ZMod D) : zeta Φ a ^ D = 1 := by simp [zeta_pow]

lemma norm_zeta (a : ZMod D) : ‖zeta Φ a‖ = 1 := by
  apply pow_left_inj₀ (norm_nonneg _) zero_le_one (NeZero.ne D) |>.mp
  rw [one_pow, ← norm_pow, zeta_power, norm_one]

lemma zeta_ne (a : ZMod D) : zeta Φ a ≠ 0 := norm_ne_zero_iff.mp (by rw [norm_zeta]; simp)

lemma zeta_reduce {L k : ℕ} [NeZero L] (d : D ∣ L) (e : L = k * D) (a : ZMod L) :
    zeta Φ a ^ k = zeta Φ (ZMod.castHom d (ZMod D) a) := by
  apply (thru Φ).injective
  rw [map_pow, thru_zeta, thru_zeta, ← ZMod.natCast_zmod_val a, map_natCast,
    root_nat, root_nat, pow_right_comm]
  congr 1
  have nk : (k:ℂ) ≠ 0 := by exact_mod_cast left_ne_zero_of_mul (e ▸ NeZero.ne L)
  have nD : (D:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne D
  unfold qp Function.Periodic.qParam
  rw [e, ← Complex.exp_nat_mul]
  congr 1; push_cast; field_simp

lemma zeta_surj {x : Sea p} (h : x ^ D = 1) :
    ∃ a : ZMod D, algebraMap _ _ (zeta Φ a) = x := by
  obtain ⟨i,-,hi⟩ := (qp_primitive D).eq_pow_of_pow_eq_one (ξ := Φ x) (by rw [← map_pow, h, map_one])
  refine ⟨i, Φ.injective ?_⟩
  change thru Φ _ = _
  rw [thru_zeta, root_nat, hi]

abbrev tempest (g : Zephyr p) : ℂ ≃+* ℂ :=
  Φ.symm.trans ((MulSemiringAction.toRingEquiv _ _ g).trans Φ)

lemma tempest_Phi (g : Zephyr p) (x : Sea p) : tempest Φ g (Φ x) = Φ (g • x) := by
  simp [tempest]

lemma tempest_thru (g : Zephyr p) (x : Cp p) :
    tempest Φ g (thru Φ x) = thru Φ (g.res • x) :=
  (tempest_Phi Φ g _).trans (congrArg Φ (g.smul_cp _))

lemma zeta_smul (g : Zephyr p) (a : ZMod D) :
    g.res • zeta Φ a = zeta Φ (a * (cyc D (tempest Φ g)).val) := by
  apply (thru Φ).injective
  rw [← tempest_thru, thru_zeta, map_root, thru_zeta]

variable {N : ℕ}

lemma neat (d : N ∣ D) : 0 < N := Nat.pos_of_dvd_of_pos d (NeZero.pos D)

variable {t : Sea p}

lemma base_ne (n : 0 < N) (ht : t ^ N = Sea.S p) : t ≠ 0 := by
  intro e
  rw [e, zero_pow n.ne'] at ht
  exact Sea.S_ne_zero ht.symm

omit [NeZero D] in
lemma swell (d : N ∣ D) {x : Sea p} (h : x ^ N = 1) : x ^ D = 1 := by
  rcases d with ⟨k,rfl⟩
  rw [pow_mul,h,one_pow]

private lemma ratio_exists (d : N ∣ D) (ht : t ^ N = Sea.S p) (g : Zephyr p) :
    ∃ a : ZMod D, algebraMap _ _ (zeta Φ a) * t = g • t := by
  have hn : (g • t / t) ^ N = 1 := by
    rw [div_pow, ← smul_pow', ht, g.smul_S, div_self Sea.S_ne_zero]
  obtain ⟨a,h⟩ := zeta_surj Φ (swell d hn)
  exact ⟨a, (eq_div_iff (base_ne (neat d) ht)).mp h⟩

@[no_expose] def gustTag (d : N ∣ D) (ht : t ^ N = Sea.S p) (g : Zephyr p) : ZMod D :=
  (ratio_exists Φ d ht g).choose

lemma gustTag_spec (d : N ∣ D) (ht : t ^ N = Sea.S p) (g : Zephyr p) :
    g • t = algebraMap _ _ (zeta Φ (gustTag Φ d ht g)) * t :=
  (ratio_exists Φ d ht g).choose_spec.symm

private lemma gustTag_unique (d : N ∣ D) (ht : t ^ N = Sea.S p) (g : Zephyr p)
    (a : ZMod D) (h : g • t = algebraMap _ _ (zeta Φ a) * t) :
    gustTag Φ d ht g = a := by
  rw [gustTag_spec Φ d ht g] at h
  exact zeta_injective Φ ((algebraMap _ (Sea p)).injective
    (mul_right_cancel₀ (base_ne (neat d) ht) h))

def skew (i : ℤ) : SL(2,ℤ) := ⟨!![1,i;0,1], by simp⟩

def finial (d : N ∣ D) (ht : t ^ N = Sea.S p) (g : Zephyr p) : Label D :=
  (dmat D (tempest Φ g) * GF.red D (skew (gustTag Φ d ht g).val)).gl

lemma finial_val (d : N ∣ D) (ht : t ^ N = Sea.S p) (g : Zephyr p) :
    (finial Φ d ht g).val = !![1,gustTag Φ d ht g;0,(cyc D (tempest Φ g)).val] := by
  ext i j
  change (dmat D (tempest Φ g) * GF.red D (skew (gustTag Φ d ht g).val)) i j = _
  rw [Auto.GL2.mul_apply, GF.red_apply, GF.red_apply]
  fin_cases i <;> fin_cases j <;> simp [dmat, skew]

lemma finial_mul (d : N ∣ D) (ht : t ^ N = Sea.S p) (g h : Zephyr p) :
    finial Φ d ht (g*h) = finial Φ d ht h * finial Φ d ht g := by
  have u : gustTag Φ d ht (g*h) =
      gustTag Φ d ht g + gustTag Φ d ht h * (cyc D (tempest Φ g)).val := by
    apply gustTag_unique
    rw [mul_smul, gustTag_spec Φ d ht h, smul_mul', gustTag_spec Φ d ht g, g.smul_cp,
      zeta_smul, zeta_add, map_mul, ← mul_assoc]
    congr 1; exact mul_comm ..
  have tm : tempest Φ (g*h) = tempest Φ g * tempest Φ h := by
    ext x
    obtain ⟨x,rfl⟩ := Φ.surjective x
    change tempest Φ (g*h) (Φ x) = tempest Φ g (tempest Φ h (Φ x))
    rw [tempest_Phi, tempest_Phi, tempest_Phi, mul_smul]
  apply Units.ext
  rw [Units.val_mul, finial_val, finial_val, finial_val, u, tm, map_mul]
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp [mul_comm]

lemma finial_reduce {L M k : ℕ} [NeZero L] (d : N ∣ D) (d' : M ∣ L)
    (e : D ∣ L) (h : L = k * D) {T : Sea p}
    (ht : t ^ N = Sea.S p) (hT : T ^ M = Sea.S p) (eqn : T ^ k = t)
    (g : Zephyr p) :
    redLabel e (finial Φ d' hT g) = finial Φ d ht g := by
  have u : ZMod.castHom e _ (gustTag Φ d' hT g) = gustTag Φ d ht g := by
    symm
    apply gustTag_unique
    rw [← zeta_reduce Φ e h, map_pow, ← eqn, smul_pow', gustTag_spec Φ d' hT g, mul_pow]
  apply Units.ext; ext i j
  change ZMod.castHom e _ ((finial Φ d' hT g).val i j) = _
  rw [finial_val, finial_val]
  fin_cases i <;> fin_cases j
  · exact map_one (ZMod.castHom e _)
  · exact u
  · exact map_zero (ZMod.castHom e _)
  · exact cast_cyc _ _ _

lemma fixed_of_finial (d : N ∣ D) (ht : t ^ N = Sea.S p) (g : Zephyr p)
    (h : finial Φ d ht g = 1) :
    (∀ x : Sea p, x ^ D = 1 → g • x = x) ∧
      ∀ x : Sea p, x ^ N = Sea.S p → g • x = x := by
  have e := congrArg Units.val h
  rw [finial_val] at e
  have c : (cyc D (tempest Φ g)).val = 1 := Matrix.ext_iff.mpr e 1 1
  have u : gustTag Φ d ht g = 0 := Matrix.ext_iff.mpr e 0 1
  have roots (x : Sea p) (hx : x ^ D = 1) : g • x = x := by
    obtain ⟨a,rfl⟩ := zeta_surj Φ hx
    rw [g.smul_cp, zeta_smul, c, mul_one]
  refine ⟨roots, fun x hx => ?_⟩
  have gt : g • t = t := by
    rw [gustTag_spec Φ d ht g, u, zeta_zero, map_one, one_mul]
  have := roots (x/t) (swell d (by rw [div_pow, hx, ht, div_self Sea.S_ne_zero]))
  calc
    _ = g • ((x/t) * t) := by rw [div_mul_cancel₀ _ (base_ne (neat d) ht)]
    _ = x := by rw [smul_mul', this, gt, div_mul_cancel₀ _ (base_ne (neat d) ht)]

lemma finial_near (D : ℕ) [NeZero D] :
    ∀ᶠ h in 𝓝 (1 : Gp p), ∀ g : Zephyr p, g.res = h →
      finial Φ (one_dvd D) (pow_one (Sea.S p)) g = 1 := by
  let ζ := zeta Φ (D:=D)
  have ev : ∀ᶠ h in 𝓝 (1 : Gp p), ∀ a, a ≠ 1 → h • ζ 1 ≠ ζ a := by
    rw [eventually_all]
    intro a
    by_cases ha : a = 1
    · exact .of_forall fun _ h => (h ha).elim
    have c : Continuous (fun h : Gp p => h • ζ 1) := by fun_prop
    refine ((c.continuousAt (x:=1)).eventually (eventually_ne_nhds ?_)).mono fun h ne _ => ne
    simp only [one_smul]; exact (zeta_injective Φ).ne (Ne.symm ha)
  filter_upwards [ev] with h hf
  rintro g rfl
  have c : (cyc D (tempest Φ g)).val = 1 := by
    by_contra e
    apply hf _ e
    rw [zeta_smul, one_mul]
  have u := gustTag_unique Φ (one_dvd D) (pow_one (Sea.S p)) g 0 (by simp)
  apply Units.ext
  rw [finial_val,u,c]; ext i j; fin_cases i <;> fin_cases j <;> rfl

def mon (P : Tile D) : Rift p :=
  algebraMap _ _ (zeta Φ (P 1)) * Rift.X ^ (P 0).val

lemma mists_mon (P : Tile D) :
    Mists Φ D (fun z => root D (P 1) * qp D z ^ (P 0).val) (mon Φ P) := by
  rw [← thru_zeta Φ]
  exact (Mists.C _).mul (Mists.X.pow _)

lemma isUnit_mon (P : Tile D) : IsUnit (mon Φ P) :=
  ((zeta_ne Φ _).isUnit.map _).mul (Rift.isUnit_X.pow _)

lemma display_finial_zero (d : N ∣ D) (ht : t ^ N = Sea.S p) (g : Zephyr p) (P : Tile D) :
    display (finial Φ d ht g) P 0 = P 0 := by
  change (P ᵥ* (finial Φ d ht g).val) 0 = P 0
  rw [finial_val]; simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two]

lemma display_finial_one (d : N ∣ D) (ht : t ^ N = Sea.S p) (g : Zephyr p) (P : Tile D) :
    display (finial Φ d ht g) P 1 =
      P 0 * gustTag Φ d ht g + P 1 * (cyc D (tempest Φ g)).val := by
  change (P ᵥ* (finial Φ d ht g).val) 1 = _
  rw [finial_val]; simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two]

lemma smul_pour_mon (d : N ∣ D) (ht : t ^ N = Sea.S p) (g : Zephyr p)
    (P : Tile D) :
    g • Rift.pour (neat d) ht (mon Φ P) =
      Rift.pour (neat d) ht (mon Φ (display (finial Φ d ht g) P)) := by
  simp only [mon, map_mul, map_pow, AlgHom.commutes, Rift.pour_X]
  rw [display_finial_zero, display_finial_one, smul_mul', g.smul_cp, zeta_smul,
    smul_pow', gustTag_spec Φ d ht g, mul_pow, ← map_pow, zeta_pow, ZMod.natCast_zmod_val,
    zeta_add, map_mul]
  ac_rfl

end BSD.P6.Spray.Drop

end OAI.NumberTheory.BirchSwinnertonDyer

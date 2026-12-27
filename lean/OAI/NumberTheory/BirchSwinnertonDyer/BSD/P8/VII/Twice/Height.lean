module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.Twice.Delta
public import Mathlib.NumberTheory.Height.NumberField
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Height
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.HeightAPI
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.HeightComparison
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.DualViaQuotient
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Canonical
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.Twice.Bern.Charts

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P8.VII.Twice

open Common

variable {F : Type} [Field F] [CharZero F]

/-- Integral vector representing the Kummer coordinates. -/
def Model (x : J.pts F) (k : Fin 4 → ℤ) : Prop :=
  ∃ c : F, c ≠ 0 ∧ Int.castRingHom F ∘ k = c • κ x

def size (k : Fin 4 → ℤ) : ℝ := ‖Int.castRingHom ℝ ∘ k‖

theorem le_size (k : Fin 4 → ℤ) (i : Fin 4) : |(k i : ℝ)| ≤ size k :=
  norm_le_pi_norm (Int.castRingHom ℝ ∘ k) i

theorem size_nonneg (k : Fin 4 → ℤ) : 0 ≤ size k := norm_nonneg _

namespace Model

variable {x : J.pts F} {k : Fin 4 → ℤ}

theorem cast_ne (h : Model x k) : Int.castRingHom F ∘ k ≠ 0 := by
  obtain ⟨c,hc,e⟩ := h
  rw [e]
  exact smul_ne_zero hc (κ_ne_zero x)

theorem surface (h : Model x k) : S k = 0 := by
  obtain ⟨c,-,e⟩ := h
  apply Int.cast_injective (α := F)
  change Int.castRingHom F (S k) = _
  rw [← S_map, e, S_smul, (duplication_field x).1, mul_zero, Int.cast_zero]

theorem doubled (h : Model x k) : Model ((2 : ℕ) • x) (δ k) := by
  obtain ⟨c,hc,e⟩ := h
  obtain ⟨a,ha,d⟩ := (duplication_field x).2
  exact ⟨c ^ 4 * a, mul_ne_zero (pow_ne_zero _ hc) ha,
    by rw [← δ_map, e, δ_smul, d, smul_smul]⟩

theorem ne (h : Model x k) {i} (hi : κ x i = 1) : k i ≠ 0 := by
  obtain ⟨c,hc,e⟩ := h
  intro hz
  exact hc (by simpa [hi,hz] using (congrFun e i).symm)

theorem size_pos (h : Model x k) : 0 < size k := by
  obtain ⟨i,hi⟩ := κ_exists_one x
  exact lt_of_lt_of_le (abs_pos.mpr (by exact_mod_cast h.ne hi)) (le_size k i)

theorem size_lower (h : Model x k) (hx : x ≠ 0) (m : ℤ) (hd : ∀ i, i ≠ 3 → m ∣ k i) :
    (m : ℝ) ≤ size k := by
  obtain ⟨i,h3,hi⟩ := κ_exists_one_of_ne hx
  refine le_trans ?_ (le_size k i)
  exact_mod_cast Int.le_of_dvd (abs_pos.mpr (h.ne hi)) ((dvd_abs _ _).mpr (hd i h3))

open scoped nonZeroDivisors

theorem exists_prim (x : J.pts F)
    (hx : ∀ i, κ x i ∈ (algebraMap ℚ F).range) :
    ∃ k, Model x k ∧ Prim k := by
  choose v hv using hx
  obtain ⟨i, hi⟩ := κ_exists_one x
  obtain ⟨k₀,h₀⟩ : ∃ k, Model x k := by
    obtain ⟨b,hb⟩ := IsLocalization.exist_integer_multiples ℤ⁰ Finset.univ v
    choose k hk using fun i => hb i (Finset.mem_univ i)
    refine ⟨k,(b.val : F), Int.cast_ne_zero.mpr (nonZeroDivisors.ne_zero b.prop), ?_⟩
    funext j
    simpa [← hv] using congrArg (algebraMap ℚ F) (hk j)
  obtain ⟨k,hk,min⟩ := WellFounded.has_min (measure fun k : Fin 4 → ℤ => (k i).natAbs).wf
    {k | Model x k} ⟨k₀,h₀⟩
  refine ⟨k,hk, fun p hp => ?_⟩
  by_contra! h
  choose w hw using h
  have hw' : Model x w := by
    obtain ⟨c,hc,e⟩ := hk
    have hp' : (p : F) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    refine ⟨(p:F)⁻¹ * c, mul_ne_zero (inv_ne_zero hp') hc, ?_⟩
    funext j
    simp only [Pi.smul_apply, smul_eq_mul, Function.comp_apply, mul_assoc]
    rw [eq_inv_mul_iff_mul_eq₀ hp']
    simpa [hw j] using congrFun e j
  apply min w hw'
  change (w i).natAbs < (k i).natAbs
  rw [hw, Int.natAbs_mul, Int.natAbs_natCast]
  simpa using Nat.mul_lt_mul_of_pos_right hp.one_lt (Int.natAbs_pos.mpr (hw'.ne hi))

end Model

section
open NumberField
open scoped NumberField

variable {K : Type} [Field K] [NumberField K]

theorem Prim.nonzero_in {k : Fin 4 → ℤ} (h : Prim k)
    (D : Type) [CommRing D] [IsDomain D] : ∃ i, (k i : D) ≠ 0 := by
  obtain ⟨p,hp,hd⟩ : ∃ p, (p : ℕ).Prime ∧ p ∣ ringChar D := by
    rcases CharP.char_is_prime_or_zero D (ringChar D) with hp|hp
    · exact ⟨_, hp, dvd_rfl⟩
    · exact ⟨2, by decide, by simp [hp]⟩
  obtain ⟨i,hi⟩ := h p hp
  exact ⟨i, fun hz => hi ((Int.natCast_dvd_natCast.mpr hd).trans
    ((CharP.intCast_eq_zero_iff D (ringChar D) _).mp hz))⟩

private theorem finite_eq {k : Fin 4 → ℤ} (h : Prim k) (v : FinitePlace K) :
    (⨆ i, v (k i)) = 1 := by
  apply le_antisymm
  · refine ciSup_le fun i => ?_
    have e := FinitePlace.norm_le_one K v.maximalIdeal (k i)
    rwa [map_intCast, v.norm_embedding_eq] at e
  obtain ⟨i,hi⟩ := h.nonzero_in (𝓞 K ⧸ v.maximalIdeal.asIdeal)
  have hn : (k i : 𝓞 K) ∉ v.maximalIdeal.asIdeal :=
    fun e => hi (by simpa only [map_intCast] using Ideal.Quotient.eq_zero_iff_mem.mpr e)
  have e := (FinitePlace.norm_eq_one_iff_notMem K v.maximalIdeal _).mpr hn
  rw [map_intCast, v.norm_embedding_eq] at e
  exact e.ge.trans (le_ciSup (Finite.bddAbove_range fun i => v (k i)) i)

omit [NumberField K] in
private theorem infinite_eq (k : Fin 4 → ℤ) (v : InfinitePlace K) :
    (⨆ i, v (k i)) = size k := by
  have ek (i) : v (k i) = |(k i : ℝ)| := v.map_intCast _
  have le (i) : |(k i : ℝ)| ≤ ⨆ i, v (k i) :=
    (ek i).ge.trans (le_ciSup (Finite.bddAbove_range fun i => v (k i)) i)
  exact le_antisymm (ciSup_le fun i => (ek i).le.trans (le_size k i))
    ((pi_norm_le_iff_of_nonneg ((abs_nonneg _).trans (le 0))).mpr fun i => le i)

theorem Prim.height {k : Fin 4 → ℤ} (h : Prim k) :
    Height.mulHeight (fun i => (k i : K)) = size k ^ Module.finrank ℚ K := by
  obtain ⟨i,hi⟩ := h.nonzero_in K
  rw [NumberField.mulHeight_eq (fun e => hi (congrFun e i))]
  simp only [finite_eq h, infinite_eq, finprod_one, mul_one,
    Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq]

end

end BSD.P8.VII.Twice

namespace BSD.P8.VII.Twice

/-!
Quadratic height of the symmetric line cut out by Kummer coordinates.
-/

open Common CategoryTheory LineBundle

/-- A quadratic height, normalized for comparison to absolute logarithmic height. -/
structure Canonical (F : Type) [Field F] [NumberField F] where
  h : J.pts F → ℝ
  nsmul (n : ℕ) (x : J.pts F) : h (n • x) = n ^ 2 * h x
  bounded : ∃ C : ℝ, ∀ (x : J.pts F) k, Model x k → Prim k →
    |h x - Real.log (size k)| ≤ C

variable (F : Type) [Field F] [NumberField F]

/-- Apply comparison to the diagonal of the cross-effect, whose line
is twice theta with the generating Kummer sections. -/
theorem canonical_eq [Places F] (Q : Biext J.toGS J.toGS)
    (hQ : Q.line.cl = J.crossCls J.pol.L.cl) :
    ∃ H : Canonical F, ∀ x, H.h x =
      Q.height (algebraMap ℚ F) x x / Module.finrank ℚ F := by
  obtain ⟨s,gen,frame⟩ := kappa_sections
  let D := Q.diagonal (𝟙 _) ^ 1
  have eq : (J.pol.L * J.pol.L.pull (-𝟙 J.toGS).space).cl = D.cl := by
    unfold D
    rw [cl_pow, one_smul]
    exact (AV.Cross.diagonal hQ).symm
  obtain ⟨u⟩ := cl_eq.mp eq
  let t i := u.sections (s i)
  have ht : Generated t := fun y => Generated.of_iso gen u y
  obtain ⟨C,hC⟩ := Q.height_comparison (algebraMap ℚ F) (𝟙 _) 1 t ht
  have hN : 0 < (Module.finrank ℚ F : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  refine ⟨⟨fun x => Q.height (algebraMap ℚ F) x x / Module.finrank ℚ F,
    ?_, C / Module.finrank ℚ F, ?_⟩, fun _ => rfl⟩
  · intro n x
    change Q.heightHom _ _ _ / _ = n ^ 2 * (Q.heightHom _ _ _ / _)
    rw [map_nsmul, map_nsmul, AddMonoidHom.smul_apply, nsmul_eq_mul, nsmul_eq_mul]
    ring
  · rintro x k ⟨c,hc,e⟩ hk
    obtain ⟨a,ha⟩ := frame x
    let b : (D.fiber x).Frame := a.map (u.app x)
    have coords : (fun i => b.coord ((t i).app x)) = κ x :=
      funext fun i => Eq.trans (LineMod.Frame.coord_map _ _ _) (ha i)
    specialize hC x b
    change (fun i => (k i : F)) = _ at e
    rw [coords, ← Height.logHeight_smul_eq_logHeight _ hc, ← e] at hC
    rw [Height.logHeight_eq_log_mulHeight, hk.height,
      Real.log_pow, Nat.cast_one, one_mul] at hC
    rw [div_sub' hN.ne', abs_div, abs_of_pos hN, div_le_div_iff_of_pos_right hN]
    exact hC

theorem exists_canonical : Nonempty (Canonical F) := by
  let : Places F := Places.canonical F
  obtain ⟨Q,hQ⟩ := AV.exists_cross J.pol.L
  exact ⟨(canonical_eq F Q hQ).choose⟩

end BSD.P8.VII.Twice

namespace BSD.P8.VII.Twice

open Bern

private theorem normalized (v : Fin 4 → ℝ) (n : Fin 4) (hv : v n = 32)
    (h : ∀ i, |v i| ≤ 32) : Lower v := by
  have hex : ∃ i j k : Fin 4, Bern.frame n (v n) (v i) (v j) (v k) = v := by
    fin_cases n
    · exact ⟨1, 2, 3, by funext i; fin_cases i <;> rfl⟩
    · exact ⟨0, 2, 3, by funext i; fin_cases i <;> rfl⟩
    · exact ⟨0, 1, 3, by funext i; fin_cases i <;> rfl⟩
    · exact ⟨0, 1, 2, by funext i; fin_cases i <;> rfl⟩
  obtain ⟨i,j,k,e⟩ := hex
  rw [← e, hv]
  exact lower_base _ (h i) (h j) (h k)

theorem arch_lower (v : Fin 4 → ℝ) (h : S v = 0) : ‖v‖ ^ 4 ≤ 2 * ‖δ v‖ := by
  obtain ⟨n, -, hn⟩ := Finset.exists_max_image Finset.univ (fun i => |v i|) Finset.univ_nonempty
  have hx : ‖v‖ ≤ |v n| := (pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr
    fun i => hn i (Finset.mem_univ i)
  suffices |v n| ^ 4 ≤ 2 * ‖δ v‖ from (pow_le_pow_left₀ (norm_nonneg _) hx _).trans this
  by_cases hz : v n = 0
  · rw [hz, abs_zero, zero_pow (by decide)]
    positivity
  let c := 32 / v n
  have e : c * v n = 32 := div_mul_cancel₀ _ hz
  have e' : |c| * |v n| = 32 := by rw [← abs_mul, e]; norm_num
  have small (i) : |(c • v) i| ≤ 32 := by
    rw [Pi.smul_apply, smul_eq_mul, abs_mul, ← e']
    exact mul_le_mul_of_nonneg_left (hn i (Finset.mem_univ _)) (abs_nonneg _)
  obtain ⟨l, hl⟩ := normalized (c • v) n e small (by rw [S_smul, h, mul_zero])
  rw [δ_smul, Pi.smul_apply, smul_eq_mul, abs_mul, abs_pow, mul_left_comm, ← e', mul_pow] at hl
  have hi := lt_of_mul_lt_mul_left hl (by positivity)
  exact hi.le.trans (mul_le_mul_of_nonneg_left (norm_le_pi_norm (δ v) l) (by norm_num))

private theorem abs_value (q : Quartic) (v : Fin 4 → ℝ) :
    |value q v| ≤ (mass q : ℝ) * ‖v‖ ^ 4 := by
  have b (i) : |v i| ≤ ‖v‖ := norm_le_pi_norm v i
  induction q with
  | nil => simp
  | cons m q ih =>
    rw [value_cons, mass_cons, Int.cast_add, Int.cast_abs, add_mul]
    refine (abs_add_le ..).trans (add_le_add ?_ ih)
    repeat rw [abs_mul]
    rw [show |(m.c : ℝ)| * ‖v‖ ^ 4 =
      |(m.c : ℝ)| * ‖v‖ * ‖v‖ * ‖v‖ * ‖v‖ by ring]
    gcongr <;> exact b _

theorem arch_upper (v : Fin 4 → ℝ) : ‖δ v‖ ≤ 352 * ‖v‖ ^ 4 := by
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  exact (abs_value _ v).trans (mul_le_mul_of_nonneg_right
    (by exact_mod_cast mass_δ i) (by positivity))

end BSD.P8.VII.Twice

namespace BSD.P8.VII.Twice

open Real

/-- Geometric-series bound via the supremum. If D is bounded above
and every discrepancy has a successor at least four times as large,
then D ≤ 0. -/
private theorem sup_trick {I : Type*} (D : I → ℝ) (bound : ∃ C, ∀ i, D i ≤ C)
    (step : ∀ i, ∃ j, 4 * D i ≤ D j) (i : I) : D i ≤ 0 := by
  let : Nonempty I := ⟨i⟩
  obtain ⟨C,hC⟩ := bound
  have bdd : BddAbove (Set.range D) := ⟨C, by rintro _ ⟨j,rfl⟩; exact hC j⟩
  apply le_trans (le_ciSup bdd i)
  have : (⨆ i, D i) ≤ (⨆ i, D i) / 4 := ciSup_le fun a => by
    obtain ⟨j,hj⟩ := step a
    linarith [le_ciSup bdd j]
  linarith

variable {F : Type} [Field F] [NumberField F]

private structure Entry (F : Type) [Field F] [NumberField F] where
  x : J.pts F
  k : Fin 4 → ℤ
  model : Model x k
  prim : Prim k

private theorem estimates (e : Entry F) :
    4 * log (size e.k) ≤ log 2 + log (size (δ e.k)) ∧
    log (size (δ e.k)) ≤ log 352 + 4 * log (size e.k) := by
  have p := e.model.size_pos
  have q := e.model.doubled.size_pos
  rw [← log_mul (by norm_num) q.ne',
    ← show log (size e.k ^ 4) = 4 * log (size e.k) by simp [log_pow],
    ← log_mul (by norm_num) (by positivity)]
  constructor
  · apply log_le_log (by positivity)
    rw [size, size, ← δ_map]
    apply arch_lower
    rw [S_map, e.model.surface, map_zero]
  · apply log_le_log q
    rw [size, size, ← δ_map]
    exact arch_upper _

theorem sharpen (H : Canonical F)
    (stable : ∀ (x : J.pts F) k, Model x k → Prim k → Prim (δ k))
    {x : J.pts F} {k} (m : Model x k) (m' : Prim k) :
    log (size k) - log 2 / 3 ≤ H.h x ∧ H.h x ≤ log (size k) + log 352 / 3 := by
  obtain ⟨C,b⟩ := H.bounded
  let nxt (e : Entry F) : Entry F :=
    ⟨(2 : ℕ) • e.x, δ e.k, e.model.doubled, stable _ _ e.model e.prim⟩
  constructor
  · exact sub_nonpos.mp (sup_trick
      (fun e : Entry F => log (size e.k) - log 2 / 3 - H.h e.x)
      ⟨C - log 2 / 3, fun e => by linarith [(abs_le.mp (b _ _ e.model e.prim)).1]⟩
      (fun e => ⟨nxt e, by dsimp [nxt]; rw [H.nsmul]; linarith [(estimates e).1]⟩)
      ⟨x,k,m,m'⟩)
  · exact sub_nonpos.mp (sup_trick
      (fun e : Entry F => H.h e.x - (log (size e.k) + log 352 / 3))
      ⟨C - log 352 / 3, fun e => by linarith [(abs_le.mp (b _ _ e.model e.prim)).2]⟩
      (fun e => ⟨nxt e, by dsimp [nxt]; rw [H.nsmul]; linarith [(estimates e).2]⟩)
      ⟨x,k,m,m'⟩)

end BSD.P8.VII.Twice

end OAI.NumberTheory.BirchSwinnertonDyer

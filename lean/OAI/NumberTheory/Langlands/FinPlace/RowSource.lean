module
public import OAI.NumberTheory.Langlands.FinPlace.Row
public import OAI.NumberTheory.Langlands.FinPlace.ContactBasic
import OAI.NumberTheory.Langlands.PlacesRational

/-!
# More row laws

Residue matching, and the place parametrizing the Frobenius orbit.
Also attainment of displacement.
-/

public noncomputable section
open NumberField
namespace OAI.NumberTheory.Langlands.FinPlace
variable {K : Type} [Field K] [NumberField K] (v : FinPlace K)

open WithZero WithZeroMulInt in
theorem exists_max_abv {ι : Type*} [Nonempty ι] (x : ι → 𝓞 K) :
    ∃ i, ∀ j, v.toPlace.abv (x j) ≤ v.toPlace.abv (x i) := by
  let f i := v.valuation K (x i)
  have hm : ∃ i, ∀ j, f j ≤ f i := by
    by_cases h : ∀ i, f i = 0
    · exact ⟨Classical.ofNonempty, fun j => by rw [h, h]⟩
    obtain ⟨i, hi⟩ := not_forall.mp h
    obtain ⟨_, ⟨j, hj⟩, hj'⟩ :=
      Int.exists_greatest_of_bdd (P := fun z => ∃ i, exp z = f i)
        ⟨0, fun _ ⟨k, hk⟩ => by rw [← exp_le_exp, hk, exp_zero]; exact v.valuation_le_one _⟩
        ⟨_, i, exp_log hi⟩
    refine ⟨j, fun k => ?_⟩
    by_cases hz : f k = 0
    · rw [hz]; exact zero_le
    rw [← exp_log hz, ← hj, exp_le_exp]
    exact hj' _ ⟨k, exp_log hz⟩
  obtain ⟨i, hi⟩ := hm
  refine ⟨i, fun j => ?_⟩
  rw [abv_eq, abv_eq, NNReal.coe_le_coe]
  exact (toNNReal_strictMono v.one_lt_scale).monotone (hi j)

theorem exists_displacement (g : Gal(K/ℚ)) :
    ∃ x : 𝓞 K, v.displacement g = v.toPlace.abv (g x - x) := by
  obtain ⟨x, hx⟩ := v.exists_max_abv fun x : 𝓞 K => g • x - x
  exact ⟨x, le_antisymm (ciSup_le hx) (v.le_displacement ..)⟩

open Ideal.Quotient

theorem row_eq_iff (g h : Gal(K/ℚ)) :
    v.row g = v.row h ↔ ∀ x : 𝓞 K, mk v.asIdeal (g • x) = mk _ (h • x) := by
  rw [row_eq]
  constructor
  · intro hm x
    simpa [mul_smul] using Ideal.Quotient.eq.mpr (hm (h • x))
  · intro hg x
    apply Ideal.Quotient.eq.mp
    simpa [mul_smul] using hg (h⁻¹ • x)

section
variable [IsGalois ℚ K]

theorem mk_arFrob (x : 𝓞 K) :
    mk v.asIdeal (v.arFrob ℚ • x) = mk v.asIdeal x ^ v.p.val := by
  rw [← map_pow]
  apply Ideal.Quotient.eq.mpr
  simpa only [q_rat, p_restrict] using arFrob_mod (K := ℚ) (w := v) rfl x

theorem mk_arFrob_pow (x : 𝓞 K) (n : ℕ) :
    mk v.asIdeal ((v.arFrob ℚ ^ n) • x) = mk v.asIdeal x ^ (v.p.val ^ n) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', mul_smul, mk_arFrob, ih, ← pow_mul, ← pow_succ]

theorem row_pow_iff (g h : Gal(K/ℚ)) (n : ℕ) :
    (v.step ^ n) (v.row g) = v.row h ↔
      ∀ x : 𝓞 K, v.toPlace.abv (g x - h x ^ (v.p.val ^ n)) < 1 := by
  rw [← Equiv.eq_symm_apply, show (v.step ^ n).symm = (v.step ^ n)⁻¹ from rfl,
    ← zpow_natCast, ← zpow_neg,
    step_zpow_row, neg_neg, zpow_natCast, row_eq_iff]
  refine forall_congr' fun x => ?_
  rw [mul_smul, mk_arFrob_pow, ← map_pow, Ideal.Quotient.eq,
    ← v.abv_int_lt_one_iff]
  rfl

end

variable {v}

/-- The source place of a row (parametrizes Frobenius orbits). -/
def Row.source (r : v.Row) : FinPlace K :=
  r.rep⁻¹ • v

theorem Row.p_source (r : v.Row) : r.source.p = v.p :=
  p_restrict ..

variable [IsGalois ℚ K]

theorem source_row (v : FinPlace K) (g : Gal(K/ℚ)) :
    (v.row g).source = g⁻¹ • v :=
  exists_step_iff_source.mp ⟨0, by simp⟩

theorem Row.source_eq_iff (r s : v.Row) :
    r.source = s.source ↔ ∃ i : ℤ, (v.step ^ i) r = s := by
  obtain ⟨g, rfl⟩ := v.row_surjective r
  obtain ⟨h, rfl⟩ := v.row_surjective s
  rw [source_row, source_row, exists_step_iff_source]

@[simp] theorem Row.source_step_zpow (r : v.Row) (i : ℤ) :
    ((v.step ^ i) r).source = r.source :=
  Eq.symm ((r.source_eq_iff _).mpr ⟨i, rfl⟩)

variable (v)

theorem exists_source {w : FinPlace K} (hw : w.p = v.p) :
    ∃ r : v.Row, r.source = w := by
  obtain ⟨g, hg⟩ := exists_smul_eq (K := ℚ) (w := v) (w' := w)
    (p_injective (by rw [p_restrict, p_restrict, hw]))
  exact ⟨v.row g⁻¹, by rwa [source_row, inv_inv]⟩

theorem step_zpow_eq (r : v.Row) (i j : ℤ) :
    (v.step ^ i) r = (v.step ^ j) r ↔ Int.ModEq (v.inertiaDeg ℚ) i j := by
  rw [Int.modEq_iff_dvd, ← step_period _ r, sub_eq_neg_add, zpow_add, zpow_neg,
    Equiv.Perm.mul_apply]
  exact eq_comm.trans (Equiv.symm_apply_eq ..).symm

/-- A whole period of steps traverses each row from this source exactly once. -/
def sourceEquiv (r : v.Row) :
    Fin (v.inertiaDeg ℚ) ≃ {s : v.Row // s.source = r.source} :=
  Equiv.ofBijective (fun i => ⟨(v.step ^ (i.val : ℤ)) r, r.source_step_zpow _⟩) (by
    constructor
    · intro i j h
      have e := (v.step_zpow_eq r i.val j.val).mp (congrArg Subtype.val h)
      rw [Int.ModEq, Int.emod_eq_of_lt (by omega) (by omega),
        Int.emod_eq_of_lt (by omega) (by omega)] at e
      exact Fin.ext (by exact_mod_cast e)
    · rintro ⟨s, hs⟩
      obtain ⟨j, rfl⟩ := (r.source_eq_iff s).mp hs.symm
      let n : ℤ := v.inertiaDeg ℚ
      have hn : 0 < n := by unfold n; exact_mod_cast v.inertiaDeg_pos ℚ
      have h0 := Int.emod_nonneg j hn.ne'
      have h1 := Int.emod_lt_of_pos j hn
      refine ⟨⟨(j % n).toNat, by omega⟩,
        Subtype.ext ((v.step_zpow_eq r ((j % n).toNat) j).mpr ?_)⟩
      rw [Int.toNat_of_nonneg h0]
      exact Int.mod_modEq ..)

@[simp] theorem sourceEquiv_apply (r : v.Row) (i) :
    (v.sourceEquiv r i).val = (v.step ^ (i.val : ℤ)) r := by rfl

theorem card_source {w : FinPlace K} (hw : w.p = v.p) :
    Nat.card {r : v.Row // r.source = w} = v.inertiaDeg ℚ := by
  obtain ⟨r, rfl⟩ := v.exists_source hw
  rw [← Nat.card_congr (v.sourceEquiv r), Nat.card_fin]

end OAI.NumberTheory.Langlands.FinPlace

module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Steam.Train
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Param.Farey
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Brand.Vertical


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Steam

open Nat (Primes)
open Common Patch Brand
open scoped PowerSeries.WithPiTopology

open Spray Esis.Param Filter

variable {E : EC ℚ} {p : Primes} {τ : Branch p} {h : Γ}
variable {c d : ℕ}

private lemma vane_flip {e : ℤ} {y z : E.cofShape → ℤ} (hy : E.Vane e y) (hz : E.Vane e z)
    (β : E.cofShape → ℤ) :
    E.brace z β = E.brace y β ∨ E.brace z β = - E.brace y β := by
  obtain ⟨a,ha⟩ := hy.spans (IsRegular.of_ne_zero (by norm_num)) (hz.cast ℤ)
  simp only [Int.cast_id] at ha
  change z = a • y at ha
  subst z
  obtain ⟨w,hw⟩ := hz.prim
  rw [dotProduct_smul, smul_eq_mul] at hw
  have hua : IsUnit a := isUnit_iff_dvd_one.mpr ⟨_,hw.symm⟩
  rw [E.brace_smul_left]
  rcases Int.isUnit_iff.mp hua with rfl|rfl <;> simp

private lemma eventually_unit {k : ℤ} (hk : k ≠ 0) :
    ∀ᶠ p : Primes in cofinite, IsUnit (k : ℤ_[p]) := by
  filter_upwards [eventually_cop (Int.natAbs_pos.mpr hk)] with p hp
  rwa [PadicInt.isUnit_iff, PadicInt.norm_intCast_eq_one_iff,
    Int.isCoprime_iff_nat_coprime, Int.natAbs_natCast]

private lemma vertical_smooth (τ : Branch p) (hc : Fuel E p c)
    {g : Γ} (hg : (cyc ℚ p g).val = c) :
    ¬ (p.val : Λ p) ∣ (c : Λ p)^2 - (c : Λ p) * wind τ g⁻¹ := by
  have hr : Rich p ((wind τ).toHomUnits g).val :=
    rich_char_nat τ _ hc.gt _ hg
  have hi : Rich p (wind τ g⁻¹) := by
    have := hr.inv
    rwa [← map_inv] at this
  have hu : IsUnit (c : ℤ_[p]) :=
    PadicInt.isUnit_iff.mpr (PadicInt.norm_natCast_eq_one_iff.mpr hc.cop.symm)
  rw [← vertical_zero, pow_two, ← mul_sub, map_mul]
  apply mul_ne_zero
  · simpa only [map_natCast] using ((hu.map PowerSeries.C).map (vertical p)).ne_zero
  · rw [map_sub, map_natCast]
    refine sub_ne_zero.mpr fun e => hi ?_
    rw [← e, map_natCast, map_natCast]

/-! ### Matrix job -/

attribute [local instance] ne_conductor

private lemma Fuel.square (hc : Fuel E p c) :
    Suitable E.conductor (p.val * E.conductor) c :=
  ⟨hc.gt, hc.safe, hc.cop.mul_right hc.base, hc.level⟩

lemma square (hc : Fuel E p c) (hd : Fuel E p d) (γ : Esis.Mob) :
    Job E p (.square γ) 1 (p.val * E.conductor) (p.val * E.conductor) c d where
  yard := Yard.square _ (dvd_mul_left ..)
    (p.prop.one_lt.trans_le (Nat.le_mul_of_pos_right _ E.conductor_pos))
  dv := dvd_mul_right ..
  left := hc.square
  right := hd.square

/-- Smoothing and Euler multiplier for matrix symbols. -/
def alpha (E : EC ℚ) (τ : Branch p) (c d : ℕ) : Λ p :=
  vaneCost (wind τ) c d * E.fare p (wind τ) (omitAt (p.val * E.conductor))

lemma alpha_vertical (τ : Branch p) (hc : Fuel E p c) (hd : Fuel E p d) :
    ¬ (p.val : Λ p) ∣ alpha E τ c d := by
  rw [alpha, vaneCost, (vertical_prime p).dvd_mul, (vertical_prime p).dvd_mul,
    not_or, not_or]
  exact ⟨⟨vertical_smooth τ hc (cyc_knock hc.cop),
    vertical_smooth τ hd (cyc_knock hd.cop)⟩, E.fare_not_dvd _ _⟩

lemma good (hc : Fuel E p c) (hd : Fuel E p d)
    {i : Warp p} {f : Λ p →+* ℂ} (hf : EC.Test p (wind τ) i f) :
    f (alpha E τ c d) ≠ 0 := by
  rw [alpha, map_mul]
  exact mul_ne_zero (vaneCost_ne hf hc.gt hd.gt) (hf.fare_ne _)

lemma square_verse (hc : Fuel E p c) (hd : Fuel E p d) (P : Pin E)
    {y} (hy : E.Vane (sign τ) y) (γ : Esis.Mob) :
    E.Verse y p (wind τ) {p}
      (alpha E τ c d * algebraMap _ _ (E.axle p h) * ↑(-(thread P hy).drum γ))
      (seat (drive (square hc hd γ) P τ h)) := by
  have hv := drive_verse (h := h) (square hc hd γ) P hy
  rw [four_clean, knots_one, Comb.tip, Int.cast_one, neg_one_mul,
    EC.verse_fare (mem_omitAt.mpr (dvd_mul_right ..))] at hv
  · rw [alpha, Int.cast_neg]
    convert hv using 1
    ac_rfl
  all_goals simp [Style.level, Nat.ModEq, Nat.mod_one]

/-! ### Matrix Betti input -/

/-- Finite integral combination of Farey symbols. -/
structure Yoke (E : EC ℚ) where
  P : Pin E
  ι : Type
  [ft : Fintype ι]
  r : ι → ℤ
  γ : ι → Esis.Mob

attribute [local instance] Yoke.ft

namespace Yoke

variable (v : Yoke E)

def beta : E.cofShape → ℤ :=
  ∑ i, v.r i • (-v.P.drumVec (v.γ i))

open _root_.Matrix Matrix in
lemma brace {e : ℤ} {y} (hy : E.Vane e y) :
    E.brace y v.beta =
      ∑ i, v.r i * (-(thread v.P hy).drum (v.γ i)) := by
  rw [beta, E.brace_int, mulVec_sum, dotProduct_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mulVec_smul, mulVec_neg, dotProduct_smul, dotProduct_neg, ← Comb.drum_pair]
  rfl

theorem witness (E : EC ℚ) :
    ∃ (v : Yoke E) (k : ℤ), k ≠ 0 ∧
      ∀ e y, E.Vane e y → E.brace y v.beta = k ∨ E.brace y v.beta = -k := by
  obtain ⟨P⟩ := Pin.nonempty E
  obtain ⟨a, ha⟩ := E.exists_vane (.inl rfl)
  obtain ⟨b, hb⟩ := E.exists_vane (.inr rfl)
  obtain ⟨ι, ft, r, γ, k, hk, h1, h2⟩ :=
    couple (thread P ha) (thread P hb) rfl rfl
  let v : Yoke E := { P, ι, ft, r, γ }
  refine ⟨v,k,hk,?_⟩
  have ea : E.brace a v.beta = k := by
    rw [v.brace ha]
    simp [v, Finset.sum_neg_distrib, h1]
  have eb : E.brace b v.beta = k := by
    rw [v.brace hb]
    simp [v, Finset.sum_neg_distrib, h2]
  intro e y hy
  rcases hy.sign with rfl | rfl
  · simpa only [ea] using vane_flip ha hy v.beta
  · simpa only [eb] using vane_flip hb hy v.beta

/-! ### The matrix system -/

variable (hc : Fuel E p c) (hd : Fuel E p d)

/-- Integral combination of normalized matrix systems. -/
def system (τ : Branch p) (h : Γ) : Entries E p :=
  ∑ i, v.r i • drive (square hc hd (v.γ i)) v.P τ h

def coeff (p : Primes) (h : Γ) (y : E.cofShape → ℤ) : ℤ_[p] :=
  E.axle p h * E.brace y v.beta

theorem coach (τ : Branch p) (hh : E.axle p h ≠ 0) :
    Coach τ h (exceptions E p c d) (v.system hc hd τ h) :=
  Coach.sum _ (fun _ => (drive_coach _ _ _ hh).zsmul _)

variable {y : E.cofShape → ℤ}

theorem verse (hy : E.Vane (sign τ) y) :
    E.Verse y p (wind τ) {p}
      (alpha E τ c d * algebraMap _ _ (v.coeff p h y)) (seat (v.system hc hd τ h)) := by
  have hv := weight_verse (fun i => square_verse (h := h) hc hd v.P hy (v.γ i)) v.r
  rw [system]
  convert hv using 1
  rw [coeff, v.brace hy, map_mul, map_intCast, Int.cast_sum, ← mul_assoc, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Int.cast_mul, mul_left_comm]

/-- Vertical: e.g. use this at a fixed yoke working in both parities
(`witness`), and b will be a unit for large p (and unit axle).

Horizontal: use additive systems with **same** pin and smoothers.
The cover proof takes them as parameters so we really use these
particular weighted systems. -/
theorem portfolio (hy : E.Vane (sign τ) y) (hh : E.axle p h ≠ 0)
    (hne : E.brace y v.beta ≠ 0) :
    E.Portfolio τ y h (v.coeff p h y) (alpha E τ c d) (seat (v.system hc hd τ h)) where
  ne := mul_ne_zero hh (Int.cast_ne_zero.mpr hne)
  matrix := (v.coach hc hd τ hh).bonded hh (v.verse hc hd hy)
  vertical := alpha_vertical _ hc hd
  good _ _ := good hc hd
  liquid := (cover v.P hc hd hy hh).liquid hh

end Yoke

theorem exists_portfolio {y} (hy : E.Vane (sign τ) y) (hh : E.axle p h ≠ 0) :
    ∃ b α M, E.Portfolio τ y h b α M := by
  obtain ⟨c,hc⟩ := exists_fuel E p
  obtain ⟨v,k,hk,hv⟩ := Yoke.witness E
  exact ⟨_,_,_, v.portfolio hc hc hy hh (by rcases hv _ _ hy with f|f <;> simp [f,hk])⟩

theorem eventually_portfolio (E : EC ℚ) :
    ∀ᶠ p in cofinite, ∀ (τ : Branch p) y h,
      E.Vane (sign τ) y → IsUnit (E.axle p h) →
        ∃ b, IsUnit b ∧ ∃ α M, E.Portfolio τ y h b α M := by
  obtain ⟨c,hc⟩ := eventually_fuel E
  obtain ⟨v,k,hk,hv⟩ := Yoke.witness E
  filter_upwards [hc, eventually_unit hk] with p hp hu τ y h hy hh
  have he := hv _ _ hy
  have ne : E.brace y v.beta ≠ 0 := by rcases he with f|f <;> simp [f,hk]
  have unit : IsUnit (↑(E.brace y v.beta) : ℤ_[p]) := by
    rcases he with f|f <;> simp [f, hu]
  exact ⟨v.coeff p h y, hh.mul unit, _, _, v.portfolio hp hp hy hh.ne_zero ne⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Steam

module

public import OAI.NumberTheory.Langlands.FRep.SwanDefs
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Finiteness and elementary properties of the Swan conductor
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.FRep

open UpperRam Filter MeasureTheory Set

variable {k : Type} [Field k] {W : Type*} [Group W] [TopologicalSpace W]
  [WeilDegree W] [UpperRam W]
  (X Y : FRep k W)

theorem ramCodim_nonneg (r : ℝ) : 0 ≤ X.ramCodim r :=
  sub_nonneg.mpr (by exact_mod_cast X.fixedDim_le _)

theorem ramCodim_le (r : ℝ) : X.ramCodim r ≤ X.dim :=
  sub_le_self _ (by positivity)

theorem ramCodim_antitone : Antitone X.ramCodim :=
  fun _ _ h => sub_le_sub_left (by exact_mod_cast X.fixedDim_antitone (UpperRam.antitone h)) _

theorem ramCodim_eq_zero (r : ℝ) : X.ramCodim r = 0 ↔ ram r ≤ X.ρ.ker := by
  rw [ramCodim, sub_eq_zero, Nat.cast_inj, eq_comm, fixedDim_eq_dim]

@[simp] theorem ramCodim_zero_rep (r : ℝ) : (0 : FRep k W).ramCodim r = 0 := by
  simp [ramCodim]

@[simp] theorem ramCodim_one (r : ℝ) : (1 : FRep k W).ramCodim r = 0 := by
  simp [ramCodim]

@[simp] theorem ramCodim_prod (r : ℝ) :
    (X.prod Y).ramCodim r = X.ramCodim r + Y.ramCodim r := by
  simp [ramCodim]; abel

/-- Sufficiently deep ramification acts trivially. -/
def RamFinite : Prop := ∀ᶠ r in atTop, ram r ≤ X.ρ.ker

theorem ramFinite_iff : X.RamFinite ↔ ∀ᶠ r in atTop, X.ramCodim r = 0 := by
  simp only [RamFinite, ramCodim_eq_zero]

theorem swan_nonneg : 0 ≤ X.swan :=
  integral_nonneg X.ramCodim_nonneg

@[simp] theorem swan_zero : (0 : FRep k W).swan = 0 := by simp [swan]

@[simp] theorem swan_one : (1 : FRep k W).swan = 0 := by simp [swan]

theorem integrableOn_ramCodim (a b : ℝ) :
    IntegrableOn X.ramCodim (Ioc a b) := by
  refine IntegrableOn.of_bound measure_Ioc_lt_top X.ramCodim_antitone.measurable.aestronglyMeasurable
    X.dim (Eventually.of_forall fun r => ?_)
  rw [Real.norm_of_nonneg (X.ramCodim_nonneg r)]
  exact X.ramCodim_le r

variable {X Y}

theorem RamFinite.integrable (hx : X.RamFinite) :
    IntegrableOn X.ramCodim (Ioi 0) := by
  obtain ⟨b, hb, he⟩ :=
    (eventually_ge_atTop 0 |>.and (eventually_forall_ge_atTop.mpr (X.ramFinite_iff.mp hx))).exists
  rw [← Ioc_union_Ioi_eq_Ioi hb]
  refine (X.integrableOn_ramCodim _ _).union ?_
  exact (integrableOn_zero ..).congr_fun (fun r hr => (he _ (le_of_lt hr)).symm)
    measurableSet_Ioi

theorem Iso.ramFinite (e : X.Iso Y) : X.RamFinite ↔ Y.RamFinite := by
  rw [ramFinite_iff, ramFinite_iff, e.ramCodim]

theorem RamFinite.prod (hx : X.RamFinite) (hy : Y.RamFinite) : (X.prod Y).RamFinite := by
  rw [ramFinite_iff] at *
  filter_upwards [hx, hy] with r hr hr'
  simp [hr, hr']

theorem swan_prod (hx : X.RamFinite) (hy : Y.RamFinite) :
    (X.prod Y).swan = X.swan + Y.swan := by
  simp only [swan, ramCodim_prod]
  exact integral_add hx.integrable hy.integrable

theorem ramFinite_of_bound {b : ℝ} (hb : ∀ r, b < r → ram r ≤ X.ρ.ker) : X.RamFinite :=
  (eventually_gt_atTop b).mono hb

theorem swan_eq_of_bound {b : ℝ} (hb : ∀ r, b < r → ram r ≤ X.ρ.ker) :
    X.swan = ∫ r in Ioc 0 b, X.ramCodim r := by
  apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi Ioc_subset_Ioi_self
  rintro r ⟨hr, hn⟩
  exact (X.ramCodim_eq_zero r).mpr (hb r (lt_of_not_ge fun h => hn ⟨hr, h⟩))

theorem swan_eq_zero (hb : ∀ r, 0 < r → ram r ≤ X.ρ.ker) : X.swan = 0 := by
  rw [swan_eq_of_bound hb]
  simp

theorem swan_le_of_bound {b : ℝ} (hb : ∀ r, b < r → ram r ≤ X.ρ.ker) (hb0 : 0 ≤ b) :
    X.swan ≤ b * X.ramCodim 0 := by
  calc
    _ = ∫ r in Ioc 0 b, X.ramCodim r := swan_eq_of_bound hb
    _ ≤ ∫ _ in Ioc 0 b, X.ramCodim 0 :=
      setIntegral_mono_on (X.integrableOn_ramCodim ..) (integrableOn_const measure_Ioc_lt_top.ne)
        measurableSet_Ioc (fun _ hr => X.ramCodim_antitone hr.1.le)
    _ = _ := by rw [setIntegral_const, Real.volume_real_Ioc_of_le hb0, sub_zero, smul_eq_mul]

theorem mul_ramCodim_le_swan (hx : X.RamFinite) (r : ℝ) :
    r * X.ramCodim r ≤ X.swan := by
  rcases le_total r 0 with hr | hr
  · exact le_trans (mul_nonpos_of_nonpos_of_nonneg hr (X.ramCodim_nonneg _)) X.swan_nonneg
  calc
    _ = ∫ _ in Ioc 0 r, X.ramCodim r := by
      rw [setIntegral_const, Real.volume_real_Ioc_of_le hr, sub_zero, smul_eq_mul]
    _ ≤ ∫ t in Ioc 0 r, X.ramCodim t :=
      setIntegral_mono_on (integrableOn_const measure_Ioc_lt_top.ne) (X.integrableOn_ramCodim ..)
        measurableSet_Ioc (fun _ ht => X.ramCodim_antitone ht.2)
    _ ≤ _ := setIntegral_mono_set hx.integrable (Eventually.of_forall X.ramCodim_nonneg)
      (Eventually.of_forall fun _ ht => ht.1)

theorem RamFinite.ram_le_ker (hx : X.RamFinite) {r : ℝ} (hr : X.swan < r) :
    ram r ≤ X.ρ.ker := by
  rw [← fixedDim_eq_dim]
  by_contra hn
  have hc : 1 ≤ X.ramCodim r := by
    rw [ramCodim, le_sub_iff_add_le, add_comm]
    exact_mod_cast lt_of_le_of_ne (X.fixedDim_le _) hn
  exact hr.not_ge ((le_mul_of_one_le_right (X.swan_nonneg.trans hr.le) hc).trans
    (mul_ramCodim_le_swan hx r))

theorem swan_eq_zero_iff (hx : X.RamFinite) :
    X.swan = 0 ↔ ∀ r, 0 < r → ram r ≤ X.ρ.ker :=
  ⟨fun h _ hr => hx.ram_le_ker (by rwa [h]), swan_eq_zero⟩

end OAI.NumberTheory.Langlands.FRep

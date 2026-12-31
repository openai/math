module

public import OAI.MathematicalPhysics.NavierStokes.Singularities.Assembly.Notation
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Data
import OAI.Analysis.AsymptoticField.Offset
import OAI.Analysis.AsymptoticField.TimeDuringRest
import OAI.Analysis.AsymptoticField.TwoSidedCutoffs
import OAI.Analysis.AsymptoticField.CIWidth
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast

/-!
# Population estimates

Addition of a secondary population (slow plate frequencies) and bounds on
unmodulated populations. Paper II A7--9, A12.

By using relative symbol estimates, we can keep very narrow populations
and extremely small floor populations under one set of bounds.
-/

open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace HarmonicTransfer
open Analysis.AsymptoticField Set

section
variable [Scale] {f : 𝓡 → 𝓡}

public theorem CoarsePop.intervalIntegral_le (hf : CoarsePop f)
    (a b : 𝓡) : ‖intervalIntegral a b f‖ ≤ ‖hM‖ := by
  obtain ⟨s, hs⟩ := hf.centers
  exact norm_intervalIntegral_le_of_centers (hf.reg.ni.mono (subset_univ _)) s fun x _ => hs x

public theorem CoarsePop.norm_eq (hf : CoarsePop f) {q q'}
    (h : ‖q - q'‖ * ‖K * C‖ < 1) : ‖f q‖ = ‖f q'‖ := by
  have hp : 0 < ‖K * C‖ := by tfast
  exact Regular.norm_eq_of_cjet hf.reg
    (fun p => (hf.cjet p).mono_set fun _ hv => (le_div_iff₀ hp).mp hv)
    ((lt_div_iff₀ hp).mpr h)
end

namespace Lay

/-! ## The plate population -/

section

variable [Scale]

private abbrev r : 𝓡 := K⁻¹
private theorem r_pos : 0 < r := inv_pos.mpr (cpowN_pos _)

private def plate (q : 𝓡) := dHeight * cgate (2 - r - r) (2 + r + r) r q

private theorem plate_le (q) : ‖plate q‖ ≤ ‖dHeight‖ :=
  um_mul_right le_rfl (cgate.jetNorm le_rfl).norm

private theorem plate_short (q) (hq : plate q ≠ 0) : ‖q - 2‖ ≤ ‖K‖⁻¹ := by
  obtain ⟨l, u⟩ := cgate.support r_pos (right_ne_zero_of_mul hq)
  rw [← sub_add_eq_sub_sub] at l
  rw [add_assoc] at u
  have h : |q - 2| < r + r :=
    abs_sub_lt_iff.mpr ⟨sub_lt_iff_lt_add'.mpr u, sub_lt_comm.mp l⟩
  rw [← norm_inv]
  exact (norm_le_of_abs_le h.le).trans (um_add le_rfl le_rfl)

private theorem plate_floor (q) (h : ‖q - 2‖ < ‖K‖⁻¹) : plate q = dHeight := by
  have hh : |q - 2| ≤ r := (col_abs_lt r_pos.le (by rwa [r, norm_inv])).le
  obtain ⟨h₁, h₂⟩ := abs_sub_le_iff.mp hh
  rw [plate, cgate.one r_pos, mul_one]
  · rw [sub_add_cancel]
    exact sub_le_comm.mp h₂
  · rw [add_sub_cancel_right]
    exact sub_le_iff_le_add'.mp h₁

private theorem plate_bank : IsBankPop plate where
  reg := (RegularOn.const _).mul (cgate.reg _ _ _)
  nonneg q := mul_nonneg (by tfast) (cgate.mem ..).1
  norm_le q := (plate_le q).trans (by tfast)
  short h := .inr ⟨plate_short _ h, plate_le _⟩
  cjet q := (JetBound.const _).rel_mul <|
    (cgate.jetNorm_rel (show 1 / ‖K * C‖ ≤ ‖r‖ by tfast)).mono_set
    fun _ hv => (le_div_iff₀ (by tfast : 0 < ‖K * C‖)).mpr hv
  centers := by
    refine ⟨{2}, fun q => ⟨2, Finset.mem_singleton_self _, ?_⟩⟩
    by_cases h : plate q = 0
    · rw [h, norm_zero, mul_zero]
      exact norm_nonneg _
    exact (mul_le_mul (plate_short _ h) (plate_le _) (norm_nonneg _)
      (inv_nonneg.mpr (norm_nonneg _))).trans (by tfast)

end

public theorem putD : WStep () (DPop : DPopBounds) := by
  filter_upwards with p
  intro _
  let d : DPop := ⟨plate⟩
  exact ⟨d, ⟨plate_bank, plate_short, plate_floor⟩⟩

/-! ## The compact populations -/

section Bank

variable [Scale]
variable {f g : 𝓡 → 𝓡}

private theorem smaller {q x y} (hx : ShortPop q x) (h : ‖y‖ ≤ ‖x‖) :
    ShortPop q y := by
  intro hy
  have hx' := norm_pos_iff.mp ((norm_pos_iff.mpr hy).trans_le h)
  exact (hx hx').imp_right fun he => ⟨he.1, h.trans he.2⟩

private theorem center {s t : Finset 𝓡} (h : s ⊆ t) {q x y : 𝓡}
    (hx : ∃ c ∈ s, ‖q - c‖ * ‖x‖ ≤ ‖hM‖) (hy : ‖y‖ ≤ ‖x‖) :
    ∃ c ∈ t, ‖q - c‖ * ‖y‖ ≤ ‖hM‖ := by
  obtain ⟨c, hc, le⟩ := hx
  exact ⟨c, h hc, (mul_le_mul_of_nonneg_left hy (norm_nonneg _)).trans le⟩

private theorem add (hf : IsBankPop f) (hg : IsBankPop g) :
    IsBankPop (fun q => f q + g q) where
  reg := hf.reg.add hg.reg
  nonneg q := add_nonneg (hf.nonneg q) (hg.nonneg q)
  cjet q := (hf.cjet q).rel_add (hg.cjet q) (hf.nonneg q) (hg.nonneg q)
  norm_le q := um_add (hf.norm_le q) (hg.norm_le q)
  short {q} := (le_max_iff.mp (IsUltrametricDist.norm_add_le_max (f q) (g q))).elim
    (smaller hf.short) (smaller hg.short)
  centers := by
    obtain ⟨s, hs⟩ := hf.centers
    obtain ⟨t, ht⟩ := hg.centers
    exact ⟨s ∪ t, fun q =>
      (le_max_iff.mp (IsUltrametricDist.norm_add_le_max (f q) (g q))).elim
        (center Finset.subset_union_left (hs q)) (center Finset.subset_union_right (ht q))⟩

private theorem scale (hf : IsBankPop f) {a : 𝓡} (ha : 0 ≤ a) (hu : ‖a‖ ≤ 1) :
    IsBankPop (fun q => a * f q) where
  reg := (RegularOn.const a).mul hf.reg
  nonneg q := mul_nonneg ha (hf.nonneg q)
  cjet q := (JetBound.const a).rel_mul (hf.cjet q)
  norm_le q := um_mul_left hu (hf.norm_le q)
  short := smaller hf.short (um_mul_left hu le_rfl)
  centers := by
    obtain ⟨s, hs⟩ := hf.centers
    exact ⟨s, fun q => center subset_rfl (hs q) (um_mul_left hu le_rfl)⟩

variable [KPop] [DPop] [KPopBounds] [DPopBounds]

private theorem n0_bank : ∀ b, IsBankPop (n0 b)
  | .core => add (KPopBounds.properties _).bank DPopBounds.bank
  | .spin => (KPopBounds.properties _).bank

omit [DPop] [DPopBounds] in
private theorem scaled_bank : IsBankPop (fun q => blanketScale * blanket q) :=
  scale KPopBounds.blanket_ok.bank (by tfast) (by tfast)

private theorem pop_bank (b) : IsBankPop (bankPop b) := by
  have he := scale (n0_bank .spin) (show (0 : 𝓡) ≤ 0 from le_rfl) (by simp)
  simp only [zero_mul] at he
  cases b
  case core => exact add (n0_bank .core) scaled_bank
  case spin => exact n0_bank .spin
  all_goals exact he

private theorem norm_max_core (q : 𝓡) :
    ‖nMax .core q‖ = max ‖n0 .core q‖ ‖blanket q‖ :=
  norm_add_of_nonneg ((n0_bank .core).nonneg q) (KPopBounds.blanket_ok.nonneg q)

private theorem mass_le (b) : ‖nMass b‖ ≤ ‖hM‖ := (n0_bank b).intervalIntegral_le _ _

private theorem MW_le : ‖MW - 1 / 2‖ ≤ ‖hM‖ := by
  rw [MW, add_sub_cancel_left]
  exact um_add (mass_le _) (mass_le _)

private theorem height (b) {y} (hy : y ∈ yBand.dom) :
    JetBound {v | ‖v‖ ≤ 1} (nHeight b) y ‖hM‖ := by
  have base (c) : JetBound {v | ‖v‖ ≤ 1} (fun z => z * nMass c) y ‖hM‖ :=
    ((JetBound.id_box (yBand.norm_le hy)).mul (JetBound.const _)).mono
      ((one_mul _).trans_le (mass_le c))
  cases b with
  | core => exact base _
  | spin => exact ((JetBound.const _).add (base _)).mono (max_le (mass_le _) le_rfl)

private theorem bankBounds : BankPopBounds where
  is_n0 := n0_bank
  is_nMax
    | .core => add (n0_bank _) KPopBounds.blanket_ok.bank
    | .spin => n0_bank .spin
  is_bankPop := pop_bank
  norm_n0_core q :=
    norm_add_of_nonneg ((KPopBounds.properties .core).nonneg q) (DPopBounds.bank.nonneg q)
  norm_nLive_core q := by
    rw [← norm_mul]
    exact norm_add_of_nonneg ((n0_bank .core).nonneg q) (scaled_bank.nonneg q)
  norm_nMax_core := norm_max_core
  n0_le_nLive
    | .core, q => le_add_of_nonneg_right (scaled_bank.nonneg q)
    | .spin, _ => le_rfl
  nLive_n0 b q := by
    cases b with
    | core =>
      rw [nLive, add_sub_cancel_left, norm_mul, norm_max_core]
      exact mul_le_mul_of_nonneg_left (le_max_right ..) (norm_nonneg _)
    | spin =>
      rw [nLive, sub_self, norm_zero]
      exact mul_nonneg (norm_nonneg _) (norm_nonneg _)
  nMass_le := mass_le
  MW_le := MW_le
  norm_MW := um_eq col_half_norm (MW_le.trans_lt (by tfast))
  nHeight_regular b := by cases b <;> unfold nHeight <;> fun_prop
  nHeight_cjet := height

end Bank

public theorem putBank : WStep (KPopBounds DPopBounds) (: BankPopBounds) := by
  filter_upwards with p
  intros
  exact bankBounds

/-! ## The padding populations -/

section Pad

variable [Scale]

-- Normalize a q bump to have second moment 1.
private abbrev shape := cgate 1 3 (1 / 2)
private def moment (q : 𝓡) := q ^ 2 * shape q
private def mass : 𝓡 := intervalIntegral (1 / 2) 4 moment

private theorem moment_ni (s) : NearlyInternalOn moment s :=
  ((RegularOn.id.pow _).mul (cgate.reg _ _ _)).ni.mono (subset_univ s)

private theorem one_le_mass : 1 ≤ mass := by
  refine le_trans (b := (5 / 2 - 3 / 2) * 1) (by norm_num)
    ((moment_ni _).intervalIntegral_rect (fun q _ => mul_nonneg (sq_nonneg q) (cgate.mem ..).1)
      (by norm_num) (by norm_num) (by norm_num) ?_)
  intro q h
  rw [moment, shape, cgate.one (by norm_num), mul_one]
  · exact one_le_pow₀ (le_trans (by norm_num) h.1)
  · exact le_trans (by norm_num) h.1
  · exact h.2.trans (by norm_num)

private theorem mass_pos : 0 < mass := zero_lt_one.trans_le one_le_mass

-- Regularized endpoint singularity: construct a smooth extension using
-- a clip from below.
private abbrev s : 𝓡 := shadeFloor / 2

private theorem s_pos : 0 < s := by tfast

private def denom (y : 𝓡) : 𝓡 :=
  ctoe (s / 2) s (1 - y + shadeFloor)

private theorem denom_lower (y) : s / 2 ≤ denom y :=
  ctoe.lower (half_lt_self s_pos) _

private theorem denom_pos (y) : 0 < denom y :=
  (half_pos s_pos).trans_le (denom_lower y)

private theorem denom_eq {y} (hy : y ∈ yBand.dom) : denom y = 1 - y + shadeFloor := by
  apply ctoe.right (half_lt_self s_pos)
  obtain ⟨z, hz, h⟩ := hy
  have : y - z < s := col_lt s_pos.le (h.trans_lt (by tfast))
  calc
    s = -s + shadeFloor := by rw [eq_neg_add_iff_add_eq, s, add_halves]
    _ ≤ 1 - y + shadeFloor := by
      gcongr
      rw [neg_le, neg_sub]
      exact (sub_le_sub_left hz.2 _).trans this.le

private theorem norm_denom {y} (hy : y ∈ yBand.dom) :
    ‖denom y‖ = max ‖1 - y‖ ‖shadeFloor‖ := by
  have h : ‖shadeFloor‖ ≤ ‖denom y‖ :=
    le_trans (by tfast) (norm_mono (half_pos s_pos).le (denom_lower y))
  have e : ‖denom y - (1 - y)‖ ≤ ‖shadeFloor‖ := by rw [denom_eq hy, add_sub_cancel_left]
  rw [← um_max_eq e, max_eq_left h]

private theorem denom_jet {y} (hy : y ∈ yBand.dom) :
    JetBound {v | ‖v‖ ≤ ‖denom y‖} denom y ‖denom y‖ := by
  have j := CJetOffset.id_box y (norm_nonneg (denom y))
  refine (((j.const_sub 1).add_const shadeFloor).congr ?_).cjet le_rfl
  filter_upwards [yBand.isOpen_dom.mem_nhds hy] with z hz
  exact denom_eq hz

local instance pad : PadPop where
  qPad q := mass⁻¹ * shape q
  shade y := (denom y)⁻¹

private theorem qPad_moment : intervalIntegral (1 / 2) 4 (fun q => q ^ 2 * qPad q) = 1 := by
  have e : (fun q => q ^ 2 * qPad q) = fun q => mass⁻¹ • moment q :=
    funext fun q => mul_left_comm _ _ _
  rw [e, intervalIntegral_smul (moment_ni _)]
  exact inv_mul_cancel₀ mass_pos.ne'

private theorem qPad_le (q : 𝓡) : ‖qPad q‖ ≤ 1 := by
  refine um_mul_left ?_ (cgate.jetNorm le_rfl).norm
  rw [norm_inv]
  exact inv_le_one_of_one_le₀ (norm_one.symm.trans_le (norm_mono zero_le_one one_le_mass))

private theorem shade_regular : Regular shade :=
  ((ctoe.reg _ _).after (((RegularOn.const _).sub RegularOn.id).add (.const _))).inv
    fun y _ => (denom_pos y).ne'

private theorem norm_shade {y} (hy : y ∈ yBand.dom) :
    ‖shade y‖ = (max ‖1 - y‖ ‖shadeFloor‖)⁻¹ :=
  (norm_inv (denom y)).trans (congrArg Inv.inv (norm_denom hy))

private theorem shade_cjet {y} (hy : y ∈ yBand.dom) :
    JetBound {v | ‖v‖ ≤ max ‖1 - y‖ ‖shadeFloor‖} shade y ‖shade y‖ := by
  rw [norm_shade hy, ← norm_denom hy]
  exact (denom_jet hy).inv (denom_pos y).ne' le_rfl

private theorem padEnergy_le (b) {y} (hy : y ∈ yBand.dom) : ‖padEnergy b y‖ ≤ ‖S‖ := by
  cases b <;> dsimp only [padEnergy]
  case spin =>
    rw [norm_mul, norm_shade hy]
    exact (mul_le_mul_of_nonneg_left
      (inv_anti₀ (by tfast) (le_max_right ..)) (norm_nonneg _)).trans (by tfast)
  all_goals first | exact le_rfl | rw [norm_zero]; exact norm_nonneg _

private theorem padBounds : PadPopBounds where
  qPad_regular := (RegularOn.const _).mul (cgate.reg _ _ _)
  qPad_nonneg q := mul_nonneg (inv_pos.mpr mass_pos).le (cgate.mem ..).1
  qPad_cjet q := (JetBound.const _).rel_mul (cgate.jetNorm_rel col_half_norm.ge)
  qPad_le := qPad_le
  qPad_moment := qPad_moment
  qPad_support h := Ioo_subset_Icc_self
    (cgate.support (by norm_num) (right_ne_zero_of_mul h))
  shade_eq hy := congrArg Inv.inv (denom_eq hy)
  norm_shade := norm_shade
  padEnergy_regular b := by
    cases b
    case spin => exact (RegularOn.const shadeCoeff).mul shade_regular
    all_goals exact RegularOn.const _
  padEnergy_nonneg b y := by
    cases b <;> dsimp only [padEnergy]
    case spin => exact mul_nonneg (by tfast) (inv_pos.mpr (denom_pos y)).le
    case cap => tfast
    all_goals exact le_rfl
  padEnergy_le := padEnergy_le
  padEnergy_cjet b y hy := by
    cases b
    case spin => exact (JetBound.const _).rel_mul (shade_cjet hy)
    all_goals exact JetBound.const _
  padPop_le b y hy q := by
    rw [padPop, norm_mul, norm_div, norm_div]
    exact (mul_le_of_le_one_right
      (div_nonneg (norm_nonneg _) (norm_nonneg _)) (qPad_le q)).trans
      (div_le_div_of_nonneg_right (padEnergy_le b hy) (norm_nonneg _))

end Pad

public theorem putPad : WStep () (PadPop : PadPopBounds) := by
  filter_upwards with p
  intro _
  exact ⟨pad, padBounds⟩

/-! ## Combined profiles -/

section Film

open BankPopBounds PadPopBounds

variable [Scale]

private theorem grow (v : 𝓡) : ‖v‖ ≤ ‖v‖ * ‖K * C‖ :=
  le_mul_of_one_le_right (norm_nonneg _) (by tfast)

variable [PadPop] [PadPopBounds]

private theorem energy_jet (b) {y} (hy : y ∈ yBand.dom) :
    JetBound {v | ‖v‖ ≤ ‖shadeFloor‖} (padEnergy b) y ‖padEnergy b y‖ :=
  (padEnergy_cjet b hy).mono_set fun v h =>
    show ‖v‖ ≤ max ‖1 - y‖ ‖shadeFloor‖ from le_max_of_le_right h

variable [KPop] [DPop] [BankPopBounds]

private theorem film_jet (b i) {y} (hy : y ∈ yBand.dom) (q) :
    JetBound ({v | ‖v‖ ≤ ‖shadeFloor‖} ×ˢ {v | ‖v‖ * ‖K * C‖ ≤ 1})
      (Function.uncurry (filmPop b i)) (y, q) ‖filmPop b i y q‖ := by
  let πy := ContinuousLinearMap.fst 𝓡 𝓡 𝓡
  let πq := ContinuousLinearMap.snd 𝓡 𝓡 𝓡
  cases i
  case rc => exact ((is_bankPop b).cjet q).comp_linear πq (fun _ h => h.2)
  case pad =>
    dsimp only [filmPop, padPop, Function.uncurry]
    simp only [div_eq_mul_inv]
    exact (((energy_jet b hy).comp_linear πy (fun _ h => h.1)).rel_mul
      (JetBound.const _)).rel_mul
      ((qPad_cjet q).comp_linear πq (fun _ h => (grow _).trans h.2))
  all_goals exact JetBound.const 0

private theorem film_support {b i y q} (h : filmPop b i y q ≠ 0) : q ∈ Icc 0.99 3 := by
  cases i
  case rc => exact (is_bankPop b).support h
  case pad =>
    exact Icc_subset_Icc (by norm_num) le_rfl (qPad_support (right_ne_zero_of_mul h))
  all_goals exact (h rfl).elim

private theorem filmBounds : FilmPopBounds where
  reg b i := by
    cases i
    case rc => exact (is_bankPop b).reg.after RegularOn.id.snd
    case pad =>
      change Regular (fun v : 𝓡 × 𝓡 => padEnergy b v.1 / P ^ 2 * qPad v.2)
      simp only [div_eq_mul_inv]
      exact (((padEnergy_regular b).after RegularOn.id.fst).mul (RegularOn.const _)).mul
        (qPad_regular.after RegularOn.id.snd)
    all_goals exact RegularOn.const 0
  nonneg b i y q := by
    cases i
    case rc => exact (is_bankPop b).nonneg q
    case pad => exact mul_nonneg (div_nonneg (padEnergy_nonneg b y) (sq_nonneg P)) (qPad_nonneg q)
    all_goals exact le_rfl
  cjet := film_jet
  norm_le b i y hy q := by
    cases i
    case rc => exact (is_bankPop b).norm_le q
    case pad => exact (padPop_le b hy q).trans (by tfast)
    all_goals exact (norm_zero (E := 𝓡)).trans_le (sq_nonneg _)
  support := film_support
  sites {b i y q} h := by
    cases i
    case rc =>
      left
      cases b <;> first | rfl | exact (h rfl).elim
    case pad =>
      right
      have he : padEnergy b y ≠ 0 := by
        intro he
        apply h
        rw [filmPop, padPop, he, zero_div, zero_mul]
      cases b <;> first | rfl | exact (he rfl).elim
    all_goals exact (h rfl).elim

end Film

public theorem putFilm : WStep (BankPopBounds PadPopBounds) (: FilmPopBounds) := by
  filter_upwards with p
  intros
  exact filmBounds

end Lay
end HarmonicTransfer

end

end OAI.MathematicalPhysics.NavierStokes

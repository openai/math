module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Moments.Tariff
public import OAI.Analysis.AsymptoticField.SpatialIntegral.Mass
public import OAI.Analysis.AsymptoticField.VectorOps
public import OAI.Analysis.AsymptoticField.Tropical.NormRules
import OAI.Analysis.AsymptoticField.TwoSidedCutoffs
import OAI.Analysis.AsymptoticField.Chain

/-!
# The shared chart marker

`stock`: raw weights picking physical locations near the chart image.
Uniform lower bound for use as divisor in path averaging; also recycles
as a physical-space cutoff, avoiding selection of chart coordinates
in moment calibration. Also, jet tariffs through integration on boxes
and on space.
-/

open OAI.Analysis.AsymptoticField.SpatialIntegral
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.Moments
open Analysis.AsymptoticField Set
open scoped FastCol Matrix Matrix.Norms.Elementwise

variable [Scale]

open Filter Metric
open scoped Topology

variable {B : ℝ} {I : Set 𝓡} {w : 𝓡 → ℝ} {d : Prop} {Γ : Profile}

/-! ### Integration on the cube and space -/

section
variable {n : ℕ} {X Y : Type} {X₀ Y₀ : ℕ → Type} [Model X X₀] [Model Y Y₀]
  [NormedAddCommGroup X] [NormedSpace 𝓡 X] [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]

variable {S : Set X} {f : X → AsymptoticVector n → Y} {x : X}
variable [ModelVectorSpace X X₀] [ModelVectorSpace Y Y₀] [FiniteDimensional 𝓡 X]

theorem pay_cube {F : Fan X} {A} (hf : RegularOn (fun p => f p.1 p.2) (S ×ˢ ccube n 1))
    (ho : IsOpen S)
    (hx : x ∈ S) (hp : ∀ y ∈ ccube n 1, Pay F (fun z => f z y) x A) :
    Pay F (fun z => cubeIntegral 1 (f z)) x A := by
  obtain ⟨hr, hd⟩ := (isNIFunctional_cubeIntegral 1).regularOn_joint_open ho hf
  refine ⟨hr.regAt (ho.mem_nhds hx), fun vs hv => ?_⟩
  rw [hd x hx]
  simpa using norm_cubeIntegral_le ((hf.sliceCds_left_prod ho vs).ni.holdLeft hx)
    fun y hy => (hp y hy).bound vs hv

theorem pay_space {F : Fan X} {A R} (hf : RegularOn (fun p => f p.1 p.2) (S ×ˢ univ))
    (ho : IsOpen S) (hR : 0 ≤ R) (hb : ∀ z ∈ S, ∀ y, R < ‖y‖ → f z y = 0)
    (hx : x ∈ S) (hp : ∀ y, Pay F (fun z => f z y) x A) :
    Pay F (fun z => spaceIntegral (f z)) x (R ^ n * A) := by
  refine ⟨(RegOn.spaceIntegral_open hf ⟨R, hb⟩ ho).regAt (ho.mem_nhds hx), fun vs hv => ?_⟩
  rw [RegOn.cds_spaceIntegral_open hf ⟨R, hb⟩ ho hx]
  refine norm_spaceIntegral_le ((hf.sliceCds_left_prod ho vs).ni.holdLeft hx) hR ?_
    fun y => (hp y).bound vs hv
  intro y hy
  exact cds_zero_near (eventually_of_mem (ho.mem_nhds hx) fun z hz => hb z hz y hy) _

end

/-! ### Chart speed -/

theorem cube : ccube 3 1 = box := by
  simp [ccube, box]

theorem convex_box : Convex 𝓡 box :=
  fun _ hx _ hy _ _ ha hb he i => convex_Icc _ _ (hx i) (hy i) ha hb he

theorem zero_box : 0 ∈ box := fun _ => ⟨neg_nonpos.mpr zero_le_one, zero_le_one⟩

theorem box_norm {x} (hx : x ∈ box) : ‖x‖ ≤ 1 := by
  rw [← cube] at hx
  simpa using norm_le_of_mem_ccube hx

theorem spatial_lip {Y : Type} {Y₀ : ℕ → Type} [Model Y Y₀] [NormedAddCommGroup Y]
    [NormedSpace 𝓡 Y] [ModelVectorSpace Y Y₀] {f : TX → Y} {U : Set TX}
    (hf : RegularOn f U) (ho : IsOpen U) {t : 𝓡} {x y : AsymptoticVector3}
    (hm : ∀ u ∈ Icc (0 : 𝓡) 1, (t, x + u • (y - x)) ∈ U ∧
      ∀ i, ‖dirDerivWithin univ (0, asymptoticUnitVec i) f (t, x + u • (y - x))‖ ≤ B) :
    ‖f (t, y) - f (t, x)‖ ≤ ‖y - x‖ * B := by
  have : IsUltrametricDist Y := ModelVectorSpace.ultraDist
  have hs : RegularOn (fun z => f (t, z)) (Prod.mk t ⁻¹' U) :=
    hf.comp ((RegularOn.const t).prod .id) fun _ hz => hz
  refine hs.step_to (ho.preimage (by fun_prop)) (fun u hu => (hm u hu).1) fun u hu =>
    norm_dirDerivWithin_le_of_asymptoticUnitVec ?_ _
  intro i
  rw [(hf.regAt (ho.mem_nhds (hm u hu).1)).dirDerivWithin_right]
  exact (hm u hu).2 i

theorem Atlas.speed_limit (ha : Atlas B I w d Γ) {t a b} (ht : t ∈ I) (hx : a ∈ box)
    (hy : b ∈ box) : ‖Γ (t, b) - Γ (t, a)‖ ≤ ‖b - a‖ * B := by
  obtain ⟨_, ho, hu, h⟩ := ha.reg
  refine spatial_lip h ho ?_
  intro u hw
  have hz := convex_box.add_smul_sub_mem hx hy hw
  exact ⟨hu ⟨ht, hz⟩, fun i => (ha.speed t ht _ hz i).jet.norm⟩

section
variable {X : Type} [NormedAddCommGroup X]

/-- Canonical fan on a profile/kernel. -/
abbrev sweep (B : ℝ) (w : 𝓡 → ℝ) (d : Prop) (t : 𝓡) : Fan (𝓡 × X) :=
  dial d (w t) (steps (bill B)⁻¹)

theorem Prices.unit (hp : Prices B I w) {t} (ht : t ∈ I) :
    (sweep (X := X) B w d t).Unit := by
  have h : (bill B)⁻¹ ≤ 1 := by trop [hp.gt]
  exact dial_unit ((hp.width t ht).2.trans h) (fun _ hv => le_trans hv h)

theorem Prices.tiny [NormedSpace 𝓡 X] (hp : Prices B I w) {t} (ht : t ∈ I) :
    (sweep (X := X) B w d t).Tiny (bill B)⁻¹ :=
  dial_tiny (by trop [hp.gt]) (hp.width t ht).2 Subset.rfl
end

/-! ### Averaged marker in physical space -/

def tag (Γ : Profile) (χ : AsymptoticVector3 → 𝓡) (p : TX) (a : AsymptoticVector3) :=
  χ (p.2 - Γ (p.1, a))

def stock (Γ : Profile) (χ : AsymptoticVector3 → 𝓡) (p : TX) := cubeIntegral 1 (tag Γ χ p)

/-- Priced atlas with a cutoff for the marker. -/
structure Supply (B : ℝ) (I : Set 𝓡) (w : 𝓡 → ℝ) (d : Prop)
    (Γ : Profile) (χ : AsymptoticVector3 → 𝓡) : Prop extends Prices B I w where
  atlas : Atlas B I w d Γ
  cut : BallMask 0 (B ^ 10)⁻¹ χ

theorem Atlas.clock (ha : Atlas B I w d Γ) {t a} (ht : t ∈ I) (hx : a ∈ box) :
    Pay (tick d (w t)) (fun u => Γ (u, a)) t B :=
  (ha.time t ht a hx).clock rfl

namespace Supply
variable {χ : AsymptoticVector3 → 𝓡} (h : Supply B I w d Γ χ)
include h

theorem joint : RegularOn (fun p => tag Γ χ p.1 p.2) ((I ×ˢ univ) ×ˢ ccube 3 1) := by
  obtain ⟨_, -, hu, hr⟩ := h.atlas.reg
  rw [cube]
  exact h.cut.reg.after (RegularOn.id.fst.snd.sub
    (hr.comp (by fun_prop) (fun _ hp => hu ⟨hp.1.1, hp.2⟩)))

theorem ni_tag {t} (ht : t ∈ I) (x) : NearlyInternalOn (tag Γ χ (t, x)) (ccube 3 1) :=
  h.joint.ni.holdLeft ⟨ht, trivial⟩

theorem reg_stock : RegularOn (stock Γ χ) (I ×ˢ univ) :=
  ((isNIFunctional_cubeIntegral 1).regularOn_joint_open (h.open_time.prod isOpen_univ) h.joint).1

theorem pay_tag {t a} (ht : t ∈ I) (ha : a ∈ box) (x) :
    Pay (sweep B w d t) (fun q => tag Γ χ q a) (t, x) (B ^ 22) := by
  have hb := h.gt
  have hc : Pay (sweep B w d t) (fun q => q.2 - x) (t, x) 1 :=
    ((h.unit (d := d) ht).centered (x := (t, x))).snd
  have hi : Pay (sweep B w d t) (fun q => q.2 - Γ (q.1, a) - x) (t, x) B := by
    simp_rw [sub_right_comm _ _ x]
    exact (hc.sub (h.atlas.clock ht ha).extend).mono (max_le hb.le le_rfl)
  refine (hi.after_shift (h.tiny ht) (h.cut.jetNorm _) ?_ ?_ ?_).mono ?_
  all_goals trop [hb]

theorem pay_stock {t} (ht : t ∈ I) (x) :
    Pay (sweep B w d t) (stock Γ χ) (t, x) (B ^ 22) :=
  pay_cube h.joint (h.open_time.prod isOpen_univ) ⟨ht, trivial⟩ fun _ ha =>
    h.pay_tag ht (cube ▸ ha) x

theorem reach {t x} (hne : stock Γ χ (t, x) ≠ 0) : x ∈ tube (B ^ 10)⁻¹ Γ t := by
  by_contra ho
  have hz : EqOn (tag Γ χ (t, x)) (fun _ => 0) (ccube 3 1) :=
    fun a ha => h.cut.vanishes (lt_of_not_ge fun hh => ho ⟨a, cube ▸ ha, hh⟩)
  apply hne
  rw [stock, cubeIntegral_congr hz, cubeIntegral_zero]

theorem nonneg {t} (ht : t ∈ I) (x) : 0 ≤ stock Γ χ (t, x) :=
  cubeIntegral_nonneg zero_le_one (h.ni_tag ht _) fun _ _ => h.cut.nonneg _

/-- Uniform positive lower bound even at points in a thin buffer. -/
theorem lower {t x} (ht : t ∈ I) (hx : x ∈ tube (B ^ 100)⁻¹ Γ t) :
    (B ^ 33)⁻¹ ≤ ‖stock Γ χ (t, x)‖ := by
  obtain ⟨a, ha, hx⟩ := hx
  have hb := h.gt
  rw [show (B ^ 33)⁻¹ = 1 * ((B ^ 11)⁻¹) ^ 3 by rw [one_mul, inv_pow, ← pow_mul]]
  refine lower_cubeIntegral zero_le_one (by trop [hb]) (by trop [hb])
    (show a ∈ ccube 3 1 from cube.symm ▸ ha)
    (h.ni_tag ht _) (fun _ _ => h.cut.nonneg _) fun b hb' hd => ?_
  unfold tag
  rw [dist_eq_norm] at hd
  have hstep := h.atlas.speed_limit ht ha (cube ▸ hb')
  have : ‖x - Γ (t, b)‖ < (B ^ 10)⁻¹ := by
    rw [← sub_sub_sub_cancel_right x (Γ (t, b)) (Γ (t, a))]
    trop [hb, hx, hstep, hd]
  rw [h.cut.one this, norm_one]

end Supply

theorem exists_supply (hp : Prices B I w) (ha : Atlas B I w d Γ) :
    ∃ χ, Supply B I w d Γ χ := by
  obtain ⟨χ, hc⟩ := exists_ballMask (0 : AsymptoticVector3) (show 0 < (B ^ 10)⁻¹ by trop [hp.gt])
  exact ⟨χ, hp, ha, hc⟩

theorem tube_mono {r s : ℝ} {t} (h : r ≤ s) : tube r Γ t ⊆ tube s Γ t := by
  rintro _ ⟨a, ha, hx⟩
  exact ⟨a, ha, hx.trans h⟩

theorem Atlas.size (h : Atlas B I w d Γ) {t x r} (ht : t ∈ I)
    (hx : x ∈ tube r Γ t) (hr : r ≤ B) : ‖x‖ ≤ B := by
  obtain ⟨a, ha, hx⟩ := hx
  exact um_pass (hx.trans hr) (h.time t ht a ha).jet.norm

/-- For global compact solver kernels. -/
structure Ticket (B : ℝ) (I : Set 𝓡) (w : 𝓡 → ℝ)
    (Γ : Profile) (χ : AsymptoticVector3 → 𝓡) (ρ : TX → 𝓡) : Prop extends Supply B I w False Γ χ where
  reg : RegularOn ρ (I ×ˢ univ)
  pay : ∀ t ∈ I, ∀ x, Pay (sweep B w False t) ρ (t, x) (B ^ 400)
  cancels : ∀ t ∈ I, ∀ x ∈ tube (B ^ 100)⁻¹ Γ t, ρ (t, x) * stock Γ χ (t, x) = 1

theorem ticket (hp : Prices B I w) (ha : Atlas B I w False Γ) :
    ∃ χ ρ, Ticket B I w Γ χ ρ := by
  obtain ⟨χ, h⟩ := exists_supply hp ha
  have hb := hp.gt
  have hr : 0 < (B ^ 40)⁻¹ := by trop [hb]
  let L := cpowN (Real.log (B ^ 40)⁻¹)
  have hl := cpowN_pos (Real.log (B ^ 40)⁻¹)
  have el : ‖L‖ = (B ^ 40)⁻¹ := norm_cpowN_log hr

  refine ⟨χ, (fun p => cinv L (stock Γ χ p)), h, (regular_cinv hl).after h.reg_stock, ?_, ?_⟩
  · intro t ht x
    have j := cjet_cinv_uniform hl (stock Γ χ (t, x))
    rw [el] at j
    refine ((h.pay_stock ht x).after (hp.tiny ht) j hr ?_ ?_).mono ?_
    all_goals trop [hb]
  · intro t ht x hx
    have hs : (B ^ 40)⁻¹ < ‖stock Γ χ (t, x)‖ := by trop [hb, h.lower ht hx]
    rw [cinv_eq_of_lt hl (el.trans_lt hs)]
    exact inv_mul_cancel₀ (norm_pos_iff.mp (hr.trans hs))

end PressureFeedback.Moments

end

end OAI.MathematicalPhysics.NavierStokes

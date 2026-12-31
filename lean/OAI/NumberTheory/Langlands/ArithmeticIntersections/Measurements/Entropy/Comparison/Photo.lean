module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Comparison.Guard
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Comparison.Steer
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Comparison.Shield
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Comparison.Canopy
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Samples.Pack
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Market.MarketBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.PatternLemmas

/-!
# Linking physical readings, two sides

We pay an upfront fee and issue a letter-score levy.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy
namespace Comparison

open PF Meters Filter
open scoped RealInnerProductSpace ENNReal Topology
open Real (exp log)

namespace Photo

variable (p : Story.Phys) (g : Show)

def canopy (s : ℕ) : Canopy :=
  ⟨physJob p, p.gauge.c, g, s, p.slope s⟩

lemma valid {l : Filter ℕ} (h : p.Valid l g.e) (s) : (canopy p g s).Valid where
  job := ⟨p.r.a_pos, p.r.lt, h.base, h.duration⟩
  pos := p.gauge.pos
  upper := p.gauge.upper
  lower := p.gauge.lower
  steep := h.steep

/-- Letter-contingent charge (per prime and without seam scale). -/
def due (x : p.r.lab) : ℝ :=
  ((physJob p).width g / p.r.a / p.gauge.c / g.R) * favg (fun σ => p.gauge.b σ x)

/-- Upfront fee (without seam scale). -/
def fee : ℝ :=
  (physJob p).width g * p.gauge.bill - g.R * favg (due p g)

def y (_ : Unit) (x : p.r.lab) : p.gauge.K :=
  GField.incl p.gauge.inc (p.r.y x)

variable (s : ℕ)

def offer : Offer Unit (Fin 3) p.r.lab p.gauge.K where
  gauge := ⟨fun _ => p.gauge.Q, 0⟩
  tariff _ := (canopy p g s).tariff
  d := 0
  A _ := (canopy p g s).A
  D _ := p.gauge.D
  H _ := p.gauge.H
  b _ := p.gauge.b

lemma integral (i : Unit) (x : p.r.lab) : IsIntegral ℤ (y p i x) :=
  (show IsIntegral ℤ ((p.r.y x) : p.r.F) from (p.r.y x).2).map
    (GField.incl p.gauge.inc).toIntAlgHom

lemma offer_valid (hv : (canopy p g s).Valid) (E γ) :
    (offer p g s).Valid (canopy p g s).receiver (y p) E γ where
  gauge := {
    monic := fun _ => p.gauge.monic
    integral := fun _ => p.gauge.integral
    degree := fun _ => p.gauge.deg
    tilt := fun _ hn => (hn rfl).elim
    small := by simp [offer]
    root_margin := by simp [offer] }
  tariff _ := hv.valid_tariff
  aperture _ := hv.aperture
  H_nonneg _ := p.gauge.H_nonneg
  b_nonneg _ := p.gauge.b_nonneg
  disk σ x z hz i := by
    have hr : ‖z i - σ (y p i x)‖ ≤ (1 + 5*p.gauge.c^2) * exp (p.gauge.D σ) := by
      apply (hz i).trans
      dsimp [Offer.radius, offer]
      rw [Canopy.factor]; exact le_rfl
    simpa [offer, PF.Gauge.eval, PF.Gauge.map, PF.Gauge.n] using p.gauge.disk σ x (z i) hr

lemma offer_levy (x) : (offer p g s).levy x = g.R * (due p g x / scale s) := by
  simp only [Offer.levy, finsum_eq_sum_of_fintype, Fintype.sum_unique]
  simp only [offer, due, Canopy.A, Canopy.width, canopy, physJob]
  have := g.R_pos
  field_simp

private lemma avg_comm {ι J : Type} [Finite ι] [Finite J] (f : ι → J → ℝ) :
    favg (fun i => favg (f i)) = favg (fun j => favg (fun i => f i j)) := by
  let := Fintype.ofFinite ι
  let := Fintype.ofFinite J
  simp only [favg_eq, ← Finset.sum_div]
  rw [Finset.sum_comm, div_right_comm]

lemma offer_fee (hv : (canopy p g s).Valid) :
    (offer p g s).fee (canopy p g s).receiver ≤ fee p g / scale s := by
  rw [Offer.fee, finsum_eq_sum_of_fintype, Fintype.sum_unique]
  simp only [Offer.feeAt, offer, Pi.zero_apply, sub_zero,
    posPart_eq_self.mpr p.gauge.radius]
  apply (add_le_add (add_le_add_left hv.charge _)
    (mul_le_mul_of_nonneg_right hv.exposure p.gauge.radius)).trans_eq
  unfold fee due
  simp only [Canopy.A, Canopy.width, canopy, physJob, favg_mul,
    Meters.Gauge.bill, Meters.Gauge.penalty, favg_add]
  have hn := p.r.nu_eq
  have eq : p.r.a⁻¹ - p.r.b⁻¹ = p.r.tau/p.r.a := by
    simpa only [Meters.Reading.nu, one_div] using hn
  rw [eq, avg_comm p.gauge.b]
  have := p.r.a_pos
  have := p.gauge.pos
  have := scale_pos s
  have := g.R_pos
  field_simp
  ring

variable {N : Type} [VerticalSystem] [Nontrivial N]
  (B : Samples N) (ap : Apt N)

def pack (t : ℝ) : B.Pack p.r.lab :=
  B.sensor ap (includeY _ (y p)) (canopy p g s).receiver t 0

lemma steer (hv : (canopy p g s).Valid) (M : PF.Market B) [M.Law] :
    Steer M g.R (pack p g s B ap) (pack p g s B ap) id
      (fun x => due p g x / scale s) (fee p g / scale s) := by
  have hl : M.Dil (pack p g s B ap) :=
    M.dil_sensor _ _ (integral p) hv.valid_receiver
  refine ⟨hl, hl, fun _ => B.sensor_mul_record _ _ hv.valid_receiver.zero_mem _ _, ?_⟩
  intro E γ hE hγ sum
  have ne : (0:ℝ) < E.card := Nat.cast_pos.mpr (Finset.card_pos.mpr hE)
  apply (M.compare_sensor _ ap (integral p) hv.valid_receiver
    (offer_valid p g s hv E γ) (div_pos g.R_pos ne) hγ (by
      rw [sum, mul_div_cancel₀ _ ne.ne'])).mono _ (fun _ _ => le_rfl) (offer_fee p g s hv)
  refine .of_forall fun δ => ?_
  simp only [offer_levy]
  simp only [offer, Pi.zero_apply, mul_zero]
  rfl

end Photo

namespace Photo

open ArithmeticGeometry.Langlands

variable (p : Story.Phys) (g : Show) (s : ℕ)
variable {N : Type} (B : Samples N)

lemma letter_map (u : Nat.Primes) (i : B.sample u) :
    letter ∘ (fun x => B.emb u i (includeY _ (y p) () x)) =
      (fun x => integerMap ((hopper B u i).ang _) (p.r.y x)) := by
  funext x
  simp only [Function.comp_apply, includeY, y, GField.emb_incl]
  exact Subtype.ext (val_letter
    (norm_integer_le_one ((B.emb u i).comp p.r.F.emb) (p.r.y x)))

variable [VerticalSystem] [Nontrivial N]

lemma apply_pack (ap) (t u i) :
    pack p g s B ap t u i =
      ((physJob p).play g s (B.loc u i) ap (p.r.radio ((hopper B u i).ang _))
        ((canopy p g s).receiver.f ()) t).val := by
  unfold pack Samples.sensor sense Job.play
  rw [iSup_unique (ι := Unit)]
  simp only [show (default:Unit) = () from rfl, Pi.zero_apply, add_zero, letter_map]
  rw [← wall_sites]
  rfl

lemma shield [ProfileAPI] (ap : Apt N) (M : PF.Market B) [M.Law] :
    Shield M g.E (pack p g s B ap 1) (pack p g s B ap 1)
      ((physJob p).spanFee g p.r.lab) := by
  rw [← add_zero ((physJob p).spanFee ..)]
  apply (Shield.of_compatible
    ((physJob p).compatible_guard g s B ap M)).mono
  · intro u i
    rw [apply_pack]
    apply Job.play_le_guard _ _ _ _ _ _ (p.r.radio_valid _) zero_lt_one
    intro q
    rw [Receiver.f, Canopy.clause_inf, Canopy.first, Job.tilt_mark]
    exact min_le_of_right_le (min_le_of_left_le (le_posPart _))
  · apply ((physJob p).guard_cost _ _ B ap zero_lt_one).trans
    rw [one_mul]
    refine B.shift_mono (fun u i => ?_) le_rfl
    rw [apply_pack]
    exact State.val_mono le_sup_left

end Photo

end Comparison

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy

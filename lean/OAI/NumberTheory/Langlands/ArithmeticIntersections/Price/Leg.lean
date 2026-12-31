module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.Pair
import OAI.NumberTheory.Langlands.Profile.ColoredMass
import OAI.MeasureTheory.Langlands.FiniteHaarProbability
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Single legs, and monotonicity of pair tests
-/

public section

open Set MeasureTheory

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Price

open MeasureTheory.Langlands

open TimeGroup

variable {G : Type} [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [Finite G] [DiscreteTopology G]
  {x y ℓ a b : ℝ} {g : G} {z : TimeGroup G}

lemma step_leg (x ℓ : ℝ) (g : G) (a : ℝ) : (leg x ℓ g a).Step :=
  Profile.step_bar x _ (measurableSet_singleton g) a

open Classical in
lemma leg_apply (x ℓ : ℝ) (g : G) (a : ℝ) (z : TimeGroup G) :
    leg x ℓ g a z = if z.1.toAdd ∈ Ioc x (x + ℓ) ∧ z.2 = g then max a 0 else 0 := by
  simp [leg, Profile.colored, Profile.coe_bar, indicator]

lemma leg_of_mem (hz : z.1.toAdd ∈ Ioc x (x + ℓ)) (hg : z.2 = g) (ha : 0 ≤ a) :
    leg x ℓ g a z = a := by
  rw [leg_apply, ite_eq_left ⟨hz, hg⟩, max_eq_left ha]

lemma mem_of_leg_ne_zero (hz : leg x ℓ g a z ≠ 0) :
    z.1.toAdd ∈ Ioc x (x + ℓ) ∧ z.2 = g := by
  rw [leg_apply] at hz
  exact of_not_not fun hn => hz (ite_eq_right hn)

lemma leg_mono (x ℓ : ℝ) (g : G) (h : a ≤ b) : leg x ℓ g a ≤ leg x ℓ g b := by
  intro z
  rw [leg_apply, leg_apply]
  split
  · gcongr
  · rfl

@[simp] lemma leg_zero (x ℓ : ℝ) (g : G) : leg x ℓ g 0 = 0 := by
  ext z
  simp [leg_apply]

lemma leg_add (x ℓ : ℝ) (g : G) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    leg x ℓ g (a + b) = leg x ℓ g a + leg x ℓ g b := by
  ext z
  simp [leg_apply, max_eq_left ha, max_eq_left hb, max_eq_left (add_nonneg ha hb)]
  split <;> simp

variable [Group G]

lemma mass_leg (x : ℝ) (g : G) (hl : 0 ≤ ℓ) (ha : 0 ≤ a) :
    (leg x ℓ g a).mass = a * (ℓ / Nat.card G) := by
  rw [leg, Profile.mass_single, add_sub_cancel_left, max_eq_left hl, max_eq_left ha, mul_comm]

lemma mass_leg_le (x : ℝ) (g : G) (hl : 0 ≤ ℓ) (ha : 0 ≤ a) :
    (leg x ℓ g a).mass ≤ a * ℓ := by
  have hc : (1:ℝ) ≤ Nat.card G := by exact_mod_cast Nat.card_pos (α := G)
  rw [mass_leg _ _ hl ha]
  exact mul_le_mul_of_nonneg_left (div_le_self hl hc) ha

lemma integral_leg (x ℓ : ℝ) (g : G) (ha : 0 ≤ a) (f : TimeGroup G → ℝ) :
    ∫ z, leg x ℓ g a z * f z ∂kappa G =
      a * (∫ y in Ioc x (x + ℓ), f (Multiplicative.ofAdd y, g)) / Nat.card G := by
  have he : (fun z => leg x ℓ g a z * f z) =
      (rect x (x + ℓ) {g}).indicator (fun z => f (z.1,g) * a) := by
    ext z
    rw [leg_apply, max_eq_left ha]
    split
    · rename_i hm
      rw [indicator_of_mem (show z ∈ rect x (x + ℓ) {g} from hm)]
      rw [← hm.2, mul_comm]
    · rename_i hm
      rw [indicator_of_notMem (show z ∉ rect x (x + ℓ) {g} from hm), zero_mul]
  rw [he, integral_indicator (measurableSet_rect (measurableSet_singleton g)), kappa, rect,
    setIntegral_prod_mul (fun y => f (y,g)) (fun _ => a), setIntegral_const, smul_eq_mul,
    haarProb_real_singleton]
  change (∫ y in Ioc x (x + ℓ), f (Multiplicative.ofAdd y, g)) * _ = _
  ring

lemma moment_leg (x : ℝ) (g : G) (hl : 0 ≤ ℓ) (ha : 0 ≤ a) :
    (leg x ℓ g a).moment = a * (Real.exp (x + ℓ) - Real.exp x) / Nat.card G := by
  unfold Profile.moment
  simp_rw [mul_comm _ (leg x ℓ g a _)]
  rw [integral_leg x ℓ g ha (fun z => Real.exp z.1.toAdd),
    ← intervalIntegral.integral_of_le (by linarith)]
  simp [integral_exp]

variable {ok ok' : Profile G → Prop} {m : ℝ → Profile G → Profile G → ℝ} {r L B : ℝ}
  {f h : Profile G} {c : ℤ → G → G → ℝ}

lemma BoundTest.mono (ht : BoundTest r ok m f h B) (ho : ∀ g, ok' g → ok g) :
    BoundTest r ok' m f h B :=
  fun g hg h => ht g hg (ho _ h)

lemma MatchTest.mono (ht : MatchTest r ok m f h B) (ho : ∀ g, ok' g → ok g) :
    MatchTest r ok' m f h B :=
  fun g hg h h' => ht g hg (ho _ h) (ho _ h')

lemma PairApex.mono (ht : PairApex r L c ok m) (ho : ∀ g, ok' g → ok g) :
    PairApex r L c ok' m where
  aligned x l g h j a b hl hs hj ha hb := (ht.aligned x l g h j a b hl hs hj ha hb).mono ho
  separated x l y l' g h a b hl hs hl' hs' hd ha hb :=
    (ht.separated x l y l' g h a b hl hs hl' hs' hd ha hb).mono ho
  depth x l g h j a b hl hs hj ha hb := (ht.depth x l g h j a b hl hs hj ha hb).mono ho

lemma MatchTest.base (ht : MatchTest r ok m f h B) (hf : ok f) (hh : ok h)
    {H} (hH : 0 ≤ H) (hu : H ≤ B) : H * (r * f.mass) ≤ m H f h := by
  simpa only [zero_add] using ht 0 Profile.Step.zero (by simpa) (by simpa) H hH hu

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Price

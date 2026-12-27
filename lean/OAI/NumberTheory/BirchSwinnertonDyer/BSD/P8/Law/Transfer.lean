module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.CFT.Theta
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Law.Events
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.ComparatorDensity

/-!
# From Haar averages to prime densities
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Law

open Common BSDSpec BSDSpec.Abelian BSDSpec.P8.Law BSDSpec.Conductor
open CategoryTheory Filter Function Set

open MeasureTheory Topology

local notation "G" => GalAbs ℚ

@[expose] def Invariant (S : Set G) : Prop := ∀ g f, g*f*g⁻¹ ∈ S ↔ f ∈ S

/-- Clopen conjugacy condition corresponding to a positive-density set of primes. -/
structure Represents (S : Set G) (s : Set Nat.Primes) : Prop where
  clopen : IsClopen S
  conj : Invariant S
  nonempty : S.Nonempty
  eventual : ∀ᶠ q in cofinite, q ∈ s ↔ (ratPlace q).arithFrob ∈ S

variable (E : AV ℚ) (p : Nat.Primes)

theorem represents_split : Represents (split p) (eligible E.spec p) :=
  ⟨clopen_split p, split_conj p, ⟨1, map_one (cyclo ..)⟩, eventually_eligible E p⟩

theorem represents_parts (σ) (h : FixesMu p σ) :
    Represents (byParts E p σ) (parts E.spec p σ) := by
  refine ⟨clopen_parts .., parts_conj _ _ _,
    ⟨σ, h, 1, by simpa using E.agreeParts_refl p.val σ⟩, ?_⟩
  filter_upwards [eventually_eligible E p] with q hq
  rw [parts_fits, hq]
  exact and_iff_right_of_imp (·.1)

theorem represents_linear (σ) (h : FixesMu p σ) :
    Represents (byLinear E p σ) (linear E.spec p σ) := by
  refine ⟨clopen_linear .., linear_conj _ _ _, ⟨σ, h, 1, by simp⟩, ?_⟩
  filter_upwards [eventually_eligible E p] with q hq
  rw [linear_fits, hq]
  exact and_iff_right_of_imp (·.1)

namespace Represents

variable [MeasurableSpace G] [BorelSpace G]
instance (μ : Measure G) [μ.IsHaarMeasure] : CFT.TranslationHaar (· * ·) μ :=
  CFT.TranslationHaar.of_measurable (fun g ↦ measurable_const_mul g) (map_mul_left_eq_self μ)

variable (μ : Measure G) [IsProbabilityMeasure μ]

section
variable [CFT.TranslationHaar (· * ·) μ]
variable {S : Set G} {s : Set Nat.Primes} (h : Represents S s)
include h

omit [BorelSpace G] in
theorem pos : 0 < μ.real S := by
  have := CFT.TranslationHaar.positive (L := (· * ·)) (μ := μ)
  exact ENNReal.toReal_pos (h.clopen.isOpen.measure_pos μ h.nonempty).ne' (measure_ne_top _ _)

end

variable [μ.IsHaarMeasure]
variable {S : Set G} {s t : Set Nat.Primes} (h : Represents S s)
include h

theorem density : HasPrimeDensity s (μ.real S) :=
  hasPrimeDensity_of_clopen μ h.clopen <| h.eventual.mono fun _ e g => (h.conj g _).trans e.symm

theorem transfer {T : Set G} {r : ℝ} (tc : IsClopen T) (ti : Invariant T)
    (e : ∀ᶠ q in cofinite, q ∈ s → (q ∈ t ↔ (ratPlace q).arithFrob ∈ T))
    (hr : μ.real (S ∩ T) = μ.real S * r) :
    HasConditionalDensity s t r := by
  refine ⟨_, h.pos μ, h.density μ, hr ▸ ?_⟩
  apply hasPrimeDensity_of_clopen μ (h.clopen.inter tc)
  filter_upwards [h.eventual, e] with q hq ht g
  simp only [mem_inter_iff, h.conj g _, ti g _, ← hq]
  exact and_congr_right (fun h => (ht h).symm)

private def freq (t : Set Nat.Primes) (n : ℕ) : ℝ :=
  ((t ∩ {p | p.val ≤ n}).ncard : ℝ) / {p : Nat.Primes | p.val ≤ n}.ncard

omit h [MeasurableSpace G] [BorelSpace G] in
private theorem mono (n : ℕ) {a b : Set Nat.Primes} (hab : a ⊆ b) : freq a n ≤ freq b n := by
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast Set.ncard_le_ncard (inter_subset_inter_left _ hab)
    ((Set.finite_Iic n).preimage Subtype.val_injective.injOn |>.inter_of_right _)

/-- Relative density from clopen approximations with constant proportion
off a small discarded set. -/
theorem approx (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (H : ∀ ε > 0, ∃ U T : Set G,
      U ⊆ S ∧ IsClopen U ∧ Invariant U ∧ μ.real (S \ U) < ε ∧
      IsClopen (U ∩ T) ∧ Invariant (U ∩ T) ∧ μ.real (U ∩ T) = μ.real U * r ∧
      ∀ᶠ q in cofinite, q ∈ s → (ratPlace q).arithFrob ∈ U →
        (q ∈ t ↔ (ratPlace q).arithFrob ∈ T)) :
    HasConditionalDensity s t r := by
  refine ⟨_, h.pos μ, h.density μ, Metric.tendsto_nhds.mpr fun ε hε => ?_⟩
  obtain ⟨U,T,hus,huc,hui,he,htc,hti,htm,ht⟩ := H _ (half_pos hε)
  let u := {q | (ratPlace q).arithFrob ∈ U}
  have eq : ∀ᶠ q in cofinite, ∀ g,
      g * (ratPlace q).arithFrob * g⁻¹ ∈ U ∩ T ↔ q ∈ (s ∩ t) ∩ u := by
    filter_upwards [ht, h.eventual] with q hq hs g
    rw [hti]
    exact ⟨fun ⟨x,y⟩ => by
      have z := hs.mpr (hus x); exact ⟨⟨z,(hq z x).mpr y⟩,x⟩,
      fun ⟨⟨z,y⟩,x⟩ => ⟨x,(hq z x).mp y⟩⟩
  have lo : Tendsto (freq ((s ∩ t) ∩ u)) atTop (𝓝 (μ.real U * r)) :=
    htm ▸ hasPrimeDensity_of_clopen μ htc eq
  have hi : Tendsto (freq (((s ∩ t) ∩ u) ∪ (s \ u))) atTop
      (𝓝 (μ.real ((U ∩ T) ∪ (S \ U)))) := by
    apply hasPrimeDensity_of_clopen μ (htc.union (h.clopen.inter huc.compl))
    filter_upwards [eq, h.eventual] with q eq hs g
    exact or_congr (eq g) <| and_congr ((h.conj _ _).trans hs.symm) (not_congr (hui _ _))
  have hm0 := measureReal_union_le (μ := μ) (U ∩ T) (S \ U)
  have hm : μ.real (S \ U) = μ.real S - μ.real U := measureReal_sdiff hus huc.1.measurableSet
  have hn : 0 ≤ μ.real (S \ U) := measureReal_nonneg
  have hm1 := mul_le_mul_of_nonneg_left hr1 hn
  have hm2 := mul_nonneg hn hr0
  rw [hm] at hm1 hm2
  filter_upwards [lo.eventually_const_lt (sub_lt_self _ (half_pos hε)),
                  hi.eventually_lt_const (lt_add_of_pos_right _ (half_pos hε))]
    with n low upp
  have h1 := mono n (inter_subset_left (s := s ∩ t) (t := u))
  have h2 := mono n (show s ∩ t ⊆ ((s ∩ t) ∩ u) ∪ s \ u by grind)
  change dist (freq (s ∩ t) n) _ < ε
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

end Represents

/-- Fix Haar probability measure. -/
theorem usingHaar {P : Prop} (h : ∀ [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsHaarMeasure], P) : P := by
  borelize G
  let μ : Measure G := Measure.haarMeasure ⊤
  have : IsProbabilityMeasure μ := ⟨Measure.haarMeasure_self (K₀ := ⊤)⟩
  exact h μ

theorem conditional_compl {s t : Set Nat.Primes} {r : ℝ}
    (h : HasConditionalDensity s t r) : HasConditionalDensity s tᶜ (1 - r) := by
  obtain ⟨d,hpos,hs,ht⟩ := h
  refine ⟨d,hpos,hs,?_⟩
  rw [mul_sub, mul_one]
  refine (Tendsto.sub hs ht).congr' (Eventually.of_forall fun n => ?_)
  let b := {p : Nat.Primes | p.val ≤ n}
  have fb : b.Finite := (finite_Iic n).preimage Subtype.val_injective.injOn
  change ((s ∩ b).ncard : ℝ) / b.ncard - (s ∩ t ∩ b).ncard / b.ncard =
    (s ∩ tᶜ ∩ b).ncard / b.ncard
  have hc : (s ∩ tᶜ ∩ b).ncard + (s ∩ t ∩ b).ncard = (s ∩ b).ncard := by
    rw [← ncard_union_eq (by rw [disjoint_left]; grind)
      (fb.inter_of_right _) (fb.inter_of_right _)]
    congr 1; grind
  rw [← hc, Nat.cast_add, add_div, add_sub_cancel_right]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Law

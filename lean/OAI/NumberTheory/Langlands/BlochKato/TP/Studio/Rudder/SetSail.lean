module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Rudder.ErasePixel
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Hitch
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Rudder.Moor
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RudderAPI
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Rudder.Recur
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Rudder.Templates
public import OAI.NumberTheory.Langlands.BlochKato.TP.Pixel.StepAPI.Step
public import OAI.NumberTheory.Langlands.BlochKato.TP.Pixel.Voyage

/-!
# Arc recurrence, wind and attachment logic: both APIs from Pixel
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

open Filter Scale
open scoped Studio.Slices

/-!
## The four recurrence rules from Pixel

Use Era for erosion at one prime and full-period plateau, Step for
the interval geometry, Voyage for complementary-arc dismissal.
-/

namespace Rudder

open Pixel

private lemma bleed_bound {c ℓ h d : ℝ} (hl : 4 ≤ ℓ) (hh : 0 ≤ h) (hd : 0 ≤ d) :
    100 * (ℓ * (2 * Real.exp c * h) + Real.exp (- -c) * d)
      ≤ 1000 * Real.exp c * (h * ℓ + d) := by
  rw [neg_neg]
  have h1 : 0 ≤ Real.exp c * h * ℓ := by positivity
  have h2 : 0 ≤ Real.exp c * d := by positivity
  linarith

private lemma roof_price {p t u ℓ a d b : ℝ}
    (hl : 4 ≤ ℓ) (hd : 0 ≤ d) (hb : 0 ≤ b)
    (h1 : 1000*d ≤ a) (h2 : 1000*b*Real.exp (-t) ≤ a)
    (hu : t ≤ u) (hp : a ≤ p) :
    max (2*d) (2*b / Real.exp u) ≤ ℓ*p := by
  have hp0 : 0 ≤ p := by linarith
  apply le_trans _ (hp.trans (le_mul_of_one_le_left hp0 (by linarith)))
  refine max_le (by linarith) (le_trans ?_ h2)
  rw [div_eq_mul_inv, ← Real.exp_neg]
  gcongr
  norm_num

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]

private lemma bleed (era : EraAPI K)
    {x y} {e : Seam K} {v : Place ℚ} {c h d b : ℝ} (hxy : x ≠ y)
    (he : e.Sash (c-0.13) (c+0.13) h) (hl : 4 ≤ v.period) (hd : 0 ≤ d)
    (hb : 1000 * Real.exp c * (h * v.period + d) ≤ b) :
    Eligible (seam x y e) (mark x (Light.coin K v d)) (mark y (Light.coin K v b)) := by
  have hS : ∀ w ∈ ({v} : Finset _), Place.period w ≤ 2*v.period := by
    simp only [Finset.mem_singleton, forall_eq]
    linarith
  have h := erase_pixel era hxy.symm he.flip_center (by linarith) hS hd
    ((bleed_bound hl he.thick hd).trans hb)
  simpa only [Light.coin, fares, Finset.sum_singleton, Seam.seam_flip] using h

private lemma Period.at_pv {I : Batch} {q : RowSeq I Nat.Primes} {ℓ : HT I} (h : Period q ℓ) :
    ∀ᶠ n in uf.f, ∀ i, (pv (q n i)).period = reps ℓ n i := by
  filter_upwards [Draw.eventually h] with n hn i
  exact (period_pv _).trans (hn i).symm

omit [Stabilizers K] [SecondCountableTopology K] [HasContact K] in
private lemma miss_inf {e g : Seam K} {v : Place ℚ} {p : Pole K}
    (hv : 0 < v.period)
    (hm : ∀ z z', e z ≠ 0 → g z' ≠ 0 →
      ∀ k : ℤ, z'.1.toAdd - z.1.toAdd ≠ k * v.period)
    (hr : ∀ x, p.1 x ≠ 0 → Rings e g x.rational) (d : ℝ) :
    Light.coin K v d ⊓ p ≤ 0 := by
  have not_ring : ¬ Rings e g v := by
    rintro (h|⟨z,z',hz,hz',k,h⟩)
    · exact hv.ne' h
    · apply hm z z' hz.ne' hz'.ne' (-k)
      push_cast
      linarith
  refine ⟨fun x => ?_, inf_le_left⟩
  change d * Pin.base v x ⊓ p.1 x ≤ 0
  rw [Pin.base_apply]
  split
  · rename_i heq
    apply le_trans inf_le_right
    by_contra! h
    exact not_ring (heq ▸ hr x h.ne')
  · rw [mul_zero]
    exact inf_le_left

lemma arc_pixel (era : EraAPI K) (step : StepAPI K) (voyage : VoyageAPI K)
    (I : Batch) : Arc I K where
  bleed hxy he hq hl hd hb := by
    ultra [he, hq.at_pv, hl, hd, hb] with n he hq hl hd hb i
    apply bleed era hxy (he i) _ (hd i)
    · rw [hq i]; exact hb i
    · rw [hq i]; exact hl i
  step hl ha := by
    obtain ⟨p, hp, hs, h⟩ := step.step hl ha (by norm_num : (0 : ℝ) < 0.01)
    refine ⟨p, hp, hs, ?_⟩
    filter_upwards [h] with n hn i z
    obtain ⟨hspan, hfill⟩ := hn i
    exact ⟨fun hz => (hfill z hz).ge,
      fun hz => hspan.support _ (lt_of_le_of_ne (hspan.nonneg _) hz.symm)⟩
  cover hxy hq hl hr hg hs hd hb h1 h2 weave := by
    apply weave.guard (.marks hxy (HP.tagPrime_nonneg _ hd) (HP.tagPrime_nonneg _ hb))
    obtain ⟨T, _, hT⟩ := hs.box
    ultra [hq.at_pv, hl, hr, hg, hT, hd, hb, h1, h2] with n hq hl hr hg hT hd hb h1 h2 i
    apply era.plateau hxy (hg i) ⟨_, hT i⟩ (hd i) (hb i) (Place.finite_period_pos _)
    rw [hq i]
    exact ⟨_, fun z hz => roof_price (hl i) (hd i) (hb i) (h1 i) (h2 i) hz.1
      (hr i z ⟨hz.1, hz.2.le⟩)⟩
  bypass hxy hq hm he hg hse hsg ha hd := by
    obtain ⟨p, hp, h, hr⟩ := voyage.air hxy he hg hse hsg ha _ (.inl rfl)
    have hp0 : 0 ≤ p := by
      unfold HP.IsPin at hp
      ultra [hp] with n hp i
      exact (hp i).1
    refine ⟨p, h, le_antisymm ?_ (le_inf (HP.tagPrime_nonneg _ hd) hp0)⟩
    ultra [hq.at_pv, hm, hr] with n hq hm hr i
    apply miss_inf (Place.finite_period_pos _) _ (hr i)
    rw [hq i]
    exact hm i

end Rudder

/-!
## Paying for winding

Take finite set S and all outside spokes. Contains all resonant places,
periods at most twice gap in the long-gap regime.
-/

namespace Rudder

open Pixel
open scoped Studio.RowGrowth

variable [DecidableEq (Place ℚ)]

private lemma resonant_mem {S : Finset (Place ℚ)} {d : ℝ} {v : Place ℚ}
    (hS : ∀ u, Place.infinite u ∈ S) (hd : 0.5 < d) (hv : Resonant d v) :
    v ∈ S ∪ spokes S d := by
  rw [Finset.mem_union]
  cases v with
  | infinite _ => exact .inl (hS _)
  | finite v =>
    obtain ⟨j, hj⟩ := hv.resolve_left (Place.finite_period_pos v).ne'
    obtain ⟨q, rfl⟩ := FinPlace.ratEquiv.symm.surjective v
    rw [period_pv q] at hj
    refine or_iff_not_imp_left.mpr fun hn => mem_spokes.mpr ⟨q, wheel_int (j := j) hd hn ?_, rfl⟩
    convert hj using 1
    norm_num

private lemma period_bound {S : Finset (Place ℚ)} {d : ℝ}
    (hd : 1 ≤ d) (hS : ∀ v ∈ S, Place.period v ≤ 2*d) :
    ∀ v ∈ S ∪ spokes S d, Place.period v ≤ 2*d := by
  intro v hv
  rcases Finset.mem_union.mp hv with hv | hv
  · exact hS _ hv
  obtain ⟨q, hq, rfl⟩ := mem_spokes.mp hv
  rw [period_pv, Real.log_le_iff_le_exp (by exact_mod_cast q.prop.pos)]
  exact le_trans (wheel_bound hq) (Real.exp_le_exp.mpr (by linarith))

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]

omit [Stabilizers K] [SecondCountableTopology K] [HasContact K] in
private lemma unified (S : Finset (Place ℚ)) (d a : ℝ) :
    Pole.pin K (∑ v ∈ S, a • Pin.base v) + Pole.pin K (fares (spokes S d) a) =
      Pole.pin K (fares (S ∪ spokes S d) a) := by
  rw [← fares_add spokes_disjoint, map_add]
  rfl

omit [DecidableEq (Place ℚ)] in
private lemma pair_fee {d h k a : ℝ} (hd : 4 ≤ d) (hh : 0 ≤ h) (hk : 0 ≤ k)
    (h1 : 100*d*h ≤ a) (h2 : 100*d*k ≤ a) : 0 ≤ a ∧ 20*d*max h k ≤ a := by
  refine ⟨le_trans (by positivity) h1, ?_⟩
  rcases le_total h k with hx|hx
  · rw [max_eq_right hx]; exact le_trans (by gcongr; norm_num) h2
  · rw [max_eq_left hx]; exact le_trans (by gcongr; norm_num) h1

omit [DecidableEq (Place ℚ)] in
lemma wind_pixel (era : EraAPI K) (I : Batch) : WindTariff K I where
  sharp := sharp_pixel era
  flood hxy he hf hr hs hd hS h1 h2 := by
    classical
    ultra [he, hf, hd.big, h1, h2] with n he hf hd h1 h2 i
    rw [unified]
    obtain ⟨ha, hb⟩ := pair_fee (hd i) (he i).thick (hf i).thick (h1 i) (h2 i)
    apply era.wind hxy (span_pad (he i) (by linarith)) (span_pad (hf i) (by linarith))
      (le_trans (by norm_num) (hd i)) (fares_nonneg ha)
    intro x hx
    rw [fares_apply, ite_eq_left (resonant_mem hS (lt_of_lt_of_le (by norm_num) (hd i)) hx)]
    exact hb
  erase {_ _ _ _ d _ _ _ _ _} S hxy he _ hd hb ha := by
    classical
    obtain ⟨B, hB, hS⟩ := max_period S
    have hl : HB.const I B ≤ d.felt := le_trans (by row_growth []) hd.lower
    ultra [he, hl, hb, ha] with n he hl hb ha i
    specialize he i
    specialize hl i
    specialize hb i
    have hd := hB.trans hl
    rw [unified, unified]
    refine erase_pixel era hxy he hd (period_bound hd ?_) hb (le_trans ?_ (ha i))
    · intro v hv
      exact le_trans (hS v hv) (by gcongr)
    · have hh := he.thick
      exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

end Rudder

/-!
## Rudder attachment logic

Both APIs from Arc, WindTariff and SharpSpray.
-/

namespace Rudder

variable {I : Batch} {π : I.Blocks} {S : Finset (Place ℚ)}

lemma Itinerary.chop {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
    {d : HT I} {k g : HB I} {q : RowSeq I Nat.Primes} (h : Itinerary π S d k q g) :
    Chop π (flywheel S d k) (HP.tagPrime q g : HP I K) := by
  apply Chop.make ((draw g).tagPrime q) (draw_flywheel S (draw d) (draw k))
  filter_upwards [h] with n hn
  refine ⟨fun i => ?_, fun i => ?_, fun i j hij he => ?_⟩
  · rw [Pole.pin_nonneg]
    exact token_nonneg _ ((hn i).range (mem_fiber.mpr rfl)).1
  · rw [← map_sum, ← (hn i).total]
    rfl
  · have hs := (hn i).split (mem_fiber.mpr rfl) (mem_fiber.mpr he.symm) hij
    rw [← Pole.pin_inf]
    exact (congrArg (Pole.pin K) hs).trans (map_zero _)

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]

lemma Moor.hitch {x y : ℕ} {E F : HS I K} {b : HD I K} {p : Panel K}
    (h : Moor π S x y E F b) (hl : LongBlocks π) :
    Hitch π S p x y E F b := by
  obtain ⟨e, f, _, _, _, he, hr, hf, hd, haf, ha, hg⟩ := h
  obtain ⟨q, g, hq⟩ := hd.plan S hl haf ha
  obtain ⟨j, hj⟩ := hq.follows he hr hf
  exact ⟨hd.apart he.cue hf, _, _, ⟨hq.chop, q, j, g, hq.tick, hj, hq.nonneg, rfl⟩,
    fun use => hg use.toHWeft.toHBasicWeft⟩

lemma attachment (w : ∀ I, WindTariff K I) : HitchAPI K where
  pencil he hf hxy hS hl hb :=
    (((w _).pencil hxy hS he hf).mono (mark_le_mark.mpr (HP.stamp_mono _ hb))).hitch hl
  noise he hf hxy hS hl hb :=
    (((w _).noise _ hxy hS he hf).mono (mark_le_mark.mpr (HP.stamp_mono _ hb))).hitch hl

lemma palette (sharp : ∀ {I : ℕ → Type} {x y} {E : HS I K} {e r h},
      x ≠ y → E.Dab e r h → SharpSpray x y E e h)
    (w : ∀ I, Arc I K) : PaletteAPI K where
  sample := sample
  noiseStrong := noiseStrong
  slim := slim
  trial := trial
  sample_triangle := sample_triangle
  noise_triangle := noise_triangle
  steer he hxy := ((sharp hxy he.dab).tariff he.dab hxy).steer he hxy
  spray S he hxy hb := (sharp hxy he).spray S he.thick hb
  regen := (w _).regen

end Rudder

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio

module

public import OAI.NumberTheory.Langlands.BlochKato.Hedge.Box
public import OAI.NumberTheory.Langlands.BlochKato.Transverse.Float
import Mathlib.MeasureTheory.Function.AEEqOfIntegral

/-!
# Charges of trajectories

Unlike a general slab strip, a trajectory (Path) has a limit charge
phasewise; and if fitting inside a centered slab, it must charge nonnegatively
(by `Fits.transfer` on every patch). Even its finite-depth charges
are then nonnegative by a packing estimate.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Hedge
open Section Fam _root_.MeasureTheory Filter _root_.Topology Transverse Sheets
open scoped ENNReal

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {F : Fam B.D} {p : Nat.Primes}
  {R : Radar F} {M : F.Model} {L : Filter ℝ}
  {s c d : ℝ}
  {X Y Z : Strip F p}

structure Path (R : Radar F) (M : F.Model) (c s : ℝ) (Y : Strip F p) : Prop
    extends Box R M c s Y where
  rolls : ∀ᵐ z ∂legMeasure G p, F.Rolls p s (Y z)

def tariff (R : Radar F) (M : F.Model) (s : ℝ) (Y : Strip F p) (z : PhasePair G p) :=
  second s 1 (fun t => R.j p z M.val (Y z t))

namespace Path

lemma trail (h : Path R M c s Y) (f : Here R M p s) :
    ∀ᵐ z ∂legMeasure G p, Trail s (fun t => R.j p z M.val (Y z t)) 1 (tariff R M s Y z) := by
  filter_upwards [h.housed,h.rolls] with z u v
  obtain ⟨e,t⟩ := u.trail (f.film z) f.pos v
  exact t.cast rfl t.second_eq.symm

lemma charge_lim (h : Path R M c s Y) (f : Here R M p s) :
    ∀ᵐ z ∂legMeasure G p, Tendsto (fun t => charge R M s Y t z) atTop (𝓝 (tariff R M s Y z)) :=
  (h.trail f).mono fun _ t => by simpa [charge] using t.limit

lemma integral_lim (h : Path R M c s Y) (f : Here R M p s)
    (deep : L ≤ atTop) (u : Set (PhasePair G p)) :
    Tendsto (fun t => ∫ z in u, charge R M s Y t z ∂legMeasure G p) L
      (𝓝 (∫ z in u, tariff R M s Y z ∂legMeasure G p)) := by
  obtain ⟨C,b⟩ := charge_bound f h.toBox
  refine Tendsto.mono_left (tendsto_integral_filter_of_dominated_convergence
    (fun _ => C) (Eventually.of_forall fun t =>
      (charge_int f h.toBox t).restrict.aestronglyMeasurable)
    (b.mono fun _ => ae_restrict_of_ae)
    (integrable_const _) (ae_restrict_of_ae (h.charge_lim f))) deep

lemma tariff_int (h : Path R M c s Y) (f : Here R M p s) :
    Integrable (tariff R M s Y) (legMeasure G p) := by
  obtain ⟨C,b⟩ := charge_bound f h.toBox
  have m := aemeasurable_of_tendsto_metrizable_ae atTop
    (fun t => (charge_int f h.toBox t).aestronglyMeasurable.aemeasurable) (h.charge_lim f)
  refine Integrable.of_bound m.aestronglyMeasurable C ?_
  obtain ⟨T,t,ht⟩ := exists_seq_forall_of_frequently b.frequently
  filter_upwards [h.charge_lim f,ae_all_iff.mpr ht] with z l e
  exact le_of_tendsto' (l.norm.comp t) e

lemma gap_lim (h : Path R M c s Y) (f : Here R M p s) (deep : L ≤ atTop)
    (x : Level R M L d s X) (fit : Fits R L s Y X)
    (u) (hu : MeasurableSet u) :
    Tendsto (fun t => ∫ z in u, gap R s X Y t z ∂legMeasure G p) L
      (𝓝 (∫ z in u, tariff R M s Y z ∂legMeasure G p)) := by
  simpa only [sub_zero] using fit.transfer f deep x.toBox h.toBox u
    (x.center u hu) (h.integral_lim f deep u)

lemma tariff_nonneg (h : Path R M c s Y) (f : Here R M p s) [L.NeBot] (deep : L ≤ atTop)
    (x : Level R M L d s X) (fit : Fits R L s Y X) :
    ∀ᵐ z ∂legMeasure G p, 0 ≤ tariff R M s Y z :=
  ae_nonneg_of_forall_setIntegral_nonneg (h.tariff_int f) fun u hu _ =>
    ge_of_tendsto (h.gap_lim f deep x fit u hu) <|
      ((eventually_gt_atTop 0).mono fun _ ht => integral_nonneg (gap_nonneg f.pos ht)).filter_mono deep

lemma charge_nonneg (h : Path R M c s Y) (f : Here R M p s) [L.NeBot] (deep : L ≤ atTop)
    (x : Level R M L d s X) (fit : Fits R L s Y X) :
    ∀ᵐ z ∂legMeasure G p, ∀ t, 0 < t → 0 ≤ charge R M s Y t z := by
  filter_upwards [h.rolls,h.trail f,h.tariff_nonneg f deep x fit] with z r a b
  intro t ht
  unfold charge
  have g := ((f.film z).estimate f.pos r (a.cast rfl (neg_neg _).symm) ht).2
  have hs := f.pos
  field_simp at g ⊢
  nlinarith

lemma finish (h : Path R M c s Y) (f : Here R M p s) [L.NeBot] (deep : L ≤ atTop)
    (x : Level R M L d s X) (fit : Fits R L s X Y)
    (nonneg : ∀ᵐ z ∂legMeasure G p, ∀ t, 0 < t → 0 ≤ charge R M s Y t z) :
    Fits R L s Y X ∧ tariff R M s Y =ᵐ[legMeasure G p] 0 := by
  have nn : ∀ᵐ z ∂legMeasure G p, 0 ≤ tariff R M s Y z :=
    ((h.charge_lim f).and nonneg).mono fun _ ⟨l,b⟩ =>
      ge_of_tendsto l ((eventually_gt_atTop 0).mono b)
  have lim := fit.transfer f deep h.toBox x.toBox _ (h.integral_lim f deep _)
    (x.center _ MeasurableSet.univ)
  rw [Measure.restrict_univ] at lim
  have eq : (∫ z, tariff R M s Y z ∂legMeasure G p) = 0 :=
    (sub_nonneg.mp (ge_of_tendsto lim
      (((eventually_gt_atTop 0).mono fun _ ht => integral_nonneg
        (gap_nonneg f.pos ht)).filter_mono deep))).antisymm (integral_nonneg_of_ae nn)
  rw [eq,sub_zero] at lim
  exact ⟨lim, (integral_eq_zero_iff_of_nonneg_ae nn (h.tariff_int f)).mp eq⟩

lemma mono (h : Path R M c s Y) (le : c ≤ d) : Path R M d s Y :=
  ⟨h.toBox.mono le, h.rolls⟩

lemma sup (h : Path R M c s Y) (e : Path R M c s Z) :
    Path R M c s (Y ⊔ Z) where
  soft t := (h.soft t).sup (e.soft t)
  housed := (h.housed.and e.housed).mono fun _ ⟨a,b⟩ t =>
    ⟨(a t).1.trans le_sup_left, sup_le (a t).2 (b t).2⟩
  rolls := (h.rolls.and e.rolls).mono fun _ ⟨a,b⟩ => a.sup b

end Path
end OAI.NumberTheory.Langlands.BlochKato.Hedge

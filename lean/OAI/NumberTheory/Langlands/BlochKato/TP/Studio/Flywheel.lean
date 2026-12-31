module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Rudder.Wheel
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Stamp

/-!
# Hyper fare at all spokes
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

open Filter Scale
open scoped Studio.Slices

variable {I : ℕ → Type} {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]

namespace Rudder

def fares (S : Finset (Place ℚ)) (a : ℝ) : Pin := ∑ v ∈ S, a • Pin.base v

variable {S : Finset (Place ℚ)}

open scoped Classical in
lemma fares_apply (a : ℝ) (x : PinPoint) :
    fares S a x = if x.rational ∈ S then a else 0 := HP.eval_stamp S a x

lemma fares_nonneg {a : ℝ} (ha : 0 ≤ a) : 0 ≤ fares S a :=
  Finset.sum_nonneg fun _ _ => smul_nonneg ha (Pin.base_nonneg _)

lemma fares_add {T : Finset (Place ℚ)} [DecidableEq (Place ℚ)]
    (h : Disjoint S T) (a : ℝ) :
    fares S a + fares T a = fares (S ∪ T) a :=
  (Finset.sum_union h).symm

lemma fares_width (a : ℝ) : (fares S a).width = S.card * a := by
  simp [fares]

lemma fares_smul (a b : ℝ) : b • fares S a = fares S (b*a) := by
  simp only [fares, Finset.smul_sum, mul_smul]

lemma fares_mono {a b : ℝ} (h : a ≤ b) : fares S a ≤ fares S b :=
  Finset.sum_le_sum fun _ _ => smul_le_smul_of_nonneg_right h (Pin.base_nonneg _)

lemma fares_spokes (d a : ℝ) : fares (spokes S d) a =
    ∑ q ∈ wheel S d, a • Pin.base (pv q) := by
  rw [fares, spokes, Finset.sum_map]; rfl

variable (S)

lemma spokes_card_qp {d : RowSeq I ℝ} (hd : TimeFit d) :
    RowQP fun n i => ((spokes S (d n i)).card : ℝ) := by
  refine (hd.exponential.mul (RowQP.const (Real.exp 0.5))).of_abs_le ?_
  filter_upwards with n i
  rw [spokes_card, abs_of_nonneg (by positivity), ← Real.exp_add]
  exact wheel_card _ _

private lemma spokes_fit (d : HT I) :
    PoleFit (fun n i => Pole.pin K (fares (spokes S (reps d n i)) 1)) := by
  refine PoleFit.of_nonneg (.of_forall fun _ _ =>
    (Pole.pin_nonneg _).mpr (fares_nonneg zero_le_one)) ?_
  simp only [Pole.width_pin, fares_width, mul_one]
  exact spokes_card_qp _ d.fit

@[no_expose] def flywheel (d : HT I) (k : HB I) : HP I K :=
  k • HP.mk _ (spokes_fit S d)

lemma draw_flywheel {d : HT I} {k : HB I} {f g}
    (hd : Draw d f) (hk : Draw k g) :
    Draw (flywheel S d k) (fun n i => Pole.pin K (fares (spokes S (f n i)) (g n i))) := by
  unfold flywheel
  rw [(hk.smul (HP.draw_mk _ (spokes_fit S d))).iff]
  filter_upwards [((draw d).iff).mp hd] with n h i
  rw [h i, ← map_smul, fares_smul, mul_one]

end Rudder

open Rudder

namespace Slices

@[scoped ultra_rule] lemma reel_flywheel (S : Finset (Place ℚ))
    {d : HT I} {k : HB I} {f g} (hd : Draw d f) (hk : Draw k g) :
    flywheel S (reel hd) (reel hk) = reel (draw_flywheel (K := K) S hd hk) := rfl

end Slices

lemma Rudder.flywheel_nonneg (S : Finset (Place ℚ)) (d : HT I) {k : HB I} (hk : 0 ≤ k) :
    0 ≤ (flywheel S d k : HP I K) := by
  ultra [hk] with n hk i
  exact (Pole.pin_nonneg _).mpr (fares_nonneg (hk i))

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio

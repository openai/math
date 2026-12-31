module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.HP
public import OAI.NumberTheory.Langlands.PlacesRational

/-!
# Stamp fees

Constant durations at fixed or moving rational places.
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

variable (v : RowSeq I (Place ℚ)) (q : RowSeq I Nat.Primes) (S : Finset (Place ℚ))
variable {d : HB I} {f : RowSeq I ℝ}

namespace HP

private lemma fit_tag :
    PoleFit (fun n i => Pole.pin K (Pin.base (v n i))) := by
  refine PoleFit.of_nonneg (.of_forall fun _ _ =>
    (Pole.pin_nonneg _).mpr (Pin.base_nonneg _)) ?_
  simpa only [Pole.width_pin, Pin.width_base] using (RowQP.one (I := I))

/-- Duration d at rational place v. -/
@[no_expose] def tag (d : HB I) : HP I K :=
  d • mk _ (fit_tag v)

/-- Duration d at prime q. -/
def tagPrime (d : HB I) : HP I K :=
  tag (fun n i => (FinPlace.ratEquiv.symm (q n i)).toPlace) d

/-- Duration d at each place of S. -/
def stamp (d : HB I) : HP I K :=
  ∑ w ∈ S, tag (fun _ _ => w) d

end HP

open HP

lemma Draw.tag (h : Draw d f) :
    Draw (HP.tag v d) (fun n i => Pole.pin K (f n i • Pin.base (v n i))) := by
  unfold HP.tag
  rw [(h.smul (draw_mk _ (fit_tag v))).iff]
  simp

lemma Draw.tagPrime (h : Draw d f) :
    Draw (HP.tagPrime q d) (fun n i => Pole.pin K
      (f n i • Pin.base (FinPlace.ratEquiv.symm (q n i)).toPlace)) :=
  h.tag _

lemma Draw.stamp (h : Draw d f) :
    Draw (HP.stamp S d) (fun n i => Pole.pin K (∑ w ∈ S, f n i • Pin.base w)) := by
  unfold HP.stamp
  rw [(Draw.sum S (fun w => h.tag (fun _ _ => w))).iff]
  simp

namespace Slices

@[scoped ultra_rule] lemma reel_tag (h : Draw d f) :
    tag v (reel h) = reel (h.tag (K := K) v) := rfl

@[scoped ultra_rule] lemma reel_tagPrime (h : Draw d f) :
    tagPrime q (reel h) = reel (h.tagPrime (K := K) q) := rfl

@[scoped ultra_rule] lemma reel_stamp (h : Draw d f) :
    stamp S (reel h) = reel (h.stamp (K := K) S) := rfl

end Slices

namespace HP

variable (d e : HB I)

@[simp] lemma tag_zero : tag v 0 = (0 : HP I K) := zero_smul _ _

lemma tag_add : tag v (d + e) = tag v d + (tag v e : HP I K) :=
  add_smul ..

lemma tag_mul : tag v (d * e) = d • (tag v e : HP I K) :=
  mul_smul ..

@[simp] lemma tagPrime_zero : tagPrime q 0 = (0 : HP I K) := tag_zero _

lemma tagPrime_add : tagPrime q (d + e) = tagPrime q d + (tagPrime q e : HP I K) :=
  tag_add ..

lemma tagPrime_mul : tagPrime q (d * e) = d • (tagPrime q e : HP I K) :=
  tag_mul ..

@[simp] lemma stamp_zero : stamp S 0 = (0 : HP I K) := by simp [stamp]

lemma stamp_add : stamp S (d + e) = stamp S d + (stamp S e : HP I K) := by
  simp only [stamp, tag_add, Finset.sum_add_distrib]

lemma stamp_mul : stamp S (d * e) = d • (stamp S e : HP I K) := by
  simp only [stamp, tag_mul, Finset.smul_sum]

@[simp] lemma width_tag : width (tag v d : HP I K) = d := by
  ultra with n i
  simp

@[simp] lemma width_tagPrime : width (tagPrime q d : HP I K) = d :=
  width_tag ..

@[simp] lemma width_stamp : width (stamp S d : HP I K) = S.card * d := by
  simp [stamp]

variable {d e : HB I}

lemma tag_mono (h : d ≤ e) : tag v d ≤ (tag v e : HP I K) := by
  ultra [h] with n hn i
  rw [Pole.pin_le_pin]
  intro x
  exact mul_le_mul_of_nonneg_right (hn i) (Pin.base_nonneg _ _)

lemma tagPrime_mono (h : d ≤ e) : tagPrime q d ≤ (tagPrime q e : HP I K) :=
  tag_mono _ h

lemma stamp_mono (h : d ≤ e) : stamp S d ≤ (stamp S e : HP I K) :=
  Finset.sum_le_sum fun _ _ => tag_mono _ h

lemma tag_nonneg (h : 0 ≤ d) : 0 ≤ (tag v d : HP I K) :=
  (tag_zero _).ge.trans (tag_mono v h)

lemma tag_isPin (h : 0 ≤ d) : (tag v d : HP I K).IsPin := by
  ultra [tag_nonneg (K := K) v h] with n hn i
  exact ⟨hn i, rfl⟩

lemma tagPrime_nonneg (h : 0 ≤ d) : 0 ≤ (tagPrime q d : HP I K) :=
  (tagPrime_zero _).ge.trans (tagPrime_mono q h)

lemma tagPrime_isPin (h : 0 ≤ d) : (tagPrime q d : HP I K).IsPin := by
  ultra [tagPrime_nonneg (K := K) q h] with n hn i
  exact ⟨hn i, rfl⟩

lemma stamp_nonneg (h : 0 ≤ d) : 0 ≤ (stamp S d : HP I K) :=
  (stamp_zero _).ge.trans (stamp_mono S h)

lemma stamp_isPin (h : 0 ≤ d) : (stamp S d : HP I K).IsPin := by
  ultra [stamp_nonneg (K := K) S h] with n hn i
  exact ⟨hn i, rfl⟩

lemma stamp_mono_set {S S' : Finset (Place ℚ)} (hS : S ⊆ S') (h : 0 ≤ d) :
    stamp S d ≤ (stamp S' d : HP I K) :=
  Finset.sum_le_sum_of_subset_of_nonneg hS fun _ _ _ => tag_nonneg _ h

lemma tag_le_stamp (hv : ∀ᶠ n in uf.f, ∀ i, v n i ∈ S) (h : 0 ≤ d) :
    tag v d ≤ (stamp S d : HP I K) := by
  ultra [hv, h] with n hv hn i
  rw [Pole.pin_le_pin]
  exact Finset.single_le_sum
    (f := fun w => reps d n i • Pin.base w)
    (fun _ _ _ => mul_nonneg (hn i) (Pin.base_nonneg _ _)) (hv i)

open scoped Classical in
lemma eval_stamp (r : ℝ) (x : PinPoint) :
    (∑ w ∈ S, r • Pin.base w) x = if x.rational ∈ S then r else 0 := by
  simp [mul_ite]

lemma tag_inf_stamp (hv : ∀ᶠ n in uf.f, ∀ i, v n i ∉ S) (hd : 0 ≤ d) (he : 0 ≤ e) :
    tag v d ⊓ (stamp S e : HP I K) = 0 := by
  apply le_antisymm _ (le_inf (tag_nonneg _ hd) (stamp_nonneg _ he))
  ultra [hv] with n hv i
  rw [← Pole.pin_inf]
  refine ⟨?_, le_rfl⟩
  intro x
  by_cases h : x.rational = v n i
  · have hx : x.rational ∉ S := h.symm ▸ hv i
    simpa only [Pole.pin_fst, Voice.inf_apply, Prod.fst_zero, Voice.zero_apply,
      eval_stamp, ite_eq_right hx] using inf_le_right
  · simp [h]

lemma stamp_const (r : ℝ) :
    stamp S (HB.const I r) = const I (Pole.pin K (∑ w ∈ S, r • Pin.base w)) := by
  ultra with n i
  rfl

end HP

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio

module
public import OAI.Analysis.Fourier.RectangularTorus.Definition
import OAI.Analysis.Fourier.RectangularTorus.Char

/-!
# Frequency costs for spectral propagation

Both the layer's transported-longitude argument and the round-by-round
purification in Paper I use spectral gauges with exponential costs; on
plane waves we pay a factor `exp (cost k)` to include frequency `k`.

Use capped subadditive costs: the cap makes errors absorbable; subadditivity
controls products. There should only be finitely many modes below cap.
Two common constructions:

* `wordCost`: start with a cost and add shortcuts for some basic letters,
  preserving subadditivity;
* `Tariff.weight`: convert a cost defined in continuous frequency space
  (useful e.g. to incorporate inexact carrier frequencies) to a capped
  cost suitable to track modes on the period lattice.
-/

open OAI.Analysis.Fourier.RectangularTorus OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace VorticityPreparation.VortexLayer.Spec

/-- A group seminorm (unbundled, as the costs of interest are usually
defined before checking hypotheses). -/
structure Tariff {G : Type} [AddCommGroup G] (f : G → ℝ) : Prop where
  zero : f 0 = 0
  neg x : f (-x) = f x
  add x y : f (x + y) ≤ f x + f y

namespace Tariff
variable {G H : Type} [AddCommGroup G] [AddCommGroup H] {f g : G → ℝ}

theorem nonneg (hf : Tariff f) (x) : 0 ≤ f x := by
  have h := hf.add x (-x)
  rw [add_neg_cancel, hf.zero, hf.neg] at h
  linarith only [h]

theorem plus (hf : Tariff f) (hg : Tariff g) : Tariff (fun x => f x + g x) :=
  ⟨by rw [hf.zero, hg.zero, add_zero],
   fun x => by rw [hf.neg, hg.neg],
   fun x y => (add_le_add (hf.add x y) (hg.add x y)).trans_eq (add_add_add_comm ..)⟩

theorem join (hf : Tariff f) (hg : Tariff g) : Tariff (fun x => max (f x) (g x)) :=
  ⟨by rw [hf.zero, hg.zero, max_self],
   fun x => by rw [hf.neg, hg.neg],
   fun x y => max_le ((hf.add x y).trans (add_le_add (le_max_left ..) (le_max_left ..)))
      ((hg.add x y).trans (add_le_add (le_max_right ..) (le_max_right ..)))⟩

theorem scale (hf : Tariff f) {c : ℝ} (hc : 0 ≤ c) : Tariff (fun x => c * f x) :=
  ⟨by rw [hf.zero, mul_zero], fun x => by rw [hf.neg],
   fun x y => (mul_le_mul_of_nonneg_left (hf.add x y) hc).trans_eq (mul_add ..)⟩

theorem clip (hf : Tariff f) {c : ℝ} (hc : 0 ≤ c) :
    Tariff (fun x => min c (f x)) := by
  refine ⟨by rw [hf.zero, min_eq_right hc], fun x => by rw [hf.neg], fun x y => ?_⟩
  rw [← min_add_add_right]
  apply le_min (min_le_of_left_le (le_add_of_nonneg_right (le_min hc (hf.nonneg y))))
  rw [← min_add_add_left]
  exact le_min (min_le_of_left_le (le_add_of_nonneg_left (hf.nonneg x)))
    (min_le_of_right_le (hf.add ..))

theorem comp (hf : Tariff f) (X : H → G) (h : ∀ x y, X (x + y) = X x + X y) :
    Tariff (fun x => f (X x)) := by
  change Tariff (fun x => f (AddMonoidHom.mk' X h x))
  exact ⟨by rw [map_zero, hf.zero], fun _ => by rw [map_neg, hf.neg],
    fun _ _ => by rw [map_add]; exact hf.add ..⟩

theorem absVal : Tariff (fun x : ℝ => |x|) :=
  ⟨abs_zero, abs_neg, abs_add_le⟩

theorem bump (hf : Tariff f) (x y) : f x ≤ f y + f (x - y) := by
  simpa using hf.add y (x - y)

end Tariff

section
variable {G A : Type} [AddCommGroup G] {f : G → ℝ}

def wordCost (f : G → ℝ) (letter : A → G) (x : G) : ℝ :=
  ⨅ l : List A, l.length + f (x - (l.map letter).sum)

variable (letter : A → G)

theorem Tariff.word_le (hf : Tariff f) (x : G) (l : List A) :
    wordCost f letter x ≤ l.length + f (x - (l.map letter).sum) :=
  ciInf_le ⟨0, by rintro _ ⟨_, rfl⟩; exact add_nonneg (by positivity) (hf.nonneg _)⟩ l

theorem Tariff.words (hf : Tariff f) (flip : A → A) (h : ∀ a, letter (flip a) = -letter a) :
    Tariff (wordCost f letter) where
  zero := le_antisymm ((hf.word_le letter 0 []).trans_eq (by simp [hf.zero]))
    (le_ciInf fun _ => add_nonneg (by positivity) (hf.nonneg _))
  neg x := by
    have side x : wordCost f letter (-x) ≤ wordCost f letter x := by
      refine le_ciInf fun l => (hf.word_le _ _ (l.map flip)).trans_eq ?_
      have swap : ((l.map flip).map letter).sum = -(l.map letter).sum := by
        induction l with
        | nil => simp
        | cons _ _ ih => simp only [List.map_cons, List.sum_cons, h, ih, neg_add]
      rw [List.length_map, swap, ← neg_sub', hf.neg]
    exact le_antisymm (side x) (by simpa using side (-x))
  add x y := le_ciInf_add_ciInf fun l m => by
    refine (hf.word_le _ _ (l ++ m)).trans ?_
    rw [List.length_append, Nat.cast_add, List.map_append, List.sum_append,
      add_sub_add_comm]
    exact (add_le_add_right (hf.add ..) _).trans_eq (add_add_add_comm ..)
end

/-- A horizontal spectral weight: a tariff with a cap which is
paid everywhere except a finite set of "low" modes. -/
structure Weight where
  cap : ℝ
  cost : R2 → ℝ
  tariff : Tariff cost
  cost_le (k) : cost k ≤ cap
  low : Finset R2
  mem_low {k} : k ∈ low ↔ cost k < cap

namespace Weight
variable (w : Weight)

theorem cost_nonneg (k) : 0 ≤ w.cost k := w.tariff.nonneg k
theorem cost_zero : w.cost 0 = 0 := w.tariff.zero
theorem cost_neg (k) : w.cost (-k) = w.cost k := w.tariff.neg k
theorem cost_add (k l) : w.cost (k + l) ≤ w.cost k + w.cost l := w.tariff.add k l

theorem cap_nonneg : 0 ≤ w.cap := (w.cost_nonneg 0).trans (w.cost_le 0)

def trivial : Weight where
  cap := 0
  cost := fun _ => 0
  tariff := ⟨rfl, fun _ => rfl, fun _ _ => by simp⟩
  cost_le _ := le_rfl
  low := ∅
  mem_low := by simp

def truncate {c : ℝ} (hc : 0 ≤ c) : Weight where
  cap := min w.cap c
  cost k := min (w.cost k) c
  tariff := by simpa only [min_comm c] using w.tariff.clip hc
  cost_le _ := min_le_min (w.cost_le _) le_rfl
  low := w.low.filter fun k => w.cost k < c
  mem_low := by intro k; simp [w.mem_low]; exact lt_trans

theorem paid {k} (hk : k ∈ w.low) {c x : ℝ} (cap : w.cap = c)
    (bill : w.cost k = min c x) : w.cost k = x ∧ x < c := by
  simp only [w.mem_low, bill, cap, min_lt_iff, lt_self_iff_false, false_or] at hk
  exact ⟨bill.trans (min_eq_right hk.le), hk⟩

end Weight

/-- The weight admits ordinary low frequencies up to width `R` at unit cost. -/
def Allows (w : Weight) (R : ℝ) : Prop :=
  ∀ k, ‖perFreq 16 k‖ ≤ R → w.cost (perFreq 16 k) ≤ 1

theorem Allows.mono {w : Weight} {R R' : ℝ} (h : Allows w R) (hle : R' ≤ R) :
    Allows w R' := fun k hk => h k (hk.trans hle)

/-- A lattice frequency. -/
def OnGrid (k : R2) := ∃ i, k = perFreq 16 i

theorem OnGrid.add {x y} (h : OnGrid x) (g : OnGrid y) : OnGrid (x + y) := by
  obtain ⟨i, rfl⟩ := h
  obtain ⟨j, rfl⟩ := g
  exact ⟨_, (perFreq_add ..).symm⟩

theorem OnGrid.neg {x} (h : OnGrid x) : OnGrid (-x) := by
  obtain ⟨i, rfl⟩ := h
  exact ⟨_, (perFreq_neg ..).symm⟩

theorem OnGrid.sub {x y} (hx : OnGrid x) (hy : OnGrid y) : OnGrid (x - y) := by
  rw [sub_eq_add_neg]
  exact hx.add hy.neg

theorem OnGrid.zero : OnGrid 0 := ⟨0, by simp⟩

open scoped Classical

private theorem penalty_tariff {c : ℝ} (hc : 0 ≤ c) :
    Tariff (fun k => if OnGrid k then 0 else c) where
  zero := ite_eq_left OnGrid.zero
  neg k := by
    have he : OnGrid (-k) ↔ OnGrid k := ⟨fun hk => by simpa using hk.neg, OnGrid.neg⟩
    simp only [he]
  add k l := by
    split_ifs with h <;> simp [hc]
    exact False.elim (h (OnGrid.add ‹_› ‹_›))

theorem Tariff.weight {f : R2 → ℝ} (hf : Tariff f) {c R : ℝ}
    (hc : 0 ≤ c) (hR : 0 ≤ R) (focus : ∀ k, f k < c → ‖k‖ ≤ R) :
    ∃ w : Weight, w.cap = c ∧
      (∀ k, OnGrid k → w.cost k = min c (f k)) ∧
      (∀ k ∈ w.low, OnGrid k) ∧
      w.low.card ≤ (2 * (16 * R) + 1) ^ 2 := by
  let cost k := min c (max (f k) (if OnGrid k then 0 else c))
  have cheap k (h : cost k < c) : OnGrid k ∧ f k < c := by
    obtain ⟨hl, h⟩ := max_lt_iff.mp ((min_lt_iff.mp h).resolve_left (lt_irrefl _))
    exact ⟨by_contra fun hn => h.ne (ite_eq_right hn), hl⟩
  let s := perModes 2 ⌊16 * R⌋₊
  let w : Weight := {
    cap := c
    cost := cost
    tariff := (hf.join (penalty_tariff hc)).clip hc
    cost_le _ := min_le_left ..
    low := (s.image (perFreq 16)).filter (fun k => cost k < c)
    mem_low := by
      intro k
      rw [Finset.mem_filter, and_iff_right_iff_imp]
      intro hk
      obtain ⟨⟨i, rfl⟩, hl⟩ := cheap k hk
      refine Finset.mem_image_of_mem _ (mem_perModes_iff_lt.mpr ?_)
      apply lt_of_le_of_lt _ (Nat.lt_floor_add_one _)
      refine (norm_le_mul_norm_perFreq (by norm_num : (0 : ℝ) < 16) i).trans ?_
      gcongr
      exact focus _ hl
  }
  refine ⟨w, rfl, fun k hk => ?_, fun k hk => (cheap k (w.mem_low.mp hk)).1, ?_⟩
  · show cost k = _
    simp [cost, hk, hf.nonneg]
  · have hw : w.low.card ≤ s.card := (Finset.card_filter_le ..).trans Finset.card_image_le
    refine (Nat.cast_le.mpr hw).trans (card_le_of_norm_le (by positivity) ?_)
    exact fun _ hk => (mem_perModes.mp hk).trans (Nat.floor_le (by positivity))

end VorticityPreparation.VortexLayer.Spec

end

end OAI.MathematicalPhysics.NavierStokes

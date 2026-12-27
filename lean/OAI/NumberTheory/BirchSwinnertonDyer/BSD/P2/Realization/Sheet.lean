module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Plate
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Weight
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.Defs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SheetMaps

/-!
# Laws of the archimedean sheet

In a primary in de Rham weights [0,1] with nonnegative width, the plate in amplified
Betti coordinates detects the space of sections provided it is read
long enough. It satisfies the usual exact restriction/pullback
statements, and the length (when long) is given by the rank times
mean-adjusted width.
-/
public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory
namespace BSD.P2.Realization
open P3 P3.Odd P4 Log SharedCat

variable (R : Realization) [R.World]
    (x : ℝ) (P : Primary) {b c : Backdrop} {a s t : ℝ}
    (p : Nat.Primes) (n : ℕ)

-- Keep uniform positivity/width hypotheses even when the proof does not need them.

lemma sheet_shorten :
    (ha : 0 < a) → (hs : s ≤ b.mass) → {u : ℝ} → (h : t ≤ u) →
    (R.sheet x P b a s u p n).push ((R.eye p n).map (R.cropL x _ s u s t)) =
    R.sheet x P b a s t p n :=
  fun _ _ _ h => R.sheet_shorten_core x P p n h

lemma sheet_tail :
    (ha : 0 < a) → {r : ℝ} → (hr : r ≤ s) → (hs : s ≤ b.mass) →
    (R.sheet x P b a r t p n).pull ((R.eye p n).map (R.cropL x _ s t r t)) =
    R.sheet x P b a s t p n :=
  fun _ _ hr _ => R.sheet_tail_core x P p n hr

lemma sheet_cutoff (ha : 0 < a) :
    (hs : s ≤ b.mass) → {a' : ℝ} → (h : a ≤ a') →
    R.sheet x P b a s t p n ≤ R.sheet x P b a' s t p n :=
  fun _ _ h => R.sheet_cutoff_core x P p n ha h

lemma sheet_mono :
    (ha : 0 < a) → (hs : s ≤ b.mass) → (h : b.vals ≤ c.vals) →
    R.sheet x P b a s t p n ≤ R.sheet x P c a s t p n :=
  fun _ _ h => R.sheet_mono_core x P p n h

lemma sheet_meet_low {d e : Backdrop} (lo : P.obj.DRWeights 0 1) (ha : 0 < a) :
    (hs : s ≤ d.mass) → (h : b.vals ⊓ c.vals = d.vals) → (k : b.vals ⊔ c.vals = e.vals) →
    (ht : e.mass + a ≤ t) →
    R.sheet x P b a s t p n ⊓ R.sheet x P c a s t p n ≤
    R.sheet x P d a s t p n :=
  fun _ h k ht => (R.sheet_meet_eq x P p n lo ha h k ht).le

lemma sheet_detect_low (lo : P.obj.DRWeights 0 1) (ha : 0 < a) :
    (hs : s ≤ b.mass) → {u : ℝ} → (h : b.mass + a ≤ t) → (htu : t ≤ u) →
    Mono ((R.sheet x P b a s u p n).arrow ≫ (R.eye p n).map (R.cropL x _ s u s t)) :=
  fun _ _ h htu => R.sheet_detect_core x P p n lo ha h htu

/-- In pure weight zero the sharper detection bound holds. -/
lemma sheet_detect_zero (ha : 0 < a) :
    (hs : s ≤ b.mass) → (hw : P.obj.DRWeights 0 0) → (h : b.mass ≤ t) →
    Mono ((R.sheet x P b a s t p n).arrow ≫ (R.eye p n).map (R.cropL x _ s t s b.mass)) :=
  fun _ hw h => R.sheet_detect_zero_core x P p n ha hw h

lemma eye_archL (m : BSD.Shape) :
    elen ((R.eye p n).obj (R.archL x m s t)) =
      ENNReal.ofReal (n * Real.log p.val * (Fintype.card m / R.b * (t-s)⁺)) := by
  exact R.eye_archL_core x p n m

lemma sheet_size_low (lo : P.obj.DRWeights 0 1) (ha : 0 < a) (hs : s ≤ b.mass) (ht : b.mass + a ≤ t) :
    esize (R.sheet x P b a s t p n) =
      ENNReal.ofReal (n * Real.log p.val *
        (Fintype.card P.obj.ι / R.b * (b.mass - s + a * P.mean p))) := by
  exact R.sheet_size_core x P p n lo ha hs ht

lemma sheet_red (ha : 0 < a) (hs : s ≤ b.mass) {m : ℕ} (h : m ≤ n) :
    (R.sheet x P b a s t p n).push
      ((R.eval.map (CoeffMod.cast (pow_dvd_pow p.val h))).app _) =
    R.sheet x P b a s t p m := by
  exact R.sheet_red_core x P p n ha hs h

end BSD.P2.Realization

end OAI.NumberTheory.BirchSwinnertonDyer

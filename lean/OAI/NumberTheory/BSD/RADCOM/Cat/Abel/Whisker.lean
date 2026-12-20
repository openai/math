module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Abel.Core
public import OAI.NumberTheory.BSD.RADCOM.Cat.Abel.Mul

/-!
# Whiskering a test

Cut calculations. Kernel core obeys a simple formula if either

* the image core is full (epi), or
* the whiskering tile has trivial denominator, or
* rectangles are pure.

These are the three exactness cases we will need.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Abel
open Ob Arr

variable {C : Sheet} [C.Tensor] [C.Rectangle]
variable {I J K I' J' K' T S : Tile C}
variable {a b c a' b' c' : C.Arr}

/-- Clean for exactness. -/
def Clean (K : Tile C) : Prop :=
  K.lo = ⊥ ∨ C.PureRects

private lemma strip {U : C.Cut} (hu : U ≤ I.hi)
    (h : U = I.hi ∨ Clean K) :
    (U * K.hi) ⊓ (I.hi * K.lo) ≤ U * K.lo := by
  rcases h with rfl | bot | pure
  · exact inf_le_right
  · simp [bot]
  · let := pure
    rw [Cut.mul_inf_mul_cut (hu.trans I.bound) I.bound K.bound K.low,
      inf_eq_left.mpr hu, inf_eq_right.mpr K.led]

private lemma strip_sup {U : C.Cut} (hu : U ≤ I.hi)
    (h : U ⊔ I.lo = I.hi ∨ Clean K) :
    (U * K.hi) ⊓ (I*K).lo ≤ I.lo * K.hi ⊔ U * K.lo :=
  calc
    _ ≤ ((U ⊔ I.lo) * K.hi) ⊓ (I*K).lo :=
        inf_le_inf (mul_le_mul' le_sup_left le_rfl) le_rfl
    _ = ( ((U ⊔ I.lo) * K.hi) ⊓ (I.hi * K.lo)) ⊔ (I.lo * K.hi) := by
        rw [inf_sup_assoc_of_le _ (mul_le_mul' le_sup_right le_rfl), Tile.mul_lo,
          sup_comm (I.lo * K.hi)]
    _ ≤ ((U ⊔ I.lo) * K.lo) ⊔ (I.lo * K.hi) :=
        sup_le_sup (strip (sup_le hu I.led) h) le_rfl
    _ ≤ _ := by
        rw [Cut.sup_mul_cut]
        exact sup_le (sup_le le_sup_right
          ((mul_le_mul' le_rfl K.led).trans le_sup_left)) le_sup_left

lemma imCore_mul (ha : Leg T I a) (K : Tile C) :
    imCore (T*K) (I*K) (a * K.X.id) =
      imCore T I a * K.hi ⊔ I.hi * K.lo := by
  rw [imCore, Tile.mul_hi, map_mul_id ha.src_hi K.bound,
    Tile.mul_lo, imCore, Cut.sup_mul_cut, sup_assoc]

variable [C.FlatRects]

private lemma null_small (ha : Leg T I a) (K : Tile C) :
    nullCut T I a * K.hi ⊔ T.hi * K.lo =
      (T*K).hi ⊓ (a * K.X.id).comap (I.lo * K.hi ⊔ a.map T.hi * K.lo) := by
  have hm : T.hi * K.lo ≤ T.hi * K.hi := mul_le_mul' le_rfl K.led
  have hs : T.hi * K.lo ≤ (a * K.X.id).src.full := by
    rw [src_mul, src_id]
    exact Cut.mul_le_full ha.src_hi K.low
  rw [← map_mul_id ha.src_hi K.low, comap_sup_map, inf_eq_left.mpr hs,
    Tile.mul_hi, ← inf_sup_assoc_of_le _ hm,
    nullCut, Cut.inf_mul_cut ha.src_hi (a.comap_le_full _) K.bound,
    comap_mul_cut (ha.on.tgt ▸ I.low) K.bound, ← inf_assoc,
    inf_eq_left.mpr (mul_le_mul' ha.src_hi le_rfl)]

lemma null_le_mul (ha : Leg T I a) (K : Tile C) :
    nullCut T I a * K.hi ⊔ T.hi * K.lo ≤ nullCut (T*K) (I*K) (a * K.X.id) := by
  rw [null_small ha]
  exact inf_le_inf le_rfl (comap_mono _ (sup_le_sup le_rfl (mul_le_mul' ha.hi le_rfl)))

lemma null_mul (ha : Leg T I a) (cond : imCore T I a = I.hi ∨ Clean K) :
    nullCut (T*K) (I*K) (a * K.X.id) = nullCut T I a * K.hi ⊔ T.hi * K.lo := by
  apply le_antisymm _ (null_le_mul ha K)
  rw [null_small ha]
  apply le_inf inf_le_left
  have le := (ha.mul (.id K)).src_hi
  rw [← map_le_iff_le_comap (inf_le_left.trans le),
      map_inf_comap, Tile.mul_hi, map_mul_id ha.src_hi K.bound]
  exact strip_sup ha.hi cond

lemma kerCore_mul (ha : Leg T I a) (hb : Leg T J b)
    (cov : a.map T.hi = I.hi) (cond : imCore T J b = J.hi ∨ Clean K) :
    kerCore (T*K) (J*K) (a * K.X.id) (b * K.X.id) =
      kerCore T J a b * K.hi ⊔ I.hi * K.lo := by
  rw [kerCore, null_mul hb cond, map_sup,
      map_mul_id ((null_hi ..).trans ha.src_hi) K.bound,
      map_mul_id ha.src_hi K.low, cov]
  rfl

lemma whisker_compat (ha : Leg T I a) (hb : Leg T J b)
    (cov : a.map T.hi = I.hi) (compat : nullCut T I a ≤ nullCut T J b) (K : Tile C) :
    nullCut (T*K) (I*K) (a * K.X.id) ≤ nullCut (T*K) (J*K) (b * K.X.id) := by
  have epi : imCore T I a = I.hi := by rw [imCore, cov, sup_eq_left.mpr I.led]
  rw [null_mul ha (.inl epi)]
  exact (sup_le_sup (mul_le_mul' compat le_rfl) le_rfl).trans (null_le_mul hb K)

end OAI.NumberTheory.BSD.RADCOM.Sheet.Abel

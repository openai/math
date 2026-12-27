module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Field.Power
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad

/-!
# Binary bands

Index bits by integer positions. A band is a finite half-open interval, labeling
a cyclic group; realize labels as dyadic reals in a half-open box. `encode` takes
bits by downward (floor) rounding; `decode` chooses representatives.
-/

open Set

/-- Multiples of 2^k. -/
def dyGrid (k : ℤ) : AddSubgroup ℝ := AddSubgroup.zmultiples ((2 : ℝ)^k)

def dyFloor (k : ℤ) (x : ℝ) : ℝ := ⌊x / 2^k⌋ * (2 : ℝ)^k

section Grid
variable {k l : ℤ} {x y : ℝ}

lemma mem_dyGrid : x ∈ dyGrid k ↔ ∃ n : ℤ, x = n * (2 : ℝ)^k := by
  simp only [dyGrid, AddSubgroup.mem_zmultiples_iff, zsmul_eq_mul]
  exact exists_congr fun _ ↦ eq_comm

lemma two_mem_dyGrid (k : ℤ) : (2 : ℝ)^k ∈ dyGrid k :=
  mem_dyGrid.mpr ⟨1, by simp⟩

lemma dyGrid_anti (h : k ≤ l) : dyGrid l ≤ dyGrid k := by
  intro x hx
  obtain ⟨n,rfl⟩ := mem_dyGrid.mp hx
  refine mem_dyGrid.mpr ⟨n * 2^(l-k).toNat, ?_⟩
  push_cast
  rw [mul_assoc, ← zpow_natCast, ← zpow_add₀ (by norm_num)]
  congr 2
  omega

lemma dyGrid_mul (hx : x ∈ dyGrid k) (hy : y ∈ dyGrid l) :
    x * y ∈ dyGrid (k+l) := by
  obtain ⟨n,rfl⟩ := mem_dyGrid.mp hx
  obtain ⟨m,rfl⟩ := mem_dyGrid.mp hy
  refine mem_dyGrid.mpr ⟨n*m, ?_⟩
  rw [Int.cast_mul, zpow_add₀ (by norm_num)]
  ring

lemma dyGrid_gap (hx : x ∈ dyGrid k) (hpos : 0 < x) : (2 : ℝ)^k ≤ x := by
  obtain ⟨n,rfl⟩ := mem_dyGrid.mp hx
  have h : (0:ℝ) < n := pos_of_mul_pos_left hpos (by positivity)
  have h' : 0 < n := by exact_mod_cast h
  exact le_mul_of_one_le_left (by positivity) (by exact_mod_cast (show 1 ≤ n from h'))

lemma dyGrid_sep (hx : x ∈ dyGrid k) (hy : y ∈ dyGrid k) (h : x < y) :
    x + (2 : ℝ)^k ≤ y := by
  linarith only [dyGrid_gap ((dyGrid _).sub_mem hy hx) (sub_pos.mpr h)]

lemma dyGrid_unique (h : x - y ∈ dyGrid k)
    (hx : x ∈ Ico (0:ℝ) (2^k)) (hy : y ∈ Ico (0:ℝ) (2^k)) : x = y := by
  rcases lt_trichotomy x y with hlt|he|hlt
  · have := dyGrid_gap ((dyGrid _).neg_mem h) (by linarith)
    linarith [hx.1, hy.2]
  · exact he
  · linarith [dyGrid_gap h (sub_pos.mpr hlt),hx.2,hy.1]

lemma dyFloor_mem (k : ℤ) (x : ℝ) : dyFloor k x ∈ dyGrid k :=
  mem_dyGrid.mpr ⟨_, rfl⟩

lemma sub_dyFloor (k : ℤ) (x : ℝ) : x - dyFloor k x ∈ Ico (0:ℝ) (2^k) :=
  ⟨Int.sub_floor_div_mul_nonneg x (by positivity), Int.sub_floor_div_mul_lt x (by positivity)⟩

lemma dyFloor_le (k : ℤ) (x : ℝ) : dyFloor k x ≤ x :=
  sub_nonneg.mp (sub_dyFloor k x).1

lemma le_dyFloor (hx : x ∈ dyGrid k) (h : x ≤ y) : x ≤ dyFloor k y := by
  by_contra! h'
  linarith only [dyGrid_sep (dyFloor_mem k y) hx h', (sub_dyFloor k y).2, h]

lemma dyFloor_mono (k : ℤ) : Monotone (dyFloor k) :=
  fun _ _ h ↦ le_dyFloor (dyFloor_mem ..) ((dyFloor_le ..).trans h)

lemma dyFloor_same (hx : x ∈ dyGrid k) : dyFloor k x = x :=
  le_antisymm (dyFloor_le ..) (le_dyFloor hx le_rfl)

lemma dyFloor_eq (hy : y ∈ dyGrid k) (h : x-y ∈ Ico (0:ℝ) (2^k)) :
    dyFloor k x = y := by
  have he := dyGrid_unique (by
    rw [sub_sub_sub_cancel_left]
    exact (dyGrid k).sub_mem hy (dyFloor_mem _ _)) (sub_dyFloor k x) h
  linarith only [he]

lemma dyFloor_add (x : ℝ) (hy : y ∈ dyGrid k) :
    dyFloor k (x+y) = dyFloor k x + y :=
  dyFloor_eq ((dyGrid _).add_mem (dyFloor_mem ..) hy)
    (by simpa using sub_dyFloor k x)

lemma dyFloor_dyFloor (h : k ≤ l) (x : ℝ) : dyFloor l (dyFloor k x) = dyFloor l x :=
  le_antisymm (dyFloor_mono _ (dyFloor_le ..))
    (le_dyFloor (dyFloor_mem ..) (le_dyFloor (dyGrid_anti h (dyFloor_mem ..)) (dyFloor_le ..)))

end Grid

@[ext]
structure Band where
  lo : ℤ
  hi : ℤ
  le : lo ≤ hi
deriving DecidableEq

namespace Band

def symm (n : ℕ) : Band := ⟨-n, n, by omega⟩

@[simp] lemma symm_lo (n : ℕ) : (symm n).lo = -(n:ℤ) := rfl
@[simp] lemma symm_hi (n : ℕ) : (symm n).hi = n := rfl

instance : Inhabited Band := ⟨symm 0⟩

/-- Ordered by expansion, even for empty bands. -/
instance : PartialOrder Band where
  le a b := b.lo ≤ a.lo ∧ a.hi ≤ b.hi
  le_refl _ := ⟨le_rfl, le_rfl⟩
  le_trans _ _ _ h h' := ⟨h'.1.trans h.1, h.2.trans h'.2⟩
  le_antisymm _ _ h h' := Band.ext (le_antisymm h'.1 h.1) (le_antisymm h.2 h'.2)

variable (b : Band)

lemma le_iff (a b : Band) : a ≤ b ↔ b.lo ≤ a.lo ∧ a.hi ≤ b.hi := Iff.rfl

instance : SemilatticeSup Band where
  sup a b := ⟨min a.lo b.lo, max a.hi b.hi,
    (min_le_left ..).trans (a.le.trans (le_max_left ..))⟩
  le_sup_left _ _ := ⟨min_le_left ..,le_max_left ..⟩
  le_sup_right _ _ := ⟨min_le_right ..,le_max_right ..⟩
  sup_le _ _ _ h h' := ⟨le_min h.1 h'.1, max_le h.2 h'.2⟩

lemma monotone_symm : Monotone symm := by
  simp [Monotone,le_iff]

lemma cofinal_symm : ∃ n, b ≤ symm n := by
  use b.lo.natAbs + b.hi.natAbs
  rw [le_iff, symm_lo, symm_hi]
  omega

def width : ℕ := (b.hi - b.lo).toNat

lemma width_cast : (b.width : ℤ) = b.hi - b.lo := Int.toNat_of_nonneg (sub_nonneg.mpr b.le)

@[simp] lemma width_zero : b.width = 0 ↔ b.lo = b.hi := by
  have := b.width_cast
  omega

abbrev size : ℕ := 2^b.width

lemma size_mul : (b.size : ℝ) * 2^b.lo = (2:ℝ)^b.hi := by
  unfold size
  push_cast
  rw [← zpow_natCast, ← zpow_add₀ (by norm_num), b.width_cast, sub_add_cancel]

abbrev Label := ZMod b.size

def encode (x : ℝ) : b.Label := ⌊x / 2^b.lo⌋

def decode (a : b.Label) : ℝ := a.val * (2 : ℝ)^b.lo

@[simp] lemma encode_zero : b.encode 0 = 0 := by simp [encode]
@[simp] lemma decode_zero : b.decode 0 = 0 := by simp [decode]

lemma decode_grid (a : b.Label) : b.decode a ∈ dyGrid b.lo :=
  mem_dyGrid.mpr ⟨a.val, by simp [decode]⟩

lemma decode_box (a : b.Label) : b.decode a ∈ Ico (0:ℝ) (2^b.hi) := by
  unfold decode
  refine ⟨by positivity, ?_⟩
  rw [← b.size_mul]
  exact mul_lt_mul_of_pos_right (by exact_mod_cast a.val_lt) (by positivity)

lemma encode_mul (n : ℤ) : b.encode (n * (2 : ℝ)^b.lo) = n := by
  rw [encode, mul_div_cancel_right₀ _ (by positivity), Int.floor_intCast]

@[simp] lemma encode_decode (a : b.Label) : b.encode (b.decode a) = a := by
  simpa [decode] using b.encode_mul a.val

lemma decode_injective : Function.Injective b.decode :=
  Function.LeftInverse.injective b.encode_decode

lemma encode_floor (x : ℝ) : b.encode (dyFloor b.lo x) = b.encode x := b.encode_mul _

lemma encode_dyFloor {k : ℤ} (hk : k ≤ b.lo) (x : ℝ) :
    b.encode (dyFloor k x) = b.encode x := by
  rw [← encode_floor, dyFloor_dyFloor hk, encode_floor]

variable {x y : ℝ}

lemma encode_add (x : ℝ) (hy : y ∈ dyGrid b.lo) :
    b.encode (x+y) = b.encode x + b.encode y := by
  obtain ⟨n,rfl⟩ := mem_dyGrid.mp hy
  rw [encode_mul, encode, add_div, mul_div_cancel_right₀ _ (by positivity),
    Int.floor_add_intCast, Int.cast_add]
  rfl

lemma encode_sub (x : ℝ) (hy : y ∈ dyGrid b.lo) :
    b.encode (x-y) = b.encode x - b.encode y := by
  rw [eq_sub_iff_add_eq, ← b.encode_add _ hy, sub_add_cancel]

lemma encode_eq_zero (hx : x ∈ dyGrid b.lo) :
    b.encode x = 0 ↔ x ∈ dyGrid b.hi := by
  obtain ⟨n,rfl⟩ := mem_dyGrid.mp hx
  rw [encode_mul, ZMod.intCast_zmod_eq_zero_iff_dvd, mem_dyGrid]
  apply exists_congr
  intro m
  rw [← b.size_mul, ← mul_assoc, mul_left_inj' (by positivity), mul_comm (m:ℝ)]
  norm_cast

lemma encode_eq (hx : x ∈ dyGrid b.lo) (hy : y ∈ dyGrid b.lo) :
    b.encode x = b.encode y ↔ x - y ∈ dyGrid b.hi := by
  rw [← sub_eq_zero, ← b.encode_sub _ hy, b.encode_eq_zero ((dyGrid _).sub_mem hx hy)]

lemma encode_congr (h : x - y ∈ dyGrid b.hi) : b.encode x = b.encode y := by
  have h' := dyGrid_anti b.le h
  simpa [(b.encode_eq_zero h').mpr h] using b.encode_add y h'

lemma decode_encode_grid (hx : x ∈ dyGrid b.lo) :
    x - b.decode (b.encode x) ∈ dyGrid b.hi :=
  (b.encode_eq hx (b.decode_grid _)).mp (by rw [encode_decode])

lemma decode_encode_box (hx : x ∈ dyGrid b.lo) (hb : x ∈ Ico (0:ℝ) (2^b.hi)) :
    b.decode (b.encode x) = x :=
  (dyGrid_unique (b.decode_encode_grid hx) hb (b.decode_box _)).symm

lemma decode_encode (x : ℝ) :
    b.decode (b.encode x) = dyFloor b.lo x - dyFloor b.hi x := by
  rw [← sub_sub_self (dyFloor b.lo x) (b.decode (b.encode x))]
  congr 1
  rw [← dyFloor_dyFloor b.le, ← b.encode_floor x]
  symm
  apply dyFloor_eq (b.decode_encode_grid (dyFloor_mem ..))
  rw [sub_sub_cancel]
  exact b.decode_box _

lemma decode_add_grid (a c : b.Label) :
    b.decode a + b.decode c - b.decode (a+c) ∈ dyGrid b.hi := by
  simpa [b.encode_add _ (b.decode_grid c)] using
    b.decode_encode_grid ((dyGrid _).add_mem (b.decode_grid a) (b.decode_grid c))

lemma label_subsingleton (h : b.lo = b.hi) : Subsingleton b.Label := by
  have e : b.size = 1 := by rw [size, b.width_zero.mpr h, pow_zero]
  show Subsingleton (ZMod b.size)
  rw [e]
  infer_instance

/-- Transfer bits from c to b, truncating or extending with zeros. -/
def extract (c : Band) (x : c.Label) : b.Label := b.encode (c.decode x)

@[simp] lemma extract_zero (c : Band) : b.extract c 0 = 0 := by simp [extract]

@[simp] lemma extract_self (x : b.Label) : b.extract b x = x := b.encode_decode x

variable {b c d : Band}

lemma extract_encode (h : b ≤ c) (x : ℝ) : b.extract c (c.encode x) = b.encode x := by
  rw [← c.encode_floor x, ← b.encode_dyFloor h.1 x]
  exact (b.encode_congr (dyGrid_anti h.2 (c.decode_encode_grid (dyFloor_mem ..)))).symm

lemma extract_comp (h : b ≤ c) (x : d.Label) :
    b.extract c (c.extract d x) = b.extract d x := extract_encode h _

lemma decode_extract (h : c ≤ b) (x : c.Label) :
    b.decode (b.extract c x) = c.decode x :=
  b.decode_encode_box (dyGrid_anti h.1 (c.decode_grid x)) ⟨(c.decode_box x).1,
    (c.decode_box x).2.trans_le (zpow_le_zpow_right₀ (by norm_num) h.2)⟩

lemma extract_comp' (h : d ≤ c) (x : d.Label) :
    b.extract c (c.extract d x) = b.extract d x :=
  congrArg b.encode (decode_extract h x)

lemma extract_add (hl : b.lo ≤ c.lo) (hu : b.hi ≤ c.hi) (x y : c.Label) :
    b.extract c (x+y) = b.extract c x + b.extract c y := by
  rw [extract, ← b.encode_congr (dyGrid_anti hu (c.decode_add_grid x y)),
    b.encode_add _ (dyGrid_anti hl (c.decode_grid _))]
  rfl

lemma extract_below (h : b.hi ≤ c.lo) (x : c.Label) : b.extract c x = 0 :=
  (b.encode_eq_zero (dyGrid_anti (b.le.trans h) (c.decode_grid _))).mpr
    (dyGrid_anti h (c.decode_grid _))

lemma extract_above (h : c.hi ≤ b.lo) (x : c.Label) : b.extract c x = 0 := by
  rw [extract, ← b.encode_floor, dyFloor_eq ((dyGrid _).zero_mem), encode_zero]
  rw [sub_zero]
  exact ⟨(c.decode_box x).1,(c.decode_box x).2.trans_le (zpow_le_zpow_right₀ (by norm_num) h)⟩

/-- The first band splits into the second followed by the third. -/
structure Split (b c d : Band) : Prop where
  lo : b.lo = c.lo
  seam : c.hi = d.lo
  hi : b.hi = d.hi

namespace Split
variable (h : b.Split c d)
include h

lemma left : c ≤ b := ⟨h.lo.le, by rw [h.seam,h.hi]; exact d.le⟩
lemma right : d ≤ b := ⟨by rw [h.lo,← h.seam]; exact c.le, h.hi.ge⟩

lemma width : b.width = c.width + d.width := by
  have := h.lo; have := h.seam; have := h.hi
  have := b.width_cast; have := c.width_cast; have := d.width_cast
  omega

lemma decode (x : b.Label) :
    c.decode (c.extract b x) + d.decode (d.extract b x) = b.decode x := by
  rw [extract, extract, decode_encode, decode_encode, h.seam, ← h.lo, ← h.hi]
  rw [sub_add_sub_cancel, ← b.decode_encode, encode_decode]

lemma glue (x : b.Label) :
    b.extract c (c.extract b x) + b.extract d (d.extract b x) = x := by
  show b.encode (c.decode (c.extract b x)) + b.encode (d.decode (d.extract b x)) = x
  rw [← b.encode_add _ (dyGrid_anti h.right.1 (d.decode_grid _)),
    h.decode, encode_decode]

lemma add_high (x : b.Label) (y : d.Label) :
    d.extract b (x + b.extract d y) = d.extract b x + y := by
  rw [← b.encode_decode x, show b.extract d y = b.encode (d.decode y) from rfl,
    ← b.encode_add _ (dyGrid_anti h.right.1 (d.decode_grid _)),
    extract_encode h.right, extract_encode h.right, d.encode_add _ (d.decode_grid _),
    encode_decode]

lemma low_glue (x : c.Label) (y : d.Label) :
    c.extract b (b.extract c x + b.extract d y) = x := by
  rw [extract_add h.lo.ge h.left.2, extract_comp h.left, extract_comp h.left, extract_self,
    extract_below h.seam.le, add_zero]

lemma high_glue (x : c.Label) (y : d.Label) :
    d.extract b (b.extract c x + b.extract d y) = y := by
  rw [h.add_high,extract_comp h.right,extract_above h.seam.le,zero_add]

def equiv : b.Label ≃ c.Label × d.Label where
  toFun x := (c.extract b x,d.extract b x)
  invFun p := b.extract c p.1 + b.extract d p.2
  left_inv := h.glue
  right_inv _ := Prod.ext (h.low_glue ..) (h.high_glue ..)

@[simp] lemma equiv_apply (x : b.Label) :
    h.equiv x = (c.extract b x,d.extract b x) := rfl

lemma equiv_symm_apply (p : c.Label × d.Label) :
    h.equiv.symm p = b.extract c p.1 + b.extract d p.2 := rfl

lemma decode_symm (p : c.Label × d.Label) :
    b.decode (h.equiv.symm p) = c.decode p.1 + d.decode p.2 := by
  rw [← h.decode, h.equiv_symm_apply, h.low_glue, h.high_glue]

end Split

variable (b)

/-- Empty band at k. -/
def nil (k : ℤ) : Band := ⟨k,k,le_rfl⟩
@[simp] lemma nil_lo (k : ℤ) : (nil k).lo = k := rfl
@[simp] lemma nil_hi (k : ℤ) : (nil k).hi = k := rfl

lemma split_nil : b.Split (nil b.lo) b := ⟨rfl,rfl,rfl⟩
lemma split_nil' : b.Split b (nil b.hi) := ⟨rfl,rfl,rfl⟩

/-- Lower band cut by k (seam clipped). -/
def lower (k : ℤ) : Band := ⟨b.lo, max b.lo (min k b.hi), le_max_left ..⟩
def upper (k : ℤ) : Band := ⟨(b.lower k).hi, b.hi, max_le b.le (min_le_right ..)⟩

lemma split (k : ℤ) : b.Split (b.lower k) (b.upper k) := ⟨rfl,rfl,rfl⟩
@[simp] lemma lower_lo (k : ℤ) : (b.lower k).lo = b.lo := rfl
@[simp] lemma lower_hi (k : ℤ) : (b.lower k).hi = max b.lo (min k b.hi) := rfl
@[simp] lemma upper_lo (k : ℤ) : (b.upper k).lo = max b.lo (min k b.hi) := rfl
@[simp] lemma upper_hi (k : ℤ) : (b.upper k).hi = b.hi := rfl

def shift (k : ℤ) : Band := ⟨b.lo+k,b.hi+k,by have := b.le; omega⟩
@[simp] lemma shift_lo (k : ℤ) : (b.shift k).lo = b.lo+k := rfl
@[simp] lemma shift_hi (k : ℤ) : (b.shift k).hi = b.hi+k := rfl
@[simp] lemma shift_width (k : ℤ) : (b.shift k).width = b.width := by simp [width]

def single (k : ℤ) : Band := ⟨k,k+1,by omega⟩
@[simp] lemma single_lo (k : ℤ) : (single k).lo = k := rfl
@[simp] lemma single_hi (k : ℤ) : (single k).hi = k+1 := rfl
@[simp] lemma single_width (k : ℤ) : (single k).width = 1 := by simp [width]

end Band

variable {α : Type*}

/-- Label alphabet for several wires, possibly at different bands. -/
abbrev Labels (b : α → Band) := ∀ i, (b i).Label

namespace Labels

variable (b : α → Band)

def encode (x : α → ℝ) : Labels b := fun i ↦ (b i).encode (x i)
def decode (x : Labels b) : α → ℝ := fun i ↦ (b i).decode (x i)
def extract (c : α → Band) (x : Labels c) : Labels b := fun i ↦ (b i).extract (c i) (x i)

lemma encode_apply (x : α → ℝ) (i : α) : encode b x i = (b i).encode (x i) := rfl
lemma decode_apply (x : Labels b) (i : α) : decode b x i = (b i).decode (x i) := rfl
lemma extract_apply (c : α → Band) (x : Labels c) (i : α) :
    extract b c x i = (b i).extract (c i) (x i) := rfl

@[simp] lemma encode_zero : encode b 0 = 0 := funext fun i ↦ (b i).encode_zero
@[simp] lemma decode_zero : decode b 0 = 0 := funext fun i ↦ (b i).decode_zero
@[simp] lemma encode_decode (x : Labels b) : encode b (decode b x) = x :=
  funext fun i ↦ (b i).encode_decode _

@[simp] lemma extract_zero (c : α → Band) : extract b c 0 = 0 :=
  funext fun i ↦ (b i).extract_zero _

@[simp] lemma extract_self (x : Labels b) : extract b b x = x :=
  funext fun i ↦ (b i).extract_self _

lemma subsingleton (h : ∀ i, (b i).lo = (b i).hi) : Subsingleton (Labels b) :=
  ⟨fun _ _ ↦ funext fun i ↦ ((b i).label_subsingleton (h i)).allEq ..⟩

variable {b c d : α → Band}

lemma extract_comp (h : b ≤ c) (x : Labels d) :
    extract b c (extract c d x) = extract b d x :=
  funext fun i ↦ Band.extract_comp (h i) _

lemma extract_comp' (h : d ≤ c) (x : Labels d) :
    extract b c (extract c d x) = extract b d x :=
  funext fun i ↦ Band.extract_comp' (h i) _

lemma extract_add (hl : ∀ i, (b i).lo ≤ (c i).lo) (hu : ∀ i, (b i).hi ≤ (c i).hi)
    (x y : Labels c) :
    extract b c (x+y) = extract b c x + extract b c y :=
  funext fun i ↦ Band.extract_add (hl i) (hu i) _ _

lemma extract_below (h : ∀ i, (b i).hi ≤ (c i).lo) (x : Labels c) : extract b c x = 0 :=
  funext fun i ↦ Band.extract_below (h i) _

lemma extract_above (h : ∀ i, (c i).hi ≤ (b i).lo) (x : Labels c) : extract b c x = 0 :=
  funext fun i ↦ Band.extract_above (h i) _

def Split (b c d : α → Band) : Prop := ∀ i, (b i).Split (c i) (d i)

namespace Split
variable (h : Split b c d)
include h

lemma left : c ≤ b := fun i ↦ (h i).left
lemma right : d ≤ b := fun i ↦ (h i).right

lemma glue (x : Labels b) :
    extract b c (extract c b x) + extract b d (extract d b x) = x :=
  funext fun i ↦ (h i).glue _

lemma add_high (x : Labels b) (y : Labels d) :
    extract d b (x + extract b d y) = extract d b x + y :=
  funext fun i ↦ (h i).add_high _ _

lemma low_glue (x : Labels c) (y : Labels d) :
    extract c b (extract b c x + extract b d y) = x :=
  funext fun i ↦ (h i).low_glue _ _

lemma high_glue (x : Labels c) (y : Labels d) :
    extract d b (extract b c x + extract b d y) = y :=
  funext fun i ↦ (h i).high_glue _ _

def equiv : Labels b ≃ Labels c × Labels d where
  toFun x := (extract c b x,extract d b x)
  invFun p := extract b c p.1 + extract b d p.2
  left_inv := h.glue
  right_inv _ := Prod.ext (h.low_glue ..) (h.high_glue ..)

@[simp] lemma equiv_apply (x : Labels b) :
    h.equiv x = (extract c b x,extract d b x) := rfl

lemma equiv_symm_apply (p : Labels c × Labels d) :
    h.equiv.symm p = extract b c p.1 + extract b d p.2 := rfl

end Split
end Labels

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad

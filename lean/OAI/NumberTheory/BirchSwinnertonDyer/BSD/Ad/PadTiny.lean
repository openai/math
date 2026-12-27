module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Blocks
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad

/-!
# Small definitions for pads

`Span` intervals of width ≤1, `window` common symmetric bands; bits by dyadic
floor, and functions `toggle`, `stride` used to define tail costs.
-/

open Filter Topology Set

/-- Temperature interval; we normalize width to be ≤1. -/
@[ext]
structure Span where
  lo : ℝ
  hi : ℝ
  le : lo ≤ hi
  small : hi - lo ≤ 1

namespace Span

def unit : Span := ⟨0,1,zero_le_one,by norm_num⟩
@[simp] lemma unit_lo : unit.lo = 0 := rfl
@[simp] lemma unit_hi : unit.hi = 1 := rfl

instance : PartialOrder Span where
  le I J := J.lo ≤ I.lo ∧ I.hi ≤ J.hi
  le_refl _ := ⟨le_rfl, le_rfl⟩
  le_trans _ _ _ h h' := ⟨h'.1.trans h.1, h.2.trans h'.2⟩
  le_antisymm _ _ h h' := Span.ext (le_antisymm h'.1 h.1) (le_antisymm h.2 h'.2)

lemma le_iff (I J : Span) : I ≤ J ↔ J.lo ≤ I.lo ∧ I.hi ≤ J.hi := Iff.rfl

variable (I : Span)

def width : ℝ := I.hi - I.lo
lemma width_nonneg : 0 ≤ I.width := sub_nonneg.mpr I.le
lemma width_le : I.width ≤ 1 := I.small
@[simp] lemma unit_width : unit.width = 1 := by simp [width]

/-- Subtraction needed to normalize length in the limit. -/
def baseLen {α : Type*} (b : α → Band) : ℝ :=
  (∑ᶠ i, (I.hi * (b i).hi - I.lo * (b i).lo)) * Real.log 2

end Span

/-- Common band [-n,n). -/
abbrev window (α : Type*) (n : ℕ) : α → Band := fun _ => Band.symm n

lemma tendsto_window (α : Type*) [Finite α] : Tendsto (window α) atTop atTop := by
  apply tendsto_atTop.mpr
  intro b
  change ∀ᶠ n in atTop, ∀ i, b i ≤ Band.symm n
  apply eventually_all.mpr
  intro i
  obtain ⟨n,hn⟩ := (b i).cofinal_symm
  exact (eventually_ge_atTop n).mono (fun _ hm => hn.trans (Band.monotone_symm hm))

/-- A one-parameter profile for tail bounds; monotone in K. -/
def decay (K d : ℝ) : ℝ := max 1 K * Real.exp (-max 0 d / max 1 K)

lemma decay_pos (K d : ℝ) : 0 < decay K d := by
  unfold decay
  positivity

lemma decay_flat (K : ℝ) {d : ℝ} (hd : d ≤ 0) : decay K d = max 1 K := by
  simp [decay,max_eq_left hd]

@[simp] lemma decay_zero (K : ℝ) : decay K 0 = max 1 K := decay_flat K le_rfl

lemma decay_mono {K L d e : ℝ} (h : K ≤ L) (he : e ≤ d) : decay K d ≤ decay L e := by
  unfold decay
  rw [neg_div, neg_div]
  gcongr

lemma decay_tendsto (K : ℝ) : Tendsto (decay K) atTop (𝓝 0) := by
  unfold decay
  simp_rw [neg_div]
  rw [← mul_zero (max 1 K)]
  apply tendsto_const_nhds.mul
  apply Real.tendsto_exp_neg_atTop_nhds_zero.comp
  exact (tendsto_atTop_mono (fun _ => le_max_right ..) tendsto_id).atTop_div_const (by positivity)

def dyBit (j : ℤ) (x : ℝ) : ZMod 2 := ⌊x / 2^j⌋

namespace Band

def singleEquiv (j : ℤ) : (single j).Label ≃+* ZMod 2 :=
  ZMod.ringEquivCongr (by simp [size])

lemma single_encode (j : ℤ) (x : ℝ) : singleEquiv j ((single j).encode x) = dyBit j x := by
  rw [encode, map_intCast]
  rfl

lemma single_decode (j : ℤ) (x : (single j).Label) :
    (single j).decode x = (singleEquiv j x).val * (2 : ℝ)^j := by
  have h : ∀ {m n} (h : m = n) (z : ZMod m), (ZMod.ringEquivCongr h z).val = z.val := by
    rintro _ _ rfl z; simp
  rw [decode, single_lo, singleEquiv, h]

end Band

@[simp] lemma dyBit_zero (j : ℤ) : dyBit j 0 = 0 := by simp [dyBit]

lemma dyBit_shift (j k : ℤ) (x : ℝ) :
    dyBit (j+k) (x * 2^k) = dyBit j x := by
  rw [dyBit, zpow_add₀ (by norm_num), mul_div_mul_right _ _ (by positivity)]
  rfl

lemma dyBit_mul (j : ℤ) (b : ZMod 2) : dyBit j (b.val * 2^j) = b := by
  rw [dyBit,mul_div_cancel_right₀ _ (by positivity)]
  rw [Int.floor_natCast, Int.cast_natCast, ZMod.natCast_zmod_val]

lemma dyBit_val (j : ℤ) (x : ℝ) :
    ((dyBit j x).val : ℝ) * 2^j = dyFloor j x - dyFloor (j+1) x := by
  rw [← Band.single_encode, ← Band.single_decode]
  exact (Band.single j).decode_encode _


section
variable {j : ℤ} {x y : ℝ}

lemma dyBit_add (x : ℝ) (hy : y ∈ dyGrid j) :
    dyBit j (x+y) = dyBit j x + dyBit j y := by
  simp only [← Band.single_encode]
  rw [(Band.single j).encode_add x hy, map_add]

lemma dyBit_congr (h : x - y ∈ dyGrid (j+1)) :
    dyBit j x = dyBit j y := by
  simp only [← Band.single_encode]
  rw [(Band.single j).encode_congr h]

end

namespace Band

def bit (b : Band) (j : ℤ) (x : b.Label) : ZMod 2 :=
  dyBit j (b.decode x)

def stride (b : Band) (j : ℤ) (r : ZMod 2) : b.Label :=
  b.encode (r.val * 2^j)

@[simp] lemma bit_zero (b : Band) (j : ℤ) : b.bit j 0 = 0 := by simp [bit]
@[simp] lemma stride_zero (b : Band) (j : ℤ) : b.stride j 0 = 0 := by simp [stride]

variable {b : Band} {j : ℤ}

lemma single_le_iff : single j ≤ b ↔ b.lo ≤ j ∧ j < b.hi :=
  Iff.rfl

lemma bit_extract_single (x : b.Label) :
    b.bit j x = singleEquiv j ((single j).extract b x) :=
  (single_encode ..).symm

instance (b c : Band) : Decidable (b ≤ c) := inferInstanceAs (Decidable (_ ∧ _))

lemma stride_single (r : ZMod 2) :
    b.stride j r = b.extract (single j) ((singleEquiv j).symm r) := by
  rw [stride, extract, single_decode, RingEquiv.apply_symm_apply]

lemma bit_encode (h : single j ≤ b) (x : ℝ) :
    b.bit j (b.encode x) = dyBit j x := by
  rw [bit_extract_single, extract_encode h, single_encode]

lemma bit_extract (h : single j ≤ b) {c : Band} (x : c.Label) :
    b.bit j (b.extract c x) = c.bit j x :=
  bit_encode h _

lemma bit_absent (h : ¬ single j ≤ b) (x : b.Label) : b.bit j x = 0 := by
  rw [single_le_iff] at h
  rw [bit_extract_single]
  rcases not_and_or.mp h with hl|hu
  · rw [extract_below (by rw [single_hi]; omega), map_zero]
  · rw [extract_above (by rw [single_lo]; omega), map_zero]

lemma stride_absent (h : ¬ single j ≤ b) (r : ZMod 2) : b.stride j r = 0 := by
  rw [single_le_iff] at h
  rw [stride_single]
  rcases not_and_or.mp h with hl|hu
  · exact extract_above (by rw [single_hi]; omega) _
  · exact extract_below (by rw [single_lo]; omega) _

lemma decode_stride (h : single j ≤ b) (r : ZMod 2) :
    b.decode (b.stride j r) = r.val * (2 : ℝ)^j := by
  rw [stride_single, decode_extract h, single_decode, RingEquiv.apply_symm_apply]

lemma bit_stride (h : single j ≤ b) (r : ZMod 2) :
    b.bit j (b.stride j r) = r := by
  rw [bit, decode_stride h, dyBit_mul]

lemma bit_add_stride (h : single j ≤ b) (x : b.Label) (r : ZMod 2) :
    b.bit j (x + b.stride j r) = b.bit j x + r := by
  have hr : (r.val * (2 : ℝ)^j) ∈ dyGrid j :=
    mem_dyGrid.mpr ⟨r.val, by rw [Int.cast_natCast]⟩
  rw [← b.encode_decode x, stride, ← b.encode_add _ (dyGrid_anti h.1 hr),
    bit_encode h, bit_encode h, dyBit_add _ hr, dyBit_mul]

end Band

lemma telescope_Int {G : Type*} [AddCommGroup G] (f : ℤ → G) {l u : ℤ} (h : l ≤ u) :
    ∑ j ∈ Finset.Ico l u, (f j - f (j+1)) = f l - f u := by
  induction u, h using Int.leInduction with
  | base => simp
  | succ u h ih =>
    have : Finset.Ico l (u+1) = insert u (Finset.Ico l u) := by
      ext; simp only [Finset.mem_Ico,Finset.mem_insert]; omega
    rw [this,Finset.sum_insert (by simp),ih,add_comm,sub_add_sub_cancel]

lemma sum_dyBit (x : ℝ) {l u : ℤ} (h : l ≤ u) :
    ∑ j ∈ Finset.Ico l u, ((dyBit j x).val : ℝ) * 2^j = dyFloor l x - dyFloor u x := by
  simp_rw [dyBit_val]
  exact telescope_Int _ h

namespace Band

lemma sum_bit (b : Band) (x : b.Label) :
    ∑ j ∈ Finset.Ico b.lo b.hi, ((b.bit j x).val : ℝ) * 2^j = b.decode x := by
  simp_rw [bit]
  rw [sum_dyBit _ b.le, ← b.decode_encode, b.encode_decode]

lemma eq_of_bit {b : Band} {x y : b.Label}
    (h : ∀ j, single j ≤ b → b.bit j x = b.bit j y) : x = y := by
  apply b.decode_injective
  rw [← sum_bit, ← sum_bit]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [h j (Finset.mem_Ico.mp hj)]

end Band

namespace Labels
variable {α : Type*} (b : α → Band) (j : ℤ)

def toggle (m : α → ZMod 2) (x : Labels b) : α → ZMod 2 :=
  fun i ↦ m i * (b i).bit j (x i)

def stride (m r : α → ZMod 2) : Labels b :=
  fun i ↦ (b i).stride j (m i * r i)

lemma toggle_apply (m) (x) (i) :
    toggle b j m x i = m i * (b i).bit j (x i) := rfl

lemma stride_apply (m r) (i) :
    stride b j m r i = (b i).stride j (m i * r i) := rfl

lemma stride_eq_encode (m r) :
    stride b j m r = encode b (fun i ↦ (m i * r i).val * (2 : ℝ)^j) := rfl

@[simp] lemma toggle_zero (m) : toggle b j m 0 = 0 := by
  funext; simp [toggle]

@[simp] lemma stride_zero (m) : stride b j m 0 = 0 := by
  funext; simp [stride]

lemma tiny_stride (m r) (i : α) :
    |decode b (stride b j m r) i| ≤ 2^j := by
  rw [decode_apply, stride_apply]
  by_cases h : Band.single j ≤ b i
  · rw [Band.decode_stride h, abs_of_nonneg (by positivity)]
    apply mul_le_of_le_one_left (by positivity)
    exact_mod_cast Nat.le_of_lt_succ (m i * r i).val_lt
  · rw [Band.stride_absent h]
    simp
    positivity

/-- Restrict a mask to active digits. -/
def trim (m : α → ZMod 2) : α → ZMod 2 :=
  fun i ↦ if Band.single j ≤ b i then m i else 0

lemma toggle_trim (m x) : toggle b j (trim b j m) x = toggle b j m x := by
  funext i
  rw [toggle_apply,toggle_apply]
  by_cases h : Band.single j ≤ b i
  · simp [trim,h]
  · rw [Band.bit_absent h, mul_zero, mul_zero]

lemma stride_trim (m r) : stride b j (trim b j m) r = stride b j m r := by
  funext i
  by_cases h : Band.single j ≤ b i
  · simp [stride,trim,h]
  · simp [stride,Band.stride_absent h]

lemma stride_decode (m r) (i) :
    decode b (stride b j m r) i = (trim b j m i * r i).val * (2 : ℝ)^j := by
  rw [decode_apply, stride_apply]
  by_cases h : Band.single j ≤ b i
  · rw [Band.decode_stride h]
    simp [trim,h]
  · simp [Band.stride_absent h, trim,h]

lemma stride_extract (c : α → Band) (m r : α → ZMod 2) :
    extract c b (stride b j m r) = stride c j (trim b j m) r := by
  change encode c (decode b _) = _
  exact congrArg (encode c) (funext (stride_decode b j m r))

lemma toggle_extract (c : α → Band) (m : α → ZMod 2) (x : Labels c) :
    toggle b j m (extract b c x) = toggle c j (trim b j m) x := by
  funext i
  by_cases h : Band.single j ≤ b i
  · simp [toggle,extract,Band.bit_extract h,trim,h]
  · simp [toggle,Band.bit_absent h,trim,h]

end Labels
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad

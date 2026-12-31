module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable.Pale.Gap

/-!
# Excluding strong instability

Finite-dimensional core of the shifted-band stability argument
(`1 < |k|`). We show there is no solution to a system of
necessary conditions for a sufficiently unstable eigenmode. This is
the *same* exclusion proof for all the shifted sidebands.

We use row tests in one energy norm. With respect to the nearest
individual speed, we get strict gain on all coefficients except
possibly those of that one carrier, and even there we get useful
bounds. Then we take the energy relative to the nearest speed.
Positivity wins, giving a contradiction.

We conclude `ShiftTheory` by deriving these necessary conditions
from a hypothetically unstable mode on an exact invariant graph
given by `TrackTheory`.

For context and comparison with ADS (stability of the primary).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable.Pale.Shift

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section
open scoped ZoomCalc.KGrow ZoomCalc.KRing

section

open ZoomCalc Pack WGeo Mem Fan
open WGeo.Pose (major minor logPlume)
open scoped ComplexConjugate House

lemma csum_strict [Zoom] {x : K} (hx : x ≠ 0) {ι : Type} {s : Finset ι} {f : ι → KC}
    (h : ∀ i ∈ s, (f i).abs ≺ₖ[haze] x) : (∑ i ∈ s, f i).abs ≺ₖ[haze] x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp; kgrow [hx]
  | insert i s hi ih =>
    simp only [Finset.forall_mem_insert] at h
    rw [Finset.sum_insert hi]
    kgrow [h.1, ih h.2]

lemma sum_strict [Zoom] {x : K} (hx : x ≠ 0) {ι : Type} {s : Finset ι} {f : ι → K}
    (h : ∀ i ∈ s, f i ≺ₖ[haze] x) : ∑ i ∈ s, f i ≺ₖ[haze] x := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; kgrow [hx]
  | insert i s hi ih =>
    simp only [Finset.forall_mem_insert] at h
    rw [Finset.sum_insert hi]
    exact h.1.add (ih h.2)

variable [Request] [Design] [Book]

abbrev Slot := Side × Bool

/-- The other column of the same carrier. -/
def mate (i : Slot) : Slot := (i.1, !i.2)

lemma mate_mate (i) : mate (mate i) = i := by simp [mate]

lemma carrier_cases {p : Side → Prop} (maj : ∀ i, p (major i)) (min : ∀ i, p (minor i)) :
    ∀ j, p j
  | (i, false) => maj i
  | (i, true) => min i

variable [Block] [Loom] [Prime] [Through]

/-- Positive part of the ground energy. -/
def positive (k : K) (i : Slot) : K := camber k i.1 * tilt k i.2 ^ 2

variable [Rotor]

/-- Exchange matrix. -/
def link (k : K) (b : Bool) (i j : Slot) : KC :=
  postEx k b j.1 i.1 j.2 i.2

def net (k : K) (b : Bool) (a : Slot → KC) (i : Slot) : KC := ∑ j, link k b i j * a j

/-- Data of a would-be strongly unstable mode, after extracting the ground
coefficients. From the transverse vector we keep only its negative
energy, its signature, and its Hessian pairings against the columns. -/
structure Mode (k : K) (b : Bool) where
  hk : GoodK k
  far : 1 < |k|
  z : KC
  a : Slot → KC
  E : K
  signature : K
  pair : Slot → KC
  high : High 0 (stride k • z)
  growth : |k|⁻¹ ≲ₖ[haze] z.im
  nonneg : 0 ≤ E
  nonzero : E ≠ 0 ∨ a ≠ 0
  trans : signature ≲ₖ[thin] E ^ 2
  mixed (i) : (pair i).abs ≲ₖ[haze] you i.1 * E
  row (i) : (z - rate k i.1) * a (mate i) = positive k i • a i + pair i + net k b a i
  flux : ∑ i, conj (a i) * pair i = (E ^ 2 : K) + (stride k * signature) • conj z
  isotropic : ∑ i, conj (a i) * a (mate i) = (- (stride k * signature) : K)

namespace Mode

variable {k : K} {b : Bool} (h : Mode k b)

include h in
lemma ne : k ≠ 0 := by kgrow [h.far]

def size : K := h.E + ∑ i, shield k i.1 i.2 * (h.a i).abs

/-- Detuning from a carrier. -/
def D (i : Side) : K := (h.z - rate k i).abs

lemma D_low (i) : |k|⁻¹ ≲ₖ[haze] h.D i := by
  have : (h.z - rate k i).im = h.z.im := by kring
  unfold D; kgrow [h.growth, this]

def energy (i : Slot) : K := positive k i * (h.a i).abs ^ 2

def swing (w : K) (i : Slot) : KC :=
  (rate k i.1 - w) • (conj (h.a i) * h.a (mate i))

def work (i : Slot) : KC := conj (h.a i) * net k b h.a i

/-- Energy in a frame moving at any one speed. -/
lemma energy_eq (w : K) :
    ((h.E ^ 2 + ∑ i, h.energy i : K) : KC) =
      (stride k * h.signature) • (w - h.z - conj h.z) -
        (∑ i, h.swing w i) - ∑ i, h.work i := by
  have eq (i) : conj (h.a i) * h.pair i =
      (h.z - w) * (conj (h.a i) * h.a (mate i)) -
        h.swing w i - h.energy i - h.work i := by
    unfold swing energy work
    rw [KC.sq_abs]
    kring [h.row i, (h.a i).mul_conj]
  have f := h.flux
  simp_rw [eq, Finset.sum_sub_distrib, ← Finset.mul_sum, h.isotropic,
    ← KC.ofK_sum] at f
  kring +merge [f]

variable [UniformPair] [House]

lemma term (i : Slot) : 0 ≤ shield k i.1 i.2 * (h.a i).abs :=
  mul_nonneg (shield_pos ..).le (KC.abs_nonneg _)

lemma E_le : h.E ≤ h.size :=
  le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => h.term i)

lemma term_le (i : Slot) : shield k i.1 i.2 * (h.a i).abs ≤ h.size :=
  (Finset.single_le_sum (fun j _ => h.term j) (Finset.mem_univ i)).trans
    (le_add_of_nonneg_left h.nonneg)

lemma pos : 0 < h.size := by
  rcases h.nonzero with r|r
  · exact lt_of_lt_of_le (h.nonneg.lt_of_ne' r) h.E_le
  obtain ⟨i, hi⟩ : ∃ i, h.a i ≠ 0 := by_contra fun e => r (funext (not_exists_not.mp e))
  exact lt_of_lt_of_le (by kgrow [hi, shield_pos k i.1 i.2]) (h.term_le i)

lemma shield_bound (i : Slot) : shield k i.1 i.2 * (h.a i).abs ≲ₖ[haze] h.size :=
  KBound.of_le (h.term i) (h.term_le i)

lemma E_bound : h.E ≲ₖ[haze] h.size := KBound.of_le h.nonneg h.E_le

lemma k_bound (i : Slot) : |k|⁻¹ * me i.1 * (h.a i).abs ≲ₖ[haze] h.size := by
  kgrow [h.shield_bound i, (shield_terms k i.1 i.2).2]

include h

lemma positive_size (i : Slot) : positive k i ≐ₖ[haze] (you i.1 * tilt k i.2) ^ 2 := by
  unfold positive; kgrow [((camber_rule h.hk i.1).2 h.ne).2, you_sq i.1]

/-! ## Reading the rows -/

lemma rest_bound (i : Slot) :
    (positive k i • h.a i + h.pair i).abs ≲ₖ[haze] you i.1 * h.size := by
  kgrow [h.positive_size i, (shield_terms k i.1 i.2).1, h.shield_bound i,
    tilt_size h.hk i.2, h.mixed i, h.E_bound]

lemma link_bound (i j : Slot) :
    (link k b i j).abs ≺ₖ[haze] shield k j.1 j.2 * shield k i.1 i.2 ∨
    j.1 ≠ i.1 ∧ (link k b i j).abs ≲ₖ[haze] |k|⁻¹ * me j.1 * me i.1 :=
  postEx_shield h.hk h.far ..

lemma net_bound (i : Slot) : (net k b h.a i).abs ≲ₖ[haze] h.size := by
  refine csum fun j _ => ?_
  rcases h.link_bound i j with r|⟨_, r⟩
  · kgrow [r, h.shield_bound j, shield_size h.hk h.far i.1 i.2]
  · kgrow [r, h.k_bound j, me_size i.1]

lemma D_mate (i : Slot) : h.D i.1 * (h.a (mate i)).abs ≲ₖ[haze] h.size := by
  unfold D; rw [← KC.abs_mul, h.row]
  kgrow [h.net_bound i, h.rest_bound i, you_size i.1]

lemma detuned (i : Slot) : h.D i.1 * (h.a i).abs ≲ₖ[haze] h.size := by
  have r := h.D_mate (mate i)
  rwa [mate_mate] at r

/-- This is one of the two gains we need for each slot. -/
def Quiet (i : Slot) : Prop := |k|⁻¹ * me i.1 * (h.a i).abs ≺ₖ[haze] h.size

lemma net_gain (i : Slot) (q : ∀ j : Slot, j.1 ≠ i.1 → h.Quiet j) :
    (net k b h.a i).abs ≺ₖ[haze] h.size := by
  refine csum_strict h.pos.ne' fun j _ => ?_
  unfold Quiet at q
  rcases h.link_bound i j with r|⟨d, r⟩
  · kgrow [h.pos, r, h.shield_bound j, shield_size h.hk h.far i.1 i.2]
  · kgrow [r, q j d, me_size i.1]

lemma step_mate (i : Slot) (q : ∀ j : Slot, j.1 ≠ i.1 → h.Quiet j) :
    me i.1 * (h.D i.1 * (h.a (mate i)).abs) ≺ₖ[haze] h.size := by
  unfold D; rw [← KC.abs_mul, h.row]
  kgrow [h.net_gain i q, h.rest_bound i, me_size i.1, me_you i.1]

/-- If all other carriers are quiet, then this one gains
even with `|k|⁻¹` replaced by the detuning size! -/
lemma step (i : Slot) (q : ∀ j : Slot, j.1 ≠ i.1 → h.Quiet j) :
    me i.1 * (h.D i.1 * (h.a i).abs) ≺ₖ[haze] h.size := by
  have r := h.step_mate (mate i) q
  rwa [mate_mate] at r

/-! ## When the classical exchange is important

For bounded `k`, we allow the classical exchange to be order one on
the majority block. Its structure across R and Q slots plus isotropy
is key. Here we assume minority coefficients are all small, as will
be true whenever the rate nearest the mode speed is a majority rate.
-/

section Classical
variable (low : k ≲ₖ[haze] 1)
include low

lemma bounded (i) : (h.a i).abs ≲ₖ[haze] h.size := by
  kgrow [low, h.ne, h.detuned i, h.D_low i.1]

lemma net_dial (i : Side) :
    (net k b h.a (i, true) - dial i • net k b h.a (i, false)).abs ≺ₖ[haze] h.size := by
  rw [net, net, Finset.smul_sum, ← Finset.sum_sub_distrib]
  refine csum_strict h.pos.ne' fun j _ => ?_
  rw [← smul_mul_assoc, ← sub_mul]
  have d : (link k b (i, true) j - dial i • link k b (i, false) j).abs ≺ₖ[haze] 1 :=
    postEx_dial h.hk (by kgrow [low]) h.ne b j.1 i j.2
  kgrow [d, h.bounded low j, h.pos]

def defect (i : Side) : KC := h.a (i, false) - dial i • h.a (i, true)

omit low in
lemma rest_small (i s) :
    (positive k (major i, s) • h.a (major i, s) + h.pair (major i, s)).abs ≺ₖ[haze] h.size := by
  have t : you (major i) ≺ₖ[haze] 1 := me_minor i
  kgrow [h.rest_bound (major i, s), t, h.pos]

lemma defect_small (i) : (h.defect (major i)).abs ≺ₖ[haze] h.size := by
  let j := major i
  let r s := positive k (j, s) • h.a (j, s) + h.pair (j, s)
  have e (s) : (h.z - rate k j) * h.a (j, !s) = r s + net k b h.a (j, s) := h.row (j, s)
  have t : (h.z - rate k j) * h.defect j = r true - dial j • r false +
      (net k b h.a (j, true) - dial j • net k b h.a (j, false)) := by
    unfold defect
    erw [mul_sub, mul_smul_comm, e true, e false]
    kring
  have rs s : (r s).abs ≺ₖ[haze] h.size := h.rest_small i s
  have d : h.D j * (h.defect j).abs ≺ₖ[haze] h.size := by
    rw [D, ← KC.abs_mul, t]; kgrow [rs true, rs false, dial_size j, h.net_dial low j]
  change (h.defect j).abs ≺ₖ[haze] h.size
  kgrow [d, h.D_low j, low, h.ne]

variable (small : ∀ i s, (h.a (minor i, s)).abs ≺ₖ[haze] h.size)
include small

lemma slope : ∀ i,
    (h.a (i, false) - |dial i| • h.a (i, true)).abs ≺ₖ[haze] h.size := by
  refine carrier_cases (fun i => ?_) (fun i => ?_)
  · rw [abs_of_pos (dial_pos i)]
    exact h.defect_small low i
  · kgrow [small i false, small i true, dial_size (minor i)]

def deposit (i : Side) : K := |dial i| * (h.a (i, true)).abs ^ 2

lemma deposit_at (i : Slot) :
    (conj (h.a i) * h.a (mate i) - h.deposit i.1).abs ≺ₖ[haze] h.size ^ 2 := by
  rcases i with ⟨j, s⟩
  have f := h.slope low small j
  have g := h.bounded low (j, true)
  simp only [mate, deposit, KC.sq_abs]
  cases s
  · rw [Bool.not_false, show conj (h.a (j, false)) * h.a (j, true) - _ =
      conj (h.a (j, false) - |dial j| • h.a (j, true)) * h.a (j, true) by
      kring [(h.a (j, true)).mul_conj]]
    kgrow [f, g]
  · rw [Bool.not_true, show conj (h.a (j, true)) * h.a (j, false) - _ =
      (h.a (j, false) - |dial j| • h.a (j, true)) * conj (h.a (j, true)) by
      kring [(h.a (j, true)).mul_conj]]
    kgrow [f, g]

lemma classical_small (i) : (h.a i).abs ≺ₖ[haze] h.size := by
  have total : (∑ j : Slot, h.deposit j.1) ≺ₖ[haze] h.size ^ 2 := by
    have t := csum_strict (pow_ne_zero 2 h.pos.ne')
      (fun j (_ : j ∈ Finset.univ) => h.deposit_at low small j)
    rw [Finset.sum_sub_distrib, h.isotropic, ← KC.ofK_sum] at t
    kgrow [t, h.E_bound, h.trans, stride_all h.hk]
  have nn (j) : 0 ≤ h.deposit j := mul_nonneg (abs_nonneg _) (sq_nonneg _)
  have dep : h.deposit i.1 ≺ₖ[haze] h.size ^ 2 := by
    kgrow [total, nn i.1, Finset.single_le_sum (fun j _ => nn j.1) (Finset.mem_univ i)]
  rcases i with ⟨j, s⟩
  change |dial j| * (h.a (j, true)).abs ^ 2 ≺ₖ[haze] h.size ^ 2 at dep
  cases s <;> kgrow [dep, dial_size j, h.slope low small j]

end Classical

/-! ## Nearest carrier -/

lemma slips : Slips (rate k) := rate_rule h.hk

variable [Speed]

lemma minor_gap (i) : ∀ j, j ≠ minor i →
    1 ≺ₖ[haze] (rate k j - rate k (minor i)) := by
  refine carrier_cases (fun j _ => ?_) (fun j d => ?_)
  · kgrow [h.slips.mixed_gap j i, Blue.log_big]
  · kgrow [h.slips.minor_gap (show j ≠ i from mt (congrArg minor) d), Blue.log_big]

lemma carrier_gap : ∀ i j, i ≠ j → 1 ≲ₖ[haze] (rate k i - rate k j) := by
  refine carrier_cases (fun i => carrier_cases (fun j d => ?_) (fun j d => ?_)) (fun i j d => ?_)
  · kgrow [h.slips.major_gap (show i ≠ j from mt (congrArg major) d)]
  · kgrow [h.minor_gap j (major i) d]
  · kgrow [h.minor_gap i j d.symm]

def Nearest (c : Side) : Prop := ∀ i, h.D c ≤ h.D i

variable {c : Side} (hc : h.Nearest c)
include hc

omit [UniformPair] [House] [Speed] in
lemma gap_bound (i) : rate k i - rate k c ≲ₖ[haze] h.D i := by
  have u : ((rate k i - rate k c : K) : KC) =
      (h.z - rate k c) - (h.z - rate k i) := by kring
  have d := hc i
  unfold D at *
  kgrow [u, d]

lemma off_detune (i) (d : i ≠ c) : 1 ≲ₖ[haze] h.D i := by
  kgrow [h.gap_bound hc i, h.carrier_gap i c d]

lemma off_minor (i) (d : minor i ≠ c) (s) :
    (h.a (minor i, s)).abs ≺ₖ[haze] h.size := by
  have r := h.minor_gap i c d.symm
  rw [← neg_sub] at r
  kgrow [h.detuned (minor i, s), r, h.gap_bound hc (minor i), h.pos]

/-- Gain on every slot off the nearest carrier, by detuning or
(by isotropy) even if bounded exchange is important. -/
lemma off_quiet (i : Slot) (d : i.1 ≠ c) : h.Quiet i := by
  unfold Quiet
  by_cases low : k ≲ₖ[haze] 1
  · by_cases g : ∃ j, minor j = c
    · obtain ⟨j, rfl⟩ := g
      kgrow [h.minor_gap j i.1 d, h.gap_bound hc i.1, h.detuned i, h.far, me_size i.1, h.pos]
    have m j := h.off_minor hc j (fun e => g ⟨j, e⟩)
    kgrow [h.classical_small low m i, h.far, me_size i.1]
  have big : 1 ≺ₖ[haze] k := low
  kgrow [big, h.detuned i, h.off_detune hc i.1 d, me_size i.1, h.pos]

lemma quiet (i) : h.Quiet i := by
  by_cases e : i.1 = c
  · subst c
    unfold Quiet
    kgrow [h.step i (h.off_quiet hc), h.D_low i.1]
  exact h.off_quiet hc i e

lemma off_small : ∀ i : Slot, i.1 ≠ c → (h.a i).abs ≺ₖ[haze] h.size := by
  rintro ⟨j, s⟩
  induction j using carrier_cases with
  | maj j =>
    intro d
    kgrow [me_major j, h.step (major j, s) (fun i _ => h.quiet hc i), h.off_detune hc (major j) d]
  | min j => exact fun d => h.off_minor hc j d s

/-! ## Close by energy -/

lemma work_small (i) : (h.work i).abs ≺ₖ[haze] h.size ^ 2 := by
  rw [work, net, Finset.mul_sum]
  refine csum_strict (by kgrow [h.pos]) fun j _ => ?_
  rcases h.link_bound i j with r|⟨d, r⟩
  · kgrow [r, h.pos, h.shield_bound i, h.shield_bound j]
  by_cases e : i.1 = c
  · subst c; kgrow [r, h.k_bound i, h.off_small hc j d, me_size j.1]
  · kgrow [r, h.k_bound j, h.off_small hc i e, me_size i.1]

/-- Off-center, one ground coefficient is already small and
the other absorbs the speed difference. -/
lemma swing_small (i) : (h.swing (rate k c) i).abs ≺ₖ[haze] h.size ^ 2 := by
  unfold swing
  by_cases e : i.1 = c
  · rw [e, sub_self, zero_smul]; kgrow [h.pos]
  kgrow [h.off_small hc i e, h.D_mate i, h.gap_bound hc i.1]

lemma total_small : h.E ^ 2 + ∑ i, h.energy i ≺ₖ[haze] h.size ^ 2 := by
  have s := csum_strict (pow_ne_zero 2 h.pos.ne')
    (fun i (_ : i ∈ Finset.univ) => h.swing_small hc i)
  have w := csum_strict (pow_ne_zero 2 h.pos.ne')
    (fun i (_ : i ∈ Finset.univ) => h.work_small hc i)
  kgrow [s, w, h.energy_eq (rate k c), h.high, stride_all h.hk, h.trans, h.E_bound,
    rate_price h.hk c]

/-- The energy is a sum of nonnegative terms. Its gain gives
the remaining gains for the terms of `size`. -/
lemma contradiction : False := by
  have f := h.total_small hc
  have nn i : 0 ≤ h.energy i := by
    unfold energy positive
    kgrow [((camber_rule h.hk i.1).2 h.ne).1]
  have n : 0 ≤ ∑ i, h.energy i := Finset.sum_nonneg fun i _ => nn i
  have t : h.size ≺ₖ[haze] h.size := by
    conv_lhs => rw [size]
    refine KStrict.add (by kgrow [f, n]) (sum_strict h.pos.ne' fun i _ => ?_)
    have l : h.energy i ≺ₖ[haze] h.size ^ 2 := by
      kgrow [f, n, nn i, Finset.single_le_sum (fun j _ => nn j) (Finset.mem_univ i)]
    unfold energy at l
    have q := h.quiet hc i
    unfold Quiet at q
    unfold shield
    kgrow [l, h.positive_size i, q]
  exact t (by kgrow [])

omit hc

theorem impossible : False := by
  obtain ⟨c, _, g⟩ := Finset.exists_min_image Finset.univ h.D Finset.univ_nonempty
  exact h.contradiction (c := c) (fun i => g i (Finset.mem_univ _))

end Mode
end

/-!
## The track chart

Our columns (R, Q) give a frame for the ground space.
To make the graph construction well-conditioned, we normalize
to constant signature by multiplying all columns by the same small
factor.
-/

section

open ZoomCalc Pack WGeo Mem Fan Pins
open scoped ComplexConjugate Matrix House

variable [Request] [Design] [Book] [Block] [Loom] [Prime] [Rotor] [Through] [UniformPair] [House]

def col (k : K) (b : Bool) (i : Slot) : pins.V := post k b i.1 i.2

lemma col_sig {k} (hk : GoodK k) (b i j) :
    (col k b i).ip (J (col k b j)) =
      if mate i = j then (((stride k)⁻¹ : K) : KC) else 0 := by
  rw [col, col, signature hk]
  rcases i with ⟨i, _|_⟩ <;> rcases j with ⟨j, _|_⟩ <;> simp [mate]

lemma col_thin {k} (hk : GoodK k) (b i) : Thin (col k b i) := by
  rcases i with ⟨i, _|_⟩
  · exact (cast_R hk b i).thin hk
  · exact ((cast_P hk b i).thin hk).ksmul _

lemma col_entry {k} (hk : GoodK k) (ne : k ≠ 0) (b i j) :
    entry k b (col k b j) (col k b i) =
      (if i = j then (positive k i : KC) else 0) +
      (if mate i = j then (rate k i.1 : KC) else 0) + link k b i j := by
  rw [col, col, post_post hk, link]
  rcases i with ⟨i, s⟩
  rcases j with ⟨j, t⟩
  by_cases e : i = j
  · subst j; cases s <;> cases t <;> simp [mate, postDir, positive, ne]
  simp [mate, postDir, e, Ne.symm e]

def rootStep (k : K) : K := K.sqrt |stride k|

def frameCol (k : K) (b : Bool) (i : Slot) : pins.V := rootStep k • col k b i

structure Run (k u : K) : Prop where
  hk : GoodK k
  far : 1 < |k|
  time : u * plank ≲ₖ[haze] 1

namespace Run

variable {k u : K} (h : Run k u)
include h

lemma good (b) : (band 0 u k b).Good :=
  FanTheory.good .zero (by kgrow [h.time, plank_price]) h.hk b

lemma gram_formula (b i j) :
    (band 0 u k b).gram (frameCol k b) i j =
      if mate i = j then ((|stride k| * (stride k)⁻¹ : K) : KC) else 0 := by
  change (frameCol ..).ip (J (frameCol ..)) = _
  rw [frameCol, frameCol, J_scale, V.ksmul_ip, V.ip_ksmul, col_sig h.hk, rootStep]
  split <;> kring [K.sq_sqrt (abs_nonneg (stride k))]

lemma gram_square (b) :
    let g := (band 0 u k b).gram (frameCol k b)
    g * g = 1 := by
  dsimp only
  ext i j : 1
  rw [Matrix.mul_apply, Finset.sum_eq_single (mate i)]
  · rw [h.gram_formula, h.gram_formula, mate_mate, ite_eq_left rfl, Matrix.one_apply]
    split <;> kring [stride_ne k, sq_abs (stride k)]
  · intro j _ d
    rw [h.gram_formula, ite_eq_right (Ne.symm d), zero_mul]
  · exact fun d => False.elim (d (Finset.mem_univ _))

lemma gram_price (b) : Price 0 ((band 0 u k b).gram (frameCol k b)) := by
  refine price_matrix_iff.mpr fun i j => ?_
  rw [h.gram_formula]
  split <;> kgrow [stride_ne k]

omit [Book] [Loom] [Prime] [Rotor] [Through] [UniformPair] [House] in
lemma step_high : High 0 (rootStep k) := by
  unfold rootStep; kgrow [stride_all h.hk]

lemma frame_price (b i) : Price (-10) (frameCol k b i) := by
  have d : Price (-2) ((stride k)⁻¹) := by
    rw [stride]; split
    · kgrow [plank_price]
    · rw [step]; kgrow [plank_price, h.far]
  rw [← V.price_size_iff, V.size_def, frameCol, V.ksmul_ip, V.ip_ksmul]
  rcases i with ⟨i, _|_⟩
  · simp [col, post, ip_R h.hk]
    kgrow [h.step_high]
  · simp [col, post, Q, V.ksmul_ip, V.ip_ksmul, ip_P h.hk]
    kgrow [d, h.step_high]

lemma col_price (b i j) : Price 0 (entry k b (col k b i) (col k b j)) := by
  rw [col, col, post_post h.hk]
  have p := postDir_price h.hk i.1 j.1 i.2 j.2
  rcases postEx_shield h.hk h.far b i.1 j.1 i.2 j.2 with r|⟨_, r⟩
  · kgrow [r, p, shield_size h.hk h.far i.1 i.2, shield_size h.hk h.far j.1 j.2]
  · kgrow [r, p, h.far, me_size i.1, me_size j.1]

lemma center (b) : (band 0 u k b).Center (frameCol k b) where
  narrow i := (col_thin h.hk b i).ksmul _
  price := h.frame_price b
  det := Matrix.det_ne_zero_of_left_inverse (h.gram_square b)
  gram_price := h.gram_price b
  inverse := by rw [Matrix.inv_eq_left_inv (h.gram_square b)]; exact h.gram_price b
  high := by
    refine high_matrix_iff.mpr fun i j => ?_
    change High 0 (entry k b (frameCol k b j) (frameCol k b i))
    rw [frameCol, frameCol, test_scale, entry_scale h.hk]
    kgrow [h.col_price b j i, h.step_high]

omit h

def test (k : K) (b : Bool) (i : Slot) : pins.V :=
  if i.2 then P k b i.1 else R k b i.1

omit [Through] [UniformPair] [House] in
lemma trans {b v} (e : pins.row (test k b) v = 0) : Trans k b v :=
  fun i => ⟨congrFun e (i, false), congrFun e (i, true)⟩

include h

lemma J_orth {b v} (tx : Trans k b v) (i) : v.ip (J (col k b i)) = 0 := by
  rw [← V.conj_ip]
  rcases i with ⟨i, _|_⟩ <;>
    simp [col, post, Q, J_scale, J_R, J_P h.hk, V.ksmul_ip, (tx i).1, (tx i).2]

lemma tests (b) : (band 0 u k b).Tests (frameCol k b) (test k b) where
  center := h.center b
  narrow
    | (i, false) => (cast_R h.hk b i).thin h.hk
    | (i, true) => (cast_P h.hk b i).thin h.hk
  test v e hv pv := by
    have tx := trans e
    refine ⟨?_, fun i => ?_, fun i => ?_⟩
    · obtain ⟨r, s⟩ := negative_far h.hk h.far hv tx
      change (entry k b v v).re < 0 ∧ Low 0 (entry k b v v).re
      have p : ExactPrice 0 v.size := by zprice [pv, V.valZ_size v]
      kgrow [r, s, p, thermal h.hk b v]
    · change Price _ (v.ip (J _)); rw [frameCol, J_scale, V.ip_ksmul, h.J_orth tx]; kgrow []
    · change High _ (entry k b _ v)
      rw [frameCol, entry_scale h.hk, ← entry_flip h.hk, col]
      kgrow [cross_price h.hk hv tx pv.price i.1 i.2, h.step_high]

/-! ## Extracting a Mode -/

omit [Book] [Loom] [Prime] [Rotor] [Through] [UniformPair] [House] in
lemma ne : k ≠ 0 := by kgrow [h.far]

lemma ground_action (b a i) :
    entry k b (pins.frame (col k b) a) (col k b i) =
      positive k i • a i + rate k i.1 • a (mate i) + net k b a i := by
  have Hh : Herm (H 0 k b) := (h.good b).herm
  calc
    _ = ∑ j, entry k b (col k b j) (col k b i) * a j := by
      rw [entry, Hh.map_frame, frame_def, V.ip_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [V.ip_smul, mul_comm]; rfl
    _ = _ := by
      simp only [col_entry h.hk h.ne, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, net]
      kring +merge

variable {b : Bool} [Speed]

/-- Extract the mode data from the full pencil eigen-equation
and the decomposition into ground columns plus transverse.
We get a contradiction. -/
lemma exclude {x v : pins.V} {a z}
    (hx : x ≠ 0) (hv : Thin v) (tx : Trans k b v)
    (split : pins.frame (col k b) a + v = x)
    (eig : H 0 k b x = (stride k • z) • J x)
    (iso : x.ip (J x) = 0)
    (high : High 0 (stride k • z))
    (growth : |k|⁻¹ ≲ₖ[haze] (z : KC).im) : False := by
  let signature := quad J v
  have JH : Herm J := (h.good b).J
  have JT : v.ip (J x) = signature := by
    rw [← split, JH.map_add, V.ip_add, JH.map_frame, frame_def, V.ip_sum]
    simp_rw [V.ip_smul, h.J_orth tx, mul_zero, Finset.sum_const_zero, zero_add]
    exact JH.real v
  have JC (i) : (col k b i).ip (J x) = (stride k)⁻¹ • a (mate i) := by
    have zero : (col k b i).ip (J v) = 0 := by rw [← JH.conj_ip, h.J_orth tx, map_zero]
    rw [← split, JH.map_add, V.ip_add, zero, add_zero, JH.map_frame, frame_def, V.ip_sum]
    simp only [V.ip_smul, col_sig h.hk, mul_ite, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    kring
  have eigen (y) : entry k b x y = (stride k • z) * y.ip (J x) := by
    rw [entry, eig, V.ip_smul]
  let E := K.sqrt (-(entry k b v v).re)
  obtain ⟨n, d⟩ := negative_far h.hk h.far hv tx
  have esq : E ^ 2 = -(entry k b v v).re := K.sq_sqrt (neg_nonneg.mpr n)
  have et : v.size ^ 2 ≲ₖ[thin] E ^ 2 := by kgrow [thermal h.hk b v, d, esq]
  have expand (y) : x.ip y = (∑ i, conj (a i) * (col k b i).ip y) + v.ip y := by
    rw [← split, V.add_ip, frame_ip]; rfl
  refine Mode.impossible (k := k) (b := b)
    { hk := h.hk
      far := h.far
      z := z
      a := a
      E := E
      signature := signature
      pair i := entry k b v (col k b i)
      high := high
      growth := growth
      nonneg := K.sqrt_nonneg _
      nonzero := ?_
      trans := ?_
      mixed := ?_
      row := ?_
      flux := ?_
      isotropic := ?_ }
  · by_cases az : a = 0
    · left
      rw [az, frame_zero, zero_add] at split
      have nv := (V.size_eq_zero v).not.mpr (show v ≠ 0 from split.symm ▸ hx)
      kgrow [nv, et]
    exact .inr az
  · unfold signature quad
    have j : (J v).size = v.size := (h.good b).J_size v
    kgrow [v.cs (J v), j, et]
  · intro i; rw [col]; kgrow [cross h.hk hv tx i.1 i.2, you_sq i.1, d, esq]
  · intro i
    have r := eigen (col k b i)
    rw [JC, ← split, entry_add h.hk, h.ground_action] at r
    kring [r, stride_ne k]
  · have f : conj (entry k b x v) =
        (∑ i, conj (a i) * entry k b v (col k b i)) + entry k b v v := by
      rw [entry_flip h.hk]; exact expand _
    rw [eigen, JT] at f
    have r : entry k b v v = (entry k b v v).re := (h.good b).herm.real v
    kring +merge [f, r, esq]
  · have g (i) : conj (a i) * (col k b i).ip (J x) =
        (stride k)⁻¹ • (conj (a i) * a (mate i)) := by rw [JC]; kring
    rw [expand, JT] at iso
    simp_rw [g, ← Finset.smul_sum] at iso
    kring +merge [iso, stride_ne k]

omit h [Loom] [Prime] [Rotor] [Through] [UniformPair] [House] [Speed] in
lemma eigen_high {A : Matrix Slot Slot KC} (hA : High 0 A) {e : KC} {y}
    (hy : y ≠ 0) (eqn : A *ᵥ y = e • y) : High 0 e := by
  zprice [hA, hy, eqn, valZ_smul e y]

omit [Speed] [Loom] [Prime] [Rotor] [Through] [UniformPair] [House] in
lemma mode_speed {A : Matrix Slot Slot KC} (hA : High 0 A)
    {l : KC} (hl : 0.898 < |l.re|) {y} (hy : y ≠ 0)
    (eig : ((KC.I * u) • A) *ᵥ y = l • y) :
    ∃ z : KC, A *ᵥ y = (stride k • z) • y ∧
      High 0 (stride k • z) ∧ |k|⁻¹ ≲ₖ[haze] z.im := by
  rw [Matrix.smul_mulVec] at eig
  have n : KC.I * u ≠ 0 := by
    intro r
    rw [r, zero_smul] at eig
    exact (smul_ne_zero (show l ≠ 0 by kgrow [hl]) hy) eig.symm
  let z := (stride k)⁻¹ • (l / (KC.I * u))
  have f : KC.I * u * (stride k • z) = l := by
    unfold z; kring [stride_ne k, n]
  have e : A *ᵥ y = (stride k • z) • y :=
    smul_right_injective _ n (by beta_reduce; rw [eig, ← mul_smul, f])
  refine ⟨z, e, eigen_high hA hy e, ?_⟩
  have r : l.re = - (u * stride k * z.im) := by rw [← f]; kring
  rw [stride, ite_eq_right h.ne, step] at r
  kgrow [hl, r, h.time]

/-- Any violation of the growth bound on the exact invariant
graph produces the data ruled out in `exclude`. -/
lemma safe {proj f}
    (chart : (band 0 u k b).Fits ⟨frameCol k b, proj⟩)
    (test : ∀ v, proj v = v ↔ pins.row (test k b) v = 0)
    (graph : (band 0 u k b).Graph ⟨frameCol k b, proj⟩ f) :
    (band 0 u k b).Safe f := by
  intro l y hy eig
  refine le_of_not_gt fun hl => ?_
  obtain ⟨z, d, high, growth⟩ := h.mode_speed graph.high hl hy eig
  have good := h.good b
  let x := pins.frame f.z y
  have hx : x ≠ 0 := by
    rw [← frame_zero f.z]
    exact (graph.center.injective good).ne hy
  have tx : Thin x := Supported.frame graph.center.narrow _
  have eqn := graph.eqn good y
  rw [d, frame_smul, good.J.map_smul] at eqn
  have iso := (good.null (by kgrow [hl]) (graph.eigen good eig)).1
  obtain ⟨t, v, ex, split⟩ := chart.span x
  let a i := t i * (rootStep k : KC)
  have g : pins.frame (frameCol k b) t = pins.frame (col k b) a := by
    simp only [frame_def, frameCol, V.ksmul, a, mul_smul]
  change pins.frame (frameCol k b) t + v = x at split
  rw [g] at split
  refine h.exclude hx ?_ (trans ((test v).mp ex)) split eqn iso high growth
  have hv := tx.sub (Supported.frame (col_thin h.hk b) a)
  rw [← split, add_sub_cancel_left] at hv
  exact hv

lemma stable [TrackTheory] (b r) (hr : 10 ^ 6 * (book.n + 1 : ℝ) ≤ r) :
    (band 0 u k b).Stable r := by
  have good := h.good b
  obtain ⟨_, chart, test⟩ := TrackTheory.chart good (h.tests b)
  obtain ⟨_, graph, _⟩ := TrackTheory.graph good chart
  refine TrackTheory.stable good chart graph (h.safe chart test graph) ?_
  apply le_trans _ hr
  simp [Slot, Side, Chamber]
  linarith [Nat.cast_nonneg (α := ℝ) book.n]

end Run

theorem makeTheory [Speed] [TrackTheory] : ShiftTheory where
  stable {L _ _} _ hu hk far b r hr := by
    simp only [band, FanTheory.H_detune L hk far b]
    exact Run.stable ⟨hk, far, hu⟩ b r hr

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Wave.WStable.Pale.Shift.makeTheory

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable.Pale.Shift

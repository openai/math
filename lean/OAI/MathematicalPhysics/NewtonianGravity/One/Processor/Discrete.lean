module

public import OAI.MathematicalPhysics.NewtonianGravity.One.Processor.Device
import OAI.MathematicalPhysics.NewtonianGravity.One.Processor.Pattern
import OAI.MathematicalPhysics.NewtonianGravity.One.Late
import OAI.MathematicalPhysics.NewtonianGravity.NC.LateArith
import OAI.MathematicalPhysics.NewtonianGravity.Est

/-!
# Discrete processing

Proves `DiscreteTheorem`, assuming `CompileTheorem`. See `discrete`.
-/

noncomputable section

/-!
## Register layouts

§O. The last coordinate provides space for

* scratch (already accounted for in the compile theorem)
* a discrete node field, of n bits, once we shorten the last coordinate.

For the codec transformation, first split the node off and then
change units to normalize coordinates. There the node will be viewed as
a register in its own right. This all-register layout is for performing the
stretch — and now errors tiny w.r.t. the slack scale suffice.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.One.Processor

open Filter Three
open NC (Late Free Cheap)
open scoped Topology

variable {κ α ι : Type} {D : Dim} {S : Late κ α}

/-! ### Codec scales -/

def aperture (e : α → Codec D) (i : Axis D.d) := fun x => (e x).h i

def pitch (e : α → Codec D) := fun x => (e x).r

def anchor (e : α → Codec D) := fun x => (e x).p

namespace Codec.Good

variable {e : α → Codec D} {a : α → ℝ} (h : Good S a e)
include h

lemma aperture_pos (i) : ∀ᶠ x in S.l, 0 < aperture e i x :=
  h.pos_h.mono fun _ h => h i

lemma aperture_cheap (i) : Cheap S (aperture e i) :=
  h.cheap_h.apply i

lemma aperture_tiny (i) : Tiny S.l a (aperture e i) :=
  h.tiny_h.apply i

lemma aperture_inv (i) : Moderate S.l S.L (aperture e i)⁻¹ :=
  h.moderate_h_inv.apply i

lemma aperture_cheap_inv (i) : Cheap S (aperture e i)⁻¹ :=
  cheap_inv_pos (h.aperture_cheap i) (h.aperture_pos i) (h.aperture_inv i)

lemma pitch_cheap_inv (ha : Subscale S.l a S.L) : Cheap S (pitch e)⁻¹ :=
  cheap_inv_pos h.cheap_r h.pos_r (h.tiny_r_inv.moderate.scale ha)

end Codec.Good

/-! ### Layout with no tag -/

def blank : Slot := ⟨0, 0⟩

lemma blank_read (t) : blank.read t = 0 := by
  exact BitVec.toInt_zero_length _

def plain (regs : ι → Register α) : Layout α ι :=
  ⟨regs, fun _ => blank, 0⟩

lemma plain_valid {w a} {regs : ι → Register α}
    (hv : ∀ i, (regs i).Valid S w a)
    (hd : ∀ i j, i ≠ j →
      ∀ᶠ x in S.l, Disjoint ((regs i).slot x).range ((regs j).slot x).range)
    (hs : Subscale S.l a S.L) :
    (plain regs).Valid S w a where
  reg := hv
  spare := ⟨Eventually.of_forall fun _ => Nat.zero_le _, .const _, .const _⟩
  apart := fun hn => hd _ _ hn
  apart_spare _ := Eventually.of_forall fun _ =>
    Set.disjoint_left.mpr fun _ _ h => (Nat.not_lt_zero _) h.2
  scale := hs

namespace Task

variable (T : Task D S)

/-- Virtual units. Scratch cost already deducted from width. -/
def full (i : Axis D.d) : Register α :=
  ⟨fun x => T.slot x i, fun x => (T.board x).mesh⟩

/-- Shorten last slot. -/
def short (i : Axis D.d) : Register α :=
  { T.full i with
    slot := fun x => ⟨(T.slot x i).start,
      (T.slot x i).len - (if i = Codec.last D then S.n x else 0)⟩ }

def nodeSlot (x : α) : Slot :=
  ⟨((T.short (Codec.last D)).slot x).stop, S.n x⟩

section
variable (e : α → Codec D)

def normal (i : Axis D.d) : Register α :=
  { T.short i with unit := (aperture e i)⁻¹ * (T.short i).unit }

def node : Register α := ⟨T.nodeSlot, (pitch e)⁻¹⟩

/-- Normalized axes; node field is a tag. -/
def tagged (k : α → ℤ) : Layout α (Axis D.d) :=
  ⟨T.normal e, T.nodeSlot, k⟩

/-- All registers including node. -/
def wide : Layout α (Option (Axis D.d)) :=
  plain (fun i => i.elim (T.node e) (T.normal e))

end

/-- Virtual units, shortened; node field is a tag. -/
def split (k : α → ℤ) : Layout α (Axis D.d) := ⟨T.short, T.nodeSlot, k⟩

/-! ### Addresses -/

lemma slot_valid (i) : Slot.Valid S T.width (fun x => T.slot x i) where
  fits := Eventually.of_forall fun x => T.stop_le_width x i
  start := by simp only [start_eq]; nc [T.free_depth]
  len := by
    dsimp only [slot]
    split
    · nc [T.free_depth, T.free_scratch]
    · exact T.free_depth

lemma short_le (i x) : ((T.short i).slot x).stop ≤ (T.slot x i).stop :=
  add_le_add (show (T.slot x i).start ≤ _ from le_rfl) (Nat.sub_le _ _)

lemma short_sub (i x) : ((T.short i).slot x).range ⊆ (T.slot x i).range :=
  fun _ h => ⟨h.1, h.2.trans_le (T.short_le ..)⟩

lemma short_slot_valid (i) : Slot.Valid S T.width (T.short i).slot where
  fits := Eventually.of_forall fun _ => (T.short_le ..).trans (T.stop_le_width ..)
  start := (T.slot_valid i).start
  len := by dsimp only [short]; split <;> nc [(T.slot_valid i).len]

lemma short_disjoint (x) {i j} (h : i ≠ j) :
    Disjoint ((T.short i).slot x).range ((T.short j).slot x).range :=
  (T.slots_disjoint x h).mono (T.short_sub ..) (T.short_sub ..)

lemma node_disjoint (x i) : Disjoint ((T.short i).slot x).range (T.nodeSlot x).range := by
  have h : ((T.short i).slot x).stop ≤ (T.nodeSlot x).start := by
    by_cases he : i = Codec.last D
    · subst i; exact le_rfl
    · exact ((T.short_le ..).trans (T.stop_le_last x he)).trans (Nat.le_add_right ..)
  exact Set.disjoint_left.mpr fun _ ha hb => ha.2.not_ge (h.trans hb.1)

lemma split_len : ∀ᶠ x in S.l,
    ((T.short (Codec.last D)).slot x).len + S.n x = (T.slot x (Codec.last D)).len := by
  refine T.eventually_deep.mono fun x hx => ?_
  dsimp only [short]
  rw [ite_eq_left rfl, slot_last_len]
  omega

lemma parts : ∀ᶠ x in S.l,
    (T.slot x (Codec.last D)).Parts ((T.short (Codec.last D)).slot x) (T.nodeSlot x) :=
  T.split_len.mono fun _ h => ⟨congrArg (Slot.mk _) h.symm, rfl⟩

lemma node_slot_valid : Slot.Valid S T.width T.nodeSlot where
  fits := T.split_len.mono fun x h => by
    rw [← T.slot_last_stop x]
    dsimp only [Slot.stop, nodeSlot]
    rw [add_assoc, h]
    exact le_rfl
  start := by
    dsimp only [nodeSlot, Slot.stop]
    have v := T.short_slot_valid (Codec.last D)
    nc [v.start, v.len]
  len := .n

lemma short_eq {i} (h : i ≠ Codec.last D) : T.short i = T.full i := by
  simp only [short, ite_eq_right h, Nat.sub_zero]
  rfl

/-! ### Full calibration: scratch headroom -/

def cost (x : α) : ℝ := 2 ^ T.scratch x

lemma cost_le (x) : T.cost x ≤ Codec.headroom S x * 2 := by
  rw [Codec.headroom, Late.L, ← Real.rpow_natCast, ← Real.rpow_mul zero_le_two,
    mul_comm (S.n x : ℝ), cost, ← Real.rpow_natCast, ← Real.rpow_add_one (by est : (2:ℝ) ≠ 0)]
  apply Real.rpow_le_rpow_of_exponent_le one_le_two
  rw [T.rate]
  exact (Nat.ceil_lt_add_one (mul_nonneg ((T.knobs _).lo_pos _).le (Nat.cast_nonneg _))).le

lemma one_le_cost (x) : 1 ≤ T.cost x := one_le_pow₀ one_le_two

lemma cost_moderate : Moderate S.l T.a T.cost :=
  (T.headroom.mul (.const 2)).of_le (Eventually.of_forall fun x =>
    (Real.norm_of_nonneg (zero_le_one.trans (T.one_le_cost x))).trans_le (T.cost_le x))

lemma cost_cheap : Cheap S T.cost := by
  have hn : S.Poly T.scratch := Late.Poly.n.mono (Eventually.of_forall T.scratch_le)
  have hp : Free S (fun x => (2:ℕ) ^ T.scratch x) := by nc [T.free_scratch]
  have hm := late_moderate_iff.mpr (T.cost_moderate.scale T.subscale)
  unfold cost at hm ⊢
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using
    (Cheap.natCast (K := ℝ) hp (by simpa only [Nat.cast_pow, Nat.cast_ofNat] using hm))

lemma full_span (i) : (T.full i).span = if i = Codec.last D then T.cost⁻¹ else 1 := by
  funext x
  change 1 / (2:ℝ) ^ (T.board x).depth * 2 ^ (T.slot x i).len = _
  dsimp only [slot]
  split
  · rw [pow_sub₀ _ (by est) (T.scratch_le_depth _), one_div, ← mul_assoc,
      inv_mul_cancel₀ (by positivity), one_mul]
    rfl
  · rw [one_div, inv_mul_cancel₀ (by positivity)]
    rfl

lemma full_gain (i) : (T.full i).gain = if i = Codec.last D then T.cost else 1 := by
  rw [Register.gain, full_span]
  split
  · rw [inv_inv]
  · rw [inv_one]

lemma full_moderate (i) : Moderate S.l T.a (T.full i).gain := by
  rw [full_gain]
  split
  · exact T.cost_moderate
  · exact Moderate.const _

lemma full_gain_le (i x) : ‖(T.full i).gain x‖ ≤ Codec.headroom S x * 2 := by
  apply le_trans _ (T.cost_le x)
  rw [full_gain]
  split
  · exact (Real.norm_of_nonneg (zero_le_one.trans (T.one_le_cost x))).le
  · rw [Pi.one_apply, norm_one]; exact T.one_le_cost x

private lemma cheap_inv_one {x : α → ℝ} (hx : Cheap S x) (hone : ∀ i, 1 ≤ x i) :
    Cheap S x⁻¹ :=
  hx.inv ((Late.Safe.const zero_lt_one).mono
    (Eventually.of_forall fun i => (hone i).trans (le_abs_self _)))

lemma full_valid (i) : (T.full i).Valid S T.width S.L where
  slot := T.slot_valid i
  pos := Eventually.of_forall fun _ => Grid.mesh_pos _
  cheap_span := by
    rw [full_span]
    split
    · exact cheap_inv_one T.cost_cheap T.one_le_cost
    · exact Cheap.one
  tiny_unit := T.tiny_mesh
  moderate_gain := (T.full_moderate i).scale T.subscale

lemma plain_full_valid : (plain T.full).Valid S T.width S.L :=
  plain_valid T.full_valid (fun _ _ h => Eventually.of_forall fun _ => T.slots_disjoint _ h)
    (.refl ..)

/-! ### Short and normalized calibration -/

lemma short_span :
    (T.short (Codec.last D)).span =ᶠ[S.l] (T.full (Codec.last D)).span * S.L⁻¹ := by
  refine T.split_len.mono fun x h => ?_
  dsimp only [Register.span, full, Late.L, Pi.mul_apply, Pi.inv_apply]
  rw [← h, pow_add, ← mul_assoc, mul_inv_cancel_right₀ (by positivity)]
  rfl

lemma short_gain :
    (T.short (Codec.last D)).gain =ᶠ[S.l] (T.full (Codec.last D)).gain * S.L := by
  refine T.short_span.mono fun x h => ?_
  dsimp only [Register.gain, Pi.mul_apply, Pi.inv_apply]
  rw [h, Pi.mul_apply, mul_inv, Pi.inv_apply, inv_inv]

lemma short_valid (i) : (T.short i).Valid S T.width S.L := by
  by_cases hi : i = Codec.last D
  · subst i
    have h := T.full_valid (Codec.last D)
    exact
      { slot := T.short_slot_valid _
        pos := h.pos
        cheap_span := (h.cheap_span.mul (cheap_inv_one Cheap.L S.one_le_L)).congr T.short_span.symm
        tiny_unit := h.tiny_unit
        moderate_gain := (h.moderate_gain.mul Moderate.self).congr T.short_gain.symm }
  · rw [T.short_eq hi]
    exact T.full_valid i

lemma split_valid (k) : (T.split k).Valid S T.width S.L where
  reg := T.short_valid
  spare := T.node_slot_valid
  apart h := Eventually.of_forall fun _ => T.short_disjoint _ h
  apart_spare i := Eventually.of_forall fun _ => T.node_disjoint _ i
  scale := .refl ..

variable {e : α → Codec D} (he : Codec.Good S T.a e)

lemma normal_span (i) :
    (T.normal e i).span = (aperture e i)⁻¹ * (T.short i).span :=
  funext fun _ => mul_assoc ..

include he

lemma normal_gain (i) : Tiny S.l T.a (T.normal e i).gain := by
  rw [Register.gain, normal_span, mul_inv, inv_inv]
  change Tiny _ _ (_ * (T.short i).gain)
  by_cases hi : i = Codec.last D
  · subst i
    refine (he.tiny_last.mul (T.full_moderate (Codec.last D))).congr
      (T.short_gain.mono fun x hx => ?_)
    rw [Pi.mul_apply, hx, Pi.mul_apply]
    exact (mul_assoc _ _ _).trans (congrArg _ (mul_comm ..))
  · rw [T.short_eq hi]
    exact (he.aperture_tiny i).mul (T.full_moderate i)

lemma normal_valid (i) : (T.normal e i).Valid S T.width S.L where
  slot := T.short_slot_valid i
  pos := ((he.aperture_pos i).and (T.short_valid i).pos).mono fun _ h =>
    mul_pos (inv_pos.mpr h.1) h.2
  cheap_span := by
    rw [normal_span]
    exact (he.aperture_cheap_inv i).mul (T.short_valid i).cheap_span
  tiny_unit := (he.aperture_inv i).mul_tiny T.tiny_mesh
  moderate_gain := (T.normal_gain he i).moderate.scale T.subscale

lemma tagged_valid (k) : (T.tagged e k).Valid S T.width S.L :=
  { T.split_valid k with reg := T.normal_valid he }

omit he in
lemma node_gain : (T.node e).gain = pitch e / S.L := by
  change ((pitch e)⁻¹ * S.L)⁻¹ = _
  rw [mul_inv, inv_inv, div_eq_mul_inv]

lemma node_tiny : Tiny S.l T.a (T.node e).gain := by
  rw [node_gain]
  exact he.tiny_r_div

lemma node_valid : (T.node e).Valid S T.width T.a where
  slot := T.node_slot_valid
  pos := he.pos_r.mono fun _ h => inv_pos.mpr h
  cheap_span := (he.pitch_cheap_inv T.subscale).mul Cheap.L
  tiny_unit := he.tiny_r_inv
  moderate_gain := (T.node_tiny he).moderate

lemma wide_tiny (i) : Tiny S.l T.a ((T.wide e).reg i).gain := by
  cases i
  · exact T.node_tiny he
  · exact T.normal_gain he _

lemma wide_valid : (T.wide e).Valid S T.width T.a := by
  refine plain_valid ?_ ?_ T.subscale
  · rintro (_ | i)
    · exact T.node_valid he
    · have h := T.normal_valid he i
      exact { h with
        tiny_unit := h.tiny_unit.scale T.subscale
        moderate_gain := (T.normal_gain he i).moderate }
  · rintro (_ | i) (_ | j) hn
    · contradiction
    · exact Eventually.of_forall fun _ => (T.node_disjoint _ j).symm
    · exact Eventually.of_forall fun _ => T.node_disjoint _ i
    · exact Eventually.of_forall fun _ => T.short_disjoint _ (mt (congrArg some) hn)

lemma node_room {x} (hx : Moderate S.l T.a x) :
    (T.node e).Room S.l (x + anchor e * (pitch e)⁻¹) := by
  unfold Register.Room
  rw [mul_add]
  refine (((T.node_tiny he).mul hx).add
    (he.tiny_p_div.congr ?_)).tendsto
  rw [node_gain]
  refine he.pos_r.mono fun i hi => ?_
  dsimp only [anchor, pitch, Pi.div_apply, Pi.mul_apply, Pi.inv_apply]
  rw [div_mul_eq_mul_div, mul_left_comm, mul_inv_cancel₀ hi.ne', mul_one]

end Task

/-!
## The codec transformation

§O. On an inbound codec, starting from the decoded value in full layout:

* Translate and apply the inverse alignment.
* Using thick coordinates and the first thin coordinate, we can recover
  the integer node. So we can translate the *last* thin coordinate.
  The result fits a shortened register.
* Split off the high bits there to record the node.
* Translate remaining thin coordinates, then thick ones.
* Change units and apply a determinant ±1 matrix, yielding Y.

All are pattern *equivalences*, hence also sufficient to decode at an
outbound codec.
-/

private lemma Known.cheap {x} (hx : Known S S.L x) : Cheap S x :=
  let ⟨_, h, e⟩ := hx
  h.near (late_near_iff.mpr e)

lemma Task.node_scale (T : Task D S) (e : α → Codec D) k :
    (T.node e).scale k =
      (fun x => (e x).standard (k x)) + anchor e * (pitch e)⁻¹ := by
  funext x
  dsimp only [Register.scale, node, Codec.standard, anchor, pitch, Pi.add_apply,
    Pi.mul_apply, Pi.inv_apply]
  rw [div_eq_mul_inv, ← add_mul, sub_add_cancel, mul_comm]

/-- Codecs with their nodes and normalized data. -/
structure Batch (T : Task D S) where
  e : α → Codec D
  k : α → ℤ
  Y : α → D.Z
  good : Codec.Good S T.a e
  bd : Codec.Bounded S e k Y 2

namespace Batch

variable {T : Task D S} (b : Batch T)

def z i := fun x => (b.e x).decode (b.k x) (b.Y x) i

def y i := fun x => b.Y x i

def ticket := fun x => (b.e x).standard (b.k x)

lemma moderate_y (i) : Moderate S.l T.a (b.y i) :=
  (Moderate.of_bounded 2 (b.bd.mono fun _ h => h.2)).apply i

lemma moderate_ticket : Moderate S.l T.a b.ticket :=
  Moderate.of_bounded 2 (b.bd.mono fun _ h => h.1)

lemma fits : ∀ᶠ x in S.l, Fits (S.n x) (b.k x) := by
  have hr : (T.node b.e).Room S.l ((T.node b.e).scale b.k) := by
    rw [Task.node_scale]; exact T.node_room b.good b.moderate_ticket
  exact hr.fits (T.node_valid b.good) (by rw [sub_self]; exact Tiny.zero)

lemma reader_free : Free ((T.tagged b.e b.k).reader S) b.k := by
  have hs : ∀ᶠ x in S.l, (NC.code (b.k x)).size ≤ S.n x ^ 2 := by
    filter_upwards [b.fits, S.tendsto_n.eventually (eventually_ge_atTop 2)] with x hx hn
    refine (NC.size_code_int _).trans ((Nat.add_le_add_right (Nat.size_le.mpr
      (show (b.k x).natAbs < 2 ^ S.n x from ?_)) _).trans ?_)
    · unfold Fits at hx
      have : (2:ℤ)^S.n x = ((2^S.n x : ℕ) : ℤ) := by simp
      omega
    · rw [pow_two]
      exact le_trans (by omega) (Nat.mul_le_mul_left _ hn)
  exact tell_free hs

/-! ### The stages of normalization -/

def mixed (i) := fun x => ((b.e x).C (b.k x)).mulVec (b.Y x) i

def raw (i) := aperture b.e i * b.mixed i

def graph i := fun x => (b.e x).g (b.k x) (b.Y x) i

def shift i := fun x => (b.e x).c (b.k x) i

def aligned i := fun x => (b.e x).aligned (b.k x) (b.Y x) i

def exceptLast (i) := if i = Codec.last D then b.raw i else b.aligned i

def thick : Axis D.d → α → ℝ
  | .inl i => b.aligned (.inl i)
  | .inr i => b.raw (.inr i)

def rotated i := fun x => (b.e x).P.mulVec (fun j => b.aligned j x) i

lemma aligned_left (i) : b.aligned (.inl i) = b.raw (.inl i) + b.shift i := rfl
lemma aligned_right (i) : b.aligned (.inr i) = b.raw (.inr i) + b.graph i := rfl

lemma z_eq (i) : b.z i = (fun x => (b.e x).center i) + b.rotated i := rfl

lemma exceptLast_left (i) : b.exceptLast (.inl i) = b.aligned (.inl i) :=
  ite_eq_right (by unfold Codec.last; simp)

lemma exceptLast_last : b.exceptLast (Codec.last D) = b.raw (Codec.last D) :=
  ite_eq_left rfl

lemma atBatch : Codec.GoodAt S T.a b.e b.k b.Y := b.good.goodAt b.bd

/-! ### Room estimates -/

lemma moderate_mixed (i) : Moderate S.l T.a (b.mixed i) := by
  unfold mixed Matrix.mulVec dotProduct
  exact Moderate.sum fun j _ => (b.atBatch.moderate_C i j).mul (b.moderate_y j)

lemma tiny_raw (i) : Tiny S.l T.a (b.raw i) :=
  (b.good.aperture_tiny i).mul (b.moderate_mixed i)

lemma tiny_aligned (i) : Tiny S.l T.a (b.aligned i) := by
  cases i
  · rw [aligned_left]
    exact (b.tiny_raw _).add (b.atBatch.tiny_c.apply _)
  · rw [aligned_right]
    exact (b.tiny_raw _).add (b.atBatch.tiny_g.apply _)

lemma tiny_rotated (i) : Tiny S.l T.a (b.rotated i) := by
  unfold rotated Matrix.mulVec dotProduct
  exact Tiny.sum fun j _ => (b.good.moderate_P i j).mul_tiny (b.tiny_aligned j)

lemma full_room {x} (i) (hx : Tiny S.l T.a x) : (T.full i).Room S.l x :=
  ((T.full_moderate i).mul_tiny hx).tendsto

lemma room_rotated (i) : (T.full i).Room S.l (b.rotated i) :=
  full_room i (b.tiny_rotated i)

lemma room_z (i) : (T.full i).Room S.l (b.z i) := by
  unfold Register.Room
  rw [z_eq, mul_add]
  refine (zero_add (0:ℝ)) ▸ Tendsto.add ?_ (b.room_rotated i)
  have ht : Tendsto (fun x => ‖Codec.headroom S x • (b.e x).center‖ * 2) S.l (𝓝 0) := by
    simpa only [norm_zero, zero_mul] using (b.good.small_center.norm.mul_const 2)
  refine squeeze_zero_norm (fun x => ?_) ht
  rw [norm_smul, mul_right_comm, Pi.mul_apply, norm_mul]
  apply mul_le_mul_of_nonneg
  · exact (T.full_gain_le i x).trans
      (mul_le_mul_of_nonneg_right (le_abs_self _) zero_le_two)
  · exact norm_le_pi_norm _ i
  · exact norm_nonneg _
  · exact norm_nonneg _

lemma short_room_raw (i) : (T.short i).Room S.l (b.raw i) := by
  have h : Tiny S.l T.a ((aperture b.e i * (T.short i).gain) * b.mixed i) := by
    have ht := T.normal_gain b.good i
    rw [Register.gain, Task.normal_span, mul_inv, inv_inv] at ht
    exact ht.mul (b.moderate_mixed i)
  unfold Register.Room raw
  rw [← mul_assoc, mul_comm (T.short i).gain]
  exact h.tendsto

lemma short_room_except (i) : (T.short i).Room S.l (b.exceptLast i) := by
  unfold exceptLast
  split
  · exact b.short_room_raw i
  · rw [T.short_eq (by assumption)]
    exact full_room i (b.tiny_aligned i)

lemma short_room_thick (i) : (T.short i).Room S.l (b.thick i) := by
  cases i
  · simpa only [thick, exceptLast_left] using b.short_room_except (.inl _)
  · exact b.short_room_raw _

/-! ### Code access -/

lemma access (u) : Codec.Access (tell S u) b.e b.k b.Y :=
  b.atBatch.access _ _

lemma cheap_graph {u}
    (hq : ∀ j, Cheap (tell S u) (b.aligned (.inl j)))
    (hk : Free (tell S u) b.k) (i) :
    Cheap (tell S u) (b.graph i) :=
  ((b.access u).cheap_g hk (Cheap.pi hq)).apply i

lemma recover {u} (h : ∀ j ≠ Codec.last D, Known (tell S u) S.L (b.exceptLast j)) :
    Free (tell S u) b.k ∧ ∀ i, Cheap (tell S u) (b.graph i) := by
  have ha j hj : Cheap (tell S u) (b.aligned j) :=
    Known.cheap ((ite_eq_right hj : b.exceptLast j = _) ▸ h j hj)
  have hq j := ha (.inl j) (by unfold Codec.last; simp)
  have hk := (b.access u).recover (Cheap.pi hq) (ha (.inr 0) (by
    intro he
    have : 0 = D.d - 1 := congrArg Fin.val (Sum.inr.inj he)
    have := D.two_le
    omega))
  exact ⟨hk, b.cheap_graph hq hk⟩

/-! ### Pattern transformations -/

variable {d : Device S T.width}

lemma align :
    Pattern d S.L (plain T.full) b.z ↔ Pattern d S.L (plain T.full) b.aligned := by
  have h : Pattern d S.L (plain T.full) b.rotated ↔ Pattern d S.L (plain T.full) b.z := by
    refine Pattern.translate T.plain_full_valid Set.univ
      (fun _ hn => (hn trivial).elim)
      (fun i _ => b.room_rotated i) (fun i _ => b.room_z i) ?_
    intro u _ _ i _
    rw [z_eq, add_sub_cancel_right]
    exact Known.of_cheap ((b.good.cheap_center.apply i).lift (ext_tell S u))
  refine (Pattern.matrix T.plain_full_valid T.subscale
    (fun i j => (T.full_moderate i).mul_tiny (b.tiny_aligned j))
    (fun i => (b.tiny_aligned i).moderate)
    ?_ b.good.moderate_P
    (fun i j => (b.good.cheap_P i j).lift (ext_tell S _))
    (fun _ => Eventually.of_forall fun _ => rfl)
    |>.trans h).symm
  exact Tiny.zero.congr (b.good.det_P.mono fun _ hx => by simp only [hx, sub_self])

lemma last_move :
    Pattern d S.L (plain T.full) b.aligned ↔
      Pattern d S.L (plain T.full) b.exceptLast := by
  symm
  refine Pattern.translate_one T.plain_full_valid (Codec.last D)
    (fun _ hj => ite_eq_right hj) ?_ (full_room _ (b.tiny_aligned _)) ?_
  · rw [exceptLast_last]
    exact full_room _ (b.tiny_raw _)
  · intro u _ h
    rw [exceptLast_last, Codec.last, aligned_right, add_sub_cancel_left]
    exact Known.of_cheap ((b.recover h).2 _)

lemma split :
    Pattern d S.L (plain T.full) b.exceptLast ↔
      Pattern d S.L (T.split b.k) b.exceptLast :=
  Pattern.split (T.split_valid b.k) (Codec.last D)
    T.parts rfl (fun _ hj => (T.short_eq hj).symm) (fun _ => blank_read)
    (b.short_room_except _) b.fits (fun _ h => (b.recover (fun j _ => h j)).1)

lemma thin_move :
    Pattern d S.L (T.split b.k) b.exceptLast ↔
      Pattern d S.L (T.split b.k) b.thick := by
  symm
  refine Pattern.translate (T.split_valid b.k) (Set.range Sum.inr) ?_
    (fun i _ => b.short_room_thick i) (fun i _ => b.short_room_except i) ?_
  · rintro (i | i) hi
    · exact (b.exceptLast_left i).symm
    · exact (hi ⟨_, rfl⟩).elim
  · rintro u hk h _ ⟨i, rfl⟩
    have hq j : Cheap (tell S u) (b.aligned (.inl j)) :=
      (h (.inl j) (by simp)).cheap
    rw [thick, exceptLast]
    split
    · rw [sub_self]; exact Known.of_cheap .zero
    · rw [aligned_right, add_sub_cancel_left]
      exact Known.of_cheap (b.cheap_graph hq hk i)

lemma thick_move :
    Pattern d S.L (T.split b.k) b.thick ↔
      Pattern d S.L (T.split b.k) b.raw := by
  symm
  refine Pattern.translate (T.split_valid b.k) Set.univ
    (fun _ hn => (hn trivial).elim)
    (fun i _ => b.short_room_raw i) (fun i _ => b.short_room_thick i) ?_
  rintro u hk _ (i | i) _
  · rw [thick, aligned_left, add_sub_cancel_left]
    exact Known.of_cheap (((b.access u).cheap_c hk).apply i)
  · rw [thick, sub_self]; exact Known.of_cheap .zero

lemma rescale :
    Pattern d S.L (T.split b.k) b.raw ↔
      Pattern d S.L (T.tagged b.e b.k) b.mixed := by
  refine Pattern.rescale (u := fun i => (aperture b.e i)⁻¹)
    (fun _ => rfl) rfl rfl b.good.aperture_inv ?_ ?_
  · intro i
    rw [inv_inv]
    exact (b.good.aperture_tiny i).moderate.scale T.subscale
  · exact fun i => (b.good.aperture_pos i).mono fun _ hp =>
      ⟨(inv_pos.mpr hp).ne', rfl, (inv_mul_cancel_left₀ hp.ne' _).symm⟩

lemma normalize_mix :
    Pattern d S.L (T.tagged b.e b.k) b.mixed ↔
      Pattern d S.L (T.tagged b.e b.k) b.y := by
  symm
  refine Pattern.matrix (T.tagged_valid b.good b.k) T.subscale
    (fun i j => (T.normal_gain b.good i).mul (b.moderate_y j))
    b.moderate_y ?_ b.atBatch.moderate_C
    ((b.access _).cheap_C b.reader_free)
    (fun _ => Eventually.of_forall fun _ => rfl)
  exact Tiny.zero.congr (b.atBatch.det_C.mono fun _ hx => by simp only [hx, sub_self])

theorem normalize :
    Pattern d S.L (plain T.full) b.z ↔ Pattern d S.L (T.tagged b.e b.k) b.y := by
  rw [align, last_move, split, thin_move, thick_move, rescale, normalize_mix]

end Batch

/-!
## Discrete match by a reversible stretch

§O. The normalization puts link data (a node and continuous coordinates)
in normalized registers, with very fine errors. The heart of the match
is then a stretch of **all** registers, including the discrete node.
Here we can work with coarser errors — at the slack scale — and rely on
superfine accuracy only for normalizing on input and un-normalizing
on output. In particular, one never has to transport a node _exactly_
through the rounded stretch.
-/

/-! ### Wide layout patterns

The node value is represented with unit `1/r`, whereas we care about
matching `(k-p)/r`. So we'll use a translation by `p/r` to switch
between centered and off-center patterns.
-/

def off (e : α → Codec D) (x : Option (Axis D.d) → α → ℝ) :
    Option (Axis D.d) → α → ℝ
  | none => x none + anchor e * (pitch e)⁻¹
  | some i => x (some i)

namespace Task

variable (T : Task D S) {e f : α → Codec D} (he : Codec.Good S T.a e)
    (hf : Codec.Good S T.a f) (s : Codec.Stretch S T.a e f)
    {d : Device S T.width}
    {x : Option (Axis D.d) → α → ℝ}

include he in
lemma center (hx : Moderate S.l T.a (x none)) :
    Pattern d T.a (T.wide e) x ↔ Pattern d T.a (T.wide e) (off e x) := by
  refine Pattern.translate_one (T.wide_valid he) none ?_
    ((T.node_tiny he).mul hx).tendsto (T.node_room he hx) ?_
  · rintro (_ | i) h
    · contradiction
    · rfl
  · intro z _ _
    rw [off, add_sub_cancel_left]
    exact Known.of_cheap ((he.cheap_p.mul (he.pitch_cheap_inv T.subscale)).lift (ext_tell S z))

/-! ### The stretch -/

def size (e : α → Codec D) : Option (Axis D.d) → α → ℝ
  | none => pitch e
  | some i => aperture e i

def ratio (e f : α → Codec D) i := size f i / size e i

include he in
lemma size_pos (i) : ∀ᶠ p in S.l, 0 < size e i p := by
  cases i
  · exact he.pos_r
  · exact he.aperture_pos _

include s

lemma ratio_mod (i) : Moderate S.l T.a (ratio e f i) := by
  cases i
  · exact s.r
  · exact s.h.apply _

lemma ratio_inv_mod (i) : Moderate S.l T.a (ratio e f i)⁻¹ := by
  rw [ratio, inv_div]
  cases i
  · exact s.r'
  · exact s.h'.apply _

lemma ratio_det :
    Tiny S.l T.a (fun p => (∏ i, ratio e f i p) - 1) := by
  simp only [Fintype.prod_option]
  exact s.det

omit s
include he hf

lemma ratio_cheap (i) : Cheap S (ratio e f i) := by
  rw [ratio, div_eq_mul_inv]
  cases i
  · exact hf.cheap_r.mul (he.pitch_cheap_inv T.subscale)
  · exact (hf.aperture_cheap _).mul (he.aperture_cheap_inv _)

lemma ratio_units (i) :
    ∀ᶠ p in S.l, ratio e f i p ≠ 0 ∧
      ((T.wide e).reg i).unit p = ratio e f i p * ((T.wide f).reg i).unit p := by
  filter_upwards [T.size_pos he i, T.size_pos hf i] with p h₁ h₂
  refine ⟨(div_pos h₂ h₁).ne', ?_⟩
  have hi : (size e i p)⁻¹ = ratio e f i p * (size f i p)⁻¹ := by
    rw [ratio, Pi.div_apply, div_mul_eq_mul_div, mul_inv_cancel₀ h₂.ne', one_div]
  cases i
  · exact hi
  · exact (congrArg (· * _) hi).trans (mul_assoc ..)

include s

lemma stretch (hm : ∀ i, Moderate S.l T.a (x i)) :
    Pattern d T.a (T.wide e) x ↔ Pattern d T.a (T.wide f) x := by
  let M p := Matrix.diagonal (fun i => ratio e f i p)
  let y i := ratio e f i * x i
  have mat : Pattern d T.a (T.wide e) x ↔ Pattern d T.a (T.wide e) y := by
    refine Pattern.matrix (M := M) (T.wide_valid he) (.refl ..)
      (fun i j => (T.wide_tiny he i).mul (hm j)) hm ?_ ?_ ?_ ?_
    · simp only [M, Matrix.det_diagonal]
      exact (T.ratio_det s).of_bound (Eventually.of_forall fun _ => by est)
    · intro i j
      simp only [M, Matrix.diagonal_apply]
      split
      · exact T.ratio_mod s i
      · exact Moderate.const _
    · intro i j
      simp only [M, Matrix.diagonal_apply]
      split
      · exact (T.ratio_cheap he hf i).lift (ext_tell S _)
      · exact Cheap.zero
    · exact fun _ => Eventually.of_forall fun _ => by
        simp only [M, Matrix.mulVec_diagonal, y, Pi.mul_apply]
  rw [mat]
  symm
  refine Pattern.rescale ?_ rfl rfl (T.ratio_mod s) (T.ratio_inv_mod s) ?_
  · rintro (_ | _) <;> rfl
  · exact fun i => (T.ratio_units he hf i).mono fun _ h => ⟨h.1, h.2, rfl⟩

lemma transfer (hm : ∀ i, Moderate S.l T.a (x i)) :
    Pattern d T.a (T.wide e) (off e x) ↔
    Pattern d T.a (T.wide f) (off f x) := by
  rw [← T.center he (hm none), ← T.center hf (hm none)]
  exact T.stretch he hf s hm

end Task

/-! ### Endpoints and cells -/

namespace Batch

variable {T : Task D S} (b : Batch T) {d : Device S T.width}

def close (i : T.Cells) : Prop :=
  ∀ u, Tiny S.l S.L ((T.full u).scale (fun x => (i x u).toInt) - b.z u)

lemma at_iff (i : T.Cells) : T.At i b.e b.k b.Y ↔ b.close i := by
  have h (u) : Tiny S.l S.L
      (fun x => (T.board x).center (i x) u - (T.full u).scale (fun x => (i x u).toInt) x) := by
    refine ((Moderate.const (1/2:ℝ)).mul_tiny T.tiny_mesh).congr
      (Eventually.of_forall fun x => ?_)
    dsimp only [Grid.center, Register.scale, Task.full]
    rw [add_mul, mul_comm ((i x u).toInt : ℝ), add_sub_cancel_left]
  unfold Task.At
  exact ⟨fun h' u => (h u).symm.trans (h'.apply u), fun h' => Tiny.pi (fun u => (h u).trans (h' u))⟩

lemma narrow {i : T.Cells} (hc : b.close i) : T.Narrow i :=
  eventually_all.mpr fun u => (b.room_z u).fits (T.full_valid u) (hc u)

lemma reads_iff {i : T.Cells} {t} (h : T.Reads t i) :
    b.close i ↔ (plain T.full).Match S S.L b.z t := by
  refine forall_congr' fun u => ?_
  have e : (T.full u).scale (fun x => (i x u).toInt) =ᶠ[S.l] (T.full u).value t :=
    h.mono fun x hx => congrArg (fun z : ℤ => (T.full u).unit x * z) (hx u).symm
  exact ⟨fun h => h.congr (e.sub .rfl), fun h => h.congr (e.symm.sub .rfl)⟩

def center : Option (Axis D.d) → α → ℝ
  | none => b.ticket
  | some i => b.y i

lemma center_mod (i) : Moderate S.l T.a (b.center i) := by
  cases i
  · exact b.moderate_ticket
  · exact b.moderate_y _

/-- Normalize, and promote the node tag to register status. -/
lemma promote (h : Pattern d S.L (plain T.full) b.z) :
    Pattern d T.a (T.wide b.e) (off b.e b.center) := by
  obtain ⟨t, ht, hk, hy⟩ := b.normalize.mp h
  refine ⟨t, ht, Eventually.of_forall fun _ => blank_read _, ?_⟩
  rintro (_ | i)
  · change Tiny _ _ ((T.node b.e).value t -
      ((fun x => (b.e x).standard (b.k x)) + _))
    rw [← T.node_scale]
    refine Tiny.zero.congr (hk.mono fun x hk => ?_)
    change (T.node b.e).read t x = b.k x at hk
    simp only [Pi.sub_apply, Register.value, Register.scale, hk, sub_self]
  · exact (hy i).scale T.subscale

lemma bound_out {f : α → Codec D} {k Y}
    (hb : Codec.Bounded S b.e b.k b.Y (3/2))
    (ek : Tiny S.l T.a ((fun x => (f x).standard (k x)) - b.ticket))
    (eY : Tiny S.l T.a (Y - b.Y)) :
    Codec.Bounded S f k Y 2 := by
  have h := gt_mem_nhds (show (0:ℝ) < 1/2 by est)
  filter_upwards [hb, ek.norm.tendsto.eventually h, eY.norm.tendsto.eventually h] with x hx hk hy
  constructor
  · apply (norm_le_norm_sub_add _ ((b.e x).standard (b.k x))).trans
    exact (add_le_add hk.le hx.1).trans (by est)
  · apply (norm_le_norm_sub_add _ (b.Y x)).trans
    exact (add_le_add hy.le hx.2).trans (by est)

end Batch

/-! ### Discrete match -/

/-- Cell matching at a meeting, from the availability of signed field commands. -/
public theorem discrete (compile : CompileTheorem) : DiscreteTheorem := by
  intro κ α D S T e f i k Y he hf s hb ha

  -- Compile setup: input on tape, device for reversible operations.
  let b : Batch T := ⟨e, k, Y, he, hb.mono fun _ h =>
    ⟨h.1.trans (by est), h.2.trans (by est)⟩⟩
  have hc := (b.at_iff i).mp ha
  obtain ⟨d, ⟨t, ht, hr⟩, finish⟩ := compile T i (b.narrow hc)

  -- Normalize and stretch.
  have hin : Pattern d S.L (plain T.full) b.z :=
    ⟨t, ht, Eventually.of_forall fun _ => blank_read _, (b.reads_iff hr).mp hc⟩
  obtain ⟨u, hu, -, eu⟩ := (T.transfer he hf s b.center_mod).mp (b.promote hin)

  -- Read the outgoing normalized data from the tape itself.
  let k' := (T.node f).read u
  let Y' : α → D.Z := fun x i => (T.normal f i).value u x
  have ek : Tiny S.l T.a ((fun x => (f x).standard (k' x)) - b.ticket) := by
    have h : Tiny S.l T.a ((T.node f).scale k' - (b.ticket + anchor f * (pitch f)⁻¹)) := eu none
    rw [Task.node_scale, add_sub_add_right_eq_sub] at h
    exact h
  have eY : Tiny S.l T.a (Y' - b.Y) :=
    Tiny.pi fun i => eu (some i)
  let b' : Batch T := ⟨f, k', Y', hf, b.bound_out hb ek eY⟩

  -- Un-normalize and compile.
  have h : Pattern d S.L (T.tagged b'.e b'.k) b'.y :=
    ⟨u, hu, Eventually.of_forall fun _ => rfl, fun _ =>
      Tiny.zero.congr (Eventually.of_forall fun _ => (sub_self _).symm)⟩
  obtain ⟨v, hv, -, ev⟩ := b'.normalize.mpr h
  obtain ⟨j, hrj, p⟩ := finish v hv
  exact ⟨k', Y', j, b'.bd, ek, eY, (b'.at_iff j).mpr ((b'.reads_iff hrj).mpr ev), p⟩

end OAI.MathematicalPhysics.NewtonianGravity.One.Processor

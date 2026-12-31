module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Invoice
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Ball.Once
import OAI.MathematicalPhysics.NavierStokes.StableCascade.Ball.Weave.Slice
import OAI.Analysis.AsymptoticField.Tropical.NormRules

/-!
# Billing in isolation

Between the port and chamber:

* `Deck` supplies smooth comparison tickets, including compact primitives.
* `Cash` pays for any actual column from pure probes and the pose formula;
  no need to refer to Green or even valid play on other stages.

We also prove here the ingress parts of `Cash` (pose input costs and silence),
and prepare the factorization used to pay Main.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.ValuationHistory OAI.Analysis.Harmonic.SolidHarmonic
open OAI.MathematicalPhysics.NavierStokes.PressureFeedback
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates
open scoped OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace StableCascade.AssayBounds
open Analysis.AsymptoticField RegularStages Ball FrameRegistration Tests Set
open PressureLaw (cost peak)
open scoped FastCol DelayedFeedback.FastGL

/-! ## Deck: tasks for smoothing -/

section
wvariable Cuts Weight Anchor

/-- Exterior field at unit height (possibly high on mask S). -/
structure Flare (a : Fields) : Prop where
  off : EqOn a 0 (Ico 1 Age.last)ᶜ
  bound (t : Tm) : ‖a t‖ ≤ height maskS t.col

def ShortFlare (a : Fields) : Prop :=
  ∃ n : ℕ, (inferInstance : Params).K 569 ≤ n ∧
    EqOn a 0 (Age.window n)ᶜ

/-- Anchored regular input from the fall, at unit k-height. -/
structure Wing (a : Fields) : Prop where
  off : EqOn a 0 (Ico fall Age.last)ᶜ
  bound (t : Tm) : ‖a t‖ ≤ kHeight t
  anchor : Registry.Anchored a

/-- Ordinary weight requirement on narrow field, with graph-switch zero. -/
structure Star (a : Fields) : Prop where
  off : EqOn a 0 Iᶜ
  bound (t : Tm) : G t * ‖a t‖ ≤ 1
  pin : a tg = 0

/-- Late input: discounted peak height until the test ends; no costs after. -/
structure Swell (a : Fields) : Prop where
  off : EqOn a 0 (Ico tv Age.last)ᶜ
  bound : ∀ t ∈ I, G t * ‖a t‖ ≤ kHeight t

/-- Ticket supplies to be established by smoothing, including for
flares a stronger offer on a short window at high age. -/
class Deck : Prop where
  fire {a} : Flare a → ∃ b, Fire a b 1
  quick {a} : Flare a → ShortFlare a → ∃ b, Fire a b cheapFire
  air {a} : Wing a → ∃ b, Air a b
  sun {a} : Star a → Sun a
  wash {a} : Swell a → Washed a
  spray {l : Fields} : Witness lateStart lateEnd 1 l → (∀ t : Tm, ‖l t‖ ≤ kHeight t) →
    ∃ b, Spray tb l b

end

/-! ## Cash: billing -/

section
wvariable Sea Width.Poly Tests.Instrument Tests.Cuts Tests.Weight Anchor Score Beacon Registry

/-- Main feed formula. -/
def pane (c : Row) (t : Tm) :=
  Tangent.main c.k c.d c.j c.offset.1 c.offset.2 t

/-- The hypotheses for paying Main: a response T with pure-probe receipts;
`out` reproduces actual column output B from the cargo, feed, launch insertion.
Cargo input has ingress costs; climate input given by `pane`. -/
structure Slip (T : Response) (g : (ControllerOperation.Meter Width.panel).X) (c : Row)
    (v : (CascadeTransport.Direct .pass).X) (f : Feed.X) (B b' : PortObservation.Tape) : Prop where
  wet : Moored T g
  clock : Clocked T b'
  out : T (v, f, cmat g c.u) = B
  look (t) : lookFeed f t = pane c t
  parcel : ∀ {l}, Column purse c l → ‖v‖ ≤ cargo 5.3
  hush : Ball.Quiet Tests.left c.k → c.b = 0 → v = 0

/-- Price and silence for ingress poses; `pay` then bills the Main velocity. -/
class Cash : Prop where
  price {c : Row} : Mega purse c → ‖c.poseIn‖ ≤ stepFee 694
  quiet {c : Row} (hc : Ball.Quiet Tests.left c.k) {w : FrameRegistration.Bundle.X}
    (hw : ∀ t, look w t = Mask.bundle t (Tangent.gear c.poseIn t)) :
    w.2.1 = 0 ∧ w.2.2.1 = 0 ∧ Quiet w.1.1.2
  pay {T g c v f B b'} : Slip T g c v f B b' → MainBill c B b'

end

/-! ## Ingredients -/

section
variable [Scale] [Params]

lemma kHeight_le (t) : kHeight t ≤ PressureLaw.peak 0.65 := height_le ..

lemma φ_norm (t) : ‖φ t‖ ≤ 1 :=
  (MCad.norm_apply_le _ _).trans norm_φ_le

lemma taper_norm (t) : ‖1 - φ t‖ ≤ 1 :=
  um_sub norm_one.le (φ_norm t)

lemma holds_plain {d} (h : Holds 1 d) (t) : ‖d t‖ ≤ kHeight t := by simpa using h.small t

section
wvariable Beacon.Price Width.Poly HarmonicTransfer.FarApart

lemma sigma_cost {c : Row} {l} (h : Column purse c l) :
    ‖(Beacon.beat c.k).sigma‖ ≤ PressureLaw.cost 691 :=
  (norm_fst_le _).trans ((norm_fst_le _).trans ((norm_snd_le _).trans
    (h.beat.trans (by trop []))))

end

section
wvariable Registry.Law

lemma zeros {k : Fields} (h : Ball.Quiet left k) {t} (ht : t < left) (lo : 0.102 ≤ t) :
    Registry.y k t = 0 ∧ Registry.T k t = 0 ∧ Registry.T' k t = 0 := by
  have p := pin_quiet h ⟨lo, ht.trans left_life.2⟩ ht.le
  have z : max ‖k t‖ (0 : ℝ) ≤ 0 := by
    rw [h t ⟨le_trans (by norm_num) lo, ht⟩, norm_zero, max_self]
  exact ⟨norm_le_zero_iff.mp (p.y.trans z), norm_le_zero_iff.mp p.T,
    norm_le_zero_iff.mp (p.T'.trans z)⟩

end

section
variable [Width] (T : Response)

lemma drift_out (v x y z) :
    T (v, x + y, z) = drift T x + T (v, y, z) := by
  unfold drift
  rw [← map_add, Prod.mk_add_mk, Prod.mk_add_mk, zero_add, zero_add]

lemma drift_add (x y) : drift T (x + y) = drift T x + drift T y :=
  drift_out ..

lemma drift_smul (z : 𝓡) (x) : drift T (z • x) = z • drift T x := by
  unfold drift
  rw [← map_smul, Prod.smul_mk, Prod.smul_mk, smul_zero, smul_zero]

end

wvariable Registry.Law HarmonicTransfer.FarApart

section
variable [Width] [Width.Poly] {c : Row} {l : Kind}

wvariable Insertion

lemma ordinary_pass (h : Column purse c l) :
    ∃ d e r, Pass 1 c.k d e r :=
  Insertion.pass c.k (.inl rfl) (fun t ht => by
    rw [Pi.one_apply, one_mul]
    exact (h.pinned (I_stamp ht)).1.trans (by trop [kHeight_one t]))

end

wvariable Weight.OK

wvariable Insertion

lemma weighted_pass {k} (h : Ball.Sun k) :
    ∃ d e r, Pass G k d e r :=
  Insertion.pass k (.inr rfl) (fun _ => h.pinnedG)

end

/-!
## Price at pose input

The actual offset in a clamped direction includes the subtraction of
the offset of the embedded readout. We would pay too much by multiplying
operator norms. Instead use the insertion identity itself to cheaply
bound the resulting narrow field. The same identity with its witness
decomposition will be needed again at the sharper Main velocity reads.

Also prove the needed exact silence of ingress poses.
-/

section
wvariable HarmonicTransfer.FarApart Width.Poly Registry.Law Insertion Offer
variable [HarmColShift]

private lemma insert_fee {c : Row} {l} (h : Column purse c l) :
    ‖(Tests.offset (Tests.embed (Tests.extract c.k))).2‖ ≤ PressureLaw.cost 691 := by
  obtain ⟨d, e, r, s⟩ := ordinary_pass h
  refine MCad.norm_le fun t => ?_
  by_cases ht : t ∈ I
  · have y := (h.pinned (I_stamp ht)).1
    rw [← sub_eq_iff_eq_add.mpr (sub_eq_iff_eq_add'.mp (s.eq t))]
    trop [y, holds_plain s.dark t, holds_plain s.early t, holds_plain s.late t,
      norm_resize_le_one, φ_norm t, kHeight_le t]
  · rw [Offer.zero _ (φ_off ht), norm_zero]
    exact (Real.exp_pos _).le

wvariable Beacon.Price Priced

private lemma column_fee {c : Row} {l} (h : Column purse c l) :
    ‖c.offset‖ ≤ PressureLaw.cost 691 := by
  unfold Case.offset
  rw [map_sub]
  refine um_sub ?_ (max_le ?_ (insert_fee h))
  · exact (Tests.offset.le_of_opNorm_le Priced.norm_offset c.x).trans (by trop [h.x])
  · rw [Insertion.scalar]
    exact sigma_cost h

wvariable Tests.Meter

lemma pose_fee {c : Row} (h : Mega purse c) : ‖c.poseIn‖ ≤ PressureLaw.cost 694 := by
  refine max_le (MCad.norm_le ?_) (max_le (h.d.trans (by trop [])) (max_le (MCad.norm_le ?_) ?_))
  · intro t
    exact (h.k t).trans (by trop [kHeight_le t])
  · intro t
    exact (h.j t).trans (by trop [height_le maskJ t.col])
  -- Priced the offset cheaply on each column; now use linearity.
  let L : RowVS.X →L[𝓡] Offset.X :=
    Tests.offset ∘L ContinuousLinearMap.fst 𝓡 _ _ ∘L unpin
  have eq (c : Row) : c.offset = L c := by
    rw [Case.offset, Ball.extract_k]
    rfl
  change ‖c.offset‖ ≤ _
  rw [eq]
  refine Weave.superpose (B := BPort) (Real.exp_pos _).le
    (fun x => ‖L x‖ ≤ PressureLaw.cost 694) ?_ ?_ c h
  · intro u l hu
    rw [map_smul, norm_smul, ← eq]
    trop [column_fee hu]
  · intro a b ha hb
    rw [map_add]
    exact um_add ha hb

end

/-! ## Silence -/

section

variable [Scale]

private lemma feed1_zero [Params] {x : Feed1.X} (h : ∀ t, lookFeed1 x t = 0) : x = 0 :=
  feed1Reads.ext fun t => (h t).trans (map_zero (feed1Reads.lin t)).symm

private lemma rate0 (t : 𝓡) : Ramp.clock 0 t = 0 ∧ Ramp.rate 0 t = 0 := by
  have e : Ramp.clock 0 = 0 := by
    funext z
    change _ * (2 * (0 : 𝓡) * z + 0) = 0
    rw [mul_zero, zero_mul, add_zero, mul_zero]
  rw [Ramp.rate, e]
  exact ⟨rfl, by simp [dirDerivWithin]⟩

private lemma blend0 (t : 𝓡) :
    Tangent.blend 0.129 0.001 0 0 t = 0 := by
  rw [Tangent.blend, smul_zero, smul_zero, smul_zero, zero_add]
  rfl

omit [Scale] in
private lemma cut_zero {a b t : Tm} {X : Type} [Zero X] {x : X}
    (h : t ∈ Ico a b → x = 0) : Mask.cut a b t x = 0 := by
  unfold Mask.cut
  split
  · exact h ‹_›
  · rfl

wvariable Score Beacon.Price
variable {k : Fields} (q : Ball.Quiet left k) {t : Tm}
include q

private lemma slotting0 (d) (ht : t < left) : Tangent.slotting k d t = 0 := by
  unfold Tangent.slotting
  apply cut_zero
  intro h
  have e := (ht.trans left_lt_one).not_ge
  rw [q t ⟨h.1, ht⟩, beat_quiet q, lag, rush, ite_eq_right e, ite_eq_right e,
    (rate0 _).1, (rate0 _).2, zero_add, add_zero, zero_smul]
  rfl

wvariable Registry.Law

private lemma travel0 (e t) : (Tangent.travel k e t).1 = 0 := by
  unfold Tangent.travel
  apply cut_zero
  intro h
  have ht : t < left := h.2.trans (by unfold left; norm_num)
  have z := zeros q ht (le_trans (by norm_num) h.1)
  rw [beat_quiet q, z.2.1, z.2.2]
  change Tangent.blend _ _ (0, (0 : 𝓡) + 0, 0) 0 _ = _
  rw [add_zero]
  exact blend0 _

omit [Beacon.Price] in
private lemma narrow0 (d j e o) (ht : t < left) :
    (Tangent.main k d j e o t).1.1 = 0 := by
  unfold Tangent.main Mask.feed
  apply cut_zero
  intro h
  have n := (zeros q ht (le_trans (by norm_num) h.1)).1
  have e₀ : t < Tests.cut := ht.trans (by unfold left Tests.cut; norm_num)
  rw [Tangent.wide, n, lag, ite_eq_right (ht.trans left_lt_one).not_ge, ite_eq_right e₀.not_ge,
    mul_zero, zero_smul, zero_smul, add_zero, sub_zero, map_zero,
    Mask.cut, ite_eq_right (fun ht' => ht.not_ge ht'.1), add_zero]

/-- Exact silence on the two fields and the Feed1 entry in the ingress
part of the bundle; early silence on the Main feed. -/
lemma hush (d j e o) {w : FrameRegistration.Bundle.X}
    (hw : ∀ t, look w t = Mask.bundle t (Tangent.gear (k, d, j, e, o) t)) :
    w.2.1 = 0 ∧ w.2.2.1 = 0 ∧ Quiet w.1.1.2 := by
  have sigma : (-2 : 𝓡) * (Beacon.beat k).sigma = 0 := by
    rw [beat_quiet q]
    exact mul_zero _

  have early (a b) (hb : b < left) (t) :
      Mask.cut a b t (Tangent.slotting k d t).1 = 0 := by
    apply cut_zero
    intro u
    rw [slotting0 q d (u.2.trans hb)]
    rfl
  refine ⟨Prod.ext (MCad.ext (X := FieldsAt) ?_) (MCad.ext (X := FieldsAt) ?_),
    feed1_zero ?_, ?_, (congrArg (fun z => z.1.1.2.2.1.2.1) (hw 0)).trans sigma⟩
  · intro t
    exact (congrArg (fun z => z.2.1.1) (hw t)).trans <|
      (early 0.02 0.055 (by unfold left; norm_num) t).trans (MCad.zero_apply t).symm
  · intro t
    exact (congrArg (fun z => z.2.1.2) (hw t)).trans <|
      (early 0 0.02 (by unfold left; norm_num) t).trans (MCad.zero_apply t).symm
  · intro t
    apply (congrArg (fun z => z.2.2.1) (hw t)).trans
    refine Prod.ext ?_ (Prod.ext ?_ sigma)
    · change Mask.cut 0.055 0.13 t ((Tangent.slotting k d t).1, (Tangent.slotting k d t).2.1) = 0
      apply cut_zero
      intro h
      rw [slotting0 q d (h.2.trans (by unfold left; norm_num))]
      rfl
    · exact cut_zero (fun _ => travel0 q e t)
  · exact fun t ht =>
      (congrArg (fun z => z.1.1.2.1.1) (hw t)).trans (narrow0 q d j e o ht)

end

/-!
## Main feed split

No exterior or clock input here. At the narrow aperture,
the regular field in `pane` is

* the apron of y minus a changing-dilation specimen term (both faded in);
* plus the hem of y (faded out);
* plus φ times y;
* all resized and then added to the narrow offset field.

The wide entry only sees the apron, and only after the test. Recall
that the cut between hem and apron occurs at a plateau of φ.
-/

section
variable [Scale] [pr : Params]

/-- Boost used in the insertion identity. -/
abbrev boostK := cpowN (pr.B 548)

lemma boost_ne : boostK ≠ 0 := (cpowN_pos _).ne'

def fade (l r : Tm) (a : Fields) : Fields :=
  MCad.segment l r (a - MCad.overlay φ a)

lemma fade_apply (l r a t) : fade l r a t =
    if t ∈ Ico l r then (1 - φ t) • a t else 0 := by
  rw [fade, MCad.segment_apply, MCad.sub_apply, MCad.overlay_apply, sub_smul, one_smul]

abbrev apron := fade cut Age.last
abbrev hem := fade 0.13 cut

lemma cut_fall : cut ≤ fall :=
  le_trans (by unfold cut; norm_num) fall_gt.le

lemma apron_off (a) : EqOn (apron a) 0 (Ico fall Age.last)ᶜ := fun t ht => by
  rw [fade_apply]
  split
  · rename_i h
    have hs : t ≤ fall := le_of_not_ge (fun e => ht ⟨e, h.2⟩)
    rw [φ_one (le_trans (by unfold cut; norm_num) h.1) hs, sub_self, zero_smul, Pi.zero_apply]
  · rfl

omit pr in
lemma cut_in : cut ∈ Icc (0.13 : Tm) Age.last :=
  ⟨by unfold cut; norm_num, le_trans (by unfold cut; norm_num) Age.good.one_lt_last.le⟩

omit pr in
lemma field_stamp : Ico 0.13 Age.last ⊆ stamp := Ico_subset_Ico_left (by norm_num)

private lemma field_box : I ⊆ Ico 0.13 Age.last := fun _ h =>
  ⟨le_trans (by unfold left; norm_num) h.1, (I_life h).2⟩

lemma cut_right : cut ≤ right := cut_fall.trans fall_right.le

omit [Scale] pr in
/-- Pointwise algebra of splitting a changed specimen at a cut,
leaving a portion for a taper supported in the whole interval. -/
private lemma two_halves {V K : Type} [Ring K] [AddCommGroup V] [Module K V]
    {T : Type} [LinearOrder T] {l c r : T} (hc : c ∈ Icc l r)
    (t : T) (y z : V) (s w : K) (hw : t ∉ Ico l r → w = 0) :
    (if t ∈ Ico l r then y - ((1 - w) * if c ≤ t then s else 0) • z else 0) =
      (if t ∈ Ico c r then (1 - w) • (y - s • z) else 0) +
      (if t ∈ Ico l c then (1 - w) • y else 0) +
      w • y := by
  by_cases h : t ∈ Ico l r
  · rw [ite_eq_left h]
    rcases lt_or_ge t c with tc | tc
    · rw [ite_eq_right tc.not_ge, ite_eq_right (fun e => tc.not_ge e.1), ite_eq_left ⟨h.1, tc⟩,
        mul_zero, zero_smul, sub_zero, zero_add, ← add_smul, sub_add_cancel, one_smul]
    · rw [ite_eq_left tc, ite_eq_left ⟨tc, h.2⟩, ite_eq_right (fun e => e.2.not_ge tc),
        add_zero, smul_sub, ← mul_smul, sub_add_eq_add_sub, ← add_smul,
        sub_add_cancel, one_smul]
  · rw [ite_eq_right h, ite_eq_right (fun e => h (Ico_subset_Ico_left hc.1 e)),
      ite_eq_right (fun e => h (Ico_subset_Ico_right hc.2 e)), hw h, zero_smul, add_zero, add_zero]

/-- Tapered split of the wide field once we've passed the common clip to the input. -/
private lemma halves (y z : Fields) (s : 𝓡) (t) :
    (if t ∈ Ico 0.13 Age.last then
      y t - ((1 - φ t) * if cut ≤ t then s else 0) • z t else 0) =
      apron (y - s • z) t + hem y t + φ t • y t := by
  rw [fade_apply, fade_apply, MCad.sub_apply, MCad.smul_apply]
  exact two_halves cut_in _ _ _ _ _ fun h => φ_off (mt (fun e => field_box e) h)

private lemma clip_narrow (o : Fields) (off : EqOn o 0 Iᶜ) (t u) :
    (if t ∈ Ico 0.13 Age.last then
      resize u + (if t ∈ I then o t else 0) else 0) =
    resize (if t ∈ Ico 0.13 Age.last then u else 0) + o t := by
  split
  · congr 1
    split
    · rfl
    · exact (off ‹_›).symm
  · rename_i h
    rw [off (show t ∉ I from fun e => h (field_box e)), Pi.zero_apply, map_zero, add_zero]

private lemma clip_wide (t) (u : FieldsAt) :
    (if t ∈ Ico right Age.last then u else 0) =
      if right ≤ t then (if t ∈ Ico 0.13 Age.last then u else 0) else 0 := by
  split
  · rename_i h
    rw [ite_eq_left h.1, ite_eq_left ⟨cut_in.1.trans (cut_right.trans h.1), h.2⟩]
  · rename_i h
    split
    · rename_i s
      rw [ite_eq_right (fun e => h ⟨s, e.2⟩)]
    · rfl

wvariable Registry

def postCenter (e : 𝓡) : Trail :=
  (-e) • MCad.segment 1 Age.last Registry.Z

lemma post_center (e t) : postCenter e t =
    if t ∈ PortObservation.cavity then -(e • Registry.Z t) else 0 := by
  rw [postCenter, MCad.smul_apply, MCad.segment_apply]
  unfold PortObservation.cavity
  split
  · rw [neg_smul]
  · rw [smul_zero]

/-- Wide regular field, plus the post-cut costs associated
with the supplied dilation (viscosity, center, length). -/
def dilation (a : Fields) (e : 𝓡) := moon a (-2 * e) (postCenter e) e

lemma dilation_zero (a) : dilation a 0 = wide a := by
  rw [dilation, postCenter, neg_zero, zero_smul, mul_zero]
  rfl

/-- Compatible distribution between wide and narrow channels.
`a` is sent through wide, `b` through narrow; only the composition matters. -/
structure Split (y apr o a b : Fields) : Prop where
  narrow (t) :
    resize (apr t + hem y t + φ t • y t) + o t = resize (a t) + b t
  wide (t) : right ≤ t → apr t = a t

omit [Registry] in
private lemma Split.fields {y z : Fields} {s : 𝓡} {o a b}
    (sp : Split y (apron (y - s • z)) o a b) (off : EqOn o 0 Iᶜ) (t) :
    let u := y t - ((1 - φ t) * if cut ≤ t then s else 0) • z t
    ((if t ∈ Ico 0.13 Age.last then
       resize u + (if t ∈ I then o t else 0) else 0),
     if t ∈ Ico right Age.last then u else 0) =
      (resize (a t) + b t, if right ≤ t then a t else 0) := by
  dsimp only
  rw [clip_narrow o off, clip_wide, halves, sp.narrow]
  split
  · rename_i h
    rw [sp.wide t h, fade_apply, ite_eq_right (fun e => e.2.not_ge (cut_right.trans h)),
      φ_off (fun e => e.2.not_ge h), zero_smul, add_zero, add_zero]
  · rfl

wvariable Tests.Offer Width.Poly
variable {c : Row}

omit [Registry] in
lemma offset_off : EqOn c.offset.2 0 Iᶜ :=
  fun _ ht => Offer.zero _ (φ_off ht)

wvariable Beacon Score

/-- Split between wide/post and narrow/pre: exact factorization
for any compatible distribution of field terms. -/
lemma feed_split {a b : Fields} {f}
    (look : ∀ t, lookFeed f t = pane c t)
    (hd : c.d = 0) (hj : c.j = 0)
    (sp : Split (Registry.y c.k)
      (apron (Registry.y c.k - c.offset.1 • Registry.specimen)) c.offset.2 a b) :
    f = dilation a ((Beacon.beat c.k).sigma + c.offset.1)
        + narrow b (-2 * (Beacon.beat c.k).sigma) := by
  apply feedReads.ext
  intro t
  rw [look, feedReads.add, dilation, look_moon, look_narrow, post_center]
  simp only [pane, hd, hj, Tangent.main, Tangent.wide, lag_zero, zero_smul, add_zero,
    Tangent.center, zero_sub, Mask.feed, MCad.zero_apply, Mask.cut, ite_self,
    Prod.mk_add_mk, zero_add]
  exact Prod.ext (sp.fields offset_off _) rfl

end

end StableCascade.AssayBounds

end

end OAI.MathematicalPhysics.NavierStokes

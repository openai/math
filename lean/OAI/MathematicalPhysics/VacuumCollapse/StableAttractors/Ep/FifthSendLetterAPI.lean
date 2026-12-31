module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthSendLetter
-- begin internal
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthSendFlashAPI
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthSendFlash
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Accelerate
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.VDom
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tactic.Generic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthProfileOps
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthFitOps
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthBeamSafeOps
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Token.Theorem
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.CircuitPricing
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthCircuitTapeOps
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochRatePrice

-- end internal

/-!
# Price estimate from linear flash programming

Proof of LetterKit using the same ideal bare rows computed
in FlashAPI.

* Ledger: quote final output at intended price O minus D, where D=0
  early, D=`qbar*s` late. Can use this price on **both** rows at a doubled
  gate; the derated drive already uses the lower-than-input slot price
  on one leaf (so bare row gain exponent is larger by D on that row).
* Substitute ideal linear token outputs for all actual token outputs on
  input (feed → reed) with plenty of small error budget, by Token line
  delivery estimates and export Lipschitz. Reduce to exported bare sum,
  still on the actual drive (not necessarily fundamental).
* Identify positive bare outputs with flashes. Only discrepancy in
  inputs is last-slot mask instead of unit; via additivity and locality,
  changing it has no effect: near a text support point they agree. Scale
  out actual drive discount exactly on the row with a drive; scale out
  signal. When there's only one row, both text components share it; split
  using flash additivity. Off fundamental harmonics the signal read
  vanishes, so do bare outputs in powers.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

open scoped Tactic.Generic

-- begin internal

open scoped Accelerate
open Fifth Fifth.Send Scale Burst

namespace Post
open scoped Price VDom

/-! ## Letter glyph bounds -/
section
variable {x : ℝ} {J J' : ℋ Glyph} {L : ℋ Letter}

lemma good_one : Glyph.Good x letterFloor 1 :=
  Token.Target.one.mono le_rfl (by norm_num [letterFloor])

lemma good_ite (P : ℋ Prop) [∀ [Cur], Decidable P]
    (h : Glyph.Good x letterFloor J) (h' : Glyph.Good x letterFloor J') :
    Glyph.Good x letterFloor (if P then J else J') := by
  by_cases hp : Ev P
  · exact h.congr (hp.mono fun a => (ite_eq_left a).symm)
  · exact h'.congr ((Ev.not_iff.mpr hp).mono fun a => (ite_eq_right a).symm)

lemma good_line (h : LetterBand x L) (f : ℋ Fibre) (k : ℋ Addr) :
    Glyph.Good x letterFloor (L.line f k) :=
  (good_ite _ (h.msg false) .zero).add (good_ite _ (h.msg true) .zero)

lemma factor : K.Bd 0 K.val⁻¹ := by vdom

lemma good_ink (h : LetterBand x L) (f : ℋ Fibre) (i : ℋ Addr) :
    Glyph.Good x letterFloor (letterInk f L i) :=
  good_ite _ ((good_line h f _).smul_zero factor) (good_ite _ h.mask good_one)

lemma payload [Epoch] [Bench] {f : ℋ Fibre} {i : ℋ Addr} (hs : Slot f i) (h : LetterBand x L) :
    Token.Target (x - a) letterFloor (letterPayload f L i) :=
  hs.toSocketAt.target (good_ink h f i)
end

variable [Epoch]

/-! ## Price ledger

A late drive socket (in an imprinted row) costs D less than a slot at that gate.
So we apply the circuit export theorem at a print quote D below target throughout
the late gate, and undo it on flashes. Early D = 0.
-/

def D : Bool → ℝ
  | false => 0
  | true => qbar * s

def offer (late : Bool) := outputPrice late - D late

def minIn (late : Bool) := inputPrice late - D late

def error (late : Bool) := inputPrice late / 2 + D late

def cut [Cur] (late : Bool) := K.val ^ (-D late)

omit [Epoch] in
lemma sender_eq {f : Fibre} (h : f.doubled) : f.sender = true := by
  cases f <;> simp [Fibre.doubled, Fibre.sender] at h ⊢

omit [Epoch] in
lemma uses_late {f : Fibre} {u : Bool} (h : flashUses f u) : f.sender = true :=
  sender_eq (Bool.and_eq_true _ _ |>.mp h).1

section
variable [Ladder] (late : Bool)

lemma d_nonneg : 0 ≤ D late := by cases late <;> simp only [D] <;> price only

lemma range : b ≤ offer late ∧ offer late ≤ s ^ 2 := by
  cases late <;> simp only [offer, D, outputPrice, inputPrice] <;> constructor <;> price only

lemma floor_le : minIn late ≤ offer late := by
  cases late <;> simp only [minIn, offer, D, outputPrice, inputPrice] <;> price only

lemma room : error late ≤ minIn late - lineLoss - stepLoss := by
  cases late <;> simp only [error, minIn, D, inputPrice] <;> price only

lemma floor_slot : minIn late ≤ inputPrice late := sub_le_self _ (d_nonneg late)

lemma floor_leaf : minIn late ≤ Dac.U + 4 * ε := by
  cases late <;> simp only [minIn, D, inputPrice] <;> price only

lemma cut_bd : K.Bd 0 (cut late) := by
  unfold cut
  vdom [d_nonneg late]
end

section
variable [Cur] (f : Fibre) (u : Bool)

lemma socket_price (i : Addr) (h : i ≠ driveLeaf) :
    ((finalGate f).consumes i).price = inputPrice f.sender :=
  congrArg Socket.price (ite_eq_right h)

lemma driver_price (h : f.sender = true) :
    ((finalGate f).consumes driveLeaf).price = minIn f.sender := by
  rw [h]; rfl

lemma price_floor [Ladder] (i : Addr) (hi : i ∈ (finalGate f).ins) :
    minIn f.sender ≤ ((finalGate f).consumes i).price := by
  by_cases h : i = driveLeaf
  · subst i
    exact le_of_eq (driver_price f (sender_eq (f.drive_mem.mp hi))).symm
  rw [socket_price f i h]
  exact floor_slot _

lemma leaf_price (j : Fin 3) :
    ((finalGate f).consumes ((row f u).leaf j)).price =
      inputPrice f.sender - if flashUses f u ∧ j = 1 then D f.sender else 0 := by
  rw [leaf_eq]
  split
  · rename_i h
    rw [(leaf_drive ..).mpr h]
    exact driver_price f (uses_late h.1)
  · rename_i h
    rw [sub_zero]
    exact socket_price _ _ (mt (leaf_drive ..).mp h)

lemma price_adjust :
    (finalGate f).rowInputs (f.key u) =
      3 * inputPrice f.sender - if flashUses f u then D f.sender else 0 := by
  change ∑ j : Fin 3, ((finalGate f).consumes ((row f u).leaf j)).price = _
  simp only [leaf_price, Finset.sum_sub_distrib]
  cases flashUses f u <;> simp

lemma no_delay (i : Addr) : delay ((finalGate f).shift i) = 0 := by
  change mark 0 / _ = _
  rw [mark_zero, zero_div]

lemma gain_price :
    (finalGate f).expGain (offer f.sender) (f.key u) =
      (if flashUses f u then 1 else cut f.sender) * K.val ^ (χ / 2) := by
  unfold Gate.expGain
  rw [price_adjust, no_delay]
  unfold offer outputPrice screenGain cut
  split
  · rw [one_mul]; congr 1; ring
  · rw [← Real.rpow_add K.pos]; congr 1; ring

lemma quote_ok [Ladder] (k : Addr) (hk : k ∈ (finalGate f).recipe.keys) :
    offer f.sender + delay ((finalGate f).shift []) ≤ (finalGate f).rowInputs k + rowSlack := by
  obtain ⟨v, rfl⟩ : ∃ v, k = f.key v := by
    rcases (f.mem_keys k).mp hk with rfl | ⟨rfl, h⟩
    · exact ⟨true, by simp [Fibre.key]⟩
    · exact ⟨false, by simp [Fibre.key, h]⟩
  rw [no_delay, price_adjust]
  unfold offer outputPrice
  split <;> price only [d_nonneg f.sender]
end

/-! ## One send job and two feeds -/

structure Job where
  f : Fibre
  L : Letter
  e : LF
  n : ℤ
  d : HTrace

namespace Job
variable [Cur] (J : Job)

abbrev g := finalGate J.f
abbrev out := letterOut J.f J.L J.e J.n J.d
abbrev ideal := letterIdeal J.f J.L J.e J.n J.d
abbrev feed := letterFeed J.f J.L J.e J.n J.d

/-- Substitute linear tokens; still allow all harmonics on drive. -/
def reed : Feed :=
  fun i => if i = driveLeaf then cut true • J.d
           else fundamental (pull J.f i J.e J.n (letterInk J.f J.L i))

def front (i : Addr) : Profile := J.reed i 1

def expOut (late : Bool) (F : Feed) :=
  J.g.expLetter (offer late) J.e J.n F []

end Job

structure Ready (late : Bool) (J : ℋ Job) : Prop where
  fit : Fitted J.f
  era : Ev (J.f.sender = late)
  text : LetterBand flashTop J.L
  back : Back J.e
  drive : TraceOK flashTop 0 J.d

def Masked (J : ℋ Job) : Prop :=
  ∀ u : Bool, ∀ y z : ℋ (X 3), K.Bd (-m / 2) (z-y) →
    ¬ K.Negl (J.L.text u y) → K.Negl (J.L.mask z - 1)

variable {late : Bool} {J : ℋ Job} {i : ℋ Addr}

lemma width_le [Ladder] : flashTop - a ≤ testWidth :=
  sub_le_sub_right cap_top.test.2 _

lemma reed_slot (hs : Slot J.f i) :
    Ev (fundamental (pull J.f i J.e J.n (letterInk J.f J.L i)) = J.reed i) :=
  hs.ne.mono fun h => (ite_eq_right h).symm

lemma feed_slot (hs : Slot J.f i) :
    Ev ((senderToken J.f i).gain J.e J.n (letterPayload J.f J.L i) = J.feed i) :=
  hs.ne.mono fun h => (ite_eq_right h).symm

lemma reed_drive {J : ℋ Job} (hi : Ev (i = driveLeaf)) :
    Ev (cut true • J.d = J.reed i) :=
  hi.mono fun h => (ite_eq_left h).symm

lemma feed_drive {J : ℋ Job} (hi : Ev (i = driveLeaf)) :
    Ev (cut true • J.d = J.feed i) :=
  hi.mono fun h => (ite_eq_left h).symm

namespace Ready
variable [Ladder] (h : Ready late J)
include h

lemma cut_ok : TraceOK flashTop (-stepBudget) (cut true • J.d) :=
  (h.drive.smul (cut_bd true)).mono le_rfl (by price only)

lemma light : Relay.Light Relay.topCap J.e :=
  (show LFGood _ _ _ from h.back).mono le_rfl (by price only [top_eq]) (by price only)

variable [Bench]

lemma reed_ok (hi : Ev (i ∈ J.g.ins)) : TraceOK flashTop (-stepBudget) (J.reed i) := by
  rcases SocketAt.cases ⟨h.fit, hi⟩ with hs | hd
  · have hv := hs.fit cap_top h.back J.n (good_ink h.text J.f i)
    refine TraceOK.congr ⟨?_, K.trReal_fundamental _⟩ (reed_slot hs)
    exact (safe_fundamental hv.rapid).mono le_rfl (by unfold letterFloor; price only)
  · exact h.cut_ok.congr (reed_drive hd)

lemma token_drive (hs : Slot J.f i) :
    K.Rapid Relay.topCap (-gainBudget)
      ((senderToken J.f i).drive J.e J.n (letterPayload J.f J.L i)) := by
  have hv := hs.active.drive.fit cap_top.low h.back.dac J.n cap_top.low.1
    (by price only [top_eq]) (payload hs h.text)
  rw [max_self] at hv
  exact hv.rapid.mono width_le (by unfold letterFloor; price only)

lemma feed_safe (hi : Ev (i ∈ J.g.ins)) : Safe testWidth (-stepBudget) (J.feed i) := by
  rcases SocketAt.cases ⟨h.fit, hi⟩ with hs | hd
  · have hv := safe_fundamental (h.token_drive hs)
    have hw := (hs.active.chain.transport (J.n - Token.ticks)).safe (by price only) le_rfl
      (Or.inl (by price only)) h.light hv (Ev.all le_rfl)
    exact (hw.congr (feed_slot hs)).mono le_rfl (by price only)
  · exact ((h.cut_ok.congr (feed_drive hd)).safe).mono width_le le_rfl

lemma reduction (hi : Ev (i ∈ J.g.ins)) :
    K.TrPays (minIn late - lineLoss) (J.feed i - J.reed i) := by
  rcases SocketAt.cases ⟨h.fit, hi⟩ with hs | hd
  · have v := h.token_drive hs
    have hi' := safe_fundamental v
    have ha := (hs.active.chain.transport (J.n - Token.ticks)).approx h.light hi'
      (K.trReal_fundamental _) v (.all <| floor_leaf late)
      (h.era.mono fun he => (floor_slot late).trans_eq (congrArg inputPrice he.symm))
      (by simp only [sub_self]; exact .zero)
    apply ha.congr
    evt [feed_slot hs, reed_slot hs] with h₁ h₂
    exact congrArg₂ (· - ·) h₁ h₂
  · apply TrPays.zero.congr
    evt [feed_drive (J := J) hd, reed_drive (J := J) hd] with h₁ h₂
    rw [← h₁, ← h₂, sub_self]

lemma step_data (F : ℋ Feed)
    (hs : ∀ i : ℋ Addr, Ev (i ∈ J.g.ins) → Safe testWidth (-stepBudget) (F i)) :
    StepData 0.051 (-stepBudget) J.g J.e F :=
  ⟨h.fit.aboard, le_rfl, le_rfl,
   (show LFGood _ _ _ from h.back).mono le_rfl cap_top.test.2 (by price only),
   fun hi => hs _ hi⟩

lemma reed_data : StepData 0.051 (-stepBudget) J.g J.e J.reed :=
  h.step_data _ fun _ hi => (h.reed_ok hi).safe.mono width_le le_rfl

omit [Bench] in
lemma quoted : Quoted J.g [] (offer late) where
  slot := (prints J.f).mono fun hp => hp.1
  range := .all (range late)
  rows := by
    evt [h.era] with he
    intro k hk _
    rw [← he]
    exact quote_ok _ k hk

variable [ExportPricing]

lemma rule : ExportRule J.g J.n [] (offer late) :=
  ExportPricing.rule h.fit.aboard J.n h.quoted

/-- Replacement by linear tokens has sufficiently small error in quoted output. -/
lemma replace :
    K.TrPays (error late) (J.expOut late J.feed - J.expOut late J.reed) := by
  apply TrPays.mono _ (room late)
  refine h.rule.lip (h.step_data _ fun _ hi => h.feed_safe hi) h.reed_data
    ?_ (fun _ hi => h.reduction hi)
  simp only [sub_self]
  intro x hx
  exact Gauge.Dom.zero

/-- It now suffices to identify the exported bare sums on the new feed. -/
lemma rows {v : ℋ ℤ} (hv : Tone v) :
    K.Pays (error late) (J.expOut late J.reed v -
      J.g.expSum (offer late) J.e J.n J.reed [] v) := by
  have he : error late ≤ minIn late - stepLoss := by price only [room late]
  apply Pays.mono _ he
  refine h.rule.bare h.reed_data ?_ (.all <| floor_le _) hv
  evt [h.era] with he'
  rw [← he']
  exact price_floor _

end Ready

/-! ## Mask replacement on positive bare outputs -/

namespace Job

def diff (J : Job) : Job := { J with L := { J.L with mask := J.L.mask - 1 } }

def base (J : Job) (u : Bool) := if flashUses J.f u then J.d 1 else 0

def line (J : Job) (u : Bool) := J.L.line J.f (J.f.key u)

variable [Cur] (J : Job) (u : Bool)

def small := cut true • J.base u

def signal := K.val⁻¹ • J.line u

/-- Inputs used in flash. -/
def leaves := flashLeaves J.e (J.small u) J.f J.n (J.signal u)

def showRow := J.g.bare J.e J.n (J.f.key u)

def flash (d : Profile) (S : Glyph) := flashAux J.e d J.f u J.n S

lemma front_first : J.front (leaf J.f u 0) =
    pull J.f (leaf J.f u 0) J.e J.n (J.signal u) := by
  unfold front reed
  rw [ite_eq_right (by simp [leaf_drive]), fundamental_one]
  rfl

lemma front_last : J.front (leaf J.f u 2) =
    pull J.f (leaf J.f u 2) J.e J.n J.L.mask := by
  unfold front reed
  rw [ite_eq_right (by simp [leaf_drive]), fundamental_one]
  rfl

lemma leaves_last : J.leaves u (leaf J.f u 2) =
    pull J.f (leaf J.f u 2) J.e J.n 1 := by
  unfold leaves flashLeaves finalFeedPos
  rw [ite_eq_right (by simp [leaf_drive])]
  rfl

lemma off_last (i : Addr) (hi : i ∈ (row J.f u).inputs) (hne : i ≠ leaf J.f u 2) :
    J.front i = J.leaves u i := by
  rw [inputs_eq] at hi
  obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hi
  unfold front reed leaves flashLeaves finalFeedPos
  split
  · rename_i h
    unfold small base
    rw [ite_eq_left ((leaf_drive ..).mp h).1]
    rfl
  · rw [fundamental_one]
    fin_cases j
    · rfl
    · rfl
    · contradiction

end Job

lemma Masked.signal (h : Masked J) (u : ℋ Bool) {y z' : ℋ (X 3)}
    (hy : ¬ K.Negl (J.signal u y)) (hnear : K.Bd (-m / 2) (z' - y)) :
    K.Negl (J.diff.L.mask z') := by
  by_contra hz
  have ht (v : Bool) : K.Negl ((if J.f.key v = J.f.key u then J.L.text v else 0) y) := by
    by_cases he : Ev (J.f.key v = J.f.key u)
    · have hv : K.Negl (J.L.text v y) := by
        by_contra hn
        exact hz (h v y z' hnear hn)
      apply hv.congr
      evt [he]
      rw [ite_eq_left he]
    · apply Negl.zero.congr
      evt [Ev.not_iff.mpr he] with hn
      rw [ite_eq_right hn]
      rfl
  have hl : K.Negl (J.line u y) := (ht false).add (ht true)
  apply hy
  change K.Negl (K.val⁻¹ • J.line u y)
  intro p
  simpa only [zero_add] using factor.smul (hl p)

namespace Ready
variable (h : Ready late J)
include h

lemma in_row {u : ℋ Bool} (hi : Ev (i ∈ (row J.f u).inputs)) : Ev (i ∈ J.g.ins) := by
  obtain ⟨j, hj⟩ := parse hi
  exact (hj.socket h.fit).input

lemma line (u : ℋ Bool) : Glyph.Good flashTop letterFloor (J.line u) := good_line h.text _ _

lemma signal (u : ℋ Bool) : Glyph.Good flashTop letterFloor (J.signal u) :=
  (h.line u).smul_zero factor

lemma diff : Ready late J.diff :=
  ⟨h.fit, h.era, ⟨h.text.msg, h.text.mask.sub good_one⟩, h.back, h.drive⟩

lemma base (u : ℋ Bool) : K.Rapid (flashTop - a) 0 (J.base u) := by
  by_cases hu : Ev (flashUses J.f u = true)
  · exact (h.drive.safe.rapid 1).congr (hu.mono fun h => (ite_eq_left h).symm)
  · exact Rapid.zero.congr ((Ev.not_iff.mpr hu).mono fun h => (ite_eq_right h).symm)

variable [Ladder]

lemma data {d : ℋ Profile} (hd : K.Rapid (flashTop - a) 0 d)
    {S : ℋ Glyph} (hs : Glyph.Good flashTop letterFloor S) :
    FlashData flashTop 0 letterFloor J.e d S :=
  ⟨cap_top.1, cap_top.2, h.back, hd, hs⟩

lemma small (u : ℋ Bool) : K.Rapid (flashTop - a) 0 (J.small u) :=
  ((h.base u).smul (cut_bd true)).mono le_rfl (by price only)

variable [Bench] (u : ℋ Bool)

lemma leaves : LeafOK J.g (J.f.key u) testWidth (J.leaves u) :=
  Burst.ok (h.data (h.small u) (h.signal u)) h.fit _ _

lemma front {x : ℝ} (hx : flashTop - a ≤ x) : LeafOK J.g (J.f.key u) x J.front :=
  fun _ hi => ⟨_, ((h.reed_ok (h.in_row hi)).safe.rapid 1).mono hx le_rfl⟩

lemma dead (hm : Masked J) : K.Vanish (J.showRow u J.diff.front) := by
  have hχ := h.diff.front u (x := χ / 4) (by price only [top_eq])
  intro w
  by_contra he
  have ht := atLeaf J.f u 0
  have hl := atLeaf J.f u 2
  obtain ⟨y, by₁, ny⟩ := touch (ht.slot h.fit (by decide)) h.back hχ he ht.mem
    (h.signal u) (.all (J.diff.front_first u))
  obtain ⟨z', bz, nz⟩ := touch (hl.slot h.fit (by decide)) h.back hχ he hl.mem
    h.diff.text.mask (.all (J.diff.front_last u))
  have hb := bz.sub by₁
  simp only [sub_sub_sub_cancel_right] at hb
  exact nz (hm.signal u ny (hb.mono (by price only)))

lemma mask (hm : Masked J) :
    K.Similar (J.showRow u J.front) (J.showRow u (J.leaves u)) := by
  -- Add the mask defect at the last input. All other inputs are identical.
  have hl := atLeaf J.f u 2
  have hs := hl.slot h.fit (by decide)
  have hadd := hs.add h.back J.n h.diff.text.mask good_one
  have ht : K.Similar (J.showRow u J.front)
      (J.showRow u J.diff.front + J.showRow u (J.leaves u)) := by
    refine (h.fit.aux u).bare.add h.back.full J.n
      (h.front u width_le) (h.diff.front u width_le) (h.leaves u) hl.mem ?_ ?_
    · apply hadd.congr
      · evt []
        rw [J.front_last]
        exact congrArg _ (sub_add_cancel ..)
      · evt []
        exact congrArg₂ (· + ·) (J.diff.front_last u).symm (J.leaves_last u).symm
    · intro i hi hne
      constructor
      · apply Similar.of_eq
        evt [hi, hne]
        exact (J.off_last _ _ hi hne).trans (J.diff.off_last _ _ hi hne).symm
      · apply Similar.of_eq
        evt [hi, hne]
        exact J.off_last _ _ hi hne
  refine ht.trans ?_
  unfold Similar
  simp only [add_sub_cancel_right]
  exact h.dead u hm

end Ready

/-! ## One row at the fundamental, after restoring price and drive -/

namespace Job
variable [Cur] (J : Job)

def read (v : ℤ) (k : Addr) :=
  (J.g.recipe.row k).read v J.reed

def raw (v : ℤ) (k : Addr) :=
  J.g.rawBare J.e J.n k v (J.read v k)

def term (late : Bool) (v : ℤ) (k : Addr) :=
  J.g.expGain (offer late) k • J.raw v k

/-- Intended price-adjusted output applied to a glyph. -/
def image (late u : Bool) (S : Glyph) :=
  cut late • K.val⁻¹ • J.flash u (J.base u) S

end Job

omit [Epoch] in
lemma complex {r : ℋ ℝ} (hr : K.Bd 0 r) : K.Modt (r • (1 : ℂ)) :=
  (hr.smul (K.const_bd 1)).modt

namespace Ready
variable [Ladder] [Bench] (h : Ready late J) (u : ℋ Bool)
include h

lemma rescale :
    K.Similar (cut late • J.flash u (J.base u) (J.signal u)) (J.image late u (J.line u)) := by
  have hs := output_smul (h.data (h.base u) (h.line u)) h.fit u J.n (complex factor)
  simp only [smul_assoc, one_smul] at hs
  exact hs.smul (cut_bd late).modt

lemma drive_scale (hu : Ev (flashUses J.f u = true)) :
    K.Similar (J.flash u (J.small u) (J.signal u))
      (cut true • J.flash u (J.base u) (J.signal u)) := by
  have hs := output_drive_smul (h.data (h.base u) (h.signal u)) h.fit J.n
    (complex (cut_bd true)) hu
  simp only [smul_assoc, one_smul] at hs
  exact hs

lemma row_scaled :
    K.Similar
      (J.g.expGain (offer late) (J.f.key u) • J.showRow u (J.leaves u))
      (J.image late u (J.line u)) := by
  apply Similar.trans _ (h.rescale u)
  by_cases hu : Ev (flashUses J.f u = true)
  · apply (h.drive_scale u hu).congr
    · evt [hu, h.era] with hu hl
      unfold Job.g
      rw [← hl, gain_price, ite_eq_left hu, one_mul]
      rfl
    · evt [hu, h.era] with hu hl
      rw [← hl, uses_late hu]
  · apply Similar.of_eq
    evt [Ev.not_iff.mpr hu, h.era] with hu hl
    unfold Job.g
    rw [← hl, gain_price, ite_eq_right hu, mul_smul]
    change cut _ • J.flash u (J.small u) (J.signal u) = _
    unfold Job.small Job.base
    rw [ite_eq_right hu, smul_zero]

variable [ExportPricing]

lemma gain : K.Modt (J.g.expGain (offer late) (J.f.key u)) :=
  (ExportPricing.gain h.fit.aboard (mem_key ..) h.quoted (.all rfl)).modt

lemma row_one (hm : Masked J) :
    K.Similar (J.term late 1 (J.f.key u)) (J.image late u (J.line u)) := by
  have ht : K.Similar (J.raw 1 (J.f.key u)) (J.showRow u J.front) :=
    (h.fit.aux u).raw_to_bare_real h.back.full J.n fun _ hi =>
      let hh := h.reed_ok (h.in_row hi)
      ⟨_, hh.safe.mono width_le le_rfl, hh.real⟩
  exact ((ht.trans (h.mask u hm)).smul (h.gain u)).trans (h.row_scaled u)

/-- Off the two fundamental harmonics the read at the first slot is zero. -/
lemma row_zero {v : ℋ ℤ} (hv : Tone v) (hp : Ev (v ≠ 1)) (hm : Ev (v ≠ -1)) :
    K.Similar (J.term late v (J.f.key u)) 0 := by
  have hok : LeafOK J.g (J.f.key u) testWidth (J.read v (J.f.key u)) :=
    fun _ hi => ⟨_, (h.reed_data.input (h.in_row hi)).rapid _⟩
  have hi := atLeaf J.f u 0
  have hz : Ev (J.read v (J.f.key u) (leaf J.f u 0) = 0) := by
    evt [reed_slot (hi.slot h.fit (by decide)), h.fit.tone hi, hp, hm] with he ht hp hm
    change J.reed (leaf J.f u 0) ((row J.f u).tone v (leaf J.f u 0)) = 0
    rw [← he, ht v, show Far.sign (0 : Fin 3) = 1 from rfl, one_mul]
    exact fundamental_of_ne _ hp hm
  have ht := ((h.fit.aux u).raw hv).smul h.back.full J.n hok hok hi.mem (K.const_bd 0).modt
    (by simp only [zero_smul]; exact Similar.of_eq hz) (fun _ _ _ => .refl)
  simp only [Gate.inputScalar, Bool.false_and, Bool.false_eq_true, ↓reduceIte, zero_smul] at ht
  simpa only [smul_zero] using! ht.smul (h.gain u)

end Ready

/-! ## Sum over keys -/

lemma keys_sum [Cur] (f : Fibre) (t : Addr → Profile) :
    ∑ k ∈ (finalGate f).rowsFor [], t k =
      if f.doubled then ∑ u, t (f.key u) else t (f.key true) := by
  have hr : (finalGate f).rowsFor [] = f.starGate.keys :=
    Finset.filter_true_of_mem fun _ _ => rfl
  rw [hr]
  cases hd : f.doubled <;>
    simp [Fibre.starGate, Far.StarGate.shared, Fibre.key, hd]

lemma sum_rule (late : Bool) (J : ℋ Job) (v : ℋ ℤ) (G : ℋ Profile)
    (both : Ev (J.f.doubled = true) →
      K.Similar (∑ u, J.term late v (J.f.key u)) G)
    (single : Ev (¬ J.f.doubled = true) → K.Similar (J.term late v (J.f.key true)) G) :
    K.Similar (J.g.expSum (offer late) J.e J.n J.reed [] v) G := by
  change K.Similar (∑ k ∈ (finalGate J.f).rowsFor [], J.term late v k) G
  simp only [keys_sum]
  by_cases hd : Ev (J.f.doubled = true)
  · exact (Similar.of_eq (hd.mono fun h => ite_eq_left h)).trans (both hd)
  · rw [← Ev.not_iff] at hd
    exact (Similar.of_eq (hd.mono fun h => ite_eq_right h)).trans (single hd)

def Job.result [Cur] (J : Job) (late : Bool) : Profile :=
  ∑ u, J.image late u (J.L.text u)

lemma Job.merged [Cur] (J : Job) (late : Bool) (hd : ¬ J.f.doubled = true) :
    J.image late false = J.image late true := by
  funext S
  simp only [image, flash, base, flashUses, flashAux, Fibre.key,
    Bool.eq_false_iff.mpr hd, Bool.false_and]

namespace Ready
variable [Ladder] [Bench] [ExportPricing] (h : Ready late J)
include h

omit [ExportPricing] in
lemma merge (hd : Ev (¬ J.f.doubled = true)) :
    K.Similar (J.image late true (J.line true)) (J.result late) := by
  have hadd := output_add (h.data (h.base true) (h.text.msg false)) h.fit true J.n (h.text.msg true)
  apply ((hadd.smul factor.modt).smul (cut_bd late).modt).congr
  · evt [hd]
    have he : J.line true = J.L.text false + J.L.text true := by
      simp [Job.line, Letter.line, Fibre.key, Bool.eq_false_iff.mpr hd]
    rw [he]
    rfl
  · evt [hd]
    rw [Job.result, Fintype.sum_bool, J.merged late hd, smul_add, smul_add]
    exact add_comm _ _

lemma sum_one (hm : Masked J) :
    K.Similar (J.g.expSum (offer late) J.e J.n J.reed [] 1) (J.result late) := by
  apply sum_rule
  · intro hd
    apply Similar.sum
    intro u _
    apply (h.row_one u hm).trans
    apply Similar.of_eq
    evt [hd]
    apply congrArg
    cases u <;> simp [Job.line, Letter.line, Fibre.key, hd]
  · exact fun hd => (h.row_one true hm).trans (h.merge hd)

lemma sum_zero {v : ℋ ℤ} (hv : Tone v) (hp : Ev (v ≠ 1)) (hm : Ev (v ≠ -1)) :
    K.Similar (J.g.expSum (offer late) J.e J.n J.reed [] v) 0 := by
  apply sum_rule
  · intro _
    simp only [Fintype.sum_bool]
    simpa only [add_zero] using (h.row_zero true hv hp hm).add (h.row_zero false hv hp hm)
  · exact fun _ => h.row_zero true hv hp hm

end Ready

/-! ## Complete the comparison by reality; undo quote -/

namespace Ready
variable [Ladder] [Bench] [ExportPricing] (h : Ready late J)
include h

lemma approx_reed (hm : Masked J) :
    K.TrPays (error late) (J.expOut late J.reed - fundamental (J.result late)) := by
  refine near_fund
    (h.rule.safe h.reed_data ⟨by price only, le_rfl⟩ (by price only))
    (h.rule.real h.reed_data fun _ hi => (h.reed_ok hi).real) ?_ ?_
  · exact (h.rows Tone.one).of_similar (.sub .refl (h.sum_one hm))
  · intro v hv hp hn
    simpa only [sub_zero] using (h.rows hv).of_similar (.sub .refl (h.sum_zero hv hp hn))

omit [Ladder] [Bench] [ExportPricing] in
lemma unquote :
    Ev (K.val ^ (-offer late) • (J.expOut late J.feed - fundamental (J.result late)) =
        J.out - J.ideal) := by
  evt [h.era] with he
  change K.val ^ (-offer late) • (K.val ^ offer late • J.out - fundamental _) = _
  rw [smul_sub, smul_smul, ← Real.rpow_add K.pos, neg_add_cancel, Real.rpow_zero, one_smul]
  unfold Job.ideal letterIdeal Job.result Job.image cut
  rw [he, ← Finset.smul_sum, ← Finset.smul_sum, fundamental_smul, smul_smul,
      ← Real.rpow_add K.pos, show -offer late + -D late = -outputPrice late by unfold offer; ring]
  rfl

lemma approx (hm : Masked J) :
    K.TrPays (outputPrice late + inputPrice late / 2) (J.out - J.ideal) := by
  have hv := h.replace.add (h.approx_reed hm)
  simp only [sub_add_sub_cancel] at hv
  have hk : K.Bd (-offer late) (K.val ^ (-offer late)) := by vdom
  exact ((hv.smul hk).congr h.unquote).mono (by unfold offer error; price only)

end Ready

end Post

-- end internal

public theorem letterKit : Usually LetterKit := /-impl-/ by
  generic e =>
    have : Bench := demand% bench
    have : ExportPricing := demand% exportPricing
    have : Ladder := demand% ladder
    exact {
      approx := fun {b f} hf hb {L} hL hm {e} he n {d} hd =>
        let J : ℋ Post.Job := ⟨f, L, e, n, d⟩
        let h : Post.Ready b J := ⟨hf, hb, hL, he, hd⟩
        h.approx hm
      payload := fun hf _ _ _ hL _ hi => Post.payload ((slot_iff hf).mpr hi) hL
    }

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

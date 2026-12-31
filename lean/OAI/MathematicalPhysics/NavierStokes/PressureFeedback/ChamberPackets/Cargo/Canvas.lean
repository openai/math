module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.Cargo.Glint

/-!
# Pasting a leaf

This is for the low (general, probe-standard-band) tests.
We have a right piece starting at the meeting time, a left piece
ending at the pivot. Both are fit for the virtual stage (deck).
So we can splice to give a whole leaf; we also include an ambient
drive operating after the pivot.

The main task is to price the defect of this leaf in probe norm
(`Canvas.settled`). We assume control of the pieces and especially
of the difference where they overlap, to the accuracy needed in
probe increments (very sharp). Through the pivot, compare with
the left piece to price the defect; then just add the incremental
error of the right piece (no splice there).

Use the leaf in two ways:

* `Canvas.relay`: to *pay for* emission of the right piece after
  the pivot, by recording that it's also emission from a compatible
  leaf with defect controlled. This is so we can continue via RR
  into pressure response.
* `Canvas.bare`: to invoke RR stability (`Bare` version; no
  ambient drive), actually bounding the momentum of the right
  piece after the pivot.

Finally `Surf`: usually the right piece comes from a calculation
on actual labels starting even before meeting. The momentum
doesn't change; it happens to be admissible also on the virtual
tail. This entails an issue in passive gaps treated separately
(ProjectionThroughPassiveGaps.lean).
-/

open OAI.Analysis.AsymptoticField SeparatedParameters
open Tropical OAI.Analysis.PotentialTheory.BiotSavart
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.ChamberPackets.Cargo

open Analysis.AsymptoticField Set Filter
open Relay hiding Ang probe
open scoped FastCol Matrix Matrix.Norms.Elementwise
open MovingDomain
open scoped DiffRules MatRules

variable [Scale]
variable {s : Scene} {p : Placement} {t : 𝓡} {k : PacketField}
variable [param : Params] {x : AsymptoticVector3}

/-! ## The incident and creation of a leaf -/

/-- Admissible ambient incident on the virtual deck; silent through the pivot. -/
structure Harp (s : Scene) (w : Stream) : Prop where
  hem : Hem s.g (pull s.virtual w)
  clear : ∀ᶠ b in atTop, ∀ t ∈ s.deck.sea b, Clear s s.virtual w t
  silent : ∀ t ∈ s.early.span, ∀ x ∈ s.g.W, ∀ θ, pull s.virtual w (t, x, θ) = 0

lemma Harp.zero : Harp s 0 :=
  ⟨Hem.zero, Eventually.of_forall fun _ _ _ => clear_zero, fun _ _ _ _ _ => rfl⟩

/-- Total velocity on labels (components still in the physical frame). -/
abbrev song (s : Scene) (p : Placement) (k : PacketField) (w : Stream) :=
  selfVel s p k + pull p w

/-- Produce a leaf (momentum and Piola velocity). -/
def score (s : Scene) (k : PacketField) (w : Stream) : Leaf :=
  ⟨k, helm s.virtual (song s s.virtual k w)⟩

/-- Post for the same leaf: ambient incident and emission. -/
abbrev program (s : Scene) (k : PacketField) (w : Stream) : Post :=
  ⟨w, emit (mass s s.virtual k 0)⟩

/-- Momentum and ambient incident fit to produce a leaf. -/
structure Choir (s : Scene) (k : PacketField) (w : Stream) : Prop
    extends Piece s s.virtual s.deck k, House s, Harp s w

variable {w : Stream}

omit [Params] in
lemma score_v (f : Full s s.virtual t) (hx : x ∈ s.g.W) (θ) :
    (score s k w).v s.g (t, x, θ) = song s s.virtual k w (t, x, θ) := f.cancel hx θ _

section

variable {E : Type} {E₀ : ℕ → Type} [Model E E₀] [NormedAddCommGroup E] [NormedSpace 𝓡 E]

lemma Shawl.reg {g : Deck} {f : Pt → E} (h : Shawl g f) :
    RegularOn f (g.span ×ˢ (g.W ×ˢ univ)) :=
  let ⟨_, m⟩ := h.mild
  m.reg.mono (prod_mono (g.span_subset_sea _) subset_rfl)

lemma Shawl.time {g : Deck} {f : Pt → E} (h : Shawl g f) (hx : x ∈ g.W) (θ) :
    NearlyInternalOn (fun t => f (t, x, θ)) g.span :=
  (h.reg.holdRight ⟨hx, trivial⟩).ni

lemma Shawl.angle {g : Deck} {f : Pt → E} (h : Shawl g f)
    (ht : t ∈ g.span) (hx : x ∈ g.W) :
    NearlyInternalOn (fun θ => f (t, x, θ)) univ :=
  ((h.reg.holdLeft ht).holdLeft hx).ni

end

namespace Choir

variable (h : Choir s k w)
include h

lemma melody : Hem s.g (song s s.virtual k w) :=
  h.voice.add h.hem

lemma helm : Hem s.g (score s k w).a where
  toShawl := h.F.adjugate.mulVec h.melody.toShawl
  tame t ht x hx θ := by
    obtain ⟨b, _, _, v, _⟩ := h.replay
    exact band_mulVec (band_adj (v.frameTame (t, x, θ)
      ⟨s.deck.span_subset_sea b ht, hx, trivial⟩)) (h.melody.tame t ht x hx θ)

lemma notice : Notice s.g.toDesk (program s k w) (s.g.sect 0 s.g.leaf)
    (s.g.sect 0 ((score s k w).m s.g)) (s.g.sect 0 ((score s k w).v s.g)) := by
  have e t (ht : t ∈ s.deck.span) :
      send s.g.W (MovingDomain.freeze (s.g.sect 0 s.g.leaf) t)
        (MovingDomain.freeze (s.g.sect 0 ((score s k w).m s.g)) t) =
      NearlyInternal.cLeray (slice s s.virtual k t 0) := by
    rw [send, slice_def]
    congr 1
    refine ((h.float ht).chart 0).put_congr (fun _ _ => rfl) (fun x hx => ?_)
    unfold cutAt address density
    rw [inv_of_det_one (h.fullDeck ht x hx _)]
    rfl
  constructor
  · intro t ht x hx
    rw [e t ht, add_comm, Deck.sect, score_v (h.fullDeck ht) hx]
    exact congrArg₂ (· + ·) (cutAt_selfVel x) rfl
  · intro t ht x _
    rw [e t ht]
    rfl

/-- The leaf produced is compatible; we can move to pricing its defect. -/
lemma candidate [NearlyInternal.ColKernelTheory] : ∀ᶠ b in atTop, ∀ᶠ c in atTop,
    Candidate s.g b c (program s k w) (score s k w) := by
  filter_upwards [h.letter.vector h.deck, h.helm.vector h.deck, h.jacket, h.clear, h.full_virtual]
    with b v a f w' u
  filter_upwards [eventually_ge_atTop b] with c hc
  refine ⟨v.mono le_rfl hc, a.mono le_rfl hc,
    fun _ hz n => (f.2 _ hz.1).onboard _ ⟨hz.2.1, fun hx => n (h.sub hx)⟩ _,
    fun β t ht => ((f.2 _ ht).split (w' t ht) β).div, ?_, h.notice⟩

  intro β t ht
  refine (((f.2 _ ht).split (w' t ht) β).congr h.room.1 (fun _ _ => rfl) ?_).curl
  intro x hx
  rw [MovingDomain.freeze, Deck.sect, Leaf.grad, score_v (u t ht) hx]
  rfl

/-- Recover leaf defect from the label-covector primitive. -/
lemma score_defect (ht : t ∈ s.g.span)
    (hx : x ∈ s.g.W) (θ pulse) :
    (score s k w).defect s.g pulse (t, x, θ) =
      k (t, x, θ) - reach s.virtual (song s s.virtual k w) s.g.start t x θ - pulse (t, x, θ) := by
  have sub : uIcc s.g.start t ⊆ s.deck.span := by
    rw [uIcc_of_le ht.1]
    exact Icc_subset_Icc_right ht.2
  rw [Leaf.defect, reach, sub_eq_add_neg _ (intervalIntegral ..)]
  congr 2
  have j := (((h.helm.time hx θ).mono sub).hasCI.const_mulVec (s.g.B (t, x, θ))).neg
  refine (neg_eq_iff_eq_neg.mpr ?_).symm
  refine (j.congr (fun u hu => ?_)).eq
  change -(s.g.B (t, x, θ) *ᵥ _) = turn _ _ _
  rw [h.spin t ht x hx, neg_neg, turn, inv_of_det_one (h.fullDeck (sub hu) x hx θ)]
  rfl

lemma defect_ni (ht : t ∈ s.g.span)
    (hx : x ∈ s.g.W) {pulse : PacketField}
    (hp : NearlyInternalOn (fun θ => pulse (t, x, θ)) univ) :
    NearlyInternalOn (fun θ => (score s k w).defect s.g pulse (t, x, θ)) univ := by
  simp only [Leaf.defect, h.spin t ht x hx]
  refine NearlyInternalOn.sub ((h.letter.angle ht hx).add
    ((NearlyInternalOn.cross ?_ (h.η.angle ht hx)).neg)) hp
  refine NearlyInternalOn.intervalIntegral_const (h.helm.reg.ni.comp (.prod NearlyInternalOn.id.snd
    (.prod (.const _) NearlyInternalOn.id.fst)) ?_)
  rw [uIcc_of_le ht.1]
  exact fun _ hz => ⟨⟨hz.2.1, hz.2.2.trans ht.2⟩, hx, trivial⟩

lemma outside (ht : t ∈ s.g.span)
    (hx : x ∈ s.g.W \ s.active) (θ) {pulse : PacketField} (hp : pulse (t, x, θ) = 0) :
    (score s k w).defect s.g pulse (t, x, θ) = 0 := by
  rw [Leaf.defect, h.spin t ht x hx.1, h.rig.supported x hx, hp, map_zero,
    neg_zero, add_zero, sub_zero]
  exact (h.still ht).onboard x hx θ

end Choir

/-! ## The paste lemma -/

variable {l r pulse : PacketField} {m : ℝ}

/-- Error of increment. -/
abbrev scar (p : Placement) (k v : PacketField) (a t : 𝓡) (x : AsymptoticVector3) (θ : Relay.Ang) :=
  k (t, x, θ) - reach p v a t x θ - k (a, x, θ)

/-- Right piece satisfies its primitive equation with small error,
starting at the pivot. -/
def Stitched (s : Scene) (p : Placement) (k v : PacketField) (e : ℝ) : Prop :=
  ∀ t ∈ s.aft, ∀ x ∈ s.active, ∀ θ, ‖scar p k v s.pivot t x θ‖ ≤ e

/-- Early piece exact. -/
structure Opening (s : Scene) (l pulse : PacketField) : Prop where
  piece : Piece s s.virtual s.early l
  pulse : ∀ t ∈ s.deck.span, ∀ x ∈ s.g.W, ∀ θ, pulse (t, x, θ) = l (s.deck.start, x, θ)
  law : ∀ t ∈ s.early.span, ∀ x ∈ s.active, ∀ θ,
    l (t, x, θ) = l (s.deck.start, x, θ) +
      reach s.virtual (selfVel s s.virtual l) s.deck.start t x θ

/-- Inputs to the paste. Through the overlap we require a precise
match (in particular in probe oscillation) between the pieces;
afterwards the right piece must solve accurately in the sense of
covector increments, including drive. -/
structure Canvas (s : Scene) (l r pulse : PacketField) (w : Stream) (m : ℝ) : Prop
    extends House s, Harp s w where
  left : Opening s l pulse
  right : Piece s s.virtual s.tail r
  cost : 0 ≤ m
  meetK : ∀ t ∈ s.both.span, ∀ x ∈ s.active,
    Duo (fun θ => r (t, x, θ) - l (t, x, θ)) m
  meetV : ∀ t ∈ s.both.span, ∀ x ∈ s.active,
    Duo (fun θ => selfVel s s.virtual r (t, x, θ) - selfVel s s.virtual l (t, x, θ)) m
  stitch : Stitched s s.virtual r (song s s.virtual r w) (m / pool)

lemma Stagecraft.dawn (h : Stagecraft s) : s.deck.start ∈ s.early.span :=
  left_mem_Icc.mpr h.early.long.le

lemma Stagecraft.noon (h : Stagecraft s) : s.pivot ∈ s.early.span :=
  right_mem_Icc.mpr h.early.long.le

lemma Stagecraft.wide (h : Stagecraft s) (ht : t ∈ s.deck.span) :
    ‖t - s.deck.start‖ ≤ 1 :=
  (col_step (Icc_subset_uIcc ht)).trans h.shortDeck

lemma Stagecraft.rising_both (h : Stagecraft s) (ht : t ∈ s.early.span) (hz : rise s t ≠ 0) :
    t ∈ s.both.span := ⟨(h.rising.support t (h.early_deck ht) hz).1, ht.2⟩

/-- Velocity of spliced momentum (including ambient). -/
abbrev posters (s : Scene) (l r : PacketField) (w : Stream) :=
  song s s.virtual (splice s l r) w

/-- Defect of spliced momentum. -/
abbrev debt (s : Scene) (l r pulse : PacketField) (w : Stream) :=
  (score s (splice s l r) w).defect s.g pulse

abbrev bill (m : ℝ) := fee 878 ^ 8 * m

namespace Canvas

variable (h : Canvas s l r pulse w m)
include h

lemma le : m ≤ bill m := by
  have i : 1 ≤ fee 878 := Real.one_le_exp (param.B_pos _).le
  trop [i, h.cost]

lemma nonneg : 0 ≤ bill m := h.cost.trans h.le

lemma canvasK (ht : t ∈ s.early.span) (hx : x ∈ s.active) :
    Duo (fun θ => splice s l r (t, x, θ) - l (t, x, θ)) (bill m) := by
  apply Duo.mono _ h.le
  simp only [splice_eq, add_sub_cancel_left]
  by_cases hz : rise s t = 0
  · simp only [hz, zero_smul]
    exact .zero h.cost
  · exact (h.meetK t (h.rising_both ht hz) x hx).smul (rise_norm ..)

variable [NearlyInternal.ColKernelTheory]

lemma choir : Choir s (splice s l r) w :=
  { h.toHouse with
    toPiece := h.left.piece.splice_piece h.rigDeck h.right
    toHarp := h.toHarp }

lemma posts : Line s (posters s l r w) s.deck.span :=
  fun _ hx => h.choir.melody.time (h.inner hx)

lemma canvasV (ht : t ∈ s.early.span) (hx : x ∈ s.active) :
    Duo (fun θ =>
      shaft s.virtual (posters s l r w) x θ t -
      shaft s.virtual (selfVel s s.virtual l) x θ t) (bill m) := by
  simp only [shaft, posters, song, Pi.add_apply, h.silent t ht x (h.inner hx),
    add_zero, ← turn_sub, splice_vel h.left.piece.toBoat h.right.toBoat ht, add_sub_cancel_left]
  by_cases hz : rise s t = 0
  · simp only [hz, zero_smul, turn_zero]
    exact .zero h.nonneg
  · have a := h.rising_both ht hz
    exact ((h.meetV t a x hx).smul (rise_norm ..)).tail h.toHouse (h.both_tail a) hx

lemma canvasCI (ht : t ∈ s.early.span) (hx : x ∈ s.active) :
    Duo (fun θ =>
      reach s.virtual (posters s l r w) s.deck.start t x θ -
      reach s.virtual (selfVel s s.virtual l) s.deck.start t x θ) (bill m) := by
  have a := h.posts.shaft_ni h.rigDeck (h.early_deck h.dawn) (h.early_deck ht) hx
  have b := h.left.piece.line.shaft_ni h.left.piece.toRig h.dawn ht hx
  simp only [reach, ← intervalIntegral_sub (a _) (b _)]
  exact .integral (h.wide (h.early_deck ht)) (fun θ => (a θ).sub (b θ))
    (fun _ hu => h.canvasV (uIcc_subset_Icc h.dawn ht hu) hx)

lemma debt_eq (ht : t ∈ s.deck.span) (hx : x ∈ s.active) (θ) :
    debt s l r pulse w (t, x, θ) =
      splice s l r (t, x, θ) - reach s.virtual (posters s l r w) s.deck.start t x θ -
        l (s.deck.start, x, θ) := by
  rw [debt, h.choir.score_defect ht (h.inner hx),
    h.left.pulse t ht x (h.inner hx)]

/-- Through pivot: all defect stems from difference to the left. -/
lemma debt_early (ht : t ∈ s.early.span) (hx : x ∈ s.active) :
    Duo (fun θ => debt s l r pulse w (t, x, θ)) (bill m) := by
  refine ((h.canvasK ht hx).sub (h.canvasCI ht hx)).congr fun θ => ?_
  rw [h.debt_eq (h.early_deck ht) hx, h.left.law t ht x hx]
  abel

omit [NearlyInternal.ColKernelTheory] in
lemma posters_aft (ht : t ∈ s.aft) (x θ) :
    posters s l r w (t, x, θ) = song s s.virtual r w (t, x, θ) :=
  congrArg₂ (· + ·) ((h.right.float (h.aft_tail ht)).vel_congr
    (fun x _ θ => splice_aft h.toStagecraft ht l r x θ) x θ) rfl

omit h [NearlyInternal.ColKernelTheory] [Params] in
private lemma debt_sum (x y z p q : AsymptoticVector3) :
    x - (p + q) - z = (y - p - z) + (x - q - y) := by abel

/-- From pivot: add right-piece scar to the cost already incurred. -/
lemma debt_aft (ht : t ∈ s.aft) (hx : x ∈ s.active) :
    Duo (fun θ => debt s l r pulse w (t, x, θ)) (bill m) := by
  refine ((h.debt_early h.noon hx).add
    ((Duo.small (h.stitch t ht x hx)).mono h.le)).congr fun θ => ?_
  have t' := h.tail_deck (h.aft_tail ht)
  have p := h.early_deck h.noon

  have noon : s.pivot ∈ s.aft := ⟨le_rfl, h.stop⟩
  have e : reach s.virtual (posters s l r w) s.pivot t x θ =
      reach s.virtual (song s s.virtual r w) s.pivot t x θ :=
    intervalIntegral_congr (fun u hu => congrArg (turn s.virtual (u, x, θ))
      (h.posters_aft (uIcc_subset_Icc noon ht hu) x θ))
  rw [h.debt_eq t' hx, h.debt_eq p hx, scar,
    h.posts.join h.rigDeck (h.early_deck h.dawn) p t' hx,
    splice_aft h.toStagecraft ht, splice_aft h.toStagecraft noon, e]
  exact debt_sum ..

/-- Conclusion about the spliced momentum: a price on its defect. -/
lemma settled {d : ℝ} (hd : fee 878 * bill m ≤ d) :
    s.g.Costs (debt s l r pulse w) d := by
  refine costs_make h.toHouse (fun t ht x hx => h.choir.defect_ni ht hx
    ((h.left.piece.letter.angle h.dawn hx).congr
      (fun _ _ => h.left.pulse t ht x hx _))) ?_ hd
  intro t ht x hx
  by_cases ha : x ∈ s.active
  · rcases le_total t s.pivot with lo | hi
    · exact h.debt_early ⟨ht.1, lo⟩ ha
    · exact h.debt_aft ⟨hi, ht.2⟩ ha
  · refine (Duo.zero h.nonneg).congr fun θ => h.choir.outside ht ⟨hx, ha⟩ θ ?_
    exact (h.left.pulse t ht x hx θ).trans ((h.left.piece.still h.dawn).onboard x ⟨hx, ha⟩ θ)

lemma relay {d} (hd : fee 878 * bill m ≤ d) {M : Stream}
    (e : ∀ t ∈ s.aft, MovingDomain.freeze M t = slice s s.virtual r t 0) :
    Invitation.Relayable s w pulse M d := by
  filter_upwards [h.choir.candidate] with _ f
  filter_upwards [f] with _ c
  refine ⟨_, _, c, h.settled hd, rfl, fun t ht y => ?_⟩
  have f := (h.right.float (h.aft_tail ht)).slice_congr
    (fun x _ θ => splice_aft h.toStagecraft ht l r x θ) 0
  change NearlyInternal.cLeray (slice _ _ _ _ _) y = NearlyInternal.cLeray (MovingDomain.freeze M t) y
  rw [f, e t ht]

end Canvas

/-- RR stability (no incident / no control) available. -/
def Bail (s : Scene) : Prop :=
  ∀ᶠ b in atTop, ∀ᶠ h in atTop, Bare s.g b h

abbrev advance (m : ℝ) := fee 901 * (fee 879 * (fee 878 * bill m))

lemma Canvas.bare [NearlyInternal.ColKernelTheory] (h : Canvas s l r 0 0 m)
    (b : Bail s) (ht : t ∈ s.aft) (hx : x ∈ s.active) (θ) :
    ‖r (t, x, θ)‖ ≤ advance m := by
  obtain ⟨_, a, c⟩ := ((show ∀ᶠ _ in _, _ from b).and h.choir.candidate).exists
  obtain ⟨_, a, c⟩ := (a.and c).exists
  have d : 0 ≤ fee 878 * bill m := by trop [h.nonneg]
  have use := a c rfl d (h.settled le_rfl)
  rw [← splice_aft h.toStagecraft ht l r]
  exact costs_use h.toHouse (by trop [d]) use.1 (h.tail_deck (h.aft_tail ht))
    (h.inner hx) θ

/-! ## The last join on the tail -/

lemma House.same_slice (h : House s) (ht : t ∈ s.tail.span)
    (f : Still s s.actual k t) (g : Still s s.virtual k t) (β) :
    slice s s.actual k t β = slice s s.virtual k t β :=
  f.matching g (fun x hx => h.agree t ht x hx _) (fun _ _ => rfl)

/-- Actual payload, also admissible on the virtual tail. -/
structure Surf (s : Scene) (k : PacketField) : Prop extends Boat s s.actual s.rough k where
  ready : Piece s s.virtual s.tail k

/-- Its section-zero compact momentum. -/
abbrev showMass (s : Scene) (k : PacketField) := mass s s.actual k 0

/-- Scar estimate in actual placement from pivot. -/
abbrev Runs (s : Scene) (k : PacketField) (w : Stream) :=
  Stitched s s.actual k (song s s.actual k w)

variable {e : ℝ}

namespace Surf

variable (f : Surf s k) (h : House s)
include f h

lemma slices (ht : t ∈ s.tail.span) (β) :
    slice s s.actual k t β = slice s s.virtual k t β :=
  h.same_slice ht (f.still (f.tail_rough ht)) (f.ready.still ht) β

lemma same_vel (ht : t ∈ s.tail.span) (hx : x ∈ s.active) (θ) :
    selfVel s s.actual k (t, x, θ) = selfVel s s.virtual k (t, x, θ) := by
  rw [vel_at, vel_at, f.slices h ht, h.agree t ht x hx]

/-- Only active labels are charged, so runs are compatible. -/
lemma stitch (a : Runs s k w e) (le : e ≤ m) :
    Stitched s s.virtual k (song s s.virtual k w) m := by
  intro t ht x hx θ
  have p : s.pivot ∈ s.aft := ⟨le_rfl, f.stop⟩
  have E : reach s.virtual (song s s.virtual k w) s.pivot t x θ =
      reach s.actual (song s s.actual k w) s.pivot t x θ := by
    refine intervalIntegral_congr (fun u hu => ?_)
    have i := h.aft_tail (uIcc_subset_Icc p ht hu)
    rw [shaft, shaft, h.turn_tail i hx]
    simp only [song, Pi.add_apply, pull, f.same_vel h i hx, h.agree u i x hx]
  rw [scar, E]
  exact (a t ht x hx θ).trans le

variable [NearlyInternal.ColKernelTheory]

omit h in
lemma difference (g : Surf s l) : Surf s (k - l) :=
  ⟨f.toBoat.difference g.toBoat, f.ready.difference g.ready⟩

lemma receipt {d} (c : Canvas s l k pulse w m) (hd : fee 878 * bill m ≤ d) :
    Invitation.Relayable s w pulse (showMass s k) d :=
  c.relay hd (fun _ ht => f.slices h (f.aft_tail ht) 0)

end Surf

lemma Rig.density_le {r : Watch} (p' : Rig s p r) (ht : t ∈ r.span) (c : Holds s t m k) :
    Holds s t (fee 878 ^ 2 * m) (density p k) := by
  intro x hx θ
  unfold density
  trop [p'.icost ht (p'.inner hx) θ, c x hx θ]

variable [NearlyInternal.ColKernelTheory]

/-- Paste with a very tight absolute trace, hence cheap even in probe price. -/
lemma Surf.tight (f : Surf s k) (h : House s)
    (o : Opening s l pulse) (g : Harp s w)
    {C} (hc : 0 ≤ C) (cm : fee 878 ^ 2 * C ≤ m / pool)
    (trace : ∀ t ∈ s.both.span, Holds s t C (k - l))
    (a : Runs s k w e) (le : e ≤ m / pool) :
    Canvas s l k pulse w m := by
  have d : C ≤ m / pool := by
    refine le_trans ?_ cm
    have i : 1 ≤ fee 878 := Real.one_le_exp (param.B_pos _).le
    trop [hc, i]
  have cash : 0 ≤ m := by
    rw [le_div_iff₀ (by trop)] at d
    exact (show 0 ≤ C * pool by trop [hc]).trans d
  refine ⟨h, g, o, f.ready, cash,
    fun t ht x hx => Duo.small (fun θ => (trace t ht x hx θ).trans d),
    ?_, f.stitch h a le⟩
  intro t ht x _
  have i := f.ready.still (f.both_tail ht)
  have j := o.piece.still (f.both_early ht)
  have p := f.ready.density_le (f.both_tail ht) (trace t ht)
  apply Duo.small
  intro θ
  rw [← i.vel_sub j]
  exact ((i.difference j).emit_le (by trop [hc]) p _ _).trans cm

end PressureFeedback.ChamberPackets.Cargo

end

end OAI.MathematicalPhysics.NavierStokes

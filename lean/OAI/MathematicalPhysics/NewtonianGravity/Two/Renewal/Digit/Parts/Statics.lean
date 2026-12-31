module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.Renewal.Primitives

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Renewal.Digit.Parts

open Exec Set Metric Filter

variable {d : ℕ} {p : Problem d}

/-! # Part 1: stockpiling

## Word budgets

The word conditions used in `Template.Fits`, including precision linear in
the resolution index `n`.
-/

def Letter (n B : ℕ) (a : Gen d × ℝ) : Prop :=
  |a.2| ≤ B ∧ DyadAt (B*n) a.2

def Within (n B : ℕ) (w : Word d) : Prop :=
  w.length ≤ B ∧ ∀ a ∈ w, Letter n B a

/-- A bound uniform in resolution. -/
def Cheap (w : ℕ → Word d) : Prop :=
  ∃ B, ∀ᶠ n in atTop, Within n B (w n)

private lemma Letter.mono {n B A} {a : Gen d × ℝ} (h : Letter n B a) (l : B ≤ A) : Letter n A a :=
  ⟨h.1.trans (Nat.cast_le.mpr l), h.2.mono (Nat.mul_le_mul_right n l)⟩

lemma Within.dyadic {n B} {w : Word d} (h : Within n B w) : w.Dyadic :=
  fun a ha => (h.2 a ha).2.isDyad

lemma Cheap.append {u v : ℕ → Word d} (hu : Cheap u) (hv : Cheap v) :
    Cheap (fun n => u n ++ v n) := by
  obtain ⟨a, ha⟩ := hu
  obtain ⟨b, hb⟩ := hv
  refine ⟨a+b, ?_⟩
  filter_upwards [ha, hb] with n hu hv
  refine ⟨List.length_append ▸ Nat.add_le_add hu.1 hv.1, ?_⟩
  rw [List.forall_mem_append]
  exact ⟨fun _ h => (hu.2 _ h).mono (Nat.le_add_right ..),
    fun _ h => (hv.2 _ h).mono (Nat.le_add_left ..)⟩

lemma Cheap.fixed {w : Word d} (hw : w.Dyadic) : Cheap (fun _ => w) := by
  induction w with
  | nil => exact ⟨0, Eventually.of_forall fun _ => ⟨le_rfl, by simp⟩⟩
  | cons a w ih =>
    obtain ⟨ha, hw⟩ := Word.dyadic_cons.mp hw
    refine Cheap.append (u := fun _ => [a]) ?_ (ih hw)
    obtain ⟨m, hm⟩ := isDyad_iff.mp ha
    obtain ⟨k, hk⟩ := exists_nat_gt |a.2|
    refine ⟨m+k+1, ?_⟩
    filter_upwards [eventually_ge_atTop 1] with n hn
    refine ⟨Nat.succ_pos _, ?_⟩
    intro _ h
    obtain rfl := List.mem_singleton.mp h
    exact ⟨hk.le.trans (Nat.cast_le.mpr (by omega)), hm.mono
      ((Nat.le_mul_of_pos_right _ hn).trans (Nat.mul_le_mul_right _ (by omega)))⟩

variable {ι : Type}

lemma cheap_family [Finite ι] {w : ι → ℕ → Word d} (h : ∀ i, Cheap (w i)) :
    ∃ B, ∀ᶠ n in atTop, ∀ i, Within n B (w i n) := by
  choose b hb using h
  obtain ⟨B, hB⟩ := (finite_range b).bddAbove
  refine ⟨B, eventually_all.mpr fun i => ?_⟩
  have l := hB (mem_range_self i)
  exact (hb i).mono fun _ hi => ⟨hi.1.trans l, fun a ha => (hi.2 a ha).mono l⟩

/-! ## Basis -/

abbrev Want (d : ℕ) := ℕ → Slot d → Prop

/-- We can make the slot with the prescribed properties, for all sufficiently
large resolutions; and it fits a uniform template. -/
def Obtainable (p : Problem d) (w : Want d) : Prop :=
  ∃ (t : Template d) (B : ℕ), t.Valid ∧
    ∀ᶠ n in atTop, ∃ S, RegularSlot S p.patch ∧ CleanSlot p.q S ∧
      t.Fits n B S ∧ w n S

def Ghosts (p : Problem d) : Slot d := Door.ghost '' p.doors

/-- Slot satisfying the requirements for use with a constant template. -/
structure Static (p : Problem d) (S : Slot d) : Prop extends RegularSlot S p.patch where
  clean : CleanSlot p.q S
  axis : HasAxis S

structure Gate (p : Problem d) (air : Slot d) : Prop extends Static p air where
  wait : ∀ v ∈ air, v.word = [] ∧ Disjoint v.K p.holes
  overlay : Static p (air ∪ Ghosts p)

/-- The stock provides a token for each catalogue entry. This lets us
abstract over the specific choice of tokens when implementing operations. -/
def Offers (s : Stock d) (w : ι → Want d) : Prop :=
  ∀ i, ∃ t, t ≠ s.air ∧ w i s.n (s.slot t)

private lemma fits_mono {t : Template d} {n A B S} (h : t.Fits n A S) (l : A ≤ B) :
    t.Fits n B S where
  assign := h.assign
  slide := h.slide
  length v hv := (h.length v hv).trans l
  coeffs v hv a ha := Letter.mono (h.coeffs v hv a ha) l

private theorem Static.template (hp : p.Valid) {S} (h : Static p S) :
    ∃ (t : Template d) (B : ℕ), t.Valid ∧ ∀ᶠ n in atTop, t.Fits n B S := by
  have := h.finite.to_subtype
  obtain ⟨B, hB⟩ := cheap_family (fun i : S => Cheap.fixed (h.version _ i.property).dyadic)
  obtain ⟨z, ne, h₁, h₂, slide⟩ := h.axis
  refine ⟨⟨S, fun v => v.val.K, fun v => v.val.image, z⟩, B, ?_, ?_⟩
  · have patch (i : S) : IsPatch i.val.K :=
      hp.patch (h.version _ i.property).compact (h.version _ i.property).convex
    exact ⟨h.finite.to_subtype, patch, fun i => (patch i).word_image _,
      fun {i j} hn => h.inputs i.property j.property (fun e => hn (Subtype.ext e)),
      fun {i j} hn => h.outputs i.property j.property (fun e => hn (Subtype.ext e)), ⟨h₁, h₂⟩, ne⟩
  · filter_upwards [hB] with n hn
    exact ⟨⟨.refl _, fun _ => ⟨subset_rfl, subset_rfl⟩⟩, slide,
      fun v h => (hn ⟨v, h⟩).1, fun v h => (hn ⟨v, h⟩).2⟩

private theorem Static.obtainable (hp : p.Valid) {S} (h : Static p S)
    {w : Want d} (hw : ∀ n, w n S) : Obtainable p w := by
  obtain ⟨t, B, ht, f⟩ := h.template hp
  exact ⟨t, B, ht, f.mono fun n hf => ⟨S, h.toRegularSlot, h.clean, hf, hw n⟩⟩

private theorem radius_bound [Finite ι] {t : ι → Template d} (ht : ∀ i, (t i).Valid) (r : ℝ) :
    ∃ R > r, ∀ (i) {n B S}, (t i).Fits n B S →
      ∀ v ∈ S, v.K ⊆ ball 0 R ∧ v.image ⊆ ball 0 R := by
  have hc : IsCompact (⋃ i, ⋃ j, (t i).src j ∪ (t i).tgt j) :=
    isCompact_iUnion fun i =>
      have := (ht i).finite
      isCompact_iUnion fun j => ((ht i).src j).compact.union ((ht i).tgt j).compact
  obtain ⟨R, hR, h⟩ := hc.isBounded.subset_ball_lt r 0
  refine ⟨R, hR, fun i _ _ _ hf v hv => ?_⟩
  obtain ⟨a, ha⟩ := hf.assign
  have hb := iUnion_subset_iff.mp (iUnion_subset_iff.mp h i) (a ⟨v, hv⟩)
  exact ⟨fun _ hx => hb (.inl ((ha ⟨v, hv⟩).1 hx)), fun _ hx => hb (.inr ((ha ⟨v, hv⟩).2 hx))⟩

/-- Use the catalogue index `ι` as the (non-gate) tokens.
There are only finitely many requirements, so we can meet all the
conditions together, and put everything in one fixed ball using the
templates. -/
theorem stockpile (C) (hp : p.Valid) [Finite ι] {w : ι → Want d} {air : Slot d}
    (hw : ∀ i, Obtainable p (w i)) (ha : Gate p air) :
    ∃ (T : Option ι → Template d) (B : ℕ) (radius : ℝ),
      (∀ t, (T t).Valid) ∧ p.q.radius < radius ∧
      ∀ lanes, ∀ᶠ n in atTop,
        ∃ slot,
          let s : Stock d := { n, C, req := p, lanes, Tok := Option ι, radius, slot, air := none }
          s.cfg.Valid ∧ s.cfg.Modeled B T ∧ Offers s w ∧ s.slot s.air = air := by
  choose t b ht hb using hw
  obtain ⟨u, b0, hu, hu'⟩ := ha.overlay.template hp
  let T (i : Option ι) := i.elim u t
  have hv (i) : (T i).Valid := by
    cases i with
    | none => exact hu
    | some i => exact ht i
  obtain ⟨B, hB⟩ := (finite_range (fun i : Option ι => i.elim b0 b)).bddAbove
  obtain ⟨radius, hr, hr'⟩ := radius_bound hv p.q.radius
  refine ⟨T, B, radius, hv, hr, fun lanes => ?_⟩
  filter_upwards [eventually_all.mpr hb, hu'] with n hn gate
  choose S reg clean fits ws using hn
  let s : Stock d := { n, C, req := p, lanes, Tok := Option ι, radius,
                        slot := (fun i => i.elim air S), air := none }
  have modeled : s.cfg.Modeled B T := by
    intro i
    rw [Config.overlay]
    cases i with
    | none =>
      rw [ite_eq_left rfl]
      exact fits_mono gate (hB (mem_range_self none))
    | some i =>
      rw [ite_eq_right (Option.some_ne_none _)]
      exact fits_mono (fits i) (hB (mem_range_self (some i)))
  have rad (i) (v) (hm : v ∈ s.cfg.slot i) := hr' i (modeled i) v (by
    rw [Config.overlay]
    split
    · exact .inl hm
    · exact hm)
  refine ⟨s.slot, show s.cfg.Valid from {
    finite_tok := inferInstanceAs (Finite (Option ι))
    finite_low := inferInstanceAs (Finite (Dial.Low n))
    finite_reg := inferInstanceAs (Finite (Dial.Reg n))
    lows := s.lows
    -- Pin the exponent base before applying `regs` (for defeq).
    regs := (congrArg (fun k => resolution k ^ 600) (show s.cfg.n = s.n from rfl)).trans_le s.regs
    radius := hr
    regular := by rintro (_|i); exact ha.toRegularSlot; exact reg i
    clean := by rintro (_|i); exact ha.clean; exact clean i
    input := fun i v hm => (rad i v hm).1
    output := fun i v hm => (rad i v hm).2
    wait := ha.wait
  }, modeled, fun i => ⟨some i, Option.some_ne_none i, ws i⟩, rfl⟩

/-! ## Separated extensions -/

/-- The two sides of a version. Indexed so that for a bridge at side `b`,
`side b` of any existing version must avoid an axis neighborhood. -/
def side : Bool → Version d → Set (PC d)
  | false => Version.image
  | true => Version.K

/-- Adding translations preserves static validity if the patches are
regular and there is no overlap on either side. In particular,
translations preserve any existing choice of sliding axis. -/
private theorem Static.more {S} (hs : Static p S)
    [Finite ι] {v : ι → Version d} (hr : ∀ i, (v i).Regular p.patch)
    (ht : ∀ i, Translation (v i))
    (hd : ∀ b, Pairwise (fun i j => Disjoint (side b (v i)) (side b (v j))))
    (he : ∀ b, ∀ z ∈ S, ∀ i, Disjoint (side b z) (side b (v i))) :
    Static p (S ∪ range v) := by
  have h (b) : (S ∪ range v).Pairwise (fun z z' => Disjoint (side b z) (side b z')) := by
    refine pairwise_union.mpr ⟨?_, ?_, ?_⟩
    · cases b
      · exact hs.outputs
      · exact hs.inputs
    · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ h
      exact hd b (fun e => h (congrArg v e))
    · rintro z hz _ ⟨i, rfl⟩ -
      exact ⟨he b z hz i, (he b z hz i).symm⟩
  refine ⟨⟨hs.finite.union (finite_range v), ?_, h true, h false⟩, ?_, ?_⟩
  · rintro z (hz | ⟨i, rfl⟩)
    · exact hs.version z hz
    · exact hr _
  · rcases hs.clean with ⟨g, hg, h⟩ | ⟨w, hw, hw', h⟩
    · refine .inl ⟨g, hg, ?_⟩
      rintro z (hz | ⟨i, rfl⟩)
      · exact h z hz
      · exact .inl (ht i)
    · refine .inr ⟨w, hw, hw'.trans subset_union_left, ?_⟩
      rintro z ⟨hz | ⟨i, rfl⟩, h'⟩
      · exact h z ⟨hz, h'⟩
      · exact ht i
  · obtain ⟨u, ne, h₁, h₂, h⟩ := hs.axis
    refine ⟨u, ne, h₁, h₂, ?_⟩
    rintro z (hz | ⟨i, rfl⟩)
    · exact h z hz
    · obtain ⟨a, _, ha⟩ := ht i
      intro x t
      rw [ha, ha, add_right_comm]

private lemma static_external (hp : p.Valid) {S} (h : S ∈ p.q.slots) : Static p S :=
  ⟨hp.regular _ h, .inr ⟨S, h, subset_rfl, fun _ hv => (hv.2 hv.1).elim⟩, hp.hasAxis _ h⟩

lemma wait_side (b) (K : Set (PC d)) : side b (wait K) = K := by
  cases b
  · exact image_id K
  · rfl

lemma ball_regular (hp : p.Valid) (x) {r} (hr : 0 < r) {w : Word d} (dw : w.Dyadic) :
    (⟨closedBall x r, w⟩ : Version d).Regular p.patch :=
  ⟨isCompact_closedBall _ _, hp.convex (isCompact_closedBall _ _) (convex_closedBall _ _),
    ⟨x, ball_subset_interior_closedBall (mem_ball_self hr)⟩, dw⟩

lemma wait_trans (K : Set (PC d)) : Translation (wait K) :=
  ⟨0, .zero, fun _ => (add_zero _).symm⟩

private lemma static_wrap (hp : p.Valid) (i : Fin d) : Static p {p.q.wrap} := by
  refine ⟨⟨finite_singleton _, ?_, pairwise_singleton _ _, pairwise_singleton _ _⟩,
    .inl ⟨.ct, trivial, ?_⟩,
    eQ i, nonzeroQ i, (DyadPoint.eQ i).1, (DyadPoint.eQ i).2, ?_⟩
  · rintro _ rfl
    exact ball_regular hp _ hp.wrap_pos Word.dyadic_nil
  · rintro _ rfl
    exact .inl (wait_trans _)
  · rintro _ rfl
    exact fun _ _ => rfl

/-! ## Workspaces -/

/-- Hub layout with disjoint vaults (`W`-balls).
Not only are these away from the external patches; we also place them away
from the whole hole region with one unit of margin. -/
structure Park (p : Problem d) (hub : ι → PC d) (W : ℝ) : Prop where
  large : 1 ≤ W
  dyad (i) : DyadPoint (hub i)
  disjoint : Pairwise (fun i j => Disjoint (closedBall (hub i) W) (closedBall (hub j) W))
  disk : ∀ i, Disjoint (closedBall 0 (p.q.radius + 1)) (closedBall (hub i) W)
  wrap : ∀ b i, Disjoint (side b p.q.wrap) (closedBall (hub i) W)
  external : ∀ S ∈ p.q.slots, ∀ b, ∀ v ∈ S, ∀ i, Disjoint (side b v) (closedBall (hub i) W)

abbrev Slots (p : Problem d) := {S // S ∈ p.q.slots}

lemma slots_finite (p : Problem d) : Finite (Slots p) := p.q.slots.finite_toSet

/-- Hub placement on a widely spaced row out of the way. -/
theorem park (hp : p.Valid) (k : Fin d) (ι : Type) [Finite ι] {W} (hW : 1 ≤ W) :
    ∃ hub : ι → PC d, Park p hub W := by
  have := slots_finite p
  have hc : IsCompact (⋃ S : Slots p, ⋃ b : Bool, ⋃ v : S.val, side b v.val) := by
    refine isCompact_iUnion fun S => isCompact_iUnion fun b => ?_
    have h := hp.regular _ S.property
    have := h.finite.to_subtype
    refine isCompact_iUnion fun v => ?_
    have g := h.version _ v.property
    cases b
    · exact ((hp.patch g.compact g.convex).word_image _).compact
    · exact g.compact
  obtain ⟨R, hR, hsub⟩ := hc.isBounded.subset_ball_lt
    (max W (max (p.q.radius + 1) p.q.wrapRadius)) 0
  have le := hR.le
  simp only [max_le_iff] at le
  obtain ⟨rW, rd, rr⟩ := le
  obtain ⟨hub, dyad, pair, far⟩ := fresh_centers k ι rW
  refine ⟨hub, hW, dyad, pair, fun i => (far i).mono_left (closedBall_subset_closedBall rd), ?_, ?_⟩
  · intro b i
    rw [Request.wrap, wait_side]
    exact (far i).mono_left (closedBall_subset_closedBall rr)
  · intro S hS b v hv i
    apply (far i).mono_left
    exact (iUnion_subset_iff.mp (iUnion_subset_iff.mp (iUnion_subset_iff.mp hsub
      ⟨S, hS⟩) b) ⟨v, hv⟩).trans ball_subset_closedBall

/-- Through operation on a patch. When the slot belongs to a token,
this says the token `fits` from identity placement. -/
def Enables (S : Slot d) (D : Set (PC d)) (g : Aut d) : Prop :=
  ∃ v ∈ S, Convex ℝ v.K ∧ D ⊆ interior v.K ∧ v.G = g

lemma Enables.mono {S : Slot d} {D D' g}
    (h : Enables S D g) (hd : D' ⊆ D) : Enables S D' g :=
  let ⟨v, hv, hc, hd', e⟩ := h
  ⟨v, hv, hc, hd.trans hd', e⟩

private lemma enables_wait {S : Slot d} {x r} (h : wait (closedBall x r) ∈ S) :
    Enables S (ball x r) (.refl _) :=
  ⟨_, h, convex_closedBall _ _, ball_subset_interior_closedBall, rfl⟩

end OAI.MathematicalPhysics.NewtonianGravity.Two.Renewal.Digit.Parts

/-!
# Part 2: fixed slots

Here the induced templates will just use the actual patches.
We supply the following:

* `outside`: copies of the external slots, augmented by waits;
* `gate`: the distinguished slot similarly augmented; its *overlay*
  (augmented also by the ghosts) is also well-formed;
* `hop`: arbitrary bijections between two button rows (across all hubs);
* `bridge`: translations added at the external slots flanking the interruption
  in the schedule, for reaching the sending axes / leaving the receiving axes
  (more precisely, fixed tubes around the axes).

All of these are independent of the resolution.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Renewal.Digit.Parts

open Exec Set Metric Filter

variable {d : ℕ} {p : Problem d} {a : Stand p} {hub : a.Key → PC d} {W : ℝ}

/-! ## Adding waits -/

private theorem Static.waits {ι : Type} [Finite ι] {x : ι → PC d} (hp : p.Valid)
    {S} (h : Static p S) {r} (hr : 0 < r)
    (hd : Pairwise (fun i j => Disjoint (closedBall (x i) r) (closedBall (x j) r)))
    (he : ∀ b, ∀ z ∈ S, ∀ i, Disjoint (side b z) (closedBall (x i) r)) :
    Static p (S ∪ range (fun i => wait (closedBall (x i) r))) := by
  refine h.more ?_ ?_ ?_ ?_
  · exact fun _ => ball_regular hp _ hr Word.dyadic_nil
  · exact fun _ => wait_trans _
  · simpa only [wait_side] using fun (_ : Bool) => hd
  · simpa only [wait_side] using he

/-- Add a wait, for example to idle in the work region. -/
private theorem Static.with_wait {S : Slot d} (hp : p.Valid) (h : Static p S)
    (P : Prop) (x) (he : P → ∀ b, ∀ z ∈ S, Disjoint (side b z) (closedBall x 1)) :
    ∃ U, Static p U ∧ S ⊆ U ∧ (P → Enables U (ball x 1) (.refl _)) := by
  by_cases hP : P
  · exact ⟨_, h.waits hp (x := fun _ : Unit => x) zero_lt_one (fun _ _ ne => (ne rfl).elim)
      (fun _ _ hz _ => he hP _ _ hz), subset_union_left, fun _ => enables_wait (.inr ⟨(), rfl⟩)⟩
  · exact ⟨S, h, subset_rfl, fun he => (hP he).elim⟩

/-! ## External -/

def outside (hub : a.Key → PC d) (W : ℝ) (x : Slots p) : Want d :=
  fun _ S => x.val ⊆ S ∧ ∀ i, Enables S (ball (hub i) W) (.refl _)

variable (hp : p.Valid) (ha : a.Valid) (park : Park p hub W)
include hp ha park in
theorem outside_ok (x : Slots p) : Obtainable p (outside hub W x) := by
  have := ha.finite
  have hw := (static_external hp x.property).waits hp (zero_lt_one.trans_le park.large)
    park.disjoint (park.external _ x.property)
  exact hw.obtainable hp (fun _ => ⟨subset_union_left,
    fun i => enables_wait (.inr ⟨i, rfl⟩)⟩)

/-! ## Gate -/

include hp in
private lemma overlay {S : Slot d} (h : Static p S)
    (waits : ∀ v ∈ S, v.word = [] ∧ Disjoint v.K p.holes) :
    Gate p S := by
  refine ⟨h, waits, ?_⟩
  have := hp.finite.to_subtype
  rw [Ghosts, image_eq_range]
  have eq (b) (i : p.doors) : side b i.val.ghost = i.val.box (!b) := by
    cases b
    · exact i.val.ghost_image
    · rfl
  apply h.more
  · intro i
    have v := hp.door _ i.property
    exact ⟨v.compact _, hp.convex (v.compact _) (v.convex _), ⟨_, v.center_mem _⟩, v.ghost_dyadic⟩
  · intro i
    have v := hp.door _ i.property
    exact ⟨_, (v.center true).sub (v.center false), DFunLike.congr_fun i.val.ghost_G⟩
  · intro b i j ne
    rw [eq, eq]
    exact hp.disjoint _ i.property j.property (fun e => ne (Subtype.ext e))
  · intro b z hz i
    have ez : z = wait z.K := by cases z; congr; exact (waits _ hz).1
    rw [eq, ez, wait_side]
    apply (waits z hz).2.mono_right
    intro _ hx
    exact ⟨_, i.property, _, hx⟩

include hp ha park in
theorem gate : ∃ S, Gate p S ∧ p.q.air ⊆ S ∧ Enables S (ball (hub a.work) 1) (.refl _) := by
  have := ha.finite
  have hx : p.q.air ∈ p.q.slots := by simp [Request.slots]
  have hw := (static_external hp hx).waits hp (zero_lt_one.trans_le park.large)
    park.disjoint (park.external _ hx)
  refine ⟨_, overlay hp hw ?_, subset_union_left,
    (enables_wait (.inr ⟨a.work, rfl⟩)).mono (ball_subset_ball park.large)⟩
  rintro z (hz | ⟨i, rfl⟩)
  · exact hp.air z hz
  · exact ⟨rfl, (park.disk i).symm.mono_right (hp.room.trans
      (closedBall_subset_closedBall (le_add_of_nonneg_right zero_le_one)))⟩

/-! ## Button hops -/

private def passage (K : Set (PC d)) (z : PC d) : Version d := ⟨K, Word.translate z⟩

private lemma pass_G (K : Set (PC d)) (z) : (passage K z).G = Equiv.addRight z :=
  Equiv.ext (Word.act_translate _)

private lemma pass_trans (K : Set (PC d)) {z} (hz : DyadPoint z) : Translation (passage K z) :=
  ⟨z, hz, Word.act_translate _⟩

abbrev Buttons (a : Stand p) := a.Key × Glyph
abbrev Switch (a : Stand p) := Bool × Bool × Bool × Equiv.Perm (Buttons a)

/-- Hop slots in two modes: normal (an arbitrary permutation) and
quiet (same-index hops at the White hub, and idle Work).
In both, we pick the source row and the destination row. -/
def hop (hub : a.Key → PC d) (x : Switch a) : Want d :=
  let (quiet, r, r', π) := x
  fun _ S => (quiet = true → π = .refl _) → p.q.wrap ∈ S ∧
    (quiet = true → Enables S (ball (hub a.work) 1) (.refl _)) ∧
    ∀ b, (quiet = true → b.1 = a.white) →
      Enables S (ball (a.pin hub r b) (1/16))
        (Equiv.addRight (a.pin hub r' (π b) - a.pin hub r b))

section
include ha park

private lemma dyad_pin (r b) : DyadPoint (a.pin hub r b) :=
  (park.dyad _).add (ha.dyad _ _)

private lemma room_pin (r b) :
    closedBall (a.pin hub r b) (1/16) ⊆ closedBall (hub b.1) W :=
  closedBall_subset_closedBall' (by
    rw [Stand.pin, dist_eq_norm_sub, add_sub_cancel_left]
    linarith only [ha.bound r b.2, park.large])

private lemma apart_pin (r) {b c : Buttons a} (ne : b ≠ c) :
    Disjoint (closedBall (a.pin hub r b) (1/16)) (closedBall (a.pin hub r c) (1/16)) := by
  by_cases h : b.1 = c.1
  · apply closedBall_disjoint_closedBall
    rw [Stand.pin, Stand.pin, h, dist_add_left]
    exact lt_of_lt_of_le (by norm_num : (1:ℝ)/16 + 1/16 < 1/4)
      (ha.sep r (fun e => ne (Prod.ext h e)))
  · exact (park.disjoint h).mono (room_pin ha park r b) (room_pin ha park r c)

include hp in
theorem hop_ok (k : Fin d) (x) : Obtainable p (hop hub x) := by
  have w := static_wrap hp k
  rcases x with ⟨quiet, r, r', π⟩
  -- No requirement for quiet mode with a nonidentity permutation.
  by_cases hπ : quiet = true → π = .refl _
  swap
  · exact w.obtainable hp (fun _ h => (hπ h).elim)
  have := ha.finite
  let active := {b : Buttons a // quiet = true → b.1 = a.white}
  let z (b : active) := a.pin hub r' (π b.val) - a.pin hub r b.val
  let src (b : active) := closedBall (a.pin hub r b.val) (1/16)
  let v b := passage (src b) (z b)
  have dz b : DyadPoint (z b) := (dyad_pin ha park _ _).sub (dyad_pin ha park _ _)
  have out (b) : side false (v b) = closedBall (a.pin hub r' (π b.val)) (1/16) := by
    rw [side, Version.image]
    dsimp only [v]
    rw [pass_G]
    exact ((IsometryEquiv.addRight (z b)).image_closedBall _ _).trans
      (congrArg (closedBall · _) (add_sub_cancel _ _))
  -- The button translations.
  have slot : Static p ({p.q.wrap} ∪ range v) := by
    apply w.more
    · intro b
      exact ball_regular hp _ (by norm_num : (0:ℝ) < 1/16) (Word.dyadic_translate (dz b))
    · exact fun b => pass_trans _ (dz b)
    · rintro (_|_) i j ne
      · rw [out, out]
        exact apart_pin ha park _ (fun e => ne (Subtype.ext (π.injective e)))
      · exact apart_pin ha park _ (fun e => ne (Subtype.ext e))
    · rintro (_|_) _ rfl i
      · rw [out]
        exact (park.wrap _ _).mono_right (room_pin ha park _ _)
      · exact (park.wrap _ _).mono_right (room_pin ha park _ _)
  -- In quiet mode add the wait, out of the way of White.
  obtain ⟨U, hu, hsub, hw⟩ := slot.with_wait hp (quiet = true) (hub a.work) (by
    intro h
    rintro b _ (rfl | ⟨i, rfl⟩)
    · exact (park.wrap _ _).mono_right (closedBall_subset_closedBall park.large)
    have ne : i.val.1 ≠ a.work := by
      rw [i.property h]
      exact fun e => by cases a.spot.injective e
    apply (park.disjoint ne).mono _ (closedBall_subset_closedBall park.large)
    cases b
    · rw [out, hπ h]
      exact room_pin ha park _ _
    · exact room_pin ha park _ _)
  exact hu.obtainable hp (fun _ _ => ⟨hsub (.inl rfl), hw, fun b hb =>
    ⟨v ⟨b, hb⟩, hsub (.inr (mem_range_self _)), convex_closedBall _ _,
      ball_subset_interior_closedBall, pass_G ..⟩⟩)

end

/-! ## Bridges

See the end of "Passages between depths at the reserved boxes".
We reach from the hub workspace to the sending door; and receive from
the receiving door into that workspace.

Use small convex thickenings (`tube`s) of the axes, still pairwise disjoint
and out of the way of the traffic in the flanking external slots (`post`).
These give the needed room: by `model_thin` the link images will be
in their interiors, at all sufficiently fine resolutions.
-/

open scoped Topology

private lemma slim {K U : Set (PC d)} (hk : IsCompact K) (ho : IsOpen U) (h : K ⊆ U) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), cthickening ε K ⊆ U := by
  obtain ⟨r, hr, hs⟩ := hk.exists_cthickening_subset_open ho h
  exact ((eventually_lt_nhds hr).filter_mono nhdsWithin_le_nhds).mono
    fun _ hx => (cthickening_mono hx.le _).trans hs

private lemma apart {K L : Set (PC d)} (hk : IsCompact K) (hl : IsCompact L)
    (h : Disjoint K L) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), Disjoint (cthickening ε K) (cthickening ε L) := by
  obtain ⟨_, _, ox, oy, sx, sy, m⟩ := normal_separation hk.isClosed hl.isClosed h
  filter_upwards [slim hk ox sx, slim hl oy sy] with _ x y using m.mono x y

private def tube (ε : ℝ) (b : Bool) (x : Door d) := cthickening ε (x.axis b)

private lemma tube_interior {ε : ℝ} (hε : 0 < ε) (b) (x : Door d) :
    x.axis b ⊆ interior (tube ε b x) :=
  subset_interior_iff_mem_nhdsSet.mpr (cthickening_mem_nhdsSet _ hε)

def post (hp : p.Valid) : Bool → Slot d
  | false => p.q.left.getLast hp.left
  | true => p.q.right.head hp.right

section
include hp

private lemma post_mem (b) : post hp b ∈ p.q.slots := by
  cases b
  · exact List.mem_append_left _ (List.mem_append_left _ (List.getLast_mem hp.left))
  · exact List.mem_append_right _ (List.head_mem hp.right)

private lemma tubes (b) :
    ∃ ε > 0,
      (∀ i : p.doors, tube ε b i.val ⊆ closedBall 0 (p.q.radius + 1)) ∧
      (∀ i j : p.doors, i ≠ j → Disjoint (tube ε b i.val) (tube ε b j.val)) ∧
      ∀ i : p.doors, ∀ z ∈ post hp b, Disjoint (side b z) (tube ε b i.val) := by
  have := hp.finite.to_subtype
  have val (i : p.doors) := hp.door _ i.property
  have c i := (val i).axis_compact b
  have m i := (val i).axis_subset b
  let f := 𝓝[>] (0:ℝ)
  have pos : ∀ᶠ ε in f, 0 < ε := eventually_mem_nhdsWithin
  refine (pos.and (Eventually.and ?_ (Eventually.and ?_ ?_))).exists
  · refine eventually_all.mpr fun i => ?_
    have h : i.val.axis b ⊆ p.q.hole := fun _ hx => hp.room ⟨_, i.property, _, m i hx⟩
    exact (slim (c i) isOpen_ball
      (h.trans (closedBall_subset_ball (lt_add_one _)))).mono
        (fun _ hx => hx.trans ball_subset_closedBall)
  · refine eventually_all.mpr fun i => eventually_all.mpr fun j =>
      eventually_all.mpr fun ne => apart (c i) (c j)
      ((hp.disjoint b i.property j.property (fun e => ne (Subtype.ext e))).mono (m i) (m j))
  · have ha (z) (hz : z ∈ post hp b) : Disjoint (side b z) (p.axes b) := by
      cases b
      · exact hp.send z hz
      · exact hp.recv z hz
    have r := hp.regular _ (post_mem hp b)
    refine eventually_all.mpr fun i => (eventually_all_finite r.finite).mpr fun z hz => ?_
    have k : IsCompact (side b z) := by
      have u := hp.patch (r.version z hz).compact (r.version z hz).convex
      cases b
      · exact (u.word_image _).compact
      · exact u.compact
    have sub : i.val.axis b ⊆ p.axes b := fun _ hx => ⟨_, i.property, hx⟩
    exact (apart k (c i) ((ha z hz).mono_right sub)).mono fun _ h =>
      h.mono_left (self_subset_cthickening _)

end

/-- Passage connecting a tube and a hub. Here `δ` points to the tube
(i.e., from the hub to the center of the door). -/
private def ferry (K : Set (PC d)) (δ : PC d) : Bool → Version d
  | false => passage ((· + δ) ⁻¹' K) δ
  | true => passage K (-δ)

private lemma ferry_eq (K : Set (PC d)) (δ : PC d) (b) :
    side b (ferry K δ b) = K ∧
    side (!b) (ferry K δ b) = (· + δ) ⁻¹' K := by
  cases b
  · refine ⟨?_, rfl⟩
    rw [ferry, side, Version.image, pass_G]
    exact image_preimage_eq _ (Equiv.addRight δ).surjective
  · refine ⟨rfl, ?_⟩
    rw [Bool.not_true, ferry, side, Version.image, pass_G]
    change (Equiv.addRight δ).symm '' K = _
    exact (Equiv.addRight δ).image_symm_eq_preimage _

private lemma ferry_regular (hp : p.Valid) {K : Set (PC d)} (hk : IsCompact K) (hc : Convex ℝ K)
    (hne : (interior K).Nonempty) {δ : PC d} (hd : DyadPoint δ) (b) :
    (ferry K δ b).Regular p.patch ∧ Convex ℝ (ferry K δ b).K ∧ Translation (ferry K δ b) := by
  cases b
  · let g := Homeomorph.addRight δ
    have c := g.isCompact_preimage.mpr hk
    have v := hc.translate_preimage_left δ
    refine ⟨⟨c, hp.convex c v, ?_, Word.dyadic_translate hd⟩, v, pass_trans _ hd⟩
    change (interior (g ⁻¹' K)).Nonempty
    rw [← g.preimage_interior]
    exact hne.preimage g.surjective
  · exact ⟨⟨hk, hp.convex hk hc, hne, Word.dyadic_translate hd.neg⟩, hc, pass_trans _ hd.neg⟩

/-- Endpoint geometry needed of the slot connecting tube to hub.
`U` will be the link image; `δ` points from hub to door center. -/
def Contact (S : Slot d) (U : Set (PC d)) (δ : PC d) : Bool → Prop
  | false => Enables S ((· + δ) ⁻¹' U) (Equiv.addRight δ)
  | true => Enables S U (Equiv.addRight (-δ))

private lemma contact {S : Slot d} {K U : Set (PC d)} {δ : PC d} {b}
    (hm : ferry K δ b ∈ S) (hc : Convex ℝ (ferry K δ b).K) (h : U ⊆ interior K) :
    Contact S U δ b := by
  cases b
  · refine ⟨_, hm, hc, ?_, pass_G ..⟩
    change _ ⊆ interior (Homeomorph.addRight δ ⁻¹' K)
    rw [← Homeomorph.preimage_interior]
    exact preimage_mono h
  · exact ⟨_, hm, hc, h, pass_G ..⟩

def bridge (C : ℕ) (hp : p.Valid) (hub : a.Key → PC d) (b : Bool) : Want d := fun n S =>
  post hp b ⊆ S ∧ Enables S (ball (hub a.work) 1) (.refl _) ∧
  ∀ i : p.doors, Contact S (i.val.model (radix C n) b '' i.val.band (radix C n) b)
    (i.val.center b - hub (a.target i)) b

include hp park in
theorem bridge_ok {C : ℕ} (hC : 0 < C) (hW : 2*p.q.radius + 1 ≤ W) (b) :
    Obtainable p (bridge C hp hub b) := by
  obtain ⟨ε, hε, disk, apart, clear⟩ := tubes hp b
  let δ (i : p.doors) := i.val.center b - hub (a.target i)
  let v (i : p.doors) := ferry (tube ε b i.val) (δ i) b
  have val (i : p.doors) := hp.door _ i.property
  -- Each ferry is at the rim (tube) on side b, and at the target hub on the other.
  have rim i : side b (v i) = tube ε b i.val := (ferry_eq ..).1
  have back i : side (!b) (v i) ⊆ closedBall (hub (a.target i)) W := by
    dsimp only [v]
    rw [(ferry_eq _ _ b).2]
    intro x hx
    have hv := mem_closedBall_zero_iff.mp (disk i hx)
    have center := mem_closedBall_zero_iff.mp (hp.room ⟨_, i.property, b,
      interior_subset ((val i).center_mem b)⟩)
    rw [mem_closedBall, dist_eq_norm_sub,
      show x - hub (a.target i) = x + δ i - i.val.center b by dsimp only [δ]; abel]
    exact (norm_sub_le ..).trans ((add_le_add hv center).trans (by linarith only [hW]))
  have reg i : (v i).Regular p.patch ∧ Convex ℝ (v i).K ∧ Translation (v i) :=
    ferry_regular hp ((val i).axis_compact b).cthickening (((val i).axis_convex b).cthickening ε)
      ⟨_, tube_interior hε b _ ((val i).axis_center _)⟩
      (((val i).center b).sub (park.dyad _)) _
  have := hp.finite.to_subtype
  have dich (c) : c = b ∨ c = !b := by cases b <;> cases c <;> simp
  have mem := post_mem hp b
  have slot : Static p (post hp b ∪ range v) := by
    refine (static_external hp mem).more (fun i => (reg i).1) (fun i => (reg i).2.2) ?_ ?_
    · intro c i j ne
      rcases dich c with h | h <;> subst c
      · rw [rim, rim]
        exact apart i j ne
      · have t : a.target i ≠ a.target j := fun h =>
          ne (Option.some.inj (Option.some.inj (a.spot.injective h)))
        exact (park.disjoint t).mono (back _) (back _)
    · intro c z hz i
      rcases dich c with h | h <;> subst c
      · rw [rim]
        exact clear _ _ hz
      · exact (park.external _ mem _ _ hz _).mono_right (back _)
  -- We can also idle Work, out of the way of both sides.
  obtain ⟨S, hs, hsub, hw⟩ := slot.with_wait hp True (hub a.work) (by
    intro _
    rintro c z (hz | ⟨i, rfl⟩)
    · exact (park.external _ mem _ _ hz _).mono_right (closedBall_subset_closedBall park.large)
    rcases dich c with h | h <;> subst c
    · rw [rim]
      exact (park.disk _).mono (disk _) (closedBall_subset_closedBall park.large)
    · have ne : a.target i ≠ a.work := fun h => by cases a.spot.injective h
      exact (park.disjoint ne).mono (back _) (closedBall_subset_closedBall park.large))
  -- All of this was independent of resolution; now we can go to high resolution.
  have thin : ∀ᶠ M in atTop, ∀ i : p.doors, ∀ b, MapsTo (i.val.model M b)
      (i.val.band M b) (interior (tube ε b i.val)) :=
    eventually_all.mpr fun i => (val i).model_thin _ (fun b =>
      subset_interior_iff_mem_nhdsSet.mp (by rw [interior_interior]; exact tube_interior hε b _))
  obtain ⟨t, B, ht, fit⟩ := hs.template hp
  refine ⟨t, B, ht, ?_⟩
  filter_upwards [fit, (tendsto_radix hC).eventually thin] with n hn m
  exact ⟨S, hs.toRegularSlot, hs.clean, hn, subset_union_left.trans hsub, hw trivial, fun i =>
    contact (hsub (.inr (mem_range_self i))) (reg i).2.1 (m i b).image_subset⟩

end OAI.MathematicalPhysics.NewtonianGravity.Two.Renewal.Digit.Parts

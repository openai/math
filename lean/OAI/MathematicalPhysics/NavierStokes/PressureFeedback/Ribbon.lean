module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ApertureScript.Statement
import OAI.Analysis.AsymptoticField.ISum
import OAI.Analysis.AsymptoticField.Point
import OAI.Analysis.AsymptoticField.Ultrametric
import OAI.Analysis.AsymptoticField.DirectionalJets

/-!
# Aperture masks or ribbons

First, read a tag's unique place from a nonvanishing mask; open plateaus of
all preceding masks (in the larger rooms or earlier slots).
Pointwise, operations on a cue's worth of tags use `bill`, the sum over those tags.

Then ('Window scales' on), budget unit Foil prices for the occupancy masks,
and regularity for sums. Gate through a slot by using how a tag opens
ancestor plateaus: the masking factors then depend only on angles fixed
through the turn. This already lets us carry dial lookups on probes.
-/

open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.ApertureScript

open NonlinearStack Analysis.AsymptoticField Set Matrix
open scoped FastCol Matrix.Norms.Elementwise

variable [Scale] {n J : ℕ} {I : Type}

namespace Fold

variable {k : ℕ} {f g : ℕ → 𝓡}

lemma abs_le_one (h : Fold k f) {s} (hs : s ≤ k) : |f s| ≤ 1 :=
  (abs_of_nonneg (h.bound _ hs).1).symm ▸ (h.bound _ hs).2

lemma norm (h : Fold k f) {s} (hs : s ≤ k) : ‖f s‖ ≤ 1 :=
  col_unit_le (h.bound _ hs)

lemma shrink (h : Fold k f) {m} (hm : m ≤ k) : Fold m f :=
  ⟨fun i hi => h.bound i (hi.trans hm), fun lt le => h.higher lt (le.trans hm)⟩

lemma congr (h : Fold k f) (e : ∀ s ≤ k, g s = f s) : Fold k g where
  bound i hi := by rw [e i hi]; exact h.bound _ hi
  higher lt le := by rw [e _ (lt.le.trans le), e _ le]; exact h.higher lt le

lemma zero : Fold k (fun _ => (0 : 𝓡)) :=
  ⟨fun _ _ => ⟨le_rfl, zero_le_one⟩, fun _ _ n => (n rfl).elim⟩

lemma one : Fold k (fun _ => (1 : 𝓡)) :=
  ⟨fun _ _ => ⟨zero_le_one, le_rfl⟩, fun _ _ _ => rfl⟩

end Fold

namespace Script

variable {c : Script n} {a : Angles I n} {q : Cue} {t t' : Tag n}

/-! ## Tag sums -/

/-- Index data for the probe sum over lane, beat and slope index. -/
def table (c : Script n) : Table (Fin n) :=
  ⟨fun _ => 0, fun i => (c.lane i).top, fun _ => -c.mesh.J, fun _ => c.mesh.J⟩

/-- Table entry as probe tag. -/
def tab (e : Table.Entry (Fin n)) : Tag n := .probe e.1 e.2.1 e.2.2

lemma bill_probe (f : Tag n → 𝓡) : c.bill .probe f = c.table.total (fun e => f (tab e)) := rfl

variable {f g : Tag n → 𝓡}

lemma bill_congr (hq : c.Use q) (h : ∀ t, c.OKTag t → t.cue = q → f t = g t) :
    c.bill q f = c.bill q g := by
  cases q
  · exact h _ hq rfl
  · exact h _ hq rfl
  · exact Finset.sum_congr rfl fun _ _ => h _ trivial rfl
  · rw [bill_probe, bill_probe]; exact c.table.congr fun _ he => h _ he rfl

lemma bill_zero (hq : c.Use q) (h : ∀ t, c.OKTag t → t.cue = q → f t = 0) :
    c.bill q f = 0 := by
  cases q
  · exact h _ hq rfl
  · exact h _ hq rfl
  · exact Finset.sum_eq_zero fun _ _ => h _ trivial rfl
  · rw [bill_probe]; exact c.table.eq_zero fun _ he => h _ he rfl

lemma bill_single (ht : c.OKTag t)
    (h : ∀ t', c.OKTag t' → t'.cue = t.cue → t' ≠ t → f t' = 0) :
    c.bill t.cue f = f t := by
  cases t with
  | one | two => rfl
  | clock i =>
    exact Finset.sum_eq_single_of_mem i (Finset.mem_univ _) fun k _ ne =>
      h _ trivial rfl (by simpa)
  | probe i b j =>
    rw [Tag.cue, bill_probe]
    refine c.table.single (e := (i, b, j)) ht ?_
    rintro ⟨l, d, k⟩ he ne
    exact h _ he rfl (by simpa [tab] using ne)

/-! ## Windows -/

variable {i : Fin n} {b j : 𝓡}

lemma R_mem : R ∈ Ioc 0 (1/8) := ⟨by norm_num [R], le_rfl⟩

lemma latch_mem : R/16 ∈ Ioc 0 (1/8) := by norm_num [R]

lemma bin_mem : pocket R 2 ∈ Ioc 0 (1/8) := pocket_mem R_mem (by norm_num)

private lemma bin_key (i : Fin 3) : (i.val : 𝓡) ∈ irange 0 2 := by
  rw [mem_irange]
  exact ⟨natCast_mem _ _, by positivity, by exact_mod_cast (show i.val ≤ 2 from Fin.le_last _)⟩

namespace Legal

variable (h : c.Legal)
include h

lemma beat_mem (i) : c.beatRad i ∈ Ioc 0 (1/8) :=
  gap_mem (h.top i).1

lemma read_mem (i) : c.probeRad i ∈ Ioc 0 (1/8) :=
  pocket_mem (h.beat_mem i) (by linarith [h.J])

lemma grid_key (hj : j ∈ c.mesh.keys) : j+c.mesh.J ∈ irange 0 (2*c.mesh.J) :=
  let ⟨n, _, _⟩ := mem_irange.mp hj
  mem_irange.mpr ⟨cInt.add_mem n h.whole, by linarith, by linarith⟩

end Legal

lemma fold_latch (θ) : Fold 64 (c.latch a · θ) := by
  unfold latch; split
  · exact fold_blink ..
  · exact .one

lemma fold_bin (θ) : Fold 64 (c.bin a i · θ) := by
  unfold bin; split
  · exact fold_blink ..
  · exact .one

/-! ## Occupancy -/

variable {z : Banner.Z I} {s : ℕ}

/-- Read a legal script pointwise with fixed angles and site. -/
structure Seat (c : Script n) (_a : Angles I n) (_z : Banner.Z I) : Prop where
  legal : c.Legal

/-- Aggregate signals against the masks at level `s`. -/
def mix [Fintype I] (c : Script n) (a : Angles I n) (q : Cue) (s : ℕ)
    (g : Tag n → Knurl I) (z : Banner.Z I) :=
  c.bill q fun t => c.atom a t s z * g t z

namespace Seat

variable (h : c.Seat a z)
include h

lemma envelope : Fold 64 (c.room · z.1) := h.legal.envelope _

lemma lane (i) : Fold 64 ((c.lane i).room · z.1) := h.legal.lane _ _

lemma base (i) : Fold 64 (c.base a i · z.1 z.2) :=
  (h.lane i).mul ((fold_latch _).mul (fold_bin _))

variable [Fintype I]

lemma fold (t) : Fold 15 (c.atom a t · z) := by
  cases t with
  | one => exact h.envelope.shift (by decide)
  | two => exact (h.envelope.mul (fold_latch _)).shift (by decide)
  | clock i => exact (h.base i).shift (by decide)
  | probe i _ _ => exact (((h.base i).shrink (by decide)).mul (fold_bell ..)).mul (fold_blink ..)

/-- Present at this site (allowing buffers). -/
structure Hit (_h : c.Seat a z) (t : Tag n) : Prop where
  ok : c.OKTag t
  outer : c.atom a t 15 z ≠ 0

lemma hit (ht : c.OKTag t) (m : c.atom a t s z ≠ 0) (hs : s ≤ 15 := by decide) : h.Hit t :=
  ⟨ht, by
    rcases hs.lt_or_eq with l|rfl
    · exact ne_zero_of_eq_one ((h.fold _).higher l le_rfl m)
    · exact m⟩

namespace Hit
variable {h}

/-! ### Ancestor plateaus -/

lemma room (u : h.Hit .one) : c.room 64 z.1 = 1 :=
  h.envelope.higher (by decide) le_rfl (show c.room 63 z.1 ≠ 0 from u.outer)

lemma one (u : h.Hit .two) : c.atom a .one 0 z = 1 ∧ pulse R (z.2 a.one) = 1 := by
  have hr : c.rinse := u.ok
  have ⟨e, m⟩ := mul_ne_zero_iff.mp u.outer
  rw [latch, ite_eq_left hr] at m
  exact ⟨h.envelope.higher (by decide) (by decide) e,
    pulse_one R_mem (blink_lt latch_mem.1 (by decide) m).le⟩

private lemma curtains (u : h.Hit (.clock i)) :
    (c.lane i).room 31 z.1 ≠ 0 ∧ c.latch a 31 z.2 ≠ 0 ∧ c.bin a i 31 z.2 ≠ 0 :=
  have ⟨m, g⟩ := mul_ne_zero_iff.mp u.outer
  ⟨m, mul_ne_zero_iff.mp g⟩

private lemma near_bin (u : h.Hit (.clock i)) (hr : c.rinse) :
    |cbar 1 (z.2 a.two - offset R 2 (c.lane i).bin.val)| < pocket R 2 := by
  have m := u.curtains.2.2
  rw [bin, ite_eq_left hr] at m
  exact blink_lt bin_mem.1 (by decide) m

lemma two (u : h.Hit (.clock i)) (hr : c.rinse) :
    c.atom a .two 0 z = 1 ∧ pulse R (z.2 a.two) = 1 := by
  obtain ⟨m, l, -⟩ := u.curtains
  rw [h.legal.same _ hr] at m
  constructor
  · rw [atom, Script.two, h.envelope.higher (by decide) (by decide) m,
      (fold_latch _).higher (by decide) (by decide) l, one_mul]
  · exact pulse_one R_mem (pocket_near (bin_key _) R_mem.1 (u.near_bin hr))

lemma lane (u : h.Hit (.clock i)) : (c.lane i).room 64 z.1 = 1 :=
  (h.lane i).higher (by decide) le_rfl u.curtains.1

lemma clock (u : h.Hit (.probe i b j)) : c.atom a (.clock i) 0 z = 1 :=
  (h.base i).higher (by decide) (by decide)
    (left_ne_zero_of_mul (left_ne_zero_of_mul u.outer))

lemma prior (u : h.Hit (.probe i b j)) : h.Hit (.clock i) :=
  h.hit trivial (ne_zero_of_eq_one u.clock)

private lemma near_read (u : h.Hit (.probe i b j)) :
    |cbar 1 ((a.clock i ⬝ᵥ z.2 - c.beatCtr i b) -
      offset (c.beatRad i) (2*c.mesh.J) (j+c.mesh.J))| < c.probeRad i := by
  rw [sub_sub]
  exact blink_lt (h.legal.read_mem i).1 (by decide) (right_ne_zero_of_mul u.outer)

lemma near_beat (u : h.Hit (.probe i b j)) :
    |cbar 1 (a.clock i ⬝ᵥ z.2 - c.beatCtr i b)| ≤ c.beatRad i / 16 :=
  pocket_near (h.legal.grid_key u.ok.2) (h.legal.beat_mem i).1 u.near_read

private lemma near (u : h.Hit (.probe i b j)) :
    |cbar 1 (a.clock i ⬝ᵥ z.2 - c.beatCtr i b)| < c.beatRad i :=
  u.near_beat.trans_lt (by linarith [(h.legal.beat_mem i).1])

lemma place (u : h.Hit t) :
    (c.rinse ∧ c.room 64 z.1 = 1) ∨ ∃ i, (c.lane i).room 64 z.1 = 1 := by
  cases t with
  | one => exact .inl ⟨u.ok, u.room⟩
  | two => exact .inl ⟨u.ok, (h.hit (t := .one) u.ok (ne_zero_of_eq_one u.one.1)).room⟩
  | clock _ => exact .inr ⟨_, u.lane⟩
  | probe => exact .inr ⟨_, u.prior.lane⟩

/-! ### Uniqueness -/

private lemma same_lane {k} (u : h.Hit (.clock i)) (v : h.Hit (.clock k)) : i = k := by
  cases hr : c.rinse
  · exact h.legal.uniqueRoom hr _ i k (ne_zero_of_eq_one u.lane) (ne_zero_of_eq_one v.lane)
  · apply h.legal.uniqueBin hr
    apply Fin.ext
    exact_mod_cast same_pocket (bin_key _) (bin_key _) R_mem (u.near_bin hr) (v.near_bin hr)

/-- Decode: clock room (or bin) gives lane; pulse window gives beat;
subwindow gives slope index. -/
lemma unique (u : h.Hit t) (v : h.Hit t') (eq : t.cue = t'.cue) : t = t' := by
  cases t <;> cases t' <;> cases eq
  · rfl
  · rfl
  · rw [u.same_lane v]
  · obtain rfl := u.prior.same_lane v.prior
    obtain rfl := same_mark u.ok.1 v.ok.1 u.near v.near
    rw [add_right_cancel (same_pocket (h.legal.grid_key u.ok.2)
      (h.legal.grid_key v.ok.2) (h.legal.beat_mem _) u.near_read v.near_read)]

end Hit

/-! ### Present or dark -/

/-- No hit, even with the furthest buffers. -/
structure Blank (h : c.Seat a z) (q : Cue) : Prop where
  use : c.Use q
  none {t : Tag n} : t.cue = q → ¬h.Hit t

/-- Main case split: a single address is present and pays everything,
or it's dark and every term vanishes. See `Hit.select`, `Hit.mix`. -/
lemma branches (hq : c.Use q) : (∃ t, h.Hit t ∧ t.cue = q) ∨ h.Blank q :=
  or_iff_not_imp_left.mpr fun n => ⟨hq, fun e m => n ⟨_, m, e⟩⟩

private lemma none (hs : s ≤ 15) (ht : c.OKTag t) (n : ¬h.Hit t) :
    c.atom a t s z = 0 :=
  not_ne_iff.mp fun m => n (h.hit ht m hs)

variable {h}

private lemma Hit.bill (u : h.Hit t)
    (hf : ∀ t, c.OKTag t → ¬h.Hit t → f t = 0) :
    c.bill t.cue f = f t :=
  bill_single u.ok fun _ ht e ne => hf _ ht fun v => ne (v.unique u e)

private lemma Blank.bill (u : h.Blank q)
    (hf : ∀ t, c.OKTag t → ¬h.Hit t → f t = 0) :
    c.bill q f = 0 :=
  bill_zero u.use fun _ ht e => hf _ ht (u.none e)

lemma Hit.select (u : h.Hit t) (s) (hs : s ≤ 15 := by decide) :
    c.curtain a t.cue s z = c.atom a t s z :=
  u.bill fun _ ht => h.none hs ht

lemma Blank.select (v : h.Blank q) (s) (hs : s ≤ 15 := by decide) :
    c.curtain a q s z = 0 :=
  v.bill fun _ ht => h.none hs ht

lemma Hit.mix (u : h.Hit t) (s g) (hs : s ≤ 15 := by decide) :
    c.mix a t.cue s g z = c.atom a t s z * g t z :=
  u.bill fun _ ht n => mul_eq_zero_of_left (h.none hs ht n) _

lemma Blank.mix (v : h.Blank q) (s g) (hs : s ≤ 15 := by decide) :
    c.mix a q s g z = 0 :=
  v.bill fun _ ht n => mul_eq_zero_of_left (h.none hs ht n) _

variable (h)

lemma folds (hq : c.Use q) : Fold 15 (c.curtain a q · z) := by
  rcases h.branches hq with ⟨t, u, rfl⟩ | v
  · exact (h.fold t).congr fun _ le => u.select _ le
  · exact Fold.zero.congr fun _ le => v.select _ le

omit h in
lemma occupant (hq : c.Use q) (m : c.curtain a q s z ≠ 0) :
    ∃ t, c.OKTag t ∧ t.cue = q ∧ c.atom a t s z ≠ 0 :=
  by_contra fun n => m (bill_zero hq fun _ ht e =>
    not_ne_iff.mp fun nz => n ⟨_, ht, e, nz⟩)

lemma mix_price {P : ℝ} {f : Tag n → Knurl I} (hq : c.Use q) (hs : s ≤ 15)
    (nn : 0 ≤ P) (hf : ∀ t, c.OKTag t → t.cue = q → ‖f t z‖ ≤ P) :
    ‖c.mix a q s f z‖ ≤ P := by
  rcases h.branches hq with ⟨t, u, rfl⟩ | v
  · rw [u.mix s f hs, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) ((h.fold t).norm hs)).trans (hf t u.ok rfl)
  · rw [v.mix s f hs, norm_zero]; exact nn

end Seat

/-! ## The wick -/

variable [Fintype I] [DecidableEq I]

/-- Mode field is mixed with selector masks or constant (unique tag).
Singleton slots, used for the first two clearance steps, use the constant
version. -/
lemma wick_cases (c : Script n) (a : Angles I n) :
    (∀ k, ((c.wick a q).mode · k) = c.mix a q 12 (fun t _ => a.mode t k)) ∨
    ∃ t, (∀ t' : Tag n, t'.cue = q → t' = t) ∧
      (c.wick a q).mode = fun _ => a.mode t := by
  cases q with
  | clock | probe => exact .inl fun _ => rfl
  | one => exact .inr ⟨.one, fun t e => by cases t <;> simp_all, rfl⟩
  | two => exact .inr ⟨.two, fun t e => by cases t <;> simp_all, rfl⟩

namespace Seat
variable (h : c.Seat a z)
include h

lemma mode (ht : c.OKTag t) (m : c.atom a t s z ≠ 0) (hs : s < 12 := by decide) :
    (c.wick a t.cue).mode z = a.mode t := by
  rcases wick_cases (q := t.cue) c a with eq | ⟨t', e, f⟩
  · funext k
    exact (congrFun (eq k) z).trans (((h.hit ht m (by omega)).mix 12 _).trans
      (by rw [(h.fold t).higher hs (by decide) m, one_mul]))
  · rw [f, e t rfl]

lemma lit (ht : c.OKTag t) (m : c.atom a t 0 z ≠ 0) : (c.wick a t.cue).lit z := by
  change ‖c.curtain a t.cue 2 z‖ = 1
  rw [(h.hit ht m).select 2, (h.fold t).higher (by decide) (by decide) m, norm_one]

lemma on_lit (hq : c.Use q) (hl : (c.wick a q).lit z) :
    ∃ t, h.Hit t ∧ t.cue = q ∧ (c.wick a q).mode z = a.mode t := by
  have m0 : c.curtain a q 2 z ≠ 0 :=
    norm_ne_zero_iff.mp ((show ‖_‖ = 1 from hl) ▸ one_ne_zero)
  obtain ⟨t, ht, rfl, m⟩ := occupant hq m0
  exact ⟨t, h.hit ht m, rfl, h.mode ht m⟩

/-! ## Clearance results -/

variable (w : Reset I)

lemma first (hr : c.rinse) (m : c.atom a .one 0 z = 1) (p : pulse R (z.2 a.one) = 1) :
    c.First a w z :=
  ⟨h.lit (t := .one) hr (ne_zero_of_eq_one m), m,
    by rw [atom] at m; simp [gain, dFirst, m, p]⟩

lemma both (hr : c.rinse) (m : c.atom a .two 0 z = 1) (p : pulse R (z.2 a.two) = 1) :
    c.Both a w z :=
  let ⟨e, f⟩ := (h.hit (t := .two) hr (ne_zero_of_eq_one m)).one
  ⟨h.first w hr e f, h.lit (t := .two) hr (ne_zero_of_eq_one m), m,
    by rw [atom] at m; simp [gain, dSecond, m, p]⟩

lemma plateau (hr : c.rinse) (m : c.room 0 z.1 ≠ 0)
    (e : z.2 a.one = 0) (f : z.2 a.two = 0) : c.Both a w z := by
  refine h.both w hr ?_ (pulse_one R_mem (by norm_num [f, R]))
  rw [atom, two, h.envelope.higher (by decide) (by decide) m, one_mul, latch, ite_eq_left hr]
  exact blink_one latch_mem.1 _ (by norm_num [e, R])

omit [DecidableEq I] in
lemma clearance :
    |c.gain a w .one z| ≤ |w.1 z| ∧ |c.gain a w .two z| ≤ |w.2 z| := by
  have bound (v : 𝓡) (t x) : |v * c.atom a t 0 z * pulse R x| ≤ |v| := by
    rw [abs_mul, abs_mul]
    exact (mul_le_of_le_one_right (by positivity) (pulse_bound ..)).trans
      (mul_le_of_le_one_right (abs_nonneg _) ((h.fold t).abs_le_one (by decide)))
  exact ⟨bound _ .one _, bound _ .two _⟩

end Seat

lemma Legal.place (h : c.Legal) (hq : c.Use q) (hl : (c.wick a q).lit z) :
    (c.rinse ∧ c.room 64 z.1 = 1) ∨ ∃ i, (c.lane i).room 64 z.1 = 1 := by
  have d : c.Seat a z := ⟨h⟩
  obtain ⟨_, u, -⟩ := d.on_lit hq hl
  exact u.place

/-! ## Clock gain (pointwise) -/

namespace Legal

omit [Fintype I] [DecidableEq I]

variable (h : c.Legal) (x : AsymptoticVector3) {t : 𝓡}
include h

lemma bite_at (hb : b ∈ (c.lane i).keys)
    (m : pulse (c.beatRad i) (t - c.beatCtr i b) ≠ 0) :
    c.bite i x t = (c.lane i).rate b x * pulse (c.beatRad i) (t - c.beatCtr i b) :=
  have p := (h.beat_mem i).1
  isum_eq_single hb fun _ hd ne => mul_eq_zero_of_right _
    (not_ne_iff.mp fun n => ne (same_mark hd hb (pulse_lt p n) (pulse_lt p m)))

lemma bite_bound (i t) : ∃ b ∈ (c.lane i).keys, |c.bite i x t| ≤ |(c.lane i).rate b x| := by
  by_cases e : ∃ b ∈ (c.lane i).keys, pulse (c.beatRad i) (t - c.beatCtr i b) ≠ 0
  · obtain ⟨b, hb, m⟩ := e
    refine ⟨b, hb, ?_⟩
    rw [h.bite_at x hb m, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (pulse_bound ..)
  · push Not at e
    have q : c.bite i x t = 0 := Table.isum_eq_zero fun b hb => mul_eq_zero_of_right _ (e b hb)
    exact ⟨0, mem_irange.mpr ⟨cInt.zero_mem, le_rfl, (h.top i).1⟩, by simp [q]⟩

end Legal

namespace Seat

variable {h : c.Seat a z} (w : Reset I)

omit [DecidableEq I] in
lemma Hit.gain (u : h.Hit (.clock i)) :
    c.gain a w .clock z = c.atom a (.clock i) 0 z * c.bite i z.1 (a.clock i ⬝ᵥ z.2) :=
  Finset.sum_eq_single_of_mem i (Finset.mem_univ _) fun k _ ne =>
    mul_eq_zero_of_left
      (h.none (s := 0) (t := .clock k) (by decide) trivial (fun v => ne (v.same_lane u))) _

lemma Hit.clockTag (u : h.Hit (.clock i)) : c.ClockTag a w z i where
  room := u.lane
  clearance hr := h.both w hr (u.two hr).1 (u.two hr).2
  envelope := by
    rw [u.gain, abs_mul]
    obtain ⟨b, hb, m⟩ := h.legal.bite_bound z.1 i (a.clock i ⬝ᵥ z.2)
    exact ⟨b, hb, (mul_le_of_le_one_left (abs_nonneg _)
      ((h.fold _).abs_le_one (by decide))).trans m⟩

variable (h)
include h

/-- From a probe aperture, read the exact clock gain — and thus rate.
Also: clearance, lane occupancy, proximity of
probe slope to peak. -/
lemma probeTag (ht : c.OKTag (.probe i b j)) (m : c.atom a (.probe i b j) 8 z ≠ 0) :
    c.ProbeTag a w z i b j := by
  have u := h.hit ht m
  have win := right_ne_zero_of_mul (left_ne_zero_of_mul m)
  refine ⟨u.prior.clockTag w, h.lit (t := .clock i) trivial (ne_zero_of_eq_one u.clock), u.clock, ?_,
    lt_of_not_ge fun no => win (bell_zero (by decide) no)⟩
  have p := pulse_one (h.legal.beat_mem i) u.near_beat
  rw [u.prior.gain, u.clock, h.legal.bite_at _ ht.1 (ne_zero_of_eq_one p), p, mul_one, one_mul]

end Seat
end Script

namespace Script

/-! ## Window scales -/

variable {c : Script n}

lemma R_norm : ‖R‖ = 1 := by rw [R, norm_div, norm_one, norm_ofNat_col, div_one]

lemma latch_norm : ‖R/16‖ = 1 := by rw [norm_div, R_norm, norm_ofNat_col, div_one]

lemma bin_norm : ‖pocket R 2‖ = 1 := by
  rw [pocket, norm_mul, latch_norm, one_mul, norm_gap (by positivity), norm_ofNat_col,
    max_self, inv_one]

namespace Legal
variable (h : c.Legal)
include h

lemma J_norm : 1 ≤ ‖c.mesh.J‖ := by simpa using norm_mono zero_le_one h.J

lemma beat_norm (i) : ‖c.beatRad i‖ = 1 := by
  have ⟨hp, _, hb⟩ := h.top i
  rw [beatRad, norm_gap hp, max_eq_right hb, inv_one]

lemma read_norm (i) : ‖c.probeRad i‖ = ‖c.mesh.J‖⁻¹ := by
  rw [probeRad, pocket, norm_mul, norm_div, h.beat_norm, norm_ofNat_col,
    div_one, one_mul, norm_gap (mul_nonneg (by positivity) (zero_le_one.trans h.J)),
    norm_mul, norm_ofNat_col, one_mul, max_eq_left h.J_norm]

end Legal

/-! ## Single-phase factors -/

variable {a : Angles I n} {B : Banner I J}

variable [Fintype I] [DecidableEq I] {q : Cue} {t : Tag n}
variable {N : Node J} {z : Banner.Z I} {i : Fin n} {b j : 𝓡} {s : ℕ}

lemma Stamp.spatial {f p} (h : Stamp B f p) :
    B.Foil N (fun z => f z.1) p := .spatial h.reg h.jet

lemma _root_.OAI.MathematicalPhysics.NavierStokes.PressureFeedback.NonlinearStack.Banner.Foil.post
    {f : Knurl I} {p}
    (h : B.Foil N f p) {M} (le : N ≤ M) : B.Foil M f p :=
  ⟨h.reg, h.jet, h.loops, fun _ hx _ _ e => h.early _ hx _ _ (fun k lt => e k (lt.trans_le le))⟩

omit [DecidableEq I] in
lemma probe_atom :
    c.atom a (.probe i b j) s = fun z =>
      c.dew s i b j z.1 * (c.latch a s z.2 * c.bin a i s z.2) *
      c.read a i b j s z.2 := by
  funext z
  rw [atom, probe, dew, base, mul_right_comm ((c.lane i).room _ _)]

namespace Cellar
variable (h : c.Cellar a B)
include h

omit [Fintype I] [DecidableEq I] in
lemma seat (z : Banner.Z I) : c.Seat a z := ⟨h.legal⟩

omit [Fintype I] [DecidableEq I] in
lemma thick : B.Thick := fun _ _ => h.w_add

omit [Fintype I] in
lemma single (k) : B.TickMark k (Pi.single k 1) 1 := by
  refine ⟨by simp, fun l => ?_, fun l ne => ?_, fun l => ?_⟩
  · rw [Pi.single_apply]; split <;> simp
  · simp [show l ≠ k by rintro rfl; contradiction]
  · rw [Pi.single_apply]; split <;> simp [h.da]

omit [Fintype I] in
lemma mark (ht : c.OKTag t) : B.TickMark (a.tick t.cue) (a.mode t) 1 := by
  cases t with
  | one | two => exact h.single _
  | clock i => exact (h.clock i).mono h.legal.J_norm
  | probe i _ _ => exact h.probe i _ ht.2

private lemma latch (hs : s ≤ 64) :
    B.Foil (B.slot a.two).castSucc (fun z => c.latch a s z.2) 1 := by
  unfold Script.latch
  split
  next hr =>
    have pat := blink_pattern latch_mem hs
    rw [latch_norm] at pat
    simpa using (h.single a.one).phase pat
      (Fin.castSucc_lt_castSucc_iff.mpr (h.clearance hr).1)
  next => simpa using (Banner.Foil.const (b := B) (n := (B.slot a.two).castSucc) (1 : 𝓡))

private lemma selectors (i) (hs : s ≤ 64) :
    B.Foil (B.slot a.clkTick).castSucc
      (fun z => c.latch a s z.2 * c.bin a i s z.2) 1 := by
  unfold Script.bin
  split
  next hr =>
    have lt := Fin.castSucc_lt_castSucc_iff.mpr (h.clearance hr).2
    have pat := blink_pattern bin_mem hs
    rw [bin_norm, ← inv_one] at pat
    simpa using ((h.latch hs).post lt.le).mul
      ((h.single a.two).subtract zero_lt_one pat lt (offset R 2 (c.lane i).bin.val))
  next hr =>
    simpa [Script.latch, hr] using
      (Banner.Foil.const (b := B) (n := (B.slot a.clkTick).castSucc) (1 : 𝓡))

/-- Mask factors depend only on space and on marked phases
of earlier slots; the clock mark budgeted the finest probe-selector scale. -/
lemma atom_foil (ht : c.OKTag t) (hs : s ≤ 15) :
    B.Foil (B.slot (a.tick t.cue)).castSucc (c.atom a t s) 1 := by
  cases t with
  | one => exact (h.room _ (by omega)).spatial
  | two => exact ((h.room _ (by omega)).spatial.mul (h.latch (by omega))).mono (by simp)
  | clock i => exact ((h.lane _ (by omega) i).spatial.mul (h.selectors i (by omega))).mono (by simp)
  | probe i b j =>
    have pat := blink_pattern (h.legal.read_mem i) (show s ≤ 64 by omega)
    rw [h.legal.read_norm] at pat
    have lt := Fin.castSucc_lt_castSucc_iff.mpr h.later
    rw [probe_atom]
    exact ((((h.dew s hs).stamp i _ ht.1 _ ht.2).spatial.mul
      ((h.selectors i (by omega)).post lt.le)).mul
      ((h.clock i).subtract (zero_lt_one.trans_le h.legal.J_norm) pat lt _)).mono (by simp)

lemma atom_joint (hs : s ≤ 15) :
    c.table.Joint B.S (fun e => c.atom a (tab e) s) := by
  intro i
  have hs' : s ≤ 64 := by omega
  simp only [tab, probe_atom]
  refine (((h.dew s hs).ni i).comp (NearlyInternalOn.id.snd.fst.prod NearlyInternalOn.id.fst)
    (fun _ hy => ⟨hy.2.1, hy.1⟩)).mul
      ((h.selectors i hs').reg.ni.comp NearlyInternalOn.id.snd (fun _ hy => hy.2)) |>.mul ?_
  apply (blink_pattern (h.legal.read_mem i) hs').reg.ni.after
  simp only [probeCtr, beatCtr, offset, ApertureScript.mark, dotProduct, div_eq_mul_inv]
  fun_prop

lemma bill_foil (hq : c.Use q) {f : Tag n → Knurl I} {p}
    (ni : c.table.Joint B.S (fun e => f (tab e)))
    (hf : ∀ t, c.OKTag t → t.cue = q → B.Foil N (f t) p) :
    ∃ P, B.Foil N (fun z => c.bill q (f · z)) P := by
  cases q
  · exact ⟨_, hf _ hq rfl⟩
  · exact ⟨_, hf _ hq rfl⟩
  · exact Banner.Foil.sum fun _ => ⟨_, hf _ trivial rfl⟩
  · simp only [bill_probe]
    exact c.table.foil h.thick (f := fun e => f (tab e)) ni (fun _ he => hf _ he rfl)

lemma curtain_foil (hq : c.Use q) (hs : s ≤ 15) :
    ∃ p, B.Foil (B.slot (a.tick q)).castSucc (c.curtain a q s) p :=
  h.bill_foil hq (h.atom_joint hs) (fun _ ht eq => eq ▸ h.atom_foil ht hs)

/-- Mask mixture on a slot. Uniform Foil cost to feed the sum;
no priced conclusion here (use decoding for sharp norm estimates). -/
lemma mix_foil (hq : c.Use q) (hs : s ≤ 15) {f : Tag n → Knurl I} {p}
    (le : (B.slot (a.tick q)).castSucc ≤ N)
    (ni : c.table.Joint B.S (fun e => f (tab e)))
    (hf : ∀ t, c.OKTag t → t.cue = q → B.Foil N (f t) p) :
    ∃ P, B.Foil N (c.mix a q s f) P :=
  h.bill_foil hq ((h.atom_joint hs).mul ni) (fun t ht e =>
    ((h.atom_foil ht hs).post (e.symm ▸ le)).mul (hf t ht e))

lemma wick_foil (hq : c.Use q) (k) :
    ∃ P, B.Foil (B.slot (a.tick q)).castSucc ((c.wick a q).mode · k) P := by
  rcases wick_cases (q := q) c a with eq | ⟨_, _, e⟩
  · rw [eq]
    refine h.mix_foil hq (by decide) le_rfl ?_ fun t ht _ =>
      (Banner.Foil.const _).mono (show _ ≤ ‖B.da k‖ by simpa using (h.mark ht).bound k)
    exact fun i => ((h.probe_ni i).comp NearlyInternalOn.id.fst.snd (fun _ hy => hy.1.2)).apply k
  · rw [e]
    exact ⟨_, Banner.Foil.const _⟩

lemma wick_mark (hq : c.Use q) (hl : (c.wick a q).lit z) :
    B.TickMark (a.tick q) ((c.wick a q).mode z) 1 := by
  obtain ⟨t, u, rfl, e⟩ := (h.seat z).on_lit hq hl
  rw [e]
  exact h.mark u.ok

/-- Wick meets layout rules, without gate premises. -/
lemma wick (hq : c.Use q) : (c.wick a q).Good B (B.slot (a.tick q)) :=
  let ⟨_, f⟩ := h.curtain_foil hq (by decide : 2 ≤ 15)
  have g := h.wick_foil hq
  ⟨rfl, f.nice, fun z _ => ((h.seat z).folds hq).norm (by decide), f.early,
    RegularOn.pi (fun k => (g k).choose_spec.reg),
    fun k => (g k).choose_spec.early,
    fun _ _ hl => (h.wick_mark hq hl).integer,
    fun _ _ hl => (h.wick_mark hq hl).here,
    fun _ _ hl => (h.wick_mark hq hl).one⟩

end Cellar

/-! ## Gate turns -/

variable {p : ℝ} {w : Reset I}

namespace Budget

variable (h : c.Budget a B w p)
include h

section

variable {k x θ θ'} (r : B.Turn k x θ θ')
include r

/-- Tag open: lit here, so gate turns respect this mode. -/
lemma dot (ht : c.OKTag t) (m : c.atom a t 0 (x, θ) ≠ 0) :
    a.mode t ⬝ᵥ θ = a.mode t ⬝ᵥ θ' :=
  have d := h.seat (x, θ)
  r.dot (h.uses ht.use) (h.mark ht).here fun _ => ⟨d.lit ht m, d.mode ht m⟩

private lemma latch (u : (h.seat (x, θ)).Hit .two) (s) :
    c.latch a s θ = c.latch a s θ' := by
  have e : θ a.one = θ' a.one := by
    simpa [Angles.mode] using h.dot r (t := .one) u.ok (ne_zero_of_eq_one u.one.1)
  simp [Script.latch, e]

private lemma base (u : (h.seat (x, θ)).Hit (.clock i)) (s) :
    c.base a i s x θ = c.base a i s x θ' := by
  cases hr : c.rinse
  · simp [Script.base, Script.latch, bin, hr]
  · have m := ne_zero_of_eq_one (u.two hr).1
    have e : θ a.two = θ' a.two := by
      simpa [Angles.mode] using h.dot r (t := .two) hr m
    have d := h.seat (x, θ)
    simp only [Script.base, h.latch r (d.hit (t := .two) hr m), bin, e]

end

/-- Even buffer mask activity opens ancestor plateaus (level zero).
So each masking factor stays fixed under the relevant gate turns. -/
lemma atom_gate (ht : c.OKTag t) (hs : s ≤ 15) :
    B.Gated (c.atom a t s) := by
  refine Banner.gated_of_turn h.ok ?_
  intro k x θ θ' r m
  have d := h.seat (x, θ)
  have u := d.hit ht m hs
  cases t with
  | one => rfl
  | two => simp only [atom, two, h.latch r u]
  | clock => exact h.base r u _
  | probe i b j =>
    have e : a.clock i ⬝ᵥ θ = a.clock i ⬝ᵥ θ' := h.dot r u.prior.ok (ne_zero_of_eq_one u.clock)
    simp only [atom, probe, read, h.base r u.prior, e]

omit h [Fintype I] [DecidableEq I] in
lemma bill_gate (hq : c.Use q) {f : Tag n → Knurl I}
    (hf : ∀ t, c.OKTag t → t.cue = q → B.Gated (f t)) :
    B.Gated (fun z => c.bill q (f · z)) :=
  fun z hz k α ga => bill_congr hq fun t ht e => hf t ht e z hz k α ga

/-- For masked carriers we only need carrier invariance while the mask is open. -/
lemma mix_gate (hq : c.Use q) (hs : s ≤ 15) {f : Tag n → Knurl I}
    (hf : ∀ t, c.OKTag t → t.cue = q → ∀ {k x θ θ'}, B.Turn k x θ θ' →
      c.atom a t s (x, θ) ≠ 0 → f t (x, θ) = f t (x, θ')) :
    B.Gated (c.mix a q s f) :=
  bill_gate hq fun t ht e => Banner.gated_of_turn h.ok fun _ _ _ _ r nz =>
    congrArg₂ (· * ·) (r.gated (h.atom_gate ht hs))
      (hf t ht e r (left_ne_zero_of_mul nz))

lemma curtain_ratchet (hq : c.Use q) (hs : s ≤ 15) :
    B.Ratchet (B.slot (a.tick q)) (c.curtain a q s) :=
  let ⟨_, f⟩ := h.curtain_foil hq hs
  ⟨f.nice, bill_gate hq (fun _ ht _ => h.atom_gate ht hs), f.early⟩

lemma mode_ratchet (hq : c.Use q) (k) :
    B.Ratchet (B.slot (a.tick q)) ((c.wick a q).mode · k) := by
  obtain ⟨_, f⟩ := h.wick_foil hq k
  refine ⟨f.nice, ?_, f.early⟩
  rcases wick_cases (q := q) c a with eq | ⟨_, _, e⟩
  · rw [eq]
    exact h.mix_gate hq (by decide) fun _ _ _ _ _ _ _ _ _ => rfl
  · rw [e]; exact fun _ _ _ _ _ => rfl

lemma wick (hq : c.Use q) : (c.wick a q).SetUp B (B.slot (a.tick q)) :=
  ⟨h.toCellar.wick hq, h.uses hq⟩

end Budget

/-! ## Dial entries -/

private def entry (d : Density n) : Tag n → Knurl I
  | .probe i b j => fun z => d i b j z.1
  | _ => 0

namespace GridCost

variable {d : Density n} {P : ℝ}

omit [Fintype I] [DecidableEq I] in
private lemma joint (hd : c.GridCost B d P) :
    c.table.Joint B.S (fun e => entry d (tab e)) :=
  fun i => (hd.ni i).comp (NearlyInternalOn.id.snd.fst.prod NearlyInternalOn.id.fst)
    (fun _ hy => ⟨hy.2.1, hy.1⟩)

private lemma foil (hd : c.GridCost B d P) (t : Tag n) (ht : c.OKTag t) (e : t.cue = .probe) :
    B.Foil N (entry d t) P := by
  cases t <;> cases e
  exact (hd.stamp _ _ ht.1 _ ht.2).spatial

end GridCost

/-- Issue a probe dial from grid data at the grid cost:
use level 1 masks to play exact grid values on inner apertures. -/
lemma Budget.sends (h : c.Budget a B w p) {d P}
    (hd : c.GridCost B (c.onGrid d) P) (nn : 0 ≤ P) (l) :
    c.Sends a B d l P := by
  let f := entry (I := I) (c.onGrid d)
  have eq (z : Banner.Z I) :
      c.issue a d l z.1 z.2 = (l^2 * c.ε)⁻¹ * c.mix a .probe 1 f z := rfl
  obtain ⟨_, foil⟩ := h.mix_foil (q := .probe) trivial (by decide : 1 ≤ 15)
    le_rfl hd.joint hd.foil
  constructor
  · rw [funext eq]
    have r : B.Ratchet (B.slot a.probeTick) (c.mix a .probe 1 f) :=
      ⟨foil.nice, h.mix_gate (q := .probe) trivial (by decide) (by
        intro t _ _ _ _ _ _ _ _; cases t <;> rfl), foil.early⟩
    exact r.smul _
  · intro z hz
    rw [eq, norm_mul]
    refine mul_le_mul_of_nonneg_left
      ((h.seat z).mix_price trivial (by decide) nn ?_) (norm_nonneg _)
    exact fun t ht e => ((hd.foil (N := 0) t ht e).jet z hz).norm
  · intro z hz i b j ht m
    have u := h.seat z
    have sel := (u.hit ht m).mix 1 f
    rw [Tag.cue, (u.fold _).higher (by decide) (by decide) m, one_mul] at sel
    rw [eq, sel]; rfl

end Script
end PressureFeedback.ApertureScript

end

end OAI.MathematicalPhysics.NavierStokes

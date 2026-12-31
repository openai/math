module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Bell.Theory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Fringe
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.GeoTorReel
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Metre.Drift

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Respond.Widen

/-! # Activation theorem

Assembly. Three parts:

1. putting the waves together,
2. running the activation machine,
3. completing the proof (dictionary bookkeeping).

The theorem `buildTheory` at the end supplies our contract.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Metre

set_option autoImplicit false
set_option genInjectivity false
set_option genSizeOf false

@[expose] public section
noncomputable section
open scoped RealArith

/-! # Part 1: Putting the waves together

* Spin tests. Simultaneous rotations, on the two signs, in every
  plane, in key and tag angles but only in a selected group.
  These give exactly the eigenvalues required in `Dance`.
* The mixing board. Hypotheses on regularity and price in the
  top-rate dictionary, including for guests.
* Debt bookkeeping and effective residual.
* `Board.drift_eff`: exact activation formula at the desired
  precision, for changes in the soft part of the effective residual.
  Quadratic terms absorbed in the debt, cubic terms evaluated as in
  `Day.cubeSong`. Essential to track even debts not paid by the
  present activation. The mixed third-order mean vanishes for each
  such debt's interaction with the new waves.
* `Fueled` stages. Soft part controlled. We use the estimates on
  debts to show even the original (pre-effective) residual has
  some smallness (`quiet`). Thus for each debt we can apply
  the acoustic estimates. To be assembled later.
-/

section

open ZoomCalc Profile Bell Respond
open scoped FastAdd Quick QuickMist

variable [Zoom]

/-! ## Angle rotations adapted to one group of waves -/

open Motif (Leaf Wheel tone)

def turn (i : ℕ) (t : Wheel) : Ang :=
  build 0
    (fun _ j => if j.1.val = i then (t.val j.2.castSucc).1 else 0)
    (fun _ j => if j.1.val = i then (t.val j.2.castSucc).2 else 0)
    0

theorem spin_turn (c : Concert) (i t) : Spin c (turn i t) :=
  ⟨by ext x; cases x <;> rfl,.inl (fun _ => rfl)⟩

def waveBack : Ang := build 0 0 0 (fun _ => 1/2)

theorem spin_waveBack (c : Concert) : Spin c waveBack :=
  ⟨by ext x; cases x <;> rfl,.inl (fun _ => rfl)⟩

variable (d : Day)

theorem chord_shift {δ : Ang} (e : ∀ p, clk p δ = 0) (m j) :
    Cmd.shift δ (d.chordCmd m j) = KC.wave (d.pulse m j δ) • d.chordCmd m j := by
  apply Prod.ext
  · funext θ x
    exact d.note_add m j θ δ x (e _)
  · exact (smul_zero _).symm

theorem guest_shift (δ : Ang) (l) :
    Cmd.shift δ (d.guestCmd l) = KC.wave (visitor true δ) • d.guestCmd l := by
  apply Prod.ext
  · funext θ x
    exact d.guest_add ..
  · exact (smul_zero _).symm

private theorem pair_charge {f : Leaf → K} (h : ∑ i, f i = 0) (j) :
    charge j ⬝ᵥ (fun i => f i.castSucc) = f j := by
  rw [Fin.sum_univ_three] at h
  fin_cases j <;> simp [charge]
  linear_combination -h

theorem pulse_turn {m : WSlot K} (hm : m.index < nAct) (j i t) :
    d.pulse m j (turn i t) =
      if m.index = i then (t.val j).1 + d.tag m * (t.val j).2 else 0 := by
  rw [Day.pulse_apply]
  unfold WSlot.soloKey WSlot.pair turn
  simp only [key_build,tagAng_build, Pi.add_apply, Pi.smul_apply, WSlot.act_val hm, smul_eq_mul]
  split
  · refine pair_charge (f := fun u => (t.val u).1 + d.tag m * (t.val u).2) ?_ j
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Prod.fst_sum, ← Prod.snd_sum,t.property]
    simp
  simp

variable {d} {m : WSlot K} {i : ℕ}

theorem chord_turn (hm : m.index < nAct) (j t) :
    Cmd.shift (turn m.index t) (d.chordCmd m j) =
      tone (d.tag m) (j,true) t • d.chordCmd m j := by
  rw [chord_shift d (fun _ => rfl), pulse_turn _ hm, ite_eq_left rfl]
  simp [tone,Motif.hum]

theorem chord_other (hm : m.index < nAct) (ne : m.index ≠ i) (j t) :
    Cmd.shift (turn i t) (d.chordCmd m j) = d.chordCmd m j := by
  rw [chord_shift d (fun _ => rfl), pulse_turn _ hm, ite_eq_right ne, KC.wave_zero, one_smul]

theorem chord_guest (m j) :
    Cmd.shift waveBack (d.chordCmd m j) = d.chordCmd m j := by
  have e : d.pulse m j waveBack = 0 := by
    simp [Day.pulse_apply, WSlot.soloKey, WSlot.pair, waveBack]
  rw [chord_shift d (fun _ => rfl), e, KC.wave_zero, one_smul]

theorem guest_turn (i t l) :
    Cmd.shift (turn i t) (d.guestCmd l) = d.guestCmd l := by
  rw [guest_shift]
  simp [turn]

/-- Invariant under guest-test rotations and block rotations from
group i onwards. -/
structure Still (i : ℕ) (W : Cmd K) : Prop where
  wave : Cmd.shift waveBack W = W
  turns {a} : i ≤ a → ∀ t, Cmd.shift (turn a t) W = W

namespace Still
variable {W V : Cmd K}

theorem add (h : Still i W) (k : Still i V) : Still i (W + V) :=
  ⟨congrArg₂ (·+·) h.wave k.wave, fun e t => congrArg₂ (·+·) (h.turns e t) (k.turns e t)⟩

theorem next (h : Still i W) : Still (i+1) W :=
  ⟨h.wave, fun e => h.turns (Nat.le_of_lt e)⟩

theorem soft (flat : ∀ θ, W.μ θ = W.μ 0) : Still i W := by
  have k (δ) : Cmd.shift δ W = W :=
    Prod.ext (funext fun _ => (flat _).trans (flat _).symm) rfl
  exact ⟨k _,fun _ _ => k _⟩

end Still

variable {c : Concert} {l : Label K} {W : Cmd K} {p : ℝ}

section
variable [Profile.Theory] [Respond.Theory] [ArcTheory] [IntegrationTheory] [GenericTheory]
  (s : Studio d c l) (g : Ordered d c l W) (k : Still i W)
include s g k

theorem Studio.quiet_guest (x : Allowed d c l p (d.guestCmd l)) :
    smog (var1 (d.act c l) W (d.guestCmd l)) = 0 := by
  refine s.quiet_v1 g (spin_waveBack c) k.wave x.pigment ?_ (guest_shift ..)
  intro e
  change KC.wave (1/2) = 1 at e
  have := IntK.zero.add_one_le (KC.wave_eq_one_iff.mp e) (by norm_num)
  norm_num at this

theorem Studio.quiet_chord {j}
    (hm : m.index < nAct) (hi : i ≤ m.index)
    (x : Allowed d c l p (d.chordCmd m j)) :
    smog (var1 (d.act c l) W (d.chordCmd m j)) = 0 := by
  obtain ⟨t,h⟩ : ∃ t, tone (d.tag m) (j,true) t ≠ 1 :=
    not_forall.mp Motif.tone_solo
  exact s.quiet_v1 g (spin_turn ..) (k.turns hi t) x.pigment h (chord_turn hm j t)

end

/-! ## The dance: current chord activation -/

def current (d : Day) (i : ℕ) (m : WSlot K) (j : Leaf) : Cmd KC :=
  if m.index = i then d.chordCmd m j else 0

def dance (d : Day) (i : ℕ) (z : WSlot K → KC) : Dance (WSlot K) :=
  ⟨turn i,d.tag,current d i,z⟩

def hit (d : Day) (i : ℕ) (z : WSlot K → KC) :=
  (dance d i z).total d.nowGrid

/-- Pending debts from group i onwards. -/
def ahead (d : Day) (i : ℕ) (m : WSlot K) (j : Leaf) : Cmd KC :=
  if i ≤ m.index then d.chordCmd m j else 0

theorem ahead_zero (d : Day) : ahead d 0 = d.chordCmd := by
  funext m j; simp [ahead]

variable {z : WSlot K → KC}

structure Tempo (d : Day) : Prop where
  serial : Serial d.nowGrid
  inj : d.nowGrid.set.InjOn d.tag
  short {m : _} : m ∈ d.nowGrid.set → m.index < nAct

theorem Tempo.pulses (h : Tempo d) (u : d.Tune z)
    (a : ∀ j, Order d c (.loose d.nowGrid.set) (fun _ => l) p (fun m => current d i m j)) :
    (dance d i z).Pulses d c l p d.nowGrid where
  serial := h.serial
  inj := h.inj
  unit m hm := by
    dsimp only [dance]
    rw [KC.mul_conj,u.unit m hm]; simp
  phase := (Discrete.loose u.lifts).fringe fun m hm =>
    price_norm_iff.mp (by
      simp [KC.abs,u.unit m hm]
      exact Price.one)
  order := a
  spin := spin_turn c i
  eigen {m} hm j t := by
    unfold dance
    dsimp only
    unfold current
    split
    · subst i; exact chord_turn (h.short hm) j t
    · rw [smul_zero]; rfl

theorem Tempo.still_hit (h : Tempo d) : Still (i+1) (hit d i z) where
  wave := by
    apply Dance.fixed
    intro m _ j
    dsimp only [dance,current]
    split
    · exact chord_guest ..
    · rfl
  turns e t := by
    apply Dance.fixed
    intro m hm j
    dsimp only [dance,current]
    split
    · subst i; exact chord_other (h.short hm) (Nat.ne_of_lt e) j t
    · rfl

theorem ahead_turn (h : Tempo d) (hm : m ∈ d.nowGrid.set) (i j t) :
    Cmd.shift (turn i t) (ahead d (i+1) m j) = ahead d (i+1) m j := by
  unfold ahead
  split
  next e => exact chord_other (h.short hm) (Nat.ne_of_gt e) j t
  rfl

/-! ## Mixing board

Prism inputs for the effective residual machinery (at top rate).
Built later using the catalog. -/

abbrev Main := Concert.top false
abbrev Annex := Concert.top true

/-- Unit price of guest waves (coarse common lower bound). -/
def guestPrice (d : Day) : ℝ := pending d nAct

section

variable [Profile.Theory]

structure Board (d : Day) : Prop where
  studio : Studio d Main 0
  annex {l : Label K} : l ∈ d.guestGrid.set → Studio d Annex l
  inc {l : Label K} : l ∈ d.guestGrid.set → Inclusion d Main 0 Annex l
  tempo : Tempo d
  finite : d.nowGrid.Finite
  finite_guest : d.guestGrid.Finite
  mass : Price (-d.tickCost) d.nowGrid.mass
  guest_mass : Price (-d.tickCost) d.guestGrid.mass
  poems (b m j) : (d.chordCmd m j).Poetic d b
  ahead_order (i j) : Order d Main (.loose d.nowGrid.set) (fun _ => 0)
    (pending d i) (fun m => ahead d i m j)
  waves (i j) : Order d Main (.loose d.nowGrid.set) (fun _ => 0)
    (stake d.k i) (fun m => current d i m j)
  entered {l : _} : l ∈ d.guestGrid.set → ∀ i j,
    Order d Annex (.loose d.nowGrid.set) (fun _ => l)
      (stake d.k i) (fun m => current d i m j)
  guest_poems (b l) : (d.guestCmd l).Poetic d b
  guests {l : _} : l ∈ d.guestGrid.set → Allowed d Annex l (guestPrice d) (d.guestCmd l)
  guests_mixed {W : _} : Ordered d Main 0 W →
    Skein d Main (.loose d.guestGrid.set) (fun _ => 0)
      (guestPrice d + guestPrice d - 2*d.tickCost) (d.guestDebt W)

end

/-- Debt due to a block (one of three leaves; all pending groups). -/
def streak (d : Day) (i : ℕ) (W : Cmd K) (j : Leaf) (m : WSlot K) :=
  debt d.topAct W (ahead d i m j)

def streakCost (d : Day) (i : ℕ) := pending d i + pending d i - 2*d.tickCost

def loanCost (d : Day) (i : ℕ) := -d.tickCost + streakCost d i

def guestLoan (d : Day) (W : Cmd K) := batch d.guestGrid (d.guestDebt W)

def localLoan (d : Day) (i : ℕ) (W : Cmd K) (j : Leaf) :=
  batch d.nowGrid (streak d i W j)

/-- Total debt due to unrealized waves. -/
def loan (d : Day) (i : ℕ) (W : Cmd K) :=
  guestLoan d W + ∑ j, localLoan d i W j

/-- Effective residual. -/
def eff (d : Day) (i : ℕ) (W : Cmd K) :=
  d.topAct W + loan d i W

theorem guest_le (d : Day) (hi : i ≤ nAct) : pending d i ≤ guestPrice d := by
  unfold guestPrice pending
  rarith [fee_mono d.k hi]

theorem across_loan {P : Report K → Prop} (add : ∀ ⦃x y⦄, P x → P y → P (x+y))
    (h : P (guestLoan d W)) (k : ∀ j, P (localLoan d i W j)) :
    P (loan d i W) := by
  unfold loan
  rw [Fin.sum_univ_three]
  exact add h (add (add (k _) (k _)) (k _))

variable [Profile.Theory]

section
variable (B : Board d)
include B

theorem Board.cost_nonneg (i) : 0 ≤ loanCost d i := by
  unfold loanCost streakCost
  insure B.studio i

theorem Board.hit_poem (b) : (hit d i z).Poetic d b := by
  apply Dance.poetic
  intro _ _ _
  dsimp only [dance,current]
  split
  · exact B.poems ..
  · exact Cmd.wired_poetic.zero

theorem Board.ahead_poem (b i m j) : (ahead d i m j).Poetic d b := by
  unfold ahead
  split
  · exact B.poems ..
  · exact Cmd.wired_poetic.zero

/-- Main response unaffected by extending the dictionary. -/
theorem Board.guestAct (hl : l ∈ d.guestGrid.set) (g : Ordered d Main 0 W) :
    d.guestAct l W = d.topAct W :=
  ((B.inc hl).forward g).symm

theorem Board.share (hl : l ∈ d.guestGrid.set) (g : Allowed d Main 0 p W) :
    Allowed d Annex l p W := (B.inc hl).allows g

end

variable [Respond.Theory] [ArcTheory]

theorem skein_debt {J J₀ : Type} [Reps J J₀] {P : Pad J} {L : J → Label K}
    (h : d.Sound) (hk : 10^200 ≤ d.k) (hl : d.Visible c P L)
    {x : J → Cmd K} {v : J → Cmd KC}
    (g : Order d c P L d.tickCost x) (t : Order d c P L p v) :
    Skein d c P L (p+p-2*d.tickCost)
      (fun j => debt (d.act c (L j)) (x j) (v j)) :=
  (h.skein_v2 hk hl g t (t.re.pack t.im.neg)).re

theorem Studio.debt_zero (s : Studio d c l) (g : Ordered d c l W) :
    debt (d.act c l) W 0 = 0 := by
  have h := s.day.triad s.hk s.valid g
  unfold debt
  rw [(h.v2.left (bar_mem_pigment (d.palette c l).zero_mem)).zero,Tint.re_zero]

namespace Board

variable (B : Board d) (g : Ordered d Main 0 W)
include B g

theorem streak_skein (i j) :
    Skein d Main (.loose d.nowGrid.set) (fun _ => 0) (streakCost d i) (streak d i W j) :=
  skein_debt B.studio.day B.studio.hk B.studio.valid.visible g.family (B.ahead_order ..)

theorem eff_end : eff d nAct W = d.withGuests W := by
  have e (j) : localLoan d nAct W j = 0 := by
    rw [← batch_zero d.nowGrid]
    apply batch_congr
    intro m hm
    unfold streak ahead
    rw [ite_eq_right (Nat.not_le.mpr (B.tempo.short hm))]
    exact B.studio.debt_zero g
  unfold eff loan
  simp only [e, Finset.sum_const_zero, add_zero]
  rfl

omit [Respond.Theory] [ArcTheory] in
theorem spun_guest : Spun d Main 0 (loanCost d nAct) (guestLoan d W) :=
  letI := B.finite_guest
  (B.guests_mixed g).collect_one B.guest_mass

theorem spun_local (i j) : Spun d Main 0 (loanCost d i) (localLoan d i W j) :=
  letI := B.finite
  (B.streak_skein g i j).collect_one B.mass

theorem spun_loan (hi : i ≤ nAct) : Spun d Main 0 (loanCost d i) (loan d i W) :=
  across_loan (fun _ _ => Skein.add) ((B.spun_guest g).mono (by
    unfold loanCost streakCost
    have : pending d i ≤ pending d nAct := guest_le _ hi
    rarith [this])) (B.spun_local g i)

theorem spun_eff (hi : i ≤ nAct) : Spun d Main 0 0 (eff d i W) :=
  (B.studio.act g).add ((B.spun_loan g hi).mono (B.cost_nonneg _))

variable [IntegrationTheory] [GenericTheory]

theorem smog_local (i j) :
    smog (localLoan d i W j) = ∫ᴮ m, smog (streak d i W j m) ∂d.nowGrid :=
  letI := B.finite
  (B.streak_skein g i j).smog_batch B.studio.rig.family

omit [Respond.Theory] [ArcTheory] in
theorem smog_guest :
    smog (guestLoan d W) = ∫ᴮ l, smog (d.guestDebt W l) ∂d.guestGrid :=
  letI := B.finite_guest
  (B.guests_mixed g).smog_batch B.studio.rig.family

omit [IntegrationTheory] [GenericTheory] in
/-- Before blurring: spun at the enlarged dictionary. -/
theorem before (hl : l ∈ d.guestGrid.set) :
    Spun d Annex l (streakCost d nAct)
      (debt (d.guestAct l) W (d.guestCmd l)) :=
  skein_debt B.studio.day B.studio.hk (B.annex hl).valid.visible
    (B.share hl g) (B.guests hl)

theorem smog_blurred (hl : l ∈ d.guestGrid.set) :
    smog (d.guestDebt W l) = smog (debt (d.guestAct l) W (d.guestCmd l)) :=
  (B.before g hl).smog_blur (B.annex hl).rig

variable {b : K} (hb : Depth b) (k : W.Poetic d b)
include hb k

theorem mood_guest (hl : l ∈ d.guestGrid.set) :
    Mood d b (d.guestDebt W l) := by
  unfold Day.guestDebt
  rw [blur_batch]
  have v := B.before g hl
  have u := (B.annex hl).rig
  refine Mood.collect (v.family.visitor u.family (δ := fun t => t) Skein.keep_map)
    u.family fun _ _ => Mood.shift ?_ v u _
  exact (B.annex hl).mood_debt hb (B.share hl g) k (B.guests hl) (B.guest_poems ..)

theorem mood_eff (i) : Mood d b (eff d i W) := by
  let := B.finite
  let := B.finite_guest
  refine (B.studio.mood hb g k).add (across_loan (fun _ _ => Mood.add) ?_ ?_)
  · exact Mood.collect (B.guests_mixed g) B.studio.rig.family fun _ => B.mood_guest g hb k
  · intro j
    exact Mood.collect (B.streak_skein g _ _) B.studio.rig.family fun _ hm =>
      B.studio.mood_debt hb g k ((B.ahead_order i j).at_param hm) (B.ahead_poem ..)

end Board

/-! ## Evolution of the soft errors -/

variable [IntegrationTheory] [GenericTheory]

omit [Respond.Theory] [ArcTheory] in
theorem Skein.price_smog_change {I I₀ : Type} [Reps I I₀] {μ : MeasureZ I} [μ.Finite]
    {r : ℝ} {R S : I → Report K}
    (h : Skein d c (.loose μ.set) (fun _ => l) r R)
    (k : Skein d c (.loose μ.set) (fun _ => l) r S)
    (u : Rigged d c l) (m : Price (-d.tickCost) μ.mass)
    (b : ∀ i ∈ μ.set, Price (p + d.tickCost) (smog (R i) - smog (S i))) :
    Price p (smog (batch μ R) - smog (batch μ S)) := by
  rw [h.smog_batch u.family,k.smog_batch u.family, ← batch_sub]
  exact (price_batch m ((h.smog_laced u.family).sub (k.smog_laced u.family)) b).mono
    (by rarith)

omit [Respond.Theory] [ArcTheory] in
theorem dance_allows [d.nowGrid.Finite] (s : Studio d c l)
    (m : Price (-d.tickCost) d.nowGrid.mass)
    (h : (dance d i z).Pulses d c l (stake d.k i) d.nowGrid) :
    Allowed d c l (strike d i) (hit d i z) :=
  (h.allows m).mono (by unfold stake; insure s i)

variable {C : Cmd K}

theorem drift_note [d.nowGrid.Finite] (s : Studio d c l)
    (g : Allowed d c l (stock d) W) (k : Still i W)
    (a : Allowed d c l (repair d i) C)
    (m : Price (-d.tickCost) d.nowGrid.mass)
    (h : (dance d i z).Pulses d c l (stake d.k i) d.nowGrid)
    {v : Cmd KC} (hv : Allowed d c l (pending d i) v)
    (e : ∀ t, Cmd.shift (turn i t) v = v) :
    Price (precision d i + d.tickCost)
      (smog (debt (d.act c l) (W + hit d i z + C) v) -
        smog (debt (d.act c l) W v)) :=
  s.drift_debt g (dance_allows s m h) a hv
    (h.mixed s (s.order_stock g) (k.turns le_rfl) hv.re.space fun t => congrArg Tint.re (e t))
    (h.mixed s (s.order_stock g) (k.turns le_rfl) hv.im.space fun t => congrArg Tint.im (e t))

namespace Board

variable (B : Board d)
include B

section
omit [Respond.Theory] [ArcTheory]

omit [IntegrationTheory] [GenericTheory] in
theorem pulses (i) (u : d.Tune z) :
    (dance d i z).Pulses d Main 0 (stake d.k i) d.nowGrid :=
  B.tempo.pulses u (B.waves i)

theorem strike_hit (i) (u : d.Tune z) : Allowed d Main 0 (strike d i) (hit d i z) :=
  letI := B.finite
  dance_allows B.studio B.mass (B.pulses i u)

theorem next (g : Allowed d Main 0 (stock d) W) (a : Allowed d Main 0 (repair d i) C)
    (u : d.Tune z) : Ordered d Main 0 (W + hit d i z + C) :=
  B.studio.order_stock (B.studio.restock g (B.strike_hit i u) a)

end

section

variable (g : Ordered d Main 0 W)
include g

/-- Pay off the just activated debt. -/
theorem split :
    smog (loan d i W) =
    smog (loan d (i+1) W) +
      ∫ᴮ m, ∑ j, smog (debt d.topAct W (current d i m j)) ∂d.nowGrid := by
  unfold loan
  rw [smog_add,smog_add,smog_sum,smog_sum,add_assoc,batch_sum,
    ← Finset.sum_add_distrib]
  refine congrArg (_ + ·) (Finset.sum_congr rfl fun j _ => ?_)
  rw [B.smog_local g,B.smog_local g, ← batch_add]
  refine batch_congr fun m _ => ?_
  have e : debt d.topAct W 0 = 0 := B.studio.debt_zero g
  unfold streak ahead current
  rcases lt_trichotomy i m.index with lt | rfl | gt
  · rw [ite_eq_left lt.le, ite_eq_left (Nat.succ_le_of_lt lt), ite_eq_right lt.ne', e, smog_zero, add_zero]
  · rw [ite_eq_left le_rfl, ite_eq_right (Nat.not_succ_le_self _), ite_eq_left rfl,e,smog_zero,zero_add]
  · rw [ite_eq_right (not_le.mpr gt), ite_eq_right (not_le.mpr (Nat.lt_succ_of_lt gt)), ite_eq_right gt.ne,
      e,smog_zero,zero_add]

theorem payback (k : Still i W) (u : d.Tune z) :
    smog (loan d i W) =
    smog (loan d (i+1) W) +
      (2 : K)⁻¹ • difZ2 (fog d Main 0) W (hit d i z) (hit d i z) := by
  let := B.finite
  rw [B.split g, hit,(B.pulses i u).duo B.studio g (k.turns le_rfl)]
  rfl

end

theorem unlock (i) (u : d.Tune z) :
    (6 : K)⁻¹ • difZ3 (fog d Main 0) 0 (hit d i z) (hit d i z) (hit d i z) =
    d.cubeSong i z := by
  let := B.finite
  rw [hit,(B.pulses i u).trio B.studio .zero (fun _ => rfl)]
  refine congrArg ((2 : K) • Tint.re ·) (batch_congr fun m _ => ?_)
  dsimp only [dance, current]
  split
  · rfl
  · have t := B.studio.day.triad B.studio.hk B.studio.valid .zero
    have o := (d.palette Main 0).zero_mem
    rw [(t.v3.right o o).zero, smog_zero, smul_zero]

section
variable (g : Allowed d Main 0 (stock d) W) (k : Still i W)
  (a : Allowed d Main 0 (repair d i) C) (u : d.Tune z)
include g k a u

theorem drift_local (j) :
    Price (precision d i)
      (smog (localLoan d (i+1) (W+hit d i z+C) j) - smog (localLoan d (i+1) W j)) := by
  let := B.finite
  refine (B.streak_skein (B.next g a u) _ _).price_smog_change
    (B.streak_skein (B.studio.order_stock g) _ _) B.studio.rig B.mass fun _ hm =>
      drift_note B.studio g k a B.mass (B.pulses i u)
        (((B.ahead_order _ _).at_param hm).mono ?_) (ahead_turn B.tempo hm _ _)
  unfold pending
  rarith [fee_mono d.k (Nat.le_succ i)]

theorem drift_guest (hi : i ≤ nAct) :
    Price (precision d i) (smog (guestLoan d (W+hit d i z+C)) - smog (guestLoan d W)) := by
  let := B.finite_guest
  let := B.finite
  refine (B.guests_mixed (B.next g a u)).price_smog_change
    (B.guests_mixed (B.studio.order_stock g)) B.studio.rig B.guest_mass fun _ hl => ?_
  rw [B.smog_blurred (B.studio.order_stock g) hl, B.smog_blurred (B.next g a u) hl]
  exact drift_note (B.annex hl) (B.share hl g) k (B.share hl a) B.mass
    (B.tempo.pulses u (B.entered hl i)) ((B.guests hl).mono (guest_le _ hi))
    fun _ => guest_turn ..

theorem drift_loan (hi : i ≤ nAct) :
    Price (precision d i)
      (smog (loan d (i+1) (W+hit d i z+C)) - smog (loan d (i+1) W)) := by
  unfold loan
  rw [smog_add,smog_add,add_sub_add_comm,smog_sum,smog_sum, ← Finset.sum_sub_distrib]
  exact (B.drift_guest g k a u hi).add (Price.sum fun j _ => B.drift_local g k a u j)

theorem drift_eff (hi : i ≤ nAct) :
    Price (precision d i)
      (smog (eff d (i+1) (W+hit d i z+C)) -
        (smog (eff d i W) + (fog d Main 0 C - fog d Main 0 0) + d.cubeSong i z)) := by
  let := B.finite
  have g' := B.studio.order_stock g
  have e := B.studio.drift g (B.strike_hit i u) a
    ((B.pulses i u).solo B.studio g' (k.turns le_rfl))
  dsimp only at e
  rw [B.unlock _ u] at e
  unfold eff
  let y := smog (loan d (i+1) W)
  rw [smog_add, smog_add, B.payback g' k u, add_comm y,
    ← add_assoc _ _ y, add_right_comm _ y, add_right_comm _ y, add_sub_add_comm]
  exact e.add (B.drift_loan g k a u hi)

end

theorem at_start : d.firstDebt = ∑ j, smog (localLoan d 0 0 j) := by
  unfold Day.firstDebt
  rw [batch_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [B.smog_local .zero]
  simp only [streak,ahead_zero,Day.topAct]

/-- Initial debt estimate after the soft metric change. -/
theorem initial (g : Allowed d Main 0 ((17/10)*d.k) W) :
    Price (3*d.k) (smog (loan d 0 W) - d.firstDebt) := by
  have g' : Ordered d Main 0 W := g.mono (by insure B.studio 0)
  unfold loan
  rw [B.at_start,smog_add,smog_sum,add_sub_assoc, ← Finset.sum_sub_distrib]
  refine Price.add (((B.spun_guest g').smog_price B.studio.rig).mono ?_)
    (Price.sum fun j _ => ?_)
  · unfold loanCost streakCost pending
    rw [fee_end]
    insure B.studio 0
  let := B.finite
  exact (B.streak_skein g' _ _).price_smog_change (B.streak_skein .zero _ _)
    B.studio.rig B.mass fun _ hm =>
      B.studio.initial_debt ((B.ahead_order 0 j).at_param hm) g

end Board

end

/-! ## Paying debts in the constraint equation -/

section
open ZoomCalc Profile Bell Respond
open scoped FastAdd Quick QuickMist

variable [Zoom]

/-- At a stage boundary in the activation iteration, the soft
part of the effective residual has reached the indicated precision. -/
structure Fueled (d : Day) (i : ℕ) (e b : K) (W : Cmd K) : Prop where
  short : i ≤ nAct
  aperture : Aperture d e
  depth : Depth b
  stock_ok : Allowed d Main 0 (stock d) W
  still : Still i W
  poem : W.Poetic d b
  fuel : ClearOn d e (3*fee d.k i) (smog (eff d i W))

variable {d : Day} {i : ℕ} {e e' b b' : K} {W : Cmd K}
variable [Profile.Theory]

namespace Fueled

variable (h : Fueled d i e b W) (B : Board d)
include h B

theorem order : Ordered d Main 0 W :=
  B.studio.order_stock h.stock_ok

variable [Respond.Theory] [ArcTheory]

theorem near :
    Price (stock d - d.tickCost) (d.topAct W - d.topAct 0) := by
  have a := B.studio.scroll.toCanvas.increment (d.scale Main 0).zero h.stock_ok.fits
    B.studio.stock_bound
  rwa [zero_add,zero_add] at a

variable [IntegrationTheory] [GenericTheory]

theorem mood : Mood d b (eff d i W) :=
  B.mood_eff (h.order B) h.depth h.poem _

theorem quiet : Quiet d e (loanCost d i - d.tickCost) (d.topAct W) := by
  have g := h.order B
  have a := B.studio.mood h.depth g h.poem
  refine B.studio.rescue h.aperture g (B.studio.act g)
    a.muffled.symm a.taut ?_ (B.studio.echo h.aperture g)
  intro x hx
  change Price _ ((smog (d.topAct W)).1 x)
  have e' : d.topAct W = eff d i W - loan d i W := (add_sub_cancel_right ..).symm
  rw [e',smog_sub]
  exact ((h.fuel.E _ (sea_subset_ice hx)).mono (by
    unfold loanCost streakCost; insure B.studio i)).sub
    (((B.spun_loan g h.short).smog_price B.studio.rig).1 x)

variable [SpoolTheory] [ElemTheory] [PorchTheory]

theorem pay_guest {l} (hl : l ∈ d.guestGrid.set) :
    (∀ θ, ∀ x ∈ d.booth.Ice e,
      Price (3*pending d i - 10*d.tickCost) ((d.guestHead W l).E θ x)) ∧
    Echo d e (desk (d.topAct W)) (precision d i + d.tickCost)
      (debt (d.guestAct l) W (d.guestCmd l)) := by
  have g := B.share hl (h.order B)
  have v := (B.guests hl).mono (guest_le _ h.short)
  have y := h.quiet B
  rw [← B.guestAct hl (h.order B)] at y ⊢
  obtain ⟨k,t⟩ := (B.annex hl).pay h.depth g h.poem h.aperture v (B.guest_poems ..)
    ((B.annex hl).quiet_guest g h.still v) y
  exact ⟨fun _ _ hx => (k _ _ hx).mono (by unfold loanCost streakCost; insure B.studio i),
    t.mono (by unfold loanCost streakCost; insure B.studio i)⟩

theorem pay_ahead {m} (hm : m ∈ d.nowGrid.set) (j) :
    Echo d e (desk (d.topAct W)) (precision d i + d.tickCost)
      (streak d i W j m) := by
  have g := h.order B
  have v := (B.ahead_order i j).at_param hm
  unfold streak
  by_cases n : i ≤ m.index
  · refine (B.studio.pay h.depth g h.poem h.aperture v (B.ahead_poem ..)
      ?_ (h.quiet B)).2.mono (by unfold loanCost streakCost; insure B.studio i)
    have k : ahead d i m j = d.chordCmd m j := ite_eq_left n
    rw [k] at v ⊢
    exact B.studio.quiet_chord g h.still (B.tempo.short hm) n v
  · have k : ahead d i m j = 0 := ite_eq_right n
    rw [k]
    have y : debt d.topAct W 0 = 0 := B.studio.debt_zero g
    rw [y]
    exact .zero

end Fueled

end

/-! # Part 2: Running the activation machine

Main argument for the activation theorem.

We parameterize by the relevant results of profile/dictionary
bookkeeping, both at top and fine rates (`Board`, `Plant`).
These are supplied separately.

* `Fueled.rescued`, `drained`: Bianchi estimates on the
  effective residual (via the debts and the slice)
* `Retreat`: aperture scheduling
* `Ready`: invariant, including fine-rate condition on the command
* `start`: ignition, from just a soft metric correction
* `Ready.flue`: crucial check; a soft error can be fed back into
  synthesis (note both the fine rate and the Bianchi gain)
* `Ready.step`: activation, one block; deploy the cubic waves
* `machine`: delivery, once all present waves are deployed
-/

/-! ## Rescue

Jet tests commute with integration. Consequently echoes pass
to integrals. In particular we can assemble all the
individual constraints on debts (`effective_echo`).
Crucially, the constraint holds at *higher* precision than
the fuel invariant. First exploit this just at ordinary precision
to rescue high modes. Now that even at fixed angle we
have high smallness, we can adjust the divergence equation
back to nominal metric and average.
-/

section

open ZoomCalc Profile Bell Respond Letter
open scoped FastAdd Quick QuickMist

variable [Zoom] [Profile.Theory] [ArcTheory] [IntegrationTheory] [GenericTheory]
variable {d : Day} {c : Concert} {l : Label K} {e : K} {R : Report K} {p q r : ℝ}
variable {t : Console}

abbrev pool (d : Day) := Mesh.disc ΛG (d.booth.Ice d.ret)

section
variable {I I₀ : Type} [Reps I I₀] {μ : MeasureZ I} [μ.Finite]

omit [Profile.Theory] in
theorem jet_sum {f : I → KV 4 → Sq 4 K}
    (a : (pool d).Cozy)
    (h : Fringe ((Pad.loose μ.set).prod (pool d).pad) r (fun z => f z.1 z.2))
    (m : Price p μ.mass)
    {x} (hx : x ∈ (pool d).s)
    (T : DivTable K)
    (k : ∀ i ∈ μ.set, Price q (applyDiv T (bundle x (f i)))) :
    Price (p + q) (applyDiv T (bundle x (fun y => ∫ᶻ i, f i y ∂μ))) := by
  rw [h.bundle_integral a hx]
  rw [map_integralZ]
  have j := (h.bundle a (r := ΛG) (by rarith) le_rfl).comp (.pair .id (.const hx))
  exact price_integralZ_finite m (j.lift.linear _) k

theorem Echo.collect (s : Studio d c l) (he : Aperture d e)
    {f : I → Report K}
    (h : Skein d c (.loose μ.set) (fun _ => l) r f)
    (m : Price p μ.mass)
    (k : ∀ i ∈ μ.set, Echo d e t q (f i)) :
    Echo d e t (p+q) (batch μ f) := by
  intro θ x hx
  have a := h.ice.physical s.rig.family.ice
  have u : (pool d).Cozy := Mesh.cozy_disc fun _ => disc_inside s.rig.ice
  have y : (batch μ f).E θ = fun y => ∫ᶻ i, (f i).E θ y ∂μ := by
    funext y
    exact batch_integral ..
  unfold replay
  rw [y]
  exact jet_sum u (a.snd.fst.comp (.pair .left (.pair (.const (Set.mem_univ θ)) .right)))
    m (s.inside he hx) _ (fun i hi => k i hi θ x hx)

end

omit [Profile.Theory] [ArcTheory] [IntegrationTheory] [GenericTheory] in
theorem Skein.desk_main (h : Spun d Main 0 p R) :
    Ignores visitors (desk R) := by
  intro θ δ hd
  have kg : R.g (θ+δ) = R.g θ := by
    funext x
    unfold Report.g
    by_cases hx : x ∈ d.booth.Ice d.ret
    · exact congrArg Prod.fst (h.ice.ignores_visitors (Set.mem_univ 0) hx
        (fun _ v => Bool.false_ne_true v.1) θ δ hd)
    rw [h.off.ice _ _ hx,h.off.ice _ _ hx]
  funext x
  unfold desk
  rw [kg]

theorem Echo.blur_reply (s : Studio d c l) (he : Aperture d e)
    (h : Echo d e t p R) (k : Spun d c l q R)
    (u : Ignores visitors t) :
    Echo d e t p (blur R) := by
  rw [blur_batch, ← zero_add p]
  refine Echo.collect s he
    (k.family.visitor s.rig.family (δ := fun a => a) Skein.keep_map)
    (by rw [unitZ_mass]; exact .one) ?_
  intro i _ θ x hx
  unfold replay
  rw [← u θ (keep visitors i) (held_keep _ _)]
  exact h _ _ hx

variable [Respond.Theory]

theorem Echo.drain (s : Studio d c l) (he : Aperture d e)
    (h : Echo d e (nominal d) p R) (k : Spun d c l q R) :
    ∀ x ∈ d.booth.Sea e, Price p (resDiv omega d.g (smog R).1 x) := by
  intro x hx
  have y := s.inside he hx
  rw [resDiv_eq ⟨_,s.ground_hol y⟩ ((k.mist s.rig).E.holAt s.rig.ice.cozy y), ← zero_add p]
  have f := (k.ice.physical s.rig.ice).snd.fst
  refine jet_sum (μ := unitZ) (f := R.E)
    (Mesh.cozy_disc fun _ => disc_inside s.rig.ice)
    (f.comp (.pair (.const (Set.mem_univ 0)) (.pair ?_ .right)))
    (by rw [unitZ_mass]; exact .one) y _ (fun _ _ => h _ _ hx)
  have a : (Pad.loose unitZ.set).Map (Mesh.disc ΛG Set.univ).pad (fun x : Ang => x) :=
    .loose .id fun _ _ => trivial
  exact a.comp .left

variable [SpoolTheory] [ElemTheory] [PorchTheory]

namespace Fueled
variable {i : ℕ} {b : K} {W : Cmd K} (h : Fueled d i e b W) (B : Board d)
include h B

theorem guest_echo :
    Echo d e (desk (d.topAct W)) (precision d i) (guestLoan d W) := by
  let := B.finite_guest
  have g := h.order B
  have k : Ignores visitors (desk (d.topAct W)) := (B.studio.act g).desk_main
  have n (l) (hl : l ∈ d.guestGrid.set) :
      Echo d e (desk (d.topAct W)) (precision d i + d.tickCost) (d.guestDebt W l) :=
    (h.pay_guest B hl).2.blur_reply (B.annex hl) h.aperture (B.before g hl) k
  exact (Echo.collect B.studio h.aperture (B.guests_mixed g) B.guest_mass n).mono (by rarith)

theorem local_echo (j) :
    Echo d e (desk (d.topAct W)) (precision d i) (localLoan d i W j) :=
  letI := B.finite
  (Echo.collect B.studio h.aperture (B.streak_skein (h.order B) _ _) B.mass
    (fun _ hm => h.pay_ahead B hm j)).mono (by rarith)

/-- Constraint paid at target precision, in the frozen metric. -/
theorem effective_echo :
    Echo d e (desk (d.topAct W)) (precision d i) (eff d i W) := by
  have g := h.order B
  let P (R : Report K) := Spun d Main 0 0 R ∧ Echo d e (desk (d.topAct W)) (precision d i) R
  have n : P (loan d i W) := by
    apply across_loan
    · exact fun _ _ a k => ⟨a.1.add k.1, a.2.add k.2 B.studio h.aperture a.1 k.1⟩
    · exact ⟨(B.spun_guest g).mono (B.cost_nonneg _), h.guest_echo B⟩
    · exact fun _ => ⟨(B.spun_local g _ _).mono (B.cost_nonneg _), h.local_echo B _⟩
  exact (B.studio.echo h.aperture g).add n.2 B.studio h.aperture (B.studio.act g) n.1

theorem rescued :
    Quiet d e (3*fee d.k i - d.tickCost) (eff d i W) :=
  B.studio.rescue h.aperture (h.order B) (B.spun_eff (h.order B) h.short)
    (h.mood B).muffled.symm (h.mood B).taut
    (fun _ hx => h.fuel.E _ (sea_subset_ice hx))
    ((h.effective_echo B).mono (by insure B.studio i))

theorem drained :
    ∀ x ∈ d.booth.Sea e, Price (precision d i) (resDiv omega d.g (smog (eff d i W)).1 x) := by
  have g := h.order B
  have n := B.spun_eff g h.short
  refine Echo.drain B.studio h.aperture
    ((h.effective_echo B).adjust (h.rescued B) B.studio h.aperture n
      (fun _ _ hx => B.studio.desk_sub g (h.near B) _ (B.studio.inside h.aperture hx)) ?_) n
  insure B.studio i

end Fueled

end

/-! ## Aperture scheduling -/

section
open scoped KArith
open ZoomCalc Profile Bell Respond Letter
open scoped FastAdd Quick QuickMist

variable [Zoom]
variable {d : Day}

theorem extent (h : d.Sound) : Aperture d d.coda := by
  constructor
  · unfold Stage.ret Day.coda
    karith [h.good.slide_pos]
  · unfold Day.coda
    karith [h.good.e_mem.2, h.good.slide_le]

theorem base_extent (h : d.Sound) : Aperture d d.ret :=
  ⟨le_rfl,(extent h).1.trans (extent h).2⟩

/-- One retreat, in both aperture and wall depth. -/
structure Retreat (d : Day) (e e' b b' : K) : Prop where
  low : d.ret ≤ e
  move : e < e'
  high : e' ≤ d.coda
  half : 1/2 ≤ b'
  shed : b' < b
  full : b ≤ 1
  width : ExactPrice 0 (e'-e)
  depth : ExactPrice 0 (b-b')

private theorem two : ExactPrice 0 (2 : K) := by
  simpa [map_ofNat] using ExactPrice.real (c := 2) (by norm_num)

theorem whole (h : d.Sound) : Retreat d d.ret d.coda 1 (1/2) := by
  have lt : d.ret < d.coda := by
    unfold Stage.ret Day.coda
    karith [h.good.slide_pos]
  refine ⟨le_rfl,lt,le_rfl,le_rfl,by norm_num,le_rfl,?_,?_⟩
  · have k : ExactPrice 0 d.slide := by
      refine ⟨Price.one.of_le h.good.slide_pos.le (h.good.slide_le.trans (by norm_num)), ?_⟩
      simpa using h.good.slide_price.inv (inv_ne_zero h.good.slide_pos.ne')
    have eq : d.coda - d.ret = d.slide/4 := by unfold Stage.ret Day.coda; karith
    rw [eq]
    simpa [map_ofNat] using k.div (ExactPrice.real (c := 4) (by norm_num))
  · simpa [map_ofNat] using ExactPrice.real (c := 1-1/2) (by norm_num)

private theorem bisect {x y : K} (h : x < y) (k : ExactPrice 0 (y-x)) :
    ∃ m, x < m ∧ m < y ∧ ExactPrice 0 (m-x) ∧ ExactPrice 0 (y-m) := by
  refine ⟨(x+y)/2, left_lt_add_div_two.mpr h, add_div_two_lt_right.mpr h, ?_⟩
  rw [show y-(x+y)/2 = (y-x)/2 by karith, show (x+y)/2-x = (y-x)/2 by karith]
  simpa using k.div two

theorem Retreat.split {e e' b b' : K} (h : Retreat d e e' b b') :
    ∃ x y, Retreat d e x b y ∧ Retreat d x e' y b' := by
  obtain ⟨x,xl,xr,xp,xq⟩ := bisect h.move h.width
  obtain ⟨y,yl,yr,yp,yq⟩ := bisect h.shed h.depth
  exact ⟨x,y, ⟨h.low,xl,xr.le.trans h.high,h.half.trans yl.le,yr,h.full,xp,yq⟩,
    ⟨h.low.trans xl.le,xr,h.high,h.half,yl,yr.le.trans h.full,xq,yp⟩⟩

theorem ClearOn.better {e p q} {f g : Smog K}
    (h : ClearOn d e p f) (k : Price q (g - f)) (b : q ≤ p) :
    ClearOn d e q g := by
  rw [← sub_add_cancel g f]
  exact ⟨fun x a => (k.1 x).add ((h.E x a).mono b), fun z a => (k.2 z).add ((h.O z a).mono b)⟩

/-! ## Machine interface -/

abbrev Fine (i : ℕ) := Concert.fine i none false
abbrev FineIn (d : Day) (i : ℕ) (p : ℝ) (W : Cmd K) :=
  Allowed d (Fine i) 0 p W

structure Ready (d : Day) (i : ℕ) (e b : K) (W : Cmd K) : Prop
    extends Fueled d i e b W where
  fine : FineIn d i (stock d) W

variable [Profile.Theory]

/-- Day inputs including fine-rate profile regularity. -/
structure Plant (d : Day) : Prop extends Board d where
  widen {i p W} : i ≤ nAct → FineIn d i p W → Allowed d Main 0 p W
  grow {i p W} : i < nAct → FineIn d i p W → FineIn d (i+1) p W
  harvest {i z} : i < nAct → d.Tune z → FineIn d (i+1) (strike d i) (hit d i z)
  mist {i W} : i ≤ nAct → FineIn d i d.tickCost W →
    Mist d (pace i) 0 (smog (eff d i W))

variable {i : ℕ} {e e' b b' : K} {p : ℝ} {W : Cmd K}

/-! ## Soft commands -/

theorem soft_in (h : d.Hum (pace i) p W) (k : W.Poetic d b) (hb : Depth b) :
    FineIn d i p W where
  μ := by
    have e : W.μ = fun _ => W.μ 0 := funext h.invariant
    rw [e]
    exact Stitch.soft (h.μ.comp .right)
  β := h.β.comp .right
  a := h.a.comp .right
  q := h.q.comp .right
  symm _ _ := h.symm
  foam _ _ x hx z := k.foamy x hx (foam_mono hb.1 z)

omit [Profile.Theory] in
theorem poem_mono (h : W.Poetic d b) (e : b' ≤ b) : W.Poetic d b' :=
  { h with foamy := fun x hx z => h.foamy x hx (foam_mono e z) }

/-! ## Ignition -/

def pilot (β : KV 4 → Sq 4 K) : Cmd K := (0, β, 0)

namespace Pilot

variable {β : KV 4 → Sq 4 K}

section
omit [Profile.Theory]

theorem poem (h : d.Spark β) : (pilot β).Poetic d 1 :=
  let z : (0 : Cmd K).Poetic d 1 := Cmd.wired_poetic.zero
  ⟨⟨z.tiled.μ, h.tile,z.tiled.a,z.tiled.q⟩, z.dummy,z.lofty,h.foam⟩

theorem hum (h : d.Spark β) : d.Hum (pace 0) ((17/10)*d.k) (pilot β) where
  invariant _ := rfl
  μ := .const .zero
  β := by rw [show (17/10:ℝ) = 1.7 by norm_num]; exact h.regular
  symm := h.symm
  a := .const .zero
  q := .const .zero

end

variable [Respond.Theory] (s : Studio d Main 0) (g : Ordered d Main 0 (pilot β))
include s g

omit [Profile.Theory] in
theorem calm : Gentle d (pilot β) (d.topAct (pilot β)) :=
  s.works.soft g fun _ _ _ => rfl

omit [Profile.Theory] in
theorem metric (θ) {x} (hx : x ∈ d.booth.Ice d.ret) :
    (d.topAct (pilot β)).g θ x = (d.g+β) x := by
  have e : (d.topAct (pilot β)).m = (d.topAct 0).m := by
    unfold Day.topAct Report.m
    rw [(s.works.auton g .zero (fun _ _ _ => rfl)).1]
  have k : Gentle d 0 (d.topAct 0) := s.works.soft .zero fun _ _ _ => rfl
  rw [(calm s g).g _ _ hx,e,Pi.add_apply]
  congr 1
  have v : (d.topAct 0).g θ x = d.g x := s.works.zero.g θ x hx
  rw [← v,k.g _ _ hx]
  exact (add_zero _).symm

open Filter

variable [ArcTheory]

theorem E {x} (hx : x ∈ d.booth.Ice d.ret) :
    (smog (d.topAct (pilot β))).1 x = WAction.B omega (d.g+β) x := by
  let R := d.topAct (pilot β)
  change avg (fun θ => R.E θ x) = _
  refine (congrArg avg (funext ?_)).trans (avg_const _)
  intro θ
  have hx' : HolAt (R.g θ) x := ⟨_,(s.act g).g_hol s.rig θ hx⟩
  have e : R.g θ =ᶠ[nhdsZ x] (d.g+β) :=
    mem_of_superset (disc_mem_nhdsZ ΛG) fun _ hy => metric s g θ (disc_inside s.rig.ice hx hy)
  refine ((s.works.reply g).ein θ x hx).trans ?_
  change WAction.B omega (R.g θ) x = _
  rw [ein_eq hx', ein_eq (hx'.congr e), bundle_congr e]

omit [Profile.Theory] [ArcTheory] in
theorem O {z} (hz : z ∈ d.booth.Reel d.ret) :
    (smog (d.topAct (pilot β))).2 z = d.booth.kl (d.g+β) d.seed.a d.seed.hi z := by
  let R := d.topAct (pilot β)
  refine ((s.works.reply g).soft 0 z hz).symm.trans (((s.works.reply g).opt 0 z hz).trans ?_)
  change d.booth.kl (R.g 0) (R.a 0) (clean (d.seed.loft + 0)) z = _
  rw [add_zero]
  refine (opt_eq d.toStage _ z (_, _)).trans
    (Eq.trans ?_ (opt_eq d.toStage _ z (_, _)).symm)
  refine congrArg _ (bundleOpt_congr d.toStage (metric s g _ (Booth.reel_ice hz)) ?_)
  have c := s.rig.reel.cozy
  exact mem_of_superset (c.nhds hz) fun _ hy =>
    ((calm s g).a _ _ (c.sub hz hy)).trans (add_zero _)

end Pilot

variable [Respond.Theory] [ArcTheory] [IntegrationTheory] [GenericTheory]

theorem start (r : Plant d) {β} (h : d.Spark β) :
    Ready d 0 d.ret 1 (pilot β) := by
  have hi := nAct_pos.le
  have b : Depth 1 := ⟨by norm_num,le_rfl⟩
  have f := soft_in (Pilot.hum h) (Pilot.poem h) b
  have g := r.widen hi f
  have g' : Ordered d Main 0 (pilot β) := g.mono (by insure r.studio 0)
  refine ⟨⟨hi,base_extent r.studio.day,b,g.mono (by insure r.studio 0),
    .soft (fun _ => rfl),Pilot.poem h,?_⟩,f.mono (by insure r.studio 0)⟩
  have e : smog (eff d 0 (pilot β)) = (smog (d.topAct (pilot β)) + d.firstDebt) +
      (smog (loan d 0 (pilot β)) - d.firstDebt) := by
    rw [eff,smog_add,add_assoc,add_sub_cancel]
  have k := r.initial g
  rw [fee_zero]
  constructor
  · intro x hx
    rcases foam_or_sea hx (show (1:K)/8 ≤ 1 by norm_num) with v|v
    · rw [(r.mood_eff g' b (Pilot.poem h) 0).E_foam hx v]
      exact .zero
    rw [e]
    refine Price.add ?_ (k.1 x)
    rw [Prod.fst_add, Pi.add_apply, Pilot.E r.studio g' hx]
    exact h.E _ v
  · intro z hz
    rw [e]
    refine Price.add ?_ (k.2 z)
    rw [Prod.snd_add, Pi.add_apply, Pilot.O r.studio g' hz]
    exact h.O _ hz

/-! ## Step -/

variable [SpoolTheory] [ElemTheory] [PorchTheory]

namespace Ready

variable (h : Ready d i e b W) (r : Plant d)
include h r

theorem flue : d.Flue i e b (smog (eff d i W)) := by
  have k := r.studio.narrower h.aperture
  have v := Booth.reel_mono r.studio.day.good.ticks h.aperture.1
  have ki : Mesh.wall (pace i) (d.booth.Ice e) ≤ Mesh.wall (pace i) (d.booth.Ice d.ret) :=
    ⟨k,fun _ _ => Set.Subset.rfl⟩
  have a := h.mood r.toBoard
  have n := r.mist h.short (h.fine.mono r.studio.stock_bound.le)
  exact {
    E := (n.E.restrict (Mesh.pad_mono ki)).reprice h.fuel.E
    O := (n.O.restrict (Mesh.pad_mono (Mesh.disc_mono le_rfl v))).reprice h.fuel.O
    Es := a.E_tile.on
    Os := a.O_tile.on
    symm _ x := a.E_symm (k x)
    foam _ x := a.E_foam (k x)
    drain _ x := by
      rw [show (0.60:ℝ) = 60/100 by norm_num]
      exact h.drained r.toBoard _ x
    lofty := fun _ hx _ y hz => a.O_lofted (v hx) y (v hz)
  }

variable (hi : i < nAct) (m : Retreat d e e' b b')
include hi m

omit [SpoolTheory] [ElemTheory] [PorchTheory] in
theorem advance {z C} (v : d.Verse i e' b' (smog (eff d i W)) z C) :
    Ready d (i+1) e' b' (W + hit d i z + C) := by
  have k : Depth b' := ⟨le_trans (by norm_num) m.half,m.shed.le.trans m.full⟩
  have g : FineIn d (i+1) (repair d i) C := by
    unfold repair
    rw [show (5/100:ℝ) = 0.05 by norm_num]
    exact soft_in v.hum v.poem k
  have n := (r.grow hi h.fine).add ((r.harvest hi v.tune).mono (by insure r.studio i))
  have t := n.add (g.mono (by insure r.studio i))
  refine {
    short := hi
    aperture := ⟨m.low.trans m.move.le, m.high.trans (extent r.studio.day).2⟩
    depth := k
    fine := t
    stock_ok := r.widen hi t
    still := (h.still.next.add r.tempo.still_hit).add (.soft v.hum.invariant)
    poem := Cmd.wired_poetic.add
      (Cmd.wired_poetic.add (poem_mono h.poem m.shed.le) (r.hit_poem _)) v.poem
    fuel := ?_
  }
  rw [fee_succ]
  refine v.clears.better
    ((r.drift_eff h.stock_ok h.still (r.widen hi g) v.tune h.short).mono (by insure r.studio i)) ?_
  rw [show (0.20:ℝ) = 20/100 by norm_num]
  insure r.studio i

theorem step (a : d.CubeCapability) :
    ∃ V, Ready d (i+1) e' b' V := by
  obtain ⟨_,_,v⟩ := a i hi _ _ _ _ m.low m.move m.high m.half m.shed m.full m.width m.depth
    _ (h.flue r)
  exact ⟨_,h.advance r hi m v⟩

end Ready

/-! ## Delivery -/

private theorem run (r : Plant d) (a : d.CubeCapability) (w : d.Ignites)
    (m : Retreat d d.ret e 1 b) (hi : i < nAct) :
    ∃ W, Ready d (i+1) e b W := by
  induction i generalizing e b with
  | zero =>
    obtain ⟨_,h⟩ := w
    exact (start r h).step r hi m a
  | succ i ih =>
    obtain ⟨_,_,j,k⟩ := m.split
    obtain ⟨_,h⟩ := ih j (Nat.lt_of_succ_lt hi)
    exact h.step r hi k a

theorem launch (r : Plant d) (w : d.Ignites) (a : d.CubeCapability) :
    ∃ W, Ready d nAct d.coda (1/2) W := by
  obtain ⟨i,h⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt nAct_pos)
  rw [h]
  exact run r a w (whole r.studio.day) (h ▸ Nat.lt_succ_self _)

omit [Respond.Theory] [ArcTheory] [IntegrationTheory] [GenericTheory]
  [SpoolTheory] [ElemTheory] [PorchTheory] in
private theorem final_rates (B : Board d) :
    3.10*(HG*d.height) ≤ 3*fee d.k nAct - d.tickCost ∧
    2.8*(HG*d.height) ≤ 3*pending d nAct - 10*d.tickCost := by
  unfold pending
  have h : (d.height : ℝ) ≤ d.k + 1 := by exact_mod_cast B.studio.day.height_le
  rw [fee_end,show (3.10:ℝ) = 310/100 by norm_num,show (2.8:ℝ) = 28/10 by norm_num]
  constructor <;> rarith [h,B.studio.rates nAct]

theorem Fueled.deliver (h : Fueled d nAct d.coda (1/2) W)
    (B : Board d) : d.EndSheet W := by
  have g := h.order B
  obtain ⟨q,p⟩ := final_rates B
  exact {
    allowed := h.stock_ok.mono (by
      rw [show (0.79:ℝ) = 79/100 by norm_num]
      insure B.studio 0)
    poem := h.poem
    near := (h.near B).mono (by
      rw [show (0.78:ℝ) = 78/100 by norm_num]
      insure B.studio 0)
    lofty _ hl := (B.mood_guest g h.depth h.poem hl).lofty
    E θ _ hx := by
      rw [← B.eff_end g]
      exact ((h.rescued B).ice (B.studio.narrower h.aperture)
        (h.mood B) (by norm_num) θ _ hx).mono q
    O θ _ hz := by
      have k := Booth.reel_mono B.studio.day.good.ticks h.aperture.1 hz
      rw [← B.eff_end g, (h.mood B).O θ k]
      exact (h.fuel.O _ hz).mono (q.trans (by insure B.studio nAct))
    head _ hl θ _ hx := ((h.pay_guest B hl).1 θ _ hx).mono p
  }

theorem machine (r : Plant d) (w : d.Ignites) (a : d.CubeCapability) :
    d.EndReport := by
  obtain ⟨_,h⟩ := launch r w a
  exact ⟨_,h.deliver r.toBoard⟩

end

/-! # Part 3: Completing activation: stage and dictionaries

Using the catalog to supply the hypotheses of the machine.
In particular the mixed debt errors can be placed at the
fine rate: for each local loan we need just one sheltered
leaf; and for the guest loan we let a single guest in,
project it out after computing the variation, then collect.
-/

section

open ZoomCalc Profile Bell Respond Letter
open scoped FastAdd Quick QuickMist

section
variable [Zoom]

structure Setup (d : Day) : Prop where
  h : d.Sound
  hk : 10^200 ≤ d.k
  cat : d.Catalog

namespace Setup

variable {d : Day} (s : Setup d)
variable {c c' : Concert} {l l' : Label K} {i : ℕ}
variable {p : ℝ} {W : Cmd K}

abbrev Wing (i : ℕ) := Concert.fine i none true

theorem main : d.Valid Main 0 := ⟨trivial, nofun, nofun⟩

theorem annex (hl : l ∈ d.guestGrid.set) : d.Valid Annex l :=
  ⟨trivial, fun _ => hl, nofun⟩

theorem shelter (hi : i ≤ nAct) (w) : d.Valid (.fine i w false) 0 :=
  ⟨⟨hi,nofun⟩,nofun,nofun⟩

theorem fine (hi : i ≤ nAct) : d.Valid (Fine i) 0 := shelter hi none

theorem finite [IntegrationTheory] : d.nowGrid.Finite := by unfold Day.nowGrid Catalyst.slots; infer_instance

theorem finite_guest [IntegrationTheory] : d.guestGrid.Finite := by unfold Day.guestGrid Catalyst.labels; infer_instance

include s

theorem tempo [IntegrationTheory] : Tempo d := by
  obtain ⟨b,e,_⟩ := s.cat.badge
  have inj : d.nowGrid.set.InjOn b.tag :=
    fun _ hm _ hn E => by rw [← b.read_tag hm, ← b.read_tag hn, E]
  refine ⟨⟨oncers_grid .., b.tag, b.tag_lifts, fun _ => b.tag_int, inj⟩, e ▸ inj, ?_⟩
  exact fun hm => (s.cat.now.slot hm).index_lt

variable {I I₀ : Type} [Reps I I₀] {P : Pad I} {L L' : I → Label K}

theorem rig (h : d.Visible c P L) : Rig d c P L :=
  let k := s.cat.sound h
  let a := base_extent s.h
  ⟨k.yard,k.ice a,k.reel a⟩

theorem studio (hl : d.Valid c l) : Studio d c l :=
  ⟨s.h,s.hk,hl,s.rig hl.visible, fun he => (s.cat.sound hl.visible).sea he,
    (s.cat.sound hl.visible).wall⟩

theorem mass : Price (-d.tickCost) d.nowGrid.mass :=
  s.cat.now.slots_mass.mono (by insure (s.studio main) 0)

theorem guest_mass : Price (-d.tickCost) d.guestGrid.mass :=
  s.cat.soon.labels_mass.mono (by insure (s.studio main) 0)

/-! ## Slot masks -/

theorem ahead_mask (i : ℕ) :
    LiftsOn (fun m => if i ≤ m.index then (1:K) else 0) d.nowGrid.set := by
  have g : LiftsOn WSlot.group d.nowGrid.set := LiftsOn.id.fst.fst
  refine ((LiftsOn.const 1).min ((LiftsOn.const 0).max
    (((LiftsOn.const 1).add g).sub (LiftsOn.const (i:K))))).congr ?_
  intro m hm
  dsimp only
  rw [(s.cat.now.slot hm).group_eq]
  split
  · exact min_eq_left (le_max_of_le_right (le_sub_iff_add_le.mpr (by gcongr)))
  · rename_i h
    have : 1 + (m.index:K) ≤ i := by exact_mod_cast show 1 + m.index ≤ i by omega
    rw [max_eq_left (sub_nonpos.mpr this),min_eq_right zero_le_one]

theorem current_mask (i : ℕ) :
    LiftsOn (fun m => if m.index = i then (1:K) else 0) d.nowGrid.set := by
  refine ((s.ahead_mask i).sub (s.ahead_mask (i+1))).congr ?_
  intro m _
  dsimp only
  split_ifs <;> first | omega | simp

omit s in
theorem wall_order {μ : I → Ang → KV 4 → Potential KC}
    (h : Stitch P (yardM c) (fun i => d.wallPrism c (L i)) p μ) :
    Order d c P L p (fun i => wallCmd (μ i)) :=
  ⟨h, .zero, .zero, .zero, fun _ _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩

omit s in
theorem wall_poem {μ : Ang → KV 4 → Potential KC}
    (h : ∀ θ, Tiles d.booth.trueSpace (μ θ)) (b) :
    (wallCmd μ).Poetic d b :=
  let z : (0 : Cmd KC).Poetic d b := Cmd.wired_poetic.zero
  ⟨⟨fun θ _ e _ _ => h θ e _, z.tiled.β,z.tiled.a,z.tiled.q⟩,z.dummy,z.lofty,z.foamy⟩

variable [Profile.Theory]

theorem masked (hl : d.Valid c l) (j) {a : WSlot K → Prop} [DecidablePred a]
    (h : LiftsOn (fun m => if a m then (1:K) else 0) d.nowGrid.set)
    (k : ∀ m, a m → c.Admit l m j ∧ p ≤ stake d.k m.index) :
    Order d c (.loose d.nowGrid.set) (fun _ => l) p
      (fun m => if a m then d.chordCmd m j else 0) := by
  by_cases b : ∃ m ∈ d.nowGrid.set, a m
  case neg =>
    refine Order.zero.congr fun m hm => ?_
    rw [ite_eq_right (fun e => b ⟨m,hm,e⟩)]
    exact ⟨fun _ _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, rfl⟩
  obtain ⟨v,hv,t⟩ := b
  let r m := if a m then m else v
  have pos (m) : a (r m) := by dsimp [r]; split <;> assumption
  have dr : Discrete (.loose d.nowGrid.set) r := by
    refine .loose (((h.smul (LiftsOn.id.sub (.const v))).add (.const v)).congr ?_)
    intro m _
    dsimp only [r,id_eq]
    split <;> simp
  have w : Order d c (.loose d.nowGrid.set) (fun _ => l) p
      (fun m => d.chordCmd (r m) j) := by
    refine wall_order ((s.cat.tunes hl.visible).note dr ?_
      (fun m _ => (k _ (pos m)).1) (fun m _ => (k _ (pos m)).2))
    intro m hm
    dsimp [r]; split <;> assumption
  have cost : ∀ m ∈ d.nowGrid.set, Price 0 (if a m then (1:K) else 0) := by
    intro m _
    split
    · exact .one
    · exact .zero
  convert w.smulFam (.loose h cost) using 1
  · exact (zero_add _).symm
  · funext m
    dsimp only [r]
    split <;> simp

theorem ahead_order (hl : d.Valid c l) (i j) (k : ∀ m, c.Admit l m j) :
    Order d c (.loose d.nowGrid.set) (fun _ => l) (pending d i)
      (fun m => ahead d i m j) := by
  refine s.masked hl j (s.ahead_mask i) fun m hm => ⟨k m,?_⟩
  calc
    _ ≤ stake d.k i := by unfold stake; insure (s.studio main) i
    _ ≤ _ := sub_le_sub (fee_mono _ hm) le_rfl

theorem waves (hl : d.Valid c l) (i j) (k : ∀ m, m.index = i → c.Admit l m j) :
    Order d c (.loose d.nowGrid.set) (fun _ => l) (stake d.k i)
      (fun m => current d i m j) :=
  s.masked hl j (s.current_mask i) fun m hm => ⟨k m hm, by rw [hm]⟩

omit [Profile.Theory] in
theorem guest_rate (i) :
    guestPrice d ≤ HG * stake d.height i :=
  calc
    _ ≤ HG * stake d.height 0 := by
      unfold guestPrice stake
      rw [fee_zero]
      have h : (d.k : ℝ) ≤ d.height := by exact_mod_cast s.h.le_height
      unfold pending
      rw [fee_end]
      rarith [h,(s.studio main).rates nAct]
    _ ≤ _ := by
      unfold stake
      gcongr
      exact fee_mono _ (Nat.zero_le i)

omit [Profile.Theory] in
theorem guest_order (h : d.Visible c P L) (g : c.guest = true) :
    Order d c P L (guestPrice d) (fun i => d.guestCmd (L i)) :=
  wall_order ((s.cat.tunes h).guest g fun _ _ => s.guest_rate _)

/-! ## Moving through the dictionaries -/

theorem widen {f : I → Cmd K} (h : d.Visible c P L) (h' : d.Visible c' P L')
    (e : ∀ i ∈ P.s, Unfold c (L i) c' (L' i))
    (w : Order d c P L p f) : Order d c' P L' p f :=
  w.widen s.cat h h' e

variable [Respond.Theory]

theorem inc (h : d.Valid c l) (h' : d.Valid c' l') (e : Unfold c l c' l') :
    Inclusion d c l c' l' :=
  s.h.inclusion s.hk h (fun _ _ => s.widen h.visible h'.visible fun _ _ => e)
    (fun _ => act_compat s.h s.hk s.cat h h' e)

variable [ArcTheory]

theorem debts (h : d.Visible c P L) (w : Order d c P L d.tickCost (fun _ => W))
    {v : I → Cmd KC} (j : Order d c P L p v)
    (h' : ∀ i ∈ P.s, d.Valid c' (L' i)) (e : ∀ i ∈ P.s, Unfold c (L i) c' (L' i)) :
    Skein d c P L (p+p-2*d.tickCost) (fun i => debt (d.act c' (L' i)) W (v i)) :=
  (skein_debt s.h s.hk h w j).congr fun i hi =>
    (s.inc (h.valid i hi) (h' i hi) (e i hi)).carries_debt (w.at_param hi) (j.at_param hi).pigment

variable [IntegrationTheory]

omit [ArcTheory] [Respond.Theory] in
theorem erase (h : d.Visible c P L) (g : c.guest = true)
    {f : I → Report K} (k : Skein d c P L p f) :
    Skein d c.hush P (fun _ => 0) p (fun i => blur (f i)) := by
  have t : c.hush.isSolo = false := by cases c; rfl; rfl; contradiction
  have u : c.hush.guest = false := by cases c <;> rfl
  have r : c.hush.rate = c.rate := by cases c <;> rfl
  have e (i) : d.stagePrism c.hush 0 = d.stagePrism c.hush (L i) :=
    d.stagePrism_congr (by simp [u]) (by simp [t])
  have a : (fun _ => d.stagePrism c.hush 0) =
      fun i => (d.stagePrism c (L i)).noGuest := by funext i; rw [e i,Day.stage_hush]
  have b : (fun _ => d.optPrism c.hush 0) =
      fun i => (d.optPrism c (L i)).noGuest := by
    funext i
    rw [← d.opt_hush]
    unfold Day.optPrism
    rw [e i]
  have rig := s.rig h
  have j := k.blurred rig
  refine ⟨⟨?_,?_,?_⟩,j.neutral⟩
  · rw [yardM,r,a]
    exact j.yard.eraseGuest rig.yard fun _ hi _ hx => (k.yard.torus rig.yard hi hx).ignores_proj _
  · rw [iceM,r,a]
    exact j.ice.eraseGuest rig.ice fun _ hi _ hx => (k.ice.torus rig.ice hi hx).ignores_proj _
  · rw [reelM,r,b]
    exact j.reel.eraseGuest rig.reel fun _ hi _ hx => (k.reel.torus rig.reel hi hx).ignores_proj _

theorem guests (o : c.Ok) (g : c.guest = true)
    (h : d.Valid c.hush 0)
    (f : ∀ l, Unfold c.hush 0 c l)
    (e : ∀ l, Unfold c l Annex l)
    (w : Ordered d c.hush 0 W) :
    Skein d c.hush (.loose d.guestGrid.set) (fun _ => 0) (streakCost d nAct)
      (d.guestDebt W) := by
  have t : c.isSolo = false := by cases c; rfl; rfl; contradiction
  have ht : d.Visible c (.loose d.guestGrid.set) id :=
    ⟨o, fun _ hl => ⟨o,fun _ => hl, by simp [t]⟩,.loose .id⟩
  exact s.erase ht g (s.debts ht
    (s.widen h.visible ht (fun l _ => f l) w.family)
    (s.guest_order ht g)
    (L' := id) (fun _ hl => annex hl) (fun l _ => e l))

/-! ## Supplying the board -/

theorem board : Board d where
  studio := s.studio main
  annex hl := s.studio (annex hl)
  inc hl := s.inc main (annex hl) .invite_top
  tempo := s.tempo
  finite := finite
  finite_guest := finite_guest
  mass := s.mass
  guest_mass := s.guest_mass
  poems b m j := wall_poem (s.cat.note_period m j) b
  ahead_order i j := s.ahead_order main i j (fun _ => trivial)
  waves i j := s.waves main i j (fun _ _ => trivial)
  entered hl i j := s.waves (annex hl) i j (fun _ _ => trivial)
  guest_poems b l := wall_poem (s.cat.guest_period l) b
  guests hl := s.guest_order (annex hl).visible rfl
  guests_mixed := s.guests (c := Annex) trivial rfl main (fun _ => .invite_top)
    (fun _ => .same (fun _ => rfl) (fun _ => rfl))

theorem local_loan (hi : i ≤ nAct) (w : Ordered d (Fine i) 0 W) (j) :
    Spun d (.fine i (some j) false) 0 (loanCost d i) (localLoan d i W j) := by
  let := finite (d := d)
  have h := shelter hi (some j) (d := d)
  exact (s.debts h.visible
    (s.widen (fine hi).visible h.visible (fun _ _ => .grow le_rfl) w.family)
    (s.ahead_order h i j fun _ => .inr rfl) (L' := fun _ => 0)
    (fun _ _ => main) (fun _ _ => .fine_top)).collect_one s.mass

theorem guest_loan (hi : i ≤ nAct) (w : Ordered d (Fine i) 0 W) :
    Spun d (Fine i) 0 (loanCost d nAct) (guestLoan d W) :=
  letI := finite_guest (d := d)
  (s.guests (c := Wing i) ⟨hi,fun _ => rfl⟩ rfl (fine hi)
    (fun _ => .invite_fine) (fun _ => .fine_top) w).collect_one s.guest_mass

theorem mist (hi : i ≤ nAct) (w : Ordered d (Fine i) 0 W) :
    Mist d (pace i) 0 (smog (eff d i W)) := by
  have a := s.studio (fine hi)
  have e : d.topAct W = d.act (Fine i) 0 W :=
    ((s.inc (fine hi) main .fine_top).forward w).symm
  rw [eff, e, smog_add]
  refine Mist.add ((a.act w).mist a.rig) (across_loan
    (P := fun R => Mist d (pace i) 0 (smog R)) ?_ ?_ ?_)
  · intro x y h k
    rw [smog_add]
    exact h.add k
  · exact ((s.guest_loan hi w).mono (s.board.cost_nonneg _)).mist a.rig
  · exact fun j => ((s.local_loan hi w j).mono (s.board.cost_nonneg _)).mist
      (s.studio (shelter hi _)).rig

theorem plant [GenericTheory] : Plant d where
  toBoard := s.board
  widen hi := (s.inc (fine hi) main .fine_top).allows
  grow hi := (s.inc (fine hi.le) (fine hi) (.grow (Nat.le_succ _))).allows
  harvest {i} _ hi u :=
    letI := finite (d := d)
    dance_allows (s.studio (fine hi)) s.mass (s.tempo.pulses u fun j =>
      s.waves (fine hi) i j fun _ hm => .inl (hm.symm ▸ i.lt_succ_self))
  mist := s.mist

end Setup

end

theorem buildTheory [Respond.Theory] [Bell.Theory] [Profile.Theory]
    [PorchTheory] [SpoolTheory] [IntegrationTheory] [GenericTheory] [ArcTheory]
    [ElemTheory] : Theory where
  activate h hk := machine (Setup.plant ⟨h,hk,Bell.Theory.catalog h⟩)

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.G.Metre.buildTheory

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Metre

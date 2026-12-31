module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.CoupledStages.Reserve.AngularPavingForEReserve
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ApertureScript.Pattern
import OAI.Tactic.TinyLinarith.SmallLinearGoals

/-!
# Paving plan

Proof of the angular layout for the E reserve (Paper III §RO).
Use one blink factor per prior latch. At latch 0 (marker), this
implements *seat addressing*:

* On the marker axis, equally spaced points represent tags (side
  and template). Their latch stripes are concentric and successively
  finer for later latches, all nested. Weak slots also have the same
  tag stripes, but use pockets in a *flank* of the stripe (indexed
  by job), so that all later slots can pass by without seeing them.
  Nothing prevents the job width being gigantic; this may make the
  pockets very small.

At each other prior latch use another blink factor:

* Pin to the derivative plateau of its pulse. Since later slots must
  see also *these* blink factors on their plateau, use decreasing
  widths as we progress to later slots. These widths all have
  valuation unit.

No use of the current angle until the actual pulse (swell); thus
unit derivative on earlier seats is retained exactly on every later
mask. The marker's own formal shape isn't used (no stroke there),
so it doesn't need the plateau.

There is no need for extra sibling-disjointness or seam clauses:
the stripe handles within-slot possibilities exactly and there are
spare plateaus between mask levels. We also multiply by spatial
cutoffs, likewise concentric.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.CoupledStages.Reserve

open PressureFeedback NonlinearStack PolarPhase Analysis.AsymptoticField Set
open scoped FastCol Matrix Matrix.Norms.Elementwise

namespace Stake

open ApertureScript
open Material (Farm)
variable [Scale]
variable {l : Reserve.Layout} {i k : ES} {c : Seat}

def latches (i : ES) : Finset ES := {k | k < i ∧ latch k}

omit [Scale] in
@[simp] lemma mem_latches : k ∈ latches i ↔ k < i ∧ latch k := by simp [latches]

abbrev Z := Banner.Z K

def shrink (i : ES) : 𝓡 := (1 / 256) * (1 / 32) ^ i.val

section
variable (l i)

/-! ### Marker stripes -/

def pool := l.tags false + l.tags true

def tag (c : Seat) := (if c.1 then l.tags false else 0) + c.2.1

def peg (c : Seat) := mark (pool l) (tag l c)

def radius := shrink i * gap (pool l)

def job (c : Seat) := c.2.2 - l.lo i

/-- Marker stripe center; weak pockets in its flank. -/
def center (c : Seat) :=
  if latch i then peg l c else peg l c + 2 * radius l i +
    offset (radius l i) (l.width i) (job l i c)

/-! ### Angular product -/

def move (c : Seat) (k : ES) := if k = 0 then center l i c else 0

def span (k : ES) :=
  if k = 0 then
    if latch i then radius l i else pocket (radius l i) (l.width i)
  else shrink i

def factor (c : Seat) (k : ES) (s : ℕ) (θ : K → 𝓡) :=
  blink (span l i k) s (l.mode k (prior k c) ⬝ᵥ θ - move l i c k)

def coeff (f : 𝓡 → 𝓡) := intervalIntegral 0 1 (fun t => f t ^ 2)

/-- Integral count. -/
def mass :=
  (∏ k ∈ latches i, coeff (blink (span l i k) 0)) * coeff (swell (1 / 8))

variable [Material.Farm]

def tier (s : ℕ) := 7 * (10 - i.val) + s

def land (s : ℕ) (x : AsymptoticVector3) := hem (tier i s)
    (100 * (Farm.garden.mark x - 6.02))

def screen (c : Seat) (s : ℕ) (z : Z) :=
  land i s z.1 * ∏ k ∈ latches i, factor l i c k s z.2

/-- Candidate shape derivative. -/
def peak (c : Seat) (z : Z) :=
  screen l i c 0 z * pulse (1 / 8) (l.mode i c ⬝ᵥ z.2)

def tile (c : Seat) : Tile where
  mask j := screen l i c (j.val + 1)
  shape z := screen l i c 0 z * swell (1 / 8) (l.mode i c ⬝ᵥ z.2)
  slope := peak l i c

def plan : Paver where
  tile i := tile l i
  mass i := mass l i

end

/-! ### Lands and levels -/

lemma prod_pi {X : Type} (P : (X → 𝓡) → Prop) {s : Finset ES} (f : ES → X → 𝓡)
    (mul : ∀ g h : X → 𝓡, P g → P h → P (g * h))
    (one : P 1) (hf : ∀ k ∈ s, P (f k)) :
    P (fun x => ∏ k ∈ s, f k x) := by
  simpa only [← Finset.prod_apply] using Finset.prod_induction f P mul one hf

section
variable [Material.Farm]

lemma fold (z : Z) : Fold 6 (fun j => screen l i c j z) := by
  unfold screen land tier
  exact ((fold_hem _ _).shift le_rfl).mul (prod_pi (Fold 6) (fun k j => factor l i c k j z.2)
    (fun _ _ hf hg => hf.mul hg) ⟨fun _ _ => ⟨zero_le_one, le_rfl⟩, fun _ _ _ => rfl⟩
    (fun _ _ => fold_blink ..))

lemma land_level (hki : k < i) {x} (h : land i 6 x ≠ 0) : land k 0 x = 1 :=
  (fold_hem _ _).higher
    (show tier i 6 < tier k 0 by unfold tier; have : k.val < i.val := hki; omega) le_rfl h

lemma land_one {x} (hx : x ∈ yard 6.01) : land i 0 x = 1 := by
  have hy : Farm.garden.mark x < fixed 6.015 :=
    yard_lt (show (6.01 : ℝ) < 6.015 by norm_num) hx
  rw [fixed_ofScientific] at hy
  exact hem_one _ (by linarith)

lemma shore {z : Z} (ha : screen l i c 6 z ≠ 0) : z.1 ∈ yard 6.05 := by
  have := hem_lt_index (left_ne_zero_of_mul ha)
  have : (tier i 6 : 𝓡) ≤ 76 := by exact_mod_cast show tier i 6 ≤ 76 by unfold tier; omega
  left
  rw [fixed_ofScientific]
  linarith

end

/-! ### Addressing and scales -/

variable {c' : Seat}

lemma seat_eq (hi : i ≠ 0) (hc : c ∈ l.seats i) (hc' : c' ∈ l.seats i)
    (ht : tag l c = tag l c') (hj : job l i c = job l i c') : c = c' := by
  rcases (Layout.mem_seats.mp hc).1 with ⟨_, hl, hu⟩
  rcases (Layout.mem_seats.mp hc').1 with ⟨_, hl', hu'⟩
  have e : c.1 = c'.1 := by
    cases a : c.1 <;> cases b : c'.1 <;> try rfl
    all_goals simp [Layout.card, tag, hi, a, b] at hu hu' ht; exfalso; tiny_linarith (α := 𝓡)
  exact Prod.ext e (Prod.ext (by simpa [tag, e] using ht) (by simpa [job] using hj))

lemma shrink_bound (i : ES) : shrink i ∈ Ioc 0 (1 / 256) :=
  ⟨by unfold shrink; positivity,
    mul_le_of_le_one_right (by tiny_linarith) (pow_le_one₀ (by tiny_linarith) (by tiny_linarith))⟩

lemma shrink_step (hki : k < i) : 32 * shrink i ≤ shrink k := by
  have h : (1 / 32 : 𝓡) ^ i.val ≤ (1 / 32 : 𝓡) ^ (k.val + 1) :=
    pow_le_pow_of_le_one (by tiny_linarith) (by tiny_linarith) hki
  rw [pow_succ] at h
  unfold shrink
  tiny_linarith

lemma short : (1 / 8 : 𝓡) ∈ Ioc 0 (1 / 8) := ⟨by tiny_linarith, le_rfl⟩

variable [p : Params] (h : l.Valid)
include h

lemma total : 0 < pool l := add_pos (h.tags false).2.1 (h.tags true).2.1

lemma wide : 1 ≤ l.width i := by
  unfold Layout.width
  tiny_linarith [(h.jobs i).2.2]

lemma radius_mem (i : ES) : radius l i ∈ Ioc 0 (1 / 8) := by
  have g := gap_mem (total h).le
  exact ⟨mul_pos (shrink_bound _).1 g.1, le_trans
    (mul_le_of_le_one_left g.1.le ((shrink_bound _).2.trans (by tiny_linarith))) g.2⟩

lemma span_mem (i k : ES) : span l i k ∈ Ioc 0 (1 / 8) := by
  unfold span
  split
  · split
    · exact radius_mem h _
    · exact pocket_mem (radius_mem h _) (zero_le_one.trans (wide h))
  · exact ⟨(shrink_bound _).1, (shrink_bound _).2.trans (by tiny_linarith)⟩

lemma radius_step (hki : k < i) : 32 * radius l i ≤ radius l k := by
  unfold radius
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (shrink_step hki) (gap_mem (total h).le).1.le

lemma tag_mem (hi : i ≠ 0) (hc : c ∈ l.seats i) : tag l c ∈ irange 0 (pool l) := by
  rcases (Layout.mem_seats.mp hc).1 with ⟨ht, hl, hu⟩
  have hf := (h.tags false).2.1
  have ht' := (h.tags true).2.1
  cases e : c.1 <;> simp [Layout.card, hi, e] at hu <;> simp [tag, e, pool, mem_irange]
  · exact ⟨ht, hl, by tiny_linarith⟩
  · exact ⟨cInt.add_mem (h.tags false).1 ht, by tiny_linarith, by tiny_linarith⟩

lemma job_mem (hc : c ∈ l.seats i) : job l i c ∈ irange 0 (l.width i) := by
  rcases (Layout.mem_seats.mp hc).2 with ⟨ht, hl, hu⟩
  unfold job Layout.width
  exact mem_irange.mpr ⟨cInt.sub_mem ht (h.jobs i).1, by tiny_linarith, by tiny_linarith⟩

/-! ### Disjoint and concentric stripes

If an outer mask is live:
* Its marker stripe pins the angle `axis` near a tag peg.
  For weak slots more precisely it is in a job pocket (`clip`).
* Thus we know the tag uniquely, then job uniquely: `disjoint`.
* We see no live earlier weak slot. It would have the same
  tag, but its pockets are further out by the scale separation.
* So we are in the plateau of the concentric marker stripe
  of each earlier non-marker latch (radius at least 32 times
  current); and for such latches we are
  additionally on a plateau for their pulse derivative because
  of a blink applied on their own angle (`pin`). -/

variable [Material.Farm] {z : Z}

def axis (l : Layout) (z : Z) := l.mode 0 (false, 0, 0) ⬝ᵥ z.2

local notation "δ" x:max => |cbar 1 x|

lemma shot (ha : screen l i c 6 z ≠ 0) (hki : k < i) (hk : latch k) :
    δ (l.mode k (prior k c) ⬝ᵥ z.2 - move l i c k) < span l i k := by
  apply blink_lt (span_mem h _ _).1 (show 6 ≤ 64 by decide)
  unfold screen at ha
  exact Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul ha) k
    (mem_latches.mpr ⟨hki, hk⟩)

lemma shadow (hi : i ≠ 0) (ha : screen l i c 6 z ≠ 0) :
    δ (axis l z - center l i c) < span l i 0 :=
  shot h ha (lt_of_le_of_ne (Fin.zero_le _) hi.symm) latch_zero

lemma clip (hi : i ≠ 0) (ha : screen l i c 6 z ≠ 0) (hw : ¬ latch i) :
    δ (axis l z - peg l c - 2 * radius l i -
       offset (radius l i) (l.width i) (job l i c)) < pocket (radius l i) (l.width i) := by
  simpa [center, span, hw, ← sub_sub] using shadow h hi ha

lemma flank (hi : i ≠ 0) (hc : c ∈ l.seats i) (ha : screen l i c 6 z ≠ 0) (hw : ¬ latch i) :
    δ (axis l z - peg l c) ∈ Icc (radius l i) (3 * radius l i) := by
  obtain ⟨rp, rb⟩ := radius_mem h i
  have w := pocket_near (job_mem h hc) rp (clip h hi ha hw)
  have e : δ (2 * radius l i) = 2 * radius l i := by
    rw [delta_eq (by rw [abs_of_pos (by positivity)]; tiny_linarith),
      abs_of_pos (by positivity)]
  constructor
  · have u := delta_sub (axis l z - peg l c) (axis l z - peg l c - 2 * radius l i)
    rw [sub_sub_cancel] at u
    tiny_linarith
  · tiny_linarith [delta_triangle (axis l z - peg l c) (2 * radius l i)]

lemma near (hi : i ≠ 0) (hc : c ∈ l.seats i) (ha : screen l i c 6 z ≠ 0) :
    δ (axis l z - peg l c) ≤ 3 * radius l i := by
  by_cases hw : latch i
  · have s := shadow h hi ha
    simp [center, span, hw] at s
    tiny_linarith [(radius_mem h i).1]
  · exact (flank h hi hc ha hw).2

lemma tagged (hi : i ≠ 0) (hc : c ∈ l.seats i) (ha : screen l i c 6 z ≠ 0) :
    δ (axis l z - peg l c) < gap (pool l) := by
  refine (near h hi hc ha).trans_lt ?_
  rw [radius, ← mul_assoc]
  exact mul_lt_of_lt_one_left (gap_mem (total h).le).1 (by tiny_linarith [(shrink_bound i).2])

lemma disjoint (hc : c ∈ l.seats i) (ha : screen l i c 6 z ≠ 0)
    (hc' : c' ∈ l.seats i) (ha' : screen l i c' 6 z ≠ 0) : c = c' := by
  by_cases hi : i = 0
  · rw [hi, h.marker, mem_singleton_iff] at hc hc'
    exact hc.trans hc'.symm
  have e := same_mark (tag_mem h hi hc) (tag_mem h hi hc')
    (tagged h hi hc ha) (tagged h hi hc' ha')
  apply seat_eq hi hc hc' e
  by_cases hw : latch i
  · have w := (Layout.mem_seats.mp hc).2
    have w' := (Layout.mem_seats.mp hc').2
    rw [h.jobs_latch hw, mem_singleton_iff] at w w'
    rw [job, job, w, w']
  · refine same_pocket (job_mem h hc) (job_mem h hc') (radius_mem h _) (clip h hi ha hw) ?_
    rw [show peg l c = peg l c' by rw [peg, peg, e]]
    exact clip h hi ha' hw

lemma weak (hc : c ∈ l.seats i) (ha : screen l i c 6 z ≠ 0)
    (hki : k < i) (hw : ¬ latch k) (hc' : c' ∈ l.seats k) : screen l k c' 6 z = 0 := by
  by_contra ha'
  have hi := (lt_of_le_of_lt (Fin.zero_le _) hki).ne'
  have hk : k ≠ 0 := by rintro rfl; exact hw latch_zero
  have e := same_mark (tag_mem h hi hc) (tag_mem h hk hc')
    (tagged h hi hc ha) (tagged h hk hc' ha')
  have w := near h hi hc ha
  rw [show peg l c = peg l c' by rw [peg, peg, e]] at w
  tiny_linarith (α := 𝓡) [(flank h hk hc' ha' hw).1, radius_step h hki, (radius_mem h i).1]

lemma pin (ha : screen l i c 6 z ≠ 0)
    (hki : k < i) (hk : latch k) (hne : k ≠ 0) :
    δ (l.mode k (prior k c) ⬝ᵥ z.2) < shrink i := by
  have u := shot h ha hki hk
  rwa [move, ite_eq_right hne, sub_zero, span, ite_eq_right hne] at u

lemma laminar (hc : c ∈ l.seats i) (ha : screen l i c 6 z ≠ 0)
    (hki : k < i) (hk : latch k) :
    screen l k (prior k c) 1 z = 1 ∧ (k ≠ 0 → peak l k (prior k c) z = 1) := by
  have hi := (lt_of_le_of_lt (Fin.zero_le _) hki).ne'
  have s : screen l k (prior k c) 0 z = 1 := by
    have hn : land i 6 z.1 ≠ 0 := left_ne_zero_of_mul ha
    rw [screen, land_level hki hn, one_mul]
    apply Finset.prod_eq_one
    intro j hj
    obtain ⟨hjk, hj⟩ := mem_latches.mp hj
    have hne := (lt_of_le_of_lt (Fin.zero_le _) hjk).ne'
    apply blink_one (span_mem h _ _).1
    by_cases hz : j = 0
    · subst j
      rw [move, ite_eq_left rfl, center, ite_eq_left hk, span, ite_eq_left rfl, ite_eq_left hk,
        show prior k c = (c.1, c.2.1, 0) by rw [prior, ite_eq_right hne]]
      exact (near h hi hc ha).trans (by tiny_linarith [radius_step h hki, (radius_mem h i).1])
    · have m : prior j (prior k c) = prior j c := by simp [prior, hz, hne]
      rw [m, move, ite_eq_right hz, span, ite_eq_right hz, sub_zero]
      exact (pin h ha (hjk.trans hki) hj hz).le.trans
        (by tiny_linarith [shrink_step hki, (shrink_bound i).1])
  refine ⟨(fold z).higher (show 0 < 1 by decide) (by decide) (by rw [s]; exact one_ne_zero), ?_⟩
  intro hne
  rw [peak, s, one_mul]
  exact pulse_one short ((pin h ha hki hk hne).le.trans
    ((shrink_bound i).2.trans (by tiny_linarith)))

end Stake
end PressureFeedback.CoupledStages.Reserve

end

end OAI.MathematicalPhysics.NavierStokes

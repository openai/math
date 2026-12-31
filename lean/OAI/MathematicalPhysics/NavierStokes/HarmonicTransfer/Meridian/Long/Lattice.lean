module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Meridian.Long.Pillow
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.PlaneAv
public import OAI.Analysis.AsymptoticField.SmoothSawtooth
public import OAI.Analysis.AsymptoticField.Glue

/-!
# Elementary geometry for the torus

Arithmetic and separation of the lattice and centers; clearance
from centers (ordinary scale and polylogarithmic scale).

Each of the four corners has a slot of radius 3/8 around it on the
torus. We use the slots to tile the plane, both to define functions
and to verify regularity. The distance `gap` to a corner and the
local displacement `off` help implement such gluing with the right
internality properties.

-/

open OAI.Analysis.AsymptoticField.SmoothRepresentative
open OAI.Analysis.AsymptoticField.StandardScale
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace HarmonicTransfer.Meridian.Long
open Analysis.AsymptoticField Set Filter
open scoped FastCol Topology

variable [Scale]

variable {x y : Plane}

/-! ### Deck lattice -/

lemma deck_zero : Deck 0 := ⟨zero_mem _, zero_mem _⟩

lemma Deck.add (hx : Deck x) (hy : Deck y) : Deck (x + y) :=
  ⟨add_mem hx.1 hy.1, add_mem hx.2 hy.2⟩

lemma Deck.neg (hx : Deck x) : Deck (-x) :=
  ⟨neg_mem hx.1, neg_mem hx.2⟩

lemma Deck.sub (hx : Deck x) (hy : Deck y) : Deck (x - y) :=
  ⟨sub_mem hx.1 hy.1, sub_mem hx.2 hy.2⟩

lemma deck_add_iff (hy : Deck y) : Deck (x + y) ↔ Deck x :=
  ⟨fun h => by simpa using h.sub hy, fun h => h.add hy⟩

lemma cmag_plane (x : Plane) : cmag x = max |x.1| |x.2| := by
  rw [cmag_prod, cmag_real, cmag_real]

lemma Deck.eq_zero (hx : Deck x) (h : cmag x < 1) : x = 0 := by
  rw [cmag_plane, max_lt_iff] at h
  exact Prod.ext (cInt_eq_zero hx.1 h.1) (cInt_eq_zero hx.2 h.2)

lemma Deck.cmag (hx : Deck x) (hne : x ≠ 0) : 1 ≤ cmag x :=
  le_of_not_gt fun h => hne (hx.eq_zero h)

lemma Deck.rad (hx : Deck x) (hne : x ≠ 0) : 1 ≤ rad x :=
  (hx.cmag hne).trans (cmag_le_rad x)

lemma deck_reduce (x : Plane) : ∃ k, Deck k ∧ cmag (x - k) ≤ 1 / 2 := by
  obtain ⟨a, ha, ha'⟩ := exists_nearest_cInt x.1
  obtain ⟨b, hb, hb'⟩ := exists_nearest_cInt x.2
  exact ⟨(a, b), ⟨ha, hb⟩, by rw [cmag_plane]; exact max_le ha' hb'⟩

/-! ### Centers -/

lemma Deck.center (hx : Deck x) : Center x := hx.add hx

lemma center_zero : Center 0 := deck_zero.center

lemma Center.add (hx : Center x) (hy : Center y) : Center (x + y) := by
  rw [Center, add_add_add_comm]
  exact Deck.add hx hy

lemma Center.neg (hx : Center x) : Center (-x) := by
  rw [Center, ← neg_add_rev]
  exact Deck.neg hx

lemma Center.sub (hx : Center x) (hy : Center y) : Center (x - y) := by
  rw [sub_eq_add_neg]
  exact hx.add hy.neg

lemma center_add_iff (hy : Center y) : Center (x + y) ↔ Center x :=
  ⟨fun h => by simpa using h.sub hy, fun h => h.add hy⟩

lemma center_iff : Center x ↔ Deck ((2 : 𝓡) • x) := by rw [two_smul]; rfl

lemma Center.cmag (hx : Center x) (hne : x ≠ 0) : 1 / 2 ≤ cmag x := by
  have h := (center_iff.mp hx).cmag (smul_ne_zero two_ne_zero hne)
  rw [cmag_smul, abs_two] at h
  linear_combination h / 2

lemma Center.rad (hx : Center x) (hne : x ≠ 0) : 1 / 2 ≤ rad x :=
  (hx.cmag hne).trans (cmag_le_rad x)

lemma center_reduce (x : Plane) : ∃ c, Center c ∧ cmag (x - c) ≤ 1 / 4 := by
  obtain ⟨k, hk, h⟩ := deck_reduce ((2 : 𝓡) • x)
  refine ⟨(2 : 𝓡)⁻¹ • k, by rw [center_iff, smul_inv_smul₀ two_ne_zero]; exact hk, ?_⟩
  rw [← smul_inv_smul₀ (two_ne_zero' 𝓡) k, ← smul_sub, cmag_smul, abs_two] at h
  linear_combination h / 2

lemma center_distance {c d} (h : Center c) (k : Center d) (ne : c ≠ d) (x) :
    1 / 2 ≤ rad (x - c) + rad (x - d) := by
  rw [rad_sub_rev x c]
  exact ((h.sub k).rad (sub_ne_zero.mpr ne)).trans (rad_triangle c x d)

lemma center_unique {c c'} (h : Center c) (h' : Center c')
    (h₁ : rad (x - c) < 1 / 4) (h₂ : rad (x - c') < 1 / 4) : c = c' := by
  by_contra he
  exact (center_distance h h' he x).not_gt ((add_lt_add h₁ h₂).trans_eq (by norm_num))

lemma pin_zero : pin 0 = (1 / 2, 0) := by simp [pin]
lemma pin_one : pin 1 = (0, 1 / 2) := by simp [pin]
lemma pin_two : pin 2 = (1 / 2, 1 / 2) := by simp [pin]

lemma center_pin (i) : Center (pin i) := by
  unfold pin
  split_ifs <;> rw [center_iff] <;> norm_num [Deck]

lemma cmag_pin (i) : cmag (pin i) = 1 / 2 := by
  rw [cmag_plane, pin]
  split_ifs <;> norm_num

lemma not_deck_pin (i) : ¬ Deck (pin i) := by
  intro h
  have h0 := h.eq_zero (by rw [cmag_pin]; norm_num)
  have := cmag_pin i
  rw [h0, cmag_zero] at this
  norm_num at this

lemma deck_pin_sub_pin {i j} : Deck (pin i - pin j) ↔ i = j := by
  have h : ¬(1 / 2 : 𝓡) ∈ cInt := fun h => (by norm_num : (1 / 2 : 𝓡) ≠ 0)
    (cInt_eq_zero h (by norm_num))
  rw [one_div] at h
  fin_cases i <;> fin_cases j <;> simp [pin, Deck, h]

lemma half_int_cases {a : 𝓡} (ha : a + a ∈ cInt) : a ∈ cInt ∨ a - 1 / 2 ∈ cInt := by
  let k := cfloor a
  have hk : k ∈ cInt := cfloor_mem _
  have h : a + a - (k + k) ∈ cInt := sub_mem ha (add_mem hk hk)
  rcases (cfloor_le a).eq_or_lt with e | h₁
  · exact .inl (e ▸ hk)
  · have he : a + a - (k + k) - 1 = 0 := cInt_eq_zero (sub_mem h (one_mem _))
      (abs_lt.mpr ⟨by dsimp [k]; linear_combination 2 * h₁,
        by dsimp [k]; linear_combination 2 * lt_cfloor_add_one a⟩)
    exact .inr ((show k = a - 1 / 2 by linear_combination -he / 2) ▸ hk)

lemma Center.cases (hx : Center x) : Deck x ∨ ∃ i, Deck (x - pin i) := by
  rcases half_int_cases (a := x.1) hx.1 with h | h <;>
    rcases half_int_cases (a := x.2) hx.2 with h' | h'
  · exact .inl ⟨h, h'⟩
  · exact .inr ⟨1, by rw [pin_one]; exact ⟨by simpa using h, h'⟩⟩
  · exact .inr ⟨0, by rw [pin_zero]; exact ⟨h, by simpa using h'⟩⟩
  · exact .inr ⟨2, by rw [pin_two]; exact ⟨h, h'⟩⟩

/-! ### Clearance -/

lemma clear_iff : Clear x ↔ ∀ c, Center c → ¬ x ≈ₛ c := by
  simp only [anear_iff_rad, ArchLT, not_not]
  rfl

lemma pclear_of_bound (h : ∀ c, Center c → clogN⁻¹ ≤ rad (x - c)) : PClear x :=
  fun c a => by ptrop [h c a]

lemma Clear.pclear (hx : Clear x) : PClear x := fun c hc => by ctrop [hx c hc]

lemma PClear.not_center (hx : PClear x) : ¬ Center x := by
  intro h
  have := hx x h
  rw [sub_self, rad_zero] at this
  ctrop (mode := polylog) [this]

lemma Clear.not_center (hx : Clear x) : ¬ Center x := hx.pclear.not_center

lemma PClear.add (hx : PClear x) (hy : Center y) : PClear (x + y) := by
  intro c hc
  rw [← sub_sub_eq_add_sub]
  exact hx _ (hc.sub hy)

lemma PClear.neg (hx : PClear x) : PClear (-x) := by
  intro c hc
  rw [← rad_neg, show -(-x - c) = x - -c by abel]
  exact hx _ hc.neg

lemma near_of_not_clear (hx : ¬ Clear x) : ∃ c, Center c ∧ x ≈ₛ c := by
  rw [clear_iff] at hx
  push Not at hx
  exact hx

lemma equator_far (l : -(7 / 24) ≤ x.2) (r : x.2 ≤ -(5 / 24)) (c) (k : Center c) :
    1 / 5 ≤ rad (x - c) := by
  apply le_trans _ (abs_snd_le_rad _)
  by_contra! b
  obtain ⟨a, d⟩ : -(1 / 5) < x.2 - c.2 ∧ x.2 - c.2 < 1 / 5 := abs_lt.mp b
  have h : c.2 + c.2 < 0 := by linear_combination 2 * a + 2 * r
  exact h.ne (cInt_eq_zero k.2 (abs_lt.mpr
    ⟨by linear_combination 2 * l + 2 * d, h.trans zero_lt_one⟩))

lemma clear_of_strip (l : -(7 / 24) ≤ x.2) (r : x.2 ≤ -(5 / 24)) : Clear x :=
  fun c k => by ptrop [equator_far l r c k]

lemma equator_clear (s : 𝓡) : Clear (s, -(1 / 4)) := clear_of_strip (by norm_num) (by norm_num)

/-! ### Corners -/

/-- Index the four corners: `none` is outer, `some` are inner. -/
abbrev Corner := Option (Fin 3)

def post : Corner → Plane
  | none => 0
  | some i => pin i

lemma post_center : ∀ i, Center (post i)
  | none => center_zero
  | some i => center_pin i

lemma post_limited : ∀ i, Limited (post i)
  | none => limited_zero
  | some i => show Limited (pin i) by ptrop [cmag_pin i]

lemma rad_post (i) : rad (post i) ≤ 1 := by
  apply (rad_le_cmag _).trans
  cases i <;> norm_num [post, cmag_pin]

variable {p q c : Plane} {i j : Corner}

lemma post_injective (h : Deck (post i - post j)) : i = j := by
  cases i <;> cases j
  · rfl
  · exact absurd (by simpa [post] using h.neg) (not_deck_pin _)
  · exact absurd (by simpa [post] using h) (not_deck_pin _)
  · exact congrArg _ (deck_pin_sub_pin.mp h)

/-- The lift p of a particular site i (`none` for outer, `some` for inner). -/
def Site (i) (p) := Deck (p - post i)

lemma post_site (i) : Site i (post i) := by rw [Site, sub_self]; exact deck_zero

lemma site_none : Site none p ↔ Deck p := by simp [Site, post]

lemma Site.center (h : Site i p) : Center p := by
  simpa using (Deck.center h).add (post_center i)

lemma center_site (hc : Center c) : ∃ i, Site i c := by
  rcases hc.cases with h | ⟨i, h⟩
  · exact ⟨none, site_none.mpr h⟩
  · exact ⟨some i, h⟩

lemma Site.deck (h : Site i p) : Deck (p - post i) := h

lemma Site.move (h : Site i p) (he : Deck (q - p)) : Site i q := by
  simpa [Site] using he.add h.deck

lemma Site.add (h : Site i p) (hq : Deck q) : Site i (p + q) :=
  h.move (by simpa)

lemma Site.unique (h : Site i p) (h' : Site j p) : i = j :=
  post_injective ((h'.move (by simpa using h.deck.neg) : Site j (post i)).deck)

lemma Site.unique_near (h : Site i p) (h' : Site j q)
    (hp : rad (x - p) < 1 / 4) (hq : rad (x - q) < 1 / 4) :
    i = j ∧ p = q := by
  obtain rfl := center_unique h.center h'.center hp hq
  exact ⟨h.unique h', rfl⟩

lemma Site.isDeck (h : Site i p) : Deck p ↔ i = none :=
  ⟨fun hp => h.unique (site_none.mpr hp), fun e => site_none.mp (e ▸ h)⟩

lemma Site.neg (h : Site i p) : Site i (-p) :=
  h.move (by simpa [sub_eq_add_neg] using Deck.neg h.center)

/-! ### Slots -/

/-- Every point amidst one of the four slots, each of radius 3/8. -/
lemma at_site (x) : ∃ i p, Site i p ∧ ∀ᶠ y in aNhd x, rad (y - p) < 3 / 8 := by
  obtain ⟨p, c, s⟩ := center_reduce x
  obtain ⟨i, h⟩ := center_site c
  have r : rad (x - p) < 23 / 64 := by
    apply lt_of_pow_lt_pow_left₀ 2 (by norm_num)
    rw [sq_rad, rsq]
    rw [cmag_plane, max_le_iff] at s
    exact (add_le_add (sq_le_sq.mpr (s.1.trans (le_abs_self _)))
      (sq_le_sq.mpr (s.2.trans (le_abs_self _)))).trans_lt (by norm_num)
  have a : Above (1 / 64) := ⟨by norm_num, by ptrop⟩
  refine ⟨i, p, h, ?_⟩
  filter_upwards [(rad_basis x).mem_of_mem a] with y ry
  exact lt_of_le_of_lt (rad_triangle y x p) ((add_lt_add ry r).trans_le (by norm_num))

lemma slot (x) : ∃ i p, Site i p ∧ rad (x - p) < 3 / 8 := by
  obtain ⟨i, p, h, r⟩ := at_site x
  exact ⟨i, p, h, of_aNhd r⟩

lemma presentation (x) : ∃ i p v, Site i p ∧ rad v < 3 / 8 ∧ x = p + v := by
  obtain ⟨i, p, h, r⟩ := slot x
  exact ⟨i, p, _, h, r, (add_sub_cancel ..).symm⟩

lemma Site.center_eq (s : Site i c) (r : rad (x - c) < 3 / 8) (h : Center x) :
    x = c :=
  by_contra fun e => r.not_ge ((show (3 / 8 : 𝓡) ≤ 1 / 2 by norm_num).trans
    ((h.sub s.center).rad (sub_ne_zero.mpr e)))

/-- In a slot, nonclear means infinitesimally close to *that* site. -/
lemma Site.near (s : Site i c) (r : rad (x - c) < 3 / 8) (n : ¬ Clear x) :
    x ≈ₛ c := by
  obtain ⟨d, k, e⟩ := near_of_not_clear n
  by_cases h : c = d
  · exact h ▸ e
  have t : rad (x - d) < 1 / 8 := by ptrop [e]
  exact ((center_distance s.center k h x).not_gt ((add_lt_add r t).trans_eq (by norm_num))).elim

lemma clear_eventually (hx : Clear x) : ∀ᶠ y in aNhd x, Clear y := by
  obtain ⟨i, c, s, r⟩ := at_site x
  have h := hx c s.center
  have a : Above (rad (x - c)) := ⟨by ptrop [h], h⟩
  filter_upwards [r, (rad_basis x).mem_of_mem a.div_two] with y t e
  change rad (y - x) < _ at e
  rw [rad_sub_rev] at e
  have l : rad (x - c) / 2 < rad (y - c) := by
    linear_combination rad_triangle x y c + e
  by_contra n
  ptrop [s.near t n, h, a.pos, l]

/-- Choice of slot. Off the clear set, unambiguous. -/
def reach (x : Plane) : Corner := (slot x).choose

lemma Site.reach (s : Site i c) (r : rad (x - c) < 3 / 8) (n : ¬ Clear x) :
    reach x = i := by
  obtain ⟨d, t, h⟩ := (slot x).choose_spec
  exact (t.unique_near s (x := x) (by ptrop [t.near h n]) (by ptrop [s.near r n])).1

section

variable {Y : Type*}

/-- Paste a formula on four slots, each in coordinates (site, offset). -/
def put (f : Corner → Plane → Plane → Y) (x : Plane) : Y :=
  let h := slot x
  let c := h.choose_spec.choose
  f h.choose c (x - c)

lemma put_eq {f : Corner → Plane → Plane → Y} {g : Plane → Y}
    (overlap : ∀ i p x, Site i p → 1 / 8 < rad x → rad x < 3 / 8 → f i p x = g (p + x))
    (s : Site i p) (r : rad x < 3 / 8) : put f (p + x) = f i p x := by
  suffices ∀ j q, Site j q → rad (p + x - q) < 3 / 8 → f j q (p + x - q) = f i p x by
    obtain ⟨s, r⟩ := (slot (p + x)).choose_spec.choose_spec
    exact this _ _ s r
  intro j q t b
  by_cases e : p = q
  · subst q
    rw [s.unique t, add_sub_cancel_left]
  have h := center_distance s.center t.center e (p + x)
  rw [add_sub_cancel_left] at h
  rw [overlap _ _ _ s (by linear_combination h + b) r,
    overlap _ _ _ t (by linear_combination h + r) b, add_sub_cancel]

end

/-! ### Gap functions -/

/-- Offset relative to a branch center (choosing a closest lift). -/
def off (i : Corner) (x : Plane) : Plane :=
  (cbar 1 (x - post i).1, cbar 1 (x - post i).2)

/-- Distance on the torus to a corner. -/
def gap (i : Corner) (x : Plane) := rad (off i x)

lemma off_deck (i x) : Deck (x - off i x - post i) := by
  have h t : t - cbar 1 t ∈ cInt := by
    obtain ⟨k, hk, e⟩ := cbar_eq_add 1 t
    simpa [e] using neg_mem hk
  rw [sub_right_comm]
  exact ⟨h _, h _⟩

lemma off_site (i x) : Site i (x - off i x) := off_deck ..

private lemma off_shift (hc : Deck (c - post i)) (x) :
    off i (c + x) = (cbar 1 x.1, cbar 1 x.2) := by
  rw [off, add_comm, add_sub_assoc]
  exact Prod.ext (by simpa using cbar_add_int zero_le_one x.1 hc.1)
    (by simpa using cbar_add_int zero_le_one x.2 hc.2)

lemma gap_nonneg (i x) : 0 ≤ gap i x := rad_nonneg _

lemma gap_le (hc : Deck (c - post i)) (x) : gap i x ≤ rad (x - c) := by
  nth_rw 1 [← add_sub_cancel c x]
  rw [gap, off_shift hc]
  unfold rad rsq
  exact csqrt_le_csqrt (add_le_add
    (sq_le_sq.mpr (abs_cbar_le ..))
    (sq_le_sq.mpr (abs_cbar_le ..)))

lemma gap_center (hc : Center c) : ∃ i, gap i c = 0 := by
  obtain ⟨i, h⟩ := center_site hc
  exact ⟨i, le_antisymm (by simpa using gap_le h c) (gap_nonneg ..)⟩

lemma gap_ni (i) : NearlyInternal (gap i) := by
  have f : NearlyInternal (fun x => x - post i) := by fun_prop
  have hf : NearlyInternal (fun x => (|(off i x).1|, |(off i x).2|)) :=
    ((ni_abs_cbar 1).comp f.fst (mapsTo_univ ..)).prod ((ni_abs_cbar 1).comp f.snd (mapsTo_univ ..))
  unfold gap
  simpa [Function.comp_def, rad, rsq] using ni_rad.comp hf (mapsTo_univ ..)

lemma off_reg (i) : RegularOn (off i) {x | gap i x < 1 / 2} := by
  have h : RegularOn (fun x => x - post i) {x | gap i x < 1 / 2} := by fun_prop
  exact ((regularOn_cbar _).comp h.fst (fun x hx => (abs_fst_le_rad (off i x)).trans_lt hx)).prod
    ((regularOn_cbar _).comp h.snd (fun x hx => (abs_snd_le_rad (off i x)).trans_lt hx))

lemma gap_lt_open (i r) : OpenRep {x | gap i x < r} :=
  (OpenRep.Iio _).preimage (gap_ni i)

lemma gap_cover (x) : ∃ i, gap i x < 1 / 2 := by
  obtain ⟨i, c, s, r⟩ := slot x
  exact ⟨i, (gap_le s x).trans_lt (r.trans (by norm_num))⟩

lemma noncenter_open : OpenRep {x | ¬ Center x} := by
  have o i : OpenRep {x | gap i x ∈ Ioo 0 (3 / 8)} :=
    (OpenRep.Ioo ..).preimage (gap_ni i)
  convert OpenRep.iUnion o using 1
  ext x
  rw [mem_ofPred, mem_iUnion]
  constructor
  · intro n
    obtain ⟨i, p, s, r⟩ := slot x
    refine ⟨i, rad_pos.mpr (fun e => n ?_), (gap_le s x).trans_lt r⟩
    simpa [e] using (off_site i x).center
  · rintro ⟨i, l, r⟩ h
    have e := (off_site i x).center_eq (x := x) (by rwa [sub_sub_cancel]) h
    exact rad_pos.mp l (by rw [← sub_sub_cancel x (off i x), ← e, sub_self])

lemma eventually_noncenter (hx : ¬ Center x) : ∀ᶠ y in 𝓝 x, ¬ Center y :=
  noncenter_open.isOpen.mem_nhds hx

/-! ### Regularity via slots -/

section

variable {Y : Type} {Y₀ : ℕ → Type} [Model Y Y₀]
  [NormedAddCommGroup Y] [NormedSpace 𝓡 Y] [ModelVectorSpace Y Y₀]

/-- Glue regularity using the four slots, represented in gap coordinates. -/
lemma slot_reg {X : Type} {X₀ : ℕ → Type} [Model X X₀]
    [NormedAddCommGroup X] [NormedSpace 𝓡 X] [ModelVectorSpace X X₀]
    {q : X → Plane} {f : X → Y} {S} (h : OpenRep S) (n : NearlyInternal q)
    (hf : ∀ i, RegularOn f (S ∩ {x | gap i (q x) < 3 / 8})) : RegularOn f S := by
  apply (regularOn_iUnion (fun i => h.inter ((gap_lt_open i _).preimage n)) hf).mono
  intro x hx
  obtain ⟨i, p, s, r⟩ := slot (q x)
  exact mem_iUnion.mpr ⟨i, hx, (gap_le s _).trans_lt r⟩

variable {f : Plane → Y} {S : Set Plane}

/-- Local-to-global regularity on a periodic set. First glue over the limited
part using a countable basis; then reduce to it by periodicity on slots. -/
lemma periodic_reg (h : OpenRep S)
    (stable : ∀ x k, x ∈ S → Deck k → x + k ∈ S)
    (per : LatticePeriodic f)
    (loc : ∀ x, Limited x → ∃ U ∈ aNhd x, RegularOn f (S ∩ U)) :
    RegularOn f S := by
  have limited : RegularOn f (S ∩ {x | Limited x}) := by
    obtain ⟨g, o, c⟩ := aNhd_countable_base (X := Plane)
    refine (regularOn_iUnion (fun j : {j | RegularOn f (S ∩ g j)} => h.inter (o j))
      (fun j => j.property)).mono ?_
    rintro x ⟨s, l⟩
    obtain ⟨U, u, r⟩ := loc x l
    obtain ⟨j, jx, w⟩ := c x l U u
    exact mem_iUnion.mpr ⟨⟨j, r.mono (inter_subset_inter_right _ w)⟩, s, jx⟩
  refine slot_reg h .id fun i => ?_
  have a : RegularOn (fun x => post i + off i x) (S ∩ {x | gap i x < 3 / 8}) :=
    (RegularOn.const _).add ((off_reg i).mono fun _ s =>
      lt_trans s.2 (by norm_num))
  have d (x) : Deck (post i + off i x - x) := by
    convert (off_deck i x).neg using 1; abel
  refine (limited.comp a ?_).congr ?_
  · rintro x ⟨s, r⟩
    change rad (off i x) < _ at r
    exact ⟨by simpa using stable x _ s (d x), (post_limited i).add (by ptrop [r])⟩
  · intro x _
    simpa using (per _ (d x) x).symm

end

/-! ### Orbits -/

/-- Equivalence mod lattice and sign. -/
def Orb (x y : Plane) : Prop := Deck (x - y) ∨ Deck (x + y)

lemma Orb.refl (x) : Orb x x := .inl (by rw [sub_self]; exact deck_zero)

lemma Orb.symm (h : Orb x y) : Orb y x :=
  h.imp (fun a => by rw [← neg_sub]; exact a.neg) (fun a => by rwa [add_comm])

lemma Orb.trans {z} (h : Orb x y) (k : Orb y z) : Orb x z := by
  rcases h with a | a <;> rcases k with b | b
  · left; convert a.add b using 1; abel
  · right; convert a.add b using 1; abel
  · right; convert a.sub b using 1; abel
  · left; convert a.sub b using 1; abel

lemma Orb.deck (h : Orb x y) : Deck x ↔ Deck y := by
  have e (z : Plane) : Deck z ↔ Orb z 0 := by simp [Orb]
  rw [e, e y]
  exact ⟨h.symm.trans, h.trans⟩

lemma Orb.shift (h : Orb x y) (z) :
    ∃ w, Orb w z ∧ rad (w - x) = rad (z - y) := by
  rcases h with a | a
  · exact ⟨z - y + x, .inl (by convert a using 1; abel), by rw [add_sub_cancel_right]⟩
  · exact ⟨-(z - y) + x, .inr (by convert a using 1; abel), by rw [add_sub_cancel_right, rad_neg]⟩

lemma Orb.at_center {c} (hc : Center c) (he : x - c = y - c ∨ x - c = -(y - c)) : Orb x y :=
  he.imp (fun e => by rw [sub_left_inj.mp e, sub_self]; exact deck_zero)
    (fun e => by rw [sub_eq_iff_eq_add.mp e]; unfold Center at hc; convert hc using 1; abel)

lemma Orb.map {p : Pillow} (h : Orb x y) (k : p.Local) : p.proj x = p.proj y := by
  rcases h with a | a
  · rw [← k.deck y a, add_sub_cancel]
  · rw [← k.even y, ← k.deck (-y) a, add_comm x y, neg_add_cancel_left]

lemma Orb.site (o : Orb x y) (s : Site i y) : Site i x :=
  o.elim s.move (fun d => s.neg.move (by simpa))

lemma Orb.center (o : Orb x y) (c : Center y) : Center x :=
  (center_site c).elim fun _ s => (o.site s).center

lemma Orb.reach (o : Orb x y) (n : ¬ Clear x) : reach x = reach y := by
  obtain ⟨c, s, r⟩ := (slot y).choose_spec
  obtain ⟨w, h, e⟩ := o.shift c
  exact (h.site s).reach (by rwa [rad_sub_rev, e, rad_sub_rev]) n

end HarmonicTransfer.Meridian.Long

end

end OAI.MathematicalPhysics.NavierStokes

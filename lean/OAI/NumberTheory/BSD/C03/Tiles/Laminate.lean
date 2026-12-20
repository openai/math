module

public import OAI.NumberTheory.BSD.C03.Tiles.Basic
public import OAI.NumberTheory.ShaFiniteness.Flags.Canonical
public import OAI.NumberTheory.ShaFiniteness.Flags.Simple
import OAI.NumberTheory.ShaFiniteness.Flags.LevelsAdd

/-!
# Lamination

A bounded scored flag gives a lattice: the least upper bound of tiles at
its level cuts. The criterion `ValidLaminate` will ensure that this
construction works, and is used to access the lemmas here. It holds for

* simple flags (`validLaminate_simple`);
* capped flags if the window lattice is complete (`validLaminate`).

For partial specialization (`IsSpecOn`) we need all level cuts in the
specialization domain.

The elementary properties and exact length of the lattice here are
important for using score filtrations functorially in the arithmetic
category.
-/

public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.AR

open ShaFiniteness

variable {L X : Type*} [RankLat L]

section
variable [ShiftLat X] {S : L → ℝ → X} {P : L → Prop} {x y : F L}
  {z : X} {a b : ℝ}

/-- `z` majorizes tiles at all levels. -/
@[expose] def CoversTiles (S : L → ℝ → X) (x : F L) (z : X) : Prop :=
  ∀ s, ∃ a, tile S a s (cut x s) ≤ z

open Classical in
/-- The lattice from a bounded flag, defined as the least lattice covering
the tiles at all levels of the flag. See `ValidLaminate`. -/
def laminate (S : L → ℝ → X) (x : F L) : X :=
  if h : ∃ z : X, ∀ w, z ≤ w ↔ CoversTiles S x w then h.choose else 0

/-- Criterion to use `laminate`. -/
structure ValidLaminate (S : L → ℝ → X) (P : L → Prop) (x : F L) : Prop where
  spec : IsSpecOn S P
  bounded : Capped x
  good : ∀ s, P (cut x s)
  le_iff {z : X} : laminate S x ≤ z ↔ CoversTiles S x z

lemma CoversTiles.mono (hz : CoversTiles S x z) {w} (h : z ≤ w) : CoversTiles S x w :=
  fun s => (hz s).imp fun _ e => e.trans h

lemma CoversTiles.shift_iff (c : ℝ) :
    CoversTiles S (shift x c) z ↔ CoversTiles S x (shift z (-c)) := by
  constructor
  · intro h s
    obtain ⟨a, ha⟩ := h (s + c)
    rw [cut_shift, add_sub_cancel_right] at ha
    refine ⟨a - c, ?_⟩
    rwa [← shift_le_iff, shift_tile, sub_add_cancel]
  · intro h s
    obtain ⟨a, ha⟩ := h (s - c)
    rw [← shift_le_iff, shift_tile, sub_add_cancel] at ha
    rw [cut_shift]
    exact ⟨_, ha⟩

lemma CoversTiles.anchor_le (hz : CoversTiles S x z) (spec : IsSpecOn S P)
    (ha : anchor a ≤ x) : anchor a ≤ z := by
  obtain ⟨b, h⟩ := hz a
  rw [anchor_le_iff.mp ha] at h
  rcases le_total b a with hab | hab
  · rwa [spec.tile_top hab] at h
  exact (anchor_mono hab).trans ((spec.anchor_le_tile spec.good_top ..).trans h)

lemma CoversTiles.tile_le_sup (hz : CoversTiles S x z) (spec : IsSpecOn S P)
    (good : ∀ s, P (cut x s)) (a s : ℝ) :
    tile S a s (cut x s) ≤ z ⊔ anchor a := by
  obtain ⟨b, hb⟩ := hz s
  rcases le_total b a with h | h
  · rw [← spec.tile_sup_anchor (good s) h]
    exact sup_le_sup hb le_rfl
  exact (spec.tile_mono_left (good s) h).trans (hb.trans le_sup_left)

lemma CoversTiles.tile_le (hz : CoversTiles S x z) (spec : IsSpecOn S P)
    (good : ∀ s, P (cut x s)) (ha : anchor a ≤ z) (s : ℝ) :
    tile S a s (cut x s) ≤ z :=
  (hz.tile_le_sup spec good a s).trans (sup_le le_rfl ha)

lemma IsSpecOn.validLaminate_of_le_iff (h : IsSpecOn S P) (cap : Capped x)
    (good : ∀ s, P (cut x s)) (hz : ∀ w, z ≤ w ↔ CoversTiles S x w) :
    ValidLaminate S P x ∧ laminate S x = z := by
  have e (w) : laminate S x ≤ w ↔ CoversTiles S x w := by
    have ex : ∃ z, ∀ w, z ≤ w ↔ CoversTiles S x w := ⟨_, hz⟩
    rw [laminate, dite_eq_left ex]
    exact ex.choose_spec w
  exact ⟨⟨h, cap, good, e _⟩, le_antisymm
    ((e _).mpr ((hz _).mp le_rfl)) ((hz _).mpr ((e _).mp le_rfl))⟩

lemma IsSpecOn.validLaminate_of_isLUB (h : IsSpecOn S P) (cap : Capped x)
    (good : ∀ s, P (cut x s)) (ha : anchor a ≤ x)
    (hz : IsLUB (Set.range (fun s => tile S a s (cut x s))) z) :
    ValidLaminate S P x ∧ laminate S x = z := by
  apply h.validLaminate_of_le_iff cap good
  intro w
  constructor
  · exact fun hw s => ⟨a, (hz.1 (Set.mem_range_self s)).trans hw⟩
  · intro hw
    apply hz.2
    rintro _ ⟨s, rfl⟩
    exact hw.tile_le h good (hw.anchor_le h ha) _

lemma IsSpecOn.validLaminate_simple (h : IsSpecOn S P) (hx : Simple x)
    (good : ∀ s, P (cut x s)) : ValidLaminate S P x := by
  obtain ⟨g, hg⟩ := hx.levels
  let f (s : ℝ) := tile S g.lo s (cut x s)
  let z := Finset.univ.sup' Finset.univ_nonempty (fun i => f (g i))
  refine (h.validLaminate_of_isLUB hx.capped good hg.cap.1 (z := z) ?_).1
  have hle (i) : f (g i) ≤ z := Finset.le_sup' (f := fun i => f (g i)) (Finset.mem_univ i)
  constructor
  · rintro _ ⟨s, rfl⟩
    dsimp only
    rcases hg.exists_eq s with e | ⟨i, hi, e⟩
    · rw [e, h.tile_bot]
      exact (h.anchor_le_tile (good _) ..).trans (hle 0)
    rw [e]
    exact (h.tile_mono_right (good _) hi).trans (hle i)
  · exact fun w hw => Finset.sup'_le _ _ fun i _ => hw (Set.mem_range_self (g i))

lemma IsSpec.validLaminate_simple (h : IsSpec S) (hx : Simple x) :
    ValidLaminate S (fun _ => True) x :=
  h.on_all.validLaminate_simple hx fun _ => trivial

end

section
variable [WindowLat X] {S : L → ℝ → X} {P : L → Prop} {x : F L}

lemma IsSpecOn.validLaminate (h : IsSpecOn S P) (cap : Capped x)
    (good : ∀ s, P (cut x s)) : ValidLaminate S P x := by
  obtain ⟨t, ht, ha, _⟩ := cap.common cap
  refine (h.validLaminate_of_isLUB cap good ha.1
    (isLUB_csSup (Set.range_nonempty _) ?_)).1
  refine ⟨anchor t, ?_⟩
  rintro _ ⟨s, rfl⟩
  have ht' : -t ≤ t := (neg_nonpos.mpr ht.le).trans ht.le
  rcases le_or_gt s t with hst | hts
  · exact h.tile_le_anchor' (good s) ht' hst
  dsimp only
  rw [ha.cut_bot hts, h.tile_bot]
  exact anchor_mono ht'

lemma IsSpec.validLaminate (h : IsSpec S) (cap : Capped x) :
    ValidLaminate S (fun _ => True) x :=
  h.on_all.validLaminate cap fun _ => trivial

end

variable [ShiftLat X] {S : L → ℝ → X} {P : L → Prop} {x y : F L}
  {a b : ℝ} {U : L}

namespace ValidLaminate

variable (hx : ValidLaminate S P x)
include hx

lemma covers : CoversTiles S x (laminate S x) :=
  hx.le_iff.mp le_rfl

lemma mono (hy : ValidLaminate S P y) (h : x ≤ y) : laminate S x ≤ laminate S y := by
  apply hx.le_iff.mpr
  intro s
  obtain ⟨c, hc⟩ := hy.covers s
  exact ⟨c, (hx.spec.tile_le_tile (hx.good s) (hy.good s) (cut_mono h s) ..).trans hc⟩

lemma anchor_le (ha : anchor a ≤ x) : anchor a ≤ laminate S x :=
  hx.covers.anchor_le hx.spec ha

lemma tile_le (ha : anchor a ≤ x) (s : ℝ) :
    tile S a s (cut x s) ≤ laminate S x :=
  hx.covers.tile_le hx.spec hx.good (hx.anchor_le ha) s

lemma isLUB (ha : anchor a ≤ x) :
    IsLUB (Set.range (fun s => tile S a s (cut x s))) (laminate S x) := by
  constructor
  · rintro _ ⟨s, rfl⟩
    exact hx.tile_le ha s
  · exact fun _ h => hx.le_iff.mpr fun s => ⟨a, h (Set.mem_range_self s)⟩

lemma le_tile (hU : P U) (hb : x ≤ anchor b)
    (ha : ∀ s, a < s → cut x s ≤ U) :
    laminate S x ≤ tile S a b U := by
  apply hx.le_iff.mpr
  intro s
  refine ⟨a, ?_⟩
  rcases le_or_gt s a with hsa | has
  · rw [hx.spec.tile_of_le (hx.good s) hsa]
    exact hx.spec.anchor_le_tile hU ..
  rcases le_or_gt s b with hsb | hbs
  · exact hx.spec.tile_mono (hx.good s) hU le_rfl hsb (ha s has)
  rw [le_anchor_iff.mp hb s hbs, hx.spec.tile_bot]
  exact hx.spec.anchor_le_tile hU ..

lemma le_tile_cut (hb : x ≤ anchor b) (a : ℝ) :
    laminate S x ≤ tile S a b (cut x a) :=
  hx.le_tile (hx.good a) hb fun _ h => antitone_cut x h.le

lemma le_anchor (hb : x ≤ anchor b) : laminate S x ≤ anchor b :=
  (hx.le_tile_cut hb b).trans (hx.spec.tile_self (hx.good b) _).le

lemma cap (h : InCap a b x) : InCap a b (laminate S x) :=
  ⟨hx.anchor_le h.1, hx.le_anchor h.2⟩

lemma capped : Capped (laminate S x) := by
  obtain ⟨_, _, h⟩ := hx.bounded.cap
  exact (hx.cap h).capped

lemma clip_le_tile (hU : P U) (ha : ∀ s, a < s → cut x s ≤ U) (b : ℝ) :
    clip (laminate S x) a b ≤ tile S a b U := by
  obtain ⟨_, d, -, hd⟩ := hx.bounded
  have e := hx.le_tile hU (hd.trans (anchor_mono (le_max_left d b))) ha
  exact (clip_mono a b e).trans (hx.spec.clip_tile hU le_rfl (le_max_right d b)).le

lemma clip_le_tile_cut (a b : ℝ) :
    clip (laminate S x) a b ≤ tile S a b (cut x a) :=
  hx.clip_le_tile (hx.good a) (fun _ h => antitone_cut x h.le) b

lemma tile_le_clip (a b : ℝ) :
    tile S a b (cut x b) ≤ clip (laminate S x) a b := by
  obtain ⟨d, _, hd, -⟩ := hx.bounded
  have e := hx.tile_le ((anchor_mono (min_le_left d a)).trans hd) b
  exact (hx.spec.clip_tile (hx.good b) (min_le_right d a) le_rfl).ge.trans (clip_mono a b e)

lemma clip_eq_tile (h : ∀ s, a < s → cut x s ≤ cut x b) :
    clip (laminate S x) a b = tile S a b (cut x b) :=
  le_antisymm (hx.clip_le_tile (hx.good b) h b) (hx.tile_le_clip ..)

private lemma shift_aux (c : ℝ) :
    ValidLaminate S P (shift x c) ∧ laminate S (shift x c) = shift (laminate S x) c := by
  apply hx.spec.validLaminate_of_le_iff (hx.bounded.shift c)
  · intro s
    rw [cut_shift]
    exact hx.good _
  · intro w
    rw [shift_le_iff, hx.le_iff, CoversTiles.shift_iff]

lemma laminate_shift (c : ℝ) : laminate S (shift x c) = shift (laminate S x) c :=
  (hx.shift_aux c).2

lemma shift (c : ℝ) : ValidLaminate S P (shift x c) :=
  (hx.shift_aux c).1

end ValidLaminate

lemma IsSpecOn.validLaminate_anchor (h : IsSpecOn S P) (c : ℝ) :
    ValidLaminate S P (anchor c) := by
  apply h.validLaminate_simple (simple_anchor c)
  intro s
  rw [cut_anchor]
  split
  · exact h.good_top
  · exact h.good_bot

lemma IsSpecOn.laminate_anchor (h : IsSpecOn S P) (c : ℝ) :
    laminate S (anchor c) = anchor c :=
  le_antisymm ((h.validLaminate_anchor c).le_anchor le_rfl)
    ((h.validLaminate_anchor c).anchor_le le_rfl)

lemma IsSpec.laminate_anchor (h : IsSpec S) (c : ℝ) :
    laminate S (anchor c) = anchor c :=
  h.on_all.laminate_anchor c

/-! ### Step flags give single tiles. -/

@[expose] def stepFlag (a b : ℝ) (U : L) : F L :=
  shift (dil (b - a) (indic U)) a

lemma cut_stepFlag (a b : ℝ) (U : L) (s : ℝ) :
    cut (stepFlag a b U) s = if s ≤ a then ⊤ else if s ≤ b then U else ⊥ := by
  rw [stepFlag, cut_shift, cut_dil_ind]
  simp

lemma anchor_le_stepFlag (a b : ℝ) (U : L) : anchor a ≤ stepFlag a b U := by
  rw [anchor_le_iff, cut_stepFlag, ite_eq_left le_rfl]

lemma stepFlag_le_anchor {c : ℝ} (U : L) (ha : a ≤ c) (hb : b ≤ c) :
    stepFlag a b U ≤ anchor c := by
  rw [le_anchor_iff]
  intro s h
  rw [cut_stepFlag, ite_eq_right (ha.trans_lt h).not_ge, ite_eq_right (hb.trans_lt h).not_ge]

lemma stepFlag_of_le (hab : b ≤ a) (U : L) : stepFlag a b U = anchor a :=
  le_antisymm (stepFlag_le_anchor U le_rfl hab) (anchor_le_stepFlag ..)

lemma simple_stepFlag (a b : ℝ) (U : L) : Simple (stepFlag a b U) :=
  ((simple_ind _).dil _).shift _

lemma IsSpecOn.validLaminate_stepFlag (h : IsSpecOn S P) (hU : P U) (a b : ℝ) :
    ValidLaminate S P (stepFlag a b U) := by
  apply h.validLaminate_simple (simple_stepFlag ..)
  intro s
  rw [cut_stepFlag]
  split_ifs
  · exact h.good_top
  · exact hU
  · exact h.good_bot

lemma IsSpecOn.laminate_stepFlag (h : IsSpecOn S P) (hU : P U) (a b : ℝ) :
    laminate S (stepFlag a b U) = tile S a b U := by
  rcases le_or_gt b a with hab | hab
  · rw [stepFlag_of_le hab, h.laminate_anchor, h.tile_of_le hU hab]
  have hv := h.validLaminate_stepFlag hU a b
  apply le_antisymm
  · refine hv.le_tile hU (stepFlag_le_anchor U hab.le le_rfl) ?_
    intro s hs
    rw [cut_stepFlag, ite_eq_right hs.not_ge]
    split
    · exact le_rfl
    · exact bot_le
  · have e := hv.tile_le (anchor_le_stepFlag ..) b
    rwa [cut_stepFlag, ite_eq_right hab.not_ge, ite_eq_left le_rfl] at e

lemma IsSpec.laminate_stepFlag (h : IsSpec S) (U : L) (a b : ℝ) :
    laminate S (stepFlag a b U) = tile S a b U :=
  h.on_all.laminate_stepFlag trivial a b

lemma len_stepFlag (U : L) (hab : a ≤ b) :
    len (stepFlag a b U) = (b - a) * len U + total L * a := by
  rw [stepFlag, len_shift, len_dil (sub_nonneg.mpr hab), len_ind, rate_F]

lemma stepFlag_le_clip (x : F L) (a b : ℝ) :
    stepFlag a b (cut x b : L) ≤ clip x a b := by
  rw [le_iff_cut]
  intro s
  rw [cut_stepFlag, cut_clip]
  split_ifs
  · exact le_rfl
  · exact antitone_cut x ‹_›
  · exact le_rfl

lemma clip_le_stepFlag (x : F L) (a b : ℝ) :
    clip x a b ≤ stepFlag a b (cut x a : L) := by
  rw [le_iff_cut]
  intro s
  rw [cut_clip, cut_stepFlag]
  split_ifs with h
  · exact le_rfl
  · exact antitone_cut x (not_le.mp h).le
  · exact le_rfl

/-! ### Valuation by subdivision. -/

/-- If on every interval two functions have similar increments, up to
interval length times a variation term, then the variation term can
be dropped. -/
lemma increments_le_via_variation {f g : ℝ → ℝ} (v : ℝ → ℝ)
    (h : ∀ a b, a ≤ b → f b - f a ≤ g b - g a + (b - a) * (v a - v b))
    (hab : a ≤ b) :
    f b - f a ≤ g b - g a := by
  have aux (n : ℕ) : ∀ a b, a ≤ b →
      2 ^ n * ((f b - f a) - (g b - g a)) ≤ (b - a) * (v a - v b) := by
    induction n with
    | zero =>
      intro c d hcd
      rw [pow_zero, one_mul]
      exact sub_le_iff_le_add'.mpr (h c d hcd)
    | succ n ih =>
      intro c d hcd
      rw [pow_succ]
      linear_combination
        2 * ih c ((c + d) / 2) (by linarith only [hcd]) +
        2 * ih ((c + d) / 2) d (by linarith only [hcd])
  by_contra! hlt
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt
    (((b - a) * (v a - v b)) / ((f b - f a) - (g b - g a))) one_lt_two
  exact (aux n a b hab).not_gt ((div_lt_iff₀ (sub_pos.mpr hlt)).mp hn)

lemma increments_le_of_sandwich {f g : ℝ → ℝ} (v : ℝ → ℝ)
    (hf : ∀ a b, a ≤ b → f b - f a ≤ (b - a) * v a)
    (hg : ∀ a b, a ≤ b → (b - a) * v b ≤ g b - g a)
    (hab : a ≤ b) :
    f b - f a ≤ g b - g a := by
  refine increments_le_via_variation v ?_ hab
  intro c d h
  linear_combination hf c d h + hg c d h

lemma flag_increment (x : F L) (hab : a ≤ b) :
    len (x ⊓ anchor b) - len (x ⊓ anchor a) ∈
      Set.Icc ((b - a) * len (cut x b)) ((b - a) * len (cut x a)) := by
  have h₁ := len_mono (stepFlag_le_clip x a b)
  have h₂ := len_mono (clip_le_stepFlag x a b)
  rw [len_stepFlag _ hab, len_clip _ hab, len_anchor, rate_F] at h₁ h₂
  constructor
  · linear_combination h₁
  · linear_combination h₂

lemma ValidLaminate.increment (hx : ValidLaminate S P x) (hab : a ≤ b) :
    len (laminate S x ⊓ anchor b) - len (laminate S x ⊓ anchor a) ∈
      Set.Icc ((b - a) * len (cut x b)) ((b - a) * len (cut x a)) := by
  have h₁ := len_mono (hx.tile_le_clip a b)
  have h₂ := len_mono (hx.clip_le_tile_cut a b)
  rw [hx.spec.len_tile (hx.good b) hab] at h₁
  rw [hx.spec.len_tile (hx.good a) hab] at h₂
  rw [len_clip _ hab, len_anchor, hx.spec.rate] at h₁ h₂
  constructor
  · linear_combination h₁
  · linear_combination h₂

lemma ValidLaminate.len_inf_anchor (hx : ValidLaminate S P x) (b : ℝ) :
    len (laminate S x ⊓ anchor b) = len (x ⊓ anchor b) := by
  obtain ⟨c, _, hc, -⟩ := hx.bounded
  let a := min b c
  have ha : anchor a ≤ x := (anchor_mono (min_le_right ..)).trans hc
  let f := fun t => len (laminate S x ⊓ anchor t)
  let g := fun t => len (x ⊓ anchor t)
  let v := fun t => len (cut x t)
  have hab : a ≤ b := min_le_left ..
  have e : f b - f a = g b - g a :=
    le_antisymm
      (increments_le_of_sandwich v (fun _ _ h => (hx.increment h).2)
        (fun _ _ h => (flag_increment x h).1) hab)
      (increments_le_of_sandwich v (fun _ _ h => (flag_increment x h).2)
        (fun _ _ h => (hx.increment h).1) hab)
  dsimp only [f, g] at e
  rw [inf_eq_right.mpr ha, inf_eq_right.mpr (hx.anchor_le ha),
    len_anchor, len_anchor, rate_F, hx.spec.rate] at e
  exact sub_left_inj.mp e

lemma ValidLaminate.len (hx : ValidLaminate S P x) : len (laminate S x) = len x := by
  obtain ⟨_, b, -, hb⟩ := hx.bounded
  simpa only [inf_eq_left.mpr hb, inf_eq_left.mpr (hx.le_anchor hb)] using hx.len_inf_anchor b

/-! ### Induction via shifted finite joins -/

/-- To prove a closed downward property of the lattice, if stable under
finite nonempty suprema, it suffices to check one tile at each level (left
endpoint as low as needed). Closedness is needed only for scalar shifts,
and only at the lattice itself. -/
lemma ValidLaminate.induct_le (hx : ValidLaminate S P x) (hb : x ≤ anchor b)
    (Q : X → Prop) (down : ∀ {z w}, z ≤ w → Q w → Q z)
    (join : ∀ {z w}, Q z → Q w → Q (z ⊔ w))
    (close : (∀ ε > 0, Q (AR.shift (laminate S x) (-ε))) → Q (laminate S x))
    (step : ∀ s ≤ b, ∃ a, Q (tile S a s (cut x s))) :
    Q (laminate S x) := by
  have hi (s : ℝ) (hs : b < s) (l : ℝ) :
      tile S l s (cut x s) ≤ tile S l b (cut x b) := by
    rw [le_anchor_iff.mp hb s hs, hx.spec.tile_bot]
    exact hx.spec.anchor_le_tile (hx.good b) ..
  have step' (s : ℝ) : ∃ a, Q (tile S a s (cut x s)) := by
    rcases le_or_gt s b with h | h
    · exact step s h
    obtain ⟨l, hl⟩ := step b le_rfl
    exact ⟨l, down (hi s h _) hl⟩
  apply close
  intro ε hε
  obtain ⟨c, _, hc, -⟩ := hx.bounded
  have aux (n : ℕ) :
      ∃ w, Q w ∧ ∀ s ≤ c + n * ε, ∃ l, tile S l s (cut x s) ≤ AR.shift w ε := by
    induction n with
    | zero =>
      rw [Nat.cast_zero, zero_mul, add_zero]
      obtain ⟨l, h⟩ := step' c
      refine ⟨_, h, fun s hs => ⟨l, ?_⟩⟩
      exact (hx.spec.tile_mono (hx.good s) (hx.good c) le_rfl hs
        (le_top.trans (anchor_le_iff.mp hc).ge)).trans (le_shift _ hε.le)
    | succ n ih =>
      rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc]
      obtain ⟨w, hw, ih'⟩ := ih
      let t := c + n * ε
      obtain ⟨l, h⟩ := step' t
      refine ⟨_, join hw h, ?_⟩
      intro s hs
      rw [shift_sup]
      rcases le_total s t with hst | hts
      · obtain ⟨m, hm⟩ := ih' s hst
        exact ⟨m, hm.trans le_sup_left⟩
      refine ⟨l + ε, le_sup_of_le_right ?_⟩
      rw [shift_tile]
      exact hx.spec.tile_mono (hx.good s) (hx.good t) le_rfl hs (antitone_cut x hts)
  obtain ⟨n, hn⟩ := exists_nat_gt ((b - c) / ε)
  have hb' : b ≤ c + n * ε := sub_le_iff_le_add'.mp ((div_lt_iff₀ hε).mp hn).le
  obtain ⟨w, hw, hw'⟩ := aux n
  refine down ?_ hw
  rw [← le_shift_iff, hx.le_iff]
  intro s
  rcases le_or_gt s b with h | h
  · exact hw' s (h.trans hb')
  obtain ⟨l, hl⟩ := hw' b hb'
  exact ⟨l, (hi s h l).trans hl⟩

lemma ValidLaminate.induct (hx : ValidLaminate S P x)
    (Q : X → Prop) (down : ∀ {z w}, z ≤ w → Q w → Q z)
    (join : ∀ {z w}, Q z → Q w → Q (z ⊔ w))
    (close : (∀ ε > 0, Q (AR.shift (laminate S x) (-ε))) → Q (laminate S x))
    (step : ∀ s, ∃ a, Q (tile S a s (cut x s))) :
    Q (laminate S x) := by
  obtain ⟨_, _, -, hb⟩ := hx.bounded
  exact hx.induct_le hb Q down join close fun s _ => step s

lemma ValidLaminate.gap_le (hx : ValidLaminate S P x) (hy : ValidLaminate S P y)
    (hxy : ValidLaminate S P (x ⊓ y)) :
    gap (laminate S x) (laminate S y) ≤ gap x y := by
  rw [gap, gap, hx.len, ← hxy.len]
  exact sub_le_sub_left (len_mono (le_inf (hxy.mono hx inf_le_left)
    (hxy.mono hy inf_le_right))) _

end OAI.NumberTheory.HeckeWeil.AR

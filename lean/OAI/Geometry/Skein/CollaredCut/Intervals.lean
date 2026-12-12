import OAI.Geometry.Skein.CollaredCut.LabeledCuts
import OAI.Geometry.Skein.SeamGrammar.CollarProfiles

/-!
Cut levels divide a collar into ordered intervals. Points away from the cuts belong to a unique
interval, compatibly with refinement.
-/

/-! ## Interval profiles on scales -/

namespace OAI.Geometry.Skein.CollaredCut

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing
open SeamGrammar
open Set Function Filter

@[ext]
structure CutInterval where
  a : ℝ
  b : ℝ
  lo : -1 ≤ a
  lt : a < b
  hi : b ≤ 1

namespace CutInterval
variable (k : CutInterval)

def full : CutInterval :=
  ⟨-1, 1, le_rfl, by norm_num, le_rfl⟩

def left (y : Band) : CutInterval :=
  ⟨-1, y.val, le_rfl, y.prop.1, y.prop.2.le⟩

def right (x : Band) : CutInterval :=
  ⟨x.val, 1, x.prop.1.le, x.prop.2, le_rfl⟩

def mid (x y : Band) (h : x < y) : CutInterval :=
  ⟨x.val, y.val, x.prop.1.le, h, y.prop.2.le⟩

instance : PartialOrder CutInterval where
  le h k := k.a ≤ h.a ∧ h.b ≤ k.b
  le_refl _ := ⟨le_rfl, le_rfl⟩
  le_trans _ _ _ h k := ⟨k.1.trans h.1, h.2.trans k.2⟩
  le_antisymm _ _ h k := CutInterval.ext (le_antisymm k.1 h.1) (le_antisymm h.2 k.2)

def region : Set Band := {x | x.val ∈ Ioo k.a k.b}

def lip : Bool → ℝ | false => k.a | true => k.b

/-- Width for anchor germ ratios (not interval length). -/
def width : ℝ :=
  if (k.a = -1 ↔ k.b = 1) then 1 else 1 / 2

lemma width_pos : 0 < k.width := by
  unfold width
  split <;> norm_num

lemma width_full : full.width = 1 := ite_eq_left (by simp [full])

lemma width_left (y : Band) : (left y).width = 1 / 2 :=
  ite_eq_right fun h => y.prop.2.ne (h.mp rfl)

lemma width_right (x : Band) : (right x).width = 1 / 2 :=
  ite_eq_right fun h => x.prop.1.ne' (h.mpr rfl)

lemma width_mid (x y : Band) (h : x < y) : (mid x y h).width = 1 :=
  ite_eq_left (iff_of_false x.prop.1.ne' y.prop.2.ne)

private lemma exists_strip :
    ∃ p : CollarProfile,
      (∀ d, p.AffineAtEnd d (k.lip d) k.width) ∧
      (k.b - k.a = 2 * k.width → ∀ x, p x = k.a + k.width * (x + 1)) := by
  by_cases h : k.b - k.a = 2 * k.width
  · let f := Manifold.Collars.IncreasingDiffeo.affine k.width (k.a + k.width) k.width_pos
    have hl : f (-1) = k.a := by dsimp [f, Manifold.Collars.IncreasingDiffeo.affine]; ring
    have hr : f 1 = k.b := by dsimp [f, Manifold.Collars.IncreasingDiffeo.affine]; linarith
    refine ⟨⟨f, by rw [hl]; exact k.lo, by rw [hr]; exact k.hi⟩, ?_, ?_⟩
    · intro d
      refine Eventually.of_forall fun x => ?_
      change k.width * x + (k.a + k.width) - k.lip d = _
      cases d <;> dsimp [lip, endpoint] <;> linarith
    · intro _ x
      change k.width * x + (k.a + k.width) = _
      ring
  obtain ⟨p, hl, hr⟩ :=
    CollarProfile.exists_affineAtEnd k.lo k.lt k.hi k.width_pos k.width_pos
  exact ⟨p, by rintro (_|_); exact hl; exact hr, fun h' => (h h').elim⟩

def strip : CollarProfile := (exists_strip k).choose

lemma strip_at_endpoint (d : Bool) : k.strip.AffineAtEnd d (k.lip d) k.width :=
  (exists_strip k).choose_spec.1 d

lemma strip_neg_one : k.strip (-1) = k.a := (k.strip_at_endpoint false).endpoint_eq

lemma strip_one : k.strip 1 = k.b := (k.strip_at_endpoint true).endpoint_eq

lemma range_belt : range k.strip.bandMap = k.region := by
  rw [CollarProfile.range_bandMap, strip_neg_one, strip_one]
  rfl

lemma strip_affine (h : k.b - k.a = 2 * k.width) (x) :
    k.strip x = k.a + k.width * (x + 1) :=
  (exists_strip k).choose_spec.2 h x

lemma strip_full : full.strip = 1 := by
  ext x
  rw [CollarProfile.one_apply, strip_affine, width_full]
  · change (-1 : ℝ) + _ = x
    ring
  · rw [width_full]
    norm_num [full]

variable {k} {l m : CutInterval}

private lemma exists_sub (h : k ≤ l) : ∃ p, l.strip * p = k.strip :=
  CollarProfile.factor (by rw [strip_neg_one, strip_neg_one]; exact h.1)
    (by rw [strip_one, strip_one]; exact h.2)

/-- Parametrization in another span. -/
def sub (h : k ≤ l) : CollarProfile := (exists_sub h).choose

lemma strip_sub (h : k ≤ l) : l.strip * sub h = k.strip :=
  (exists_sub h).choose_spec

lemma sub_eq (h : k ≤ l) (p : CollarProfile) (hp : l.strip * p = k.strip) :
    sub h = p := by
  ext x
  apply l.strip.inj
  rw [← CollarProfile.mul_apply, ← CollarProfile.mul_apply, strip_sub, hp]

lemma sub_before (h : k ≤ m) (i : l ≤ m) :
    (sub h).Before (sub i) ↔ k.b ≤ l.a := by
  unfold CollarProfile.Before
  rw [← m.strip.strict.le_iff_le, ← CollarProfile.mul_apply, ← CollarProfile.mul_apply,
    strip_sub, strip_sub, strip_one, strip_neg_one]

lemma sub_fixesEnd (h : k ≤ l) (d : Bool) (hd : k.lip d = l.lip d) :
    (sub h).FixesEnd d (k.width / l.width) := by
  refine CollarProfile.FixesEnd.of_mul (l.strip_at_endpoint d) ?_ l.width_pos.ne'
  rw [strip_sub, mul_div_cancel₀ _ l.width_pos.ne', ← hd]
  exact k.strip_at_endpoint d

lemma sub_fixesEnd_anchor (h : k ≤ l) (d : Bool) (hd : k.lip d = endpoint d) :
    (sub h).FixesEnd d (k.width / l.width) := by
  apply sub_fixesEnd
  cases d
  · exact le_antisymm (hd.le.trans l.lo) h.1
  · exact le_antisymm h.2 (l.hi.trans hd.ge)

end CutInterval

namespace CutScale

abbrev GapIndex (s : CutScale) := Fin (s.n + 2)

abbrev first (s : CutScale) : s.GapIndex := 0

abbrev last (s : CutScale) : s.GapIndex := Fin.last _

abbrev middle (s : CutScale) (i : s.Gap) : s.GapIndex := i.castSucc.succ

@[elab_as_elim]
lemma cases_gapIndex (s : CutScale) {motive : s.GapIndex → Prop}
    (first : motive s.first) (last : motive s.last)
    (middle : ∀ i, motive (s.middle i)) (j : s.GapIndex) :
    motive j := by
  cases j using Fin.cases with
  | zero => exact first
  | succ i =>
    cases i using Fin.lastCases with
    | last => exact last
    | cast i => exact middle i

variable (s : CutScale)

def cutInterval : s.GapIndex → CutInterval :=
  Fin.cases (.left (s.height 0)) (Fin.lastCases (.right (s.height s.top))
    (fun i => .mid (s.height i.castSucc) (s.height i.succ)
      (s.rising i.castSucc_lt_succ)))

lemma cutInterval_first : s.cutInterval s.first = .left (s.height 0) := rfl

lemma cutInterval_last : s.cutInterval s.last = .right (s.height s.top) := by
  change s.cutInterval (Fin.succ (Fin.last s.n)) = _
  rw [cutInterval, Fin.cases_succ, Fin.lastCases_last]

lemma cutInterval_middle (i : s.Gap) :
    s.cutInterval (s.middle i) =
      .mid (s.height i.castSucc) (s.height i.succ) (s.rising i.castSucc_lt_succ) := by
  rw [middle, cutInterval, Fin.cases_succ, Fin.lastCases_castSucc]

lemma cutInterval_cast (i : s.Pos) : (s.cutInterval i.castSucc).b = (s.height i).val := by
  cases i using Fin.cases with
  | zero => rfl
  | succ i =>
    change (s.cutInterval (s.middle i)).b = _
    rw [cutInterval_middle]
    rfl

lemma cutInterval_succ (i : s.Pos) : (s.cutInterval i.succ).a = (s.height i).val := by
  cases i using Fin.lastCases with
  | last =>
    change (s.cutInterval s.last).a = _
    rw [cutInterval_last]
    rfl
  | cast i =>
    change (s.cutInterval (s.middle i)).a = _
    rw [cutInterval_middle]
    rfl

lemma cutInterval_order {i j : s.GapIndex} (h : i < j) :
    (s.cutInterval i).b ≤ (s.cutInterval j).a := by
  cases i using Fin.lastCases with
  | last => exact (h.not_ge (Fin.le_last j)).elim
  | cast i =>
    cases j using Fin.cases with
    | zero => exact (h.not_ge (Fin.zero_le _)).elim
    | succ j =>
      rw [cutInterval_cast, cutInterval_succ]
      exact s.rising.monotone (show i ≤ j from Nat.le_of_lt_succ h)

lemma cutInterval_b_mono : Monotone fun i => (s.cutInterval i).b := by
  intro i j h
  rcases h.eq_or_lt with rfl | h
  · exact le_rfl
  exact (s.cutInterval_order h).trans (s.cutInterval j).lt.le

lemma labeledScale_outside (i : s.Pos) (j : s.GapIndex) :
    (s.height i).val ≤ (s.cutInterval j).a ∨ (s.cutInterval j).b ≤ (s.height i).val := by
  rcases lt_or_ge i.castSucc j with h|h
  · exact .inl (by rw [← cutInterval_cast]; exact s.cutInterval_order h)
  · exact .inr (by rw [← cutInterval_cast]; exact s.cutInterval_b_mono h)

lemma avoids_labeledScale (i : s.Pos) (j : s.GapIndex) :
    s.height i ∉ (s.cutInterval j).region :=
  fun h => (s.labeledScale_outside i j).elim h.1.not_ge h.2.not_ge

lemma exists_mem_region (x : Band) :
    (∃ j, x ∈ (s.cutInterval j).region) ↔ x ∉ range s.height := by
  constructor
  · rintro ⟨j, hx⟩ ⟨i, rfl⟩
    exact s.avoids_labeledScale i j hx
  intro hx
  by_contra hn
  have hit (j : s.GapIndex) : (s.cutInterval j).b ≤ x.val := by
    induction j using Fin.induction with
    | zero => exact le_of_not_gt fun h => hn ⟨0, x.prop.1, h⟩
    | succ i ih =>
      rw [cutInterval_cast] at ih
      have h := lt_of_le_of_ne ih (fun e => hx ⟨i, Subtype.ext e⟩)
      exact le_of_not_gt fun hh => hn ⟨i.succ, by rw [cutInterval_succ]; exact h, hh⟩
  have h := hit s.last
  rw [cutInterval_last] at h
  exact x.prop.2.not_ge h

lemma region_unique {x : Band} {i j : s.GapIndex}
    (hi : x ∈ (s.cutInterval i).region) (hj : x ∈ (s.cutInterval j).region) :
    i = j := by
  rcases lt_trichotomy i j with h|h|h
  · exact ((s.cutInterval_order h).not_gt (hj.1.trans hi.2)).elim
  · exact h
  · exact ((s.cutInterval_order h).not_gt (hi.1.trans hj.2)).elim

end CutScale

end

end OAI.Geometry.Skein.CollaredCut

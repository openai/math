module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.RibbonBasic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Aster.CanSwitch


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P4.Ribbon
open P3.Stars P2

/-- Restriction from `X` to `Y`, with fixed root and no coefficient change. -/
structure Restrict (X Y : Ribbon) : Prop where
  star : X.star ≤ Y.star
  root : X.star.root = Y.star.root
  coeff : X.coeff = Y.coeff
  base : X.base ≤ Y.base

variable (X : Ribbon) (x y : Wrd Unit)

/-- Retag a ribbon. -/
@[instance_reducible]
def tag (X : Ribbon) (x : Wrd Unit) : Ribbon :=
  { X with coeff := x }

/-- Primary coefficient ribbon at (physical) cutoff **exp** `c`. -/
abbrev prim (X : Ribbon) (A : Primary) (c : ℝ) : Ribbon :=
  X.tag (.ins (.plus A) () c)

@[simp] lemma star_tag : (X.tag x).star = X.star := rfl
@[simp] lemma base_tag : (X.tag x).base = X.base := rfl
@[simp] lemma coeff_tag : (X.tag x).coeff = x := rfl
@[simp] lemma scale_tag : (X.tag x).scale = X.scale := rfl
@[simp] lemma width_tag : (X.tag x).width = X.width := rfl
@[simp] lemma leaves_tag : (X.tag x).leaves = X.leaves := rfl
@[simp] lemma live_tag : (X.tag x).live = X.live := rfl
@[simp] lemma support_tag : (X.tag x).support = X.support := rfl

@[simp] lemma tag_self : X.tag X.coeff = X := rfl
@[simp] lemma tag_tag : (X.tag x).tag y = X.tag y := rfl

lemma keep_tag (s : Set ℝ) : (X.tag x).keep s = (X.keep s).tag x := rfl

variable {d : Pole} {s : Set ℝ} {X Y Z : Ribbon}

lemma Good.tag (h : X.Good d s) (x : Wrd Unit) : (X.tag x).Good d s := h.coeff x

@[simp] lemma good_tag : (X.tag x).Good d s ↔ X.Good d s :=
  ⟨fun h => h.tag X.coeff, fun h => h.tag x⟩

@[simp] lemma passive_tag : (X.tag x).Passive ↔ X.Passive := Iff.rfl
@[simp] lemma critical_tag : (X.tag x).Critical ↔ X.Critical := Iff.rfl

namespace Restrict

@[refl, simp]
lemma refl (X) : Restrict X X := ⟨le_rfl, rfl, rfl, le_rfl⟩

lemma trans (h : Restrict X Y) (k : Restrict Y Z) : Restrict X Z :=
  ⟨h.star.trans k.star, h.root.trans k.root, h.coeff.trans k.coeff, h.base.trans k.base⟩

instance : Trans Restrict Restrict Restrict := ⟨Restrict.trans⟩

lemma word (h : Restrict X Y) : X.word = Y.word := by
  rw [Ribbon.word, Ribbon.word, h.coeff, h.root]

lemma leaves (h : Restrict X Y) : X.leaves ⊆ Y.leaves := by
  rw [Finset.subset_iff]
  simp only [mem_leaves, Aster.Leaf, h.root, and_imp]
  exact fun i hi hne => ⟨h.star.1 hi, hne⟩

lemma tag (h : Restrict X Y) (x : Wrd Unit) : Restrict (X.tag x) (Y.tag x) :=
  ⟨h.star, h.root, rfl, h.base⟩

lemma keep (X) (s) : Restrict (X.keep s) X :=
  ⟨X.keep_le s, rfl, rfl, le_rfl⟩

lemma keep_mono (X : Ribbon) {s t : Set ℝ} (h : s ⊆ t) : Restrict (X.keep s) (X.keep t) :=
  ⟨X.keep_star_mono h, rfl, rfl, le_rfl⟩

end Restrict

end BSD.P4.Ribbon

namespace BSD

open P3.Stars P2

namespace P4.Spoke

/-- Maximum thickness, ROOT units. For valid profiles. -/
def height (w : Spoke) : ℝ := sSup {x | ∃ g t, x = Real.exp t * w g t}

/-- Cutoff condition for switching the coefficient from leaf to root
over `w`, at respective physical cutoffs exp `x`, exp `y`. -/
def CanSwitch (w : Spoke) (x y : ℝ) : Prop :=
  ∀ g t, 0 < w g t → Real.exp t * w g t ≤ Real.exp y ∧ x + t ≤ y

/-- Reverse cutoff condition, taking `x` at root to `y` at leaf. -/
def CanReverse (w : Spoke) (x y : ℝ) : Prop :=
  ∀ g t, 0 < w g t → w g t ≤ Real.exp y ∧ x - t ≤ y

@[simp] lemma canSwitch_zero (x y : ℝ) : CanSwitch 0 x y := by
  simp [CanSwitch]

variable {w w' : Spoke} {x y x' y' : ℝ}

lemma CanSwitch.mono (h : CanSwitch w x y) (hx : x' ≤ x) (hy : y ≤ y') :
    CanSwitch w x' y' := by
  intro g t p
  obtain ⟨a,b⟩ := h g t p
  exact ⟨a.trans (Real.exp_le_exp.mpr hy), by linarith⟩

lemma CanSwitch.shrink (h : CanSwitch w x y) (hw : w' ≤ w) :
    CanSwitch w' x y := by

  intro g t p
  obtain ⟨a,b⟩ := h g t (p.trans_le (hw g t))
  exact ⟨(mul_le_mul_of_nonneg_left (hw g t) (Real.exp_pos _).le).trans a,b⟩

lemma CanReverse.shrink (h : CanReverse w x y) (hw : w' ≤ w) :
    CanReverse w' x y := by
  intro g t p
  obtain ⟨a,b⟩ := h g t (p.trans_le (hw g t))
  exact ⟨(hw g t).trans a,b⟩

lemma height_le {H : ℝ} (h : ∀ g t, Real.exp t * w g t ≤ H) : w.height ≤ H := by
  apply csSup_le
  · exact ⟨_,1,0,rfl⟩
  rintro _ ⟨g,t,rfl⟩
  exact h g t

lemma height_le_of_positive {H : ℝ} (nn : 0 ≤ H)
    (h : ∀ g t, 0 < w g t → Real.exp t * w g t ≤ H) : w.height ≤ H := by
  apply height_le
  intro g t
  rcases ((w g).nonneg t).eq_or_lt with e|p
  · simpa [← e] using nn
  exact h g t p

lemma Valid.le_height (h : w.Valid) (g t) : Real.exp t * w g t ≤ w.height := by
  obtain ⟨C,b⟩ := h.bound
  refine le_csSup ?_ ⟨_,_,rfl⟩
  refine ⟨max 0 (Real.exp w.hi * C), ?_⟩
  rintro _ ⟨a,s,rfl⟩
  rcases ((w a).nonneg s).eq_or_lt with e|p
  · simp [← e]

  exact le_max_of_le_right <| mul_le_mul
    (Real.exp_le_exp.mpr (h.times_subset ⟨a,p⟩).2)
    (le_of_abs_le (b a s)) p.le (Real.exp_pos _).le

lemma Valid.height_nonneg (h : w.Valid) : 0 ≤ w.height :=
  le_trans (mul_nonneg (Real.exp_pos _).le ((w 1).nonneg 0)) (h.le_height _ _)

@[simp] lemma height_zero : height 0 = 0 :=
  le_antisymm (height_le (by simp)) valid_zero.height_nonneg

lemma CanSwitch.height_le (h : CanSwitch w x y) : w.height ≤ Real.exp y :=
  height_le_of_positive (Real.exp_pos _).le fun g t p => (h g t p).1

lemma Valid.canSwitch (h : w.Valid)
    (h₁ : w.height ≤ Real.exp y) (h₂ : x + w.hi ≤ y) : CanSwitch w x y :=
  fun g _ p => ⟨(h.le_height ..).trans h₁,
    (add_le_add le_rfl (h.times_subset ⟨g,p⟩).2).trans h₂⟩

lemma Valid.switch_eventually (h : w.Valid) (x : ℝ) :
    ∀ᶠ y in Filter.atTop, CanSwitch w x y := by
  filter_upwards [Real.tendsto_exp_atTop.eventually (Filter.eventually_ge_atTop w.height),
    Filter.eventually_ge_atTop (x + w.hi)]
  exact fun y h₁ h₂ => h.canSwitch h₁ h₂

lemma CanSwitch.le_hi (h : CanSwitch w x y) (hw : w ≠ 0) : x + w.hi ≤ y := by
  suffices w.hi ≤ y - x by linarith
  apply csSup_le (times_nonempty.mpr hw)
  rintro t ⟨g,p⟩
  linarith [(h g t p).2]

end P4.Spoke

namespace P3.Stars.Aster

variable {ι : Type} {x y : ℝ}

variable {A B : Aster ι GQ}

lemma CanSwitch.spoke (h : A.CanSwitch B x y) (ne : A.root ≠ B.root) :
    (B.spoke A.root).CanSwitch x y := h.move ne

lemma canSwitch_move (ne : A.root ≠ B.root) (h : (B.spoke A.root).CanSwitch x y) :
    A.CanSwitch B x y :=
  ⟨fun e => (ne e).elim, fun _ => h⟩

lemma Arithmetic.switch_eventually (h : B.Arithmetic) (hab : A ≤ B) (x : ℝ) :
    ∀ᶠ y in Filter.atTop, A.CanSwitch B x y := by
  by_cases e : A.root = B.root
  · exact (Filter.eventually_ge_atTop x).mono fun _ h => canSwitch_same e h
  exact ((h _ ⟨hab.1 A.root_mem,e⟩).switch_eventually x).mono fun _ h => canSwitch_move e h

@[simp] lemma canSwitch_uniform (A B : Aster ι Unit) :
    A.uniform.CanSwitch B.uniform x y ↔ A.CanSwitch B x y :=
  ⟨fun h => ⟨h.same, fun n _ => h.move n 1⟩,
    fun h => ⟨h.same, fun n _ => h.move n ()⟩⟩

end P3.Stars.Aster

namespace P4.Ribbon

/-- Shift active leaf widths (only) using pins at a single rational place. -/
structure Reset (X Y : Ribbon) (v : Place ℚ) : Prop where
  star : X.star = Y.star
  coeff : X.coeff = Y.coeff
  fixed : ∀ i, i ∉ X.leaves → X.base i = Y.base i
  shift : ∀ i, Y.base i = X.base i + (Y.width i - X.width i) • Pole.atBase v

namespace Reset

variable {X Y Z : Ribbon} {v : Place ℚ}

lemma tag (h : Reset X Y v) (x) : Reset (X.tag x) (Y.tag x) v :=
  ⟨h.star,rfl,h.fixed,h.shift⟩

lemma leaves (h : Reset X Y v) : X.leaves = Y.leaves := by
  rw [Ribbon.leaves, Ribbon.leaves, h.star]

lemma word (h : Reset X Y v) : X.word = Y.word := by
  rw [Ribbon.word, Ribbon.word, h.coeff, h.star]

@[simp] lemma refl (X v) : Reset X X v := ⟨rfl,rfl,by simp,by simp⟩

lemma symm (h : Reset X Y v) : Reset Y X v := by
  refine ⟨h.star.symm,h.coeff.symm,fun i hi => (h.fixed i (h.leaves.symm ▸ hi)).symm,?_⟩
  intro i
  rw [h.shift, add_assoc, ← add_smul]
  simp

lemma trans (h : Reset X Y v) (k : Reset Y Z v) : Reset X Z v := by
  refine ⟨h.star.trans k.star,h.coeff.trans k.coeff,
    fun i hi => (h.fixed i hi).trans (k.fixed i (h.leaves ▸ hi)), ?_⟩
  intro i
  rw [k.shift,h.shift,add_assoc,← add_smul, add_comm (_ - _), sub_add_sub_cancel]

end Reset
end P4.Ribbon
end BSD

end OAI.NumberTheory.BirchSwinnertonDyer

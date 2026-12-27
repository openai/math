module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.RibbonBasic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PolesWidth

/-! Changing leaf widths at one place. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon

open P2

/-- Every active leaf has width strictly above its mass. -/
def Fat (r : Ribbon) : Prop :=
  ∀ i ∈ r.leaves, (r.star.spoke i).mass < r.width i

lemma Fat.keep {r : Ribbon} (h : r.Fat) (s : Set ℝ) : (r.keep s).Fat :=
  fun i hi => h i (r.leaves_keep _ hi)

lemma Fat.passive {r : Ribbon} {d s} (h : r.Fat) (g : r.Good d s) : r.Passive :=
  g.passive fun i hi => (Spoke.mass_nonneg _).trans (h i hi).le

variable (r : Ribbon) (v : Place ℚ)

/-- Reset all widths (may also be used on non-leaves) at v. -/
@[instance_reducible]
def reset (b : ℝ → ℝ) : Ribbon :=
  { r with base := fun i => r.base i + (b i - r.width i) • Pole.atBase v }

section

variable (b c : ℝ → ℝ) {i : ℝ}

lemma base_reset (i) : (r.reset v b).base i =
    r.base i + (b i - r.width i) • Pole.atBase v := rfl

@[simp] lemma width_reset : (r.reset v b).width = b := by
  ext i
  simp [width, base_reset]

@[simp] lemma star_reset : (r.reset v b).star = r.star := rfl
@[simp] lemma leaves_reset : (r.reset v b).leaves = r.leaves := rfl
@[simp] lemma coeff_reset : (r.reset v b).coeff = r.coeff := rfl
@[simp] lemma word_reset : (r.reset v b).word = r.word := rfl
@[simp] lemma scale_reset : (r.reset v b).scale = r.scale := rfl

lemma reset_of_eq (hb : b i = r.width i) : (r.reset v b).base i = r.base i := by
  simp [base_reset,hb]

@[simp] lemma reset_width : r.reset v r.width = r :=
  Ribbon.ext rfl (funext fun _ => r.reset_of_eq _ _ rfl) rfl rfl

@[simp] lemma reset_reset : (r.reset v b).reset v c = r.reset v c := by
  refine Ribbon.ext rfl (funext fun i => ?_) rfl rfl
  rw [base_reset, base_reset, base_reset, width_reset, add_assoc, ← add_smul]
  congr 2
  ring

lemma keep_reset (s) : (r.reset v b).keep s = (r.keep s).reset v b := rfl

variable {r} {d : Pole} {s : Set ℝ}

lemma live_reset (d) (hb : ∀ i, i ∉ r.star.face → b i = r.width i) :
    (r.reset v b).live d = r.live d := by
  ext i
  simp only [mem_live, star_reset]
  by_cases e : i ∈ r.star.face
  · simp [e]
  · rw [reset_of_eq _ _ _ (hb i e)]

lemma Good.reset (g : r.Good d s) (hb : ∀ i, i ∉ r.star.face → b i = r.width i) :
    (r.reset v b).Good d s :=
  g.of_base fun i e => reset_of_eq _ _ _ (hb i e)

end

/-- Width function adjusting every leaf to critical width (=mass). -/
def target (i : ℝ) : ℝ := if i ∈ r.leaves then (r.star.spoke i).mass else r.width i

/-- Width function raising thin and marginal leaves, at least scale above mass. -/
def raised (i : ℝ) : ℝ :=
  if i ∈ r.leaves then max (r.width i) ((r.star.spoke i).mass + r.scale)
  else r.width i

/-- Adjust all leaves to critical. -/
@[simp] abbrev adjust := r.reset v r.target

/-- Raise to be at least scale above mass. -/
@[simp] abbrev raise := r.reset v r.raised

variable {i : ℝ} {d : Pole} {s : Set ℝ}

lemma target_leaf (h : i ∈ r.leaves) : r.target i = (r.star.spoke i).mass :=
  _root_.ite_eq_left h

lemma target_off (h : i ∉ r.leaves) : r.target i = r.width i :=
  _root_.ite_eq_right h

lemma target_outside (i) (h : i ∉ r.star.face) : r.target i = r.width i :=
  r.target_off (fun hi => h ((r.mem_leaves).mp hi).1)

@[simp] lemma target_root : r.target r.star.root = r.width r.star.root :=
  r.target_off (fun hi => ((r.mem_leaves).mp hi).2 rfl)

lemma Good.adjust {r : Ribbon} (g : r.Good d s) : (r.adjust v).Good d s :=
  g.reset v _ r.target_outside

lemma raised_leaf (h : i ∈ r.leaves) : r.raised i = max (r.width i) ((r.star.spoke i).mass + r.scale) :=
  _root_.ite_eq_left h

lemma raised_off (h : i ∉ r.leaves) : r.raised i = r.width i :=
  _root_.ite_eq_right h

lemma raised_outside (i) (h : i ∉ r.star.face) : r.raised i = r.width i :=
  r.raised_off (fun hi => h ((r.mem_leaves).mp hi).1)

@[simp] lemma raised_root : r.raised r.star.root = r.width r.star.root :=
  r.raised_off (fun hi => ((r.mem_leaves).mp hi).2 rfl)

lemma Good.raise {r : Ribbon} (g : r.Good d s) : (r.raise v).Good d s :=
  g.reset v _ r.raised_outside

lemma critical_adjust : (r.adjust v).Critical := by
  intro i hi
  rw [adjust, width_reset]
  exact r.target_leaf hi

lemma Critical.target {r : Ribbon} (h : r.Critical) : r.target = r.width := by
  ext i
  by_cases hi : i ∈ r.leaves
  · rw [h i hi, target_leaf _ hi]
  · exact r.target_off hi

lemma Critical.adjust {r : Ribbon} (h : r.Critical) : r.adjust v = r := by
  rw [Ribbon.adjust, h.target, reset_width]

lemma le_raised : r.width ≤ r.raised := by
  intro i; unfold raised; split
  · exact le_max_left ..
  exact le_refl _

lemma gap_raised (h : i ∈ r.leaves) : r.scale ≤ r.raised i - (r.star.spoke i).mass := by
  rw [r.raised_leaf h, le_sub_iff_add_le, add_comm]
  exact le_max_right ..

lemma Good.fat_raise {r : Ribbon} (g : r.Good d s) : (r.raise v).Fat := by
  intro i hi
  rw [Ribbon.raise, width_reset]
  exact sub_pos.mp (g.pos.trans_le (r.gap_raised hi))

lemma le_reset {b} (h : r.width ≤ b) : r.base ≤ (r.reset v b).base := by
  intro i
  rw [base_reset]
  exact le_add_of_nonneg_right (smul_nonneg (sub_nonneg.mpr (h i)) (Pole.atBase_nonneg _))

lemma le_raise : r.base ≤ (r.raise v).base := r.le_reset _ r.le_raised

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon

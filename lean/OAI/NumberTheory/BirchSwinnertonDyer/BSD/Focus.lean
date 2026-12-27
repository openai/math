module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.TimeClip
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Window.Plateau

/-!
# Focusing star windows

Clip in a ball (for the time differences) at arbitrary precision.
Frequently used for locality on retained variables.
Works also for non-Galois tests.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD

open P2 P3.Stars P4 P4.Time

namespace P3.Stars

namespace Window

/-- Clip to within `ε/2` of a center value, unchanged within `ε/4`. -/
def focus (w : Window) (a ε : ℝ) : Window :=
  w * plateau (a - ε/4) (a + ε/4) (ε/4)

lemma focus_le (w : Window) (a ε : ℝ) : w.focus a ε ≤ w :=
  fun _ => mul_le_of_le_one_right (w.nonneg _) (plateau_le_one ..)

variable {a ε s : ℝ}

lemma focus_pos (w : Window) (hε : 0 < ε) (h : 0 < w.focus a ε s) :
    |s - a| < ε / 2 := by
  simp only [focus, mul_apply] at h
  obtain ⟨l, r⟩ := (plateau_pos (by positivity)).mp
    (pos_of_mul_pos_right h (w.nonneg _))
  rw [abs_lt]
  constructor <;> linarith

lemma focus_eq (w : Window) (h : |s - a| < ε / 4) :
    w.focus a ε s = w s := by
  obtain ⟨l, r⟩ := abs_lt.mp h
  rw [focus, mul_apply, plateau_one, mul_one]
  · exact (abs_nonneg _).trans_lt h
  · constructor <;> linarith

end Window

variable {ι G : Type}
namespace Aster

variable (A : Aster ι G) (I : Finset ι) (x : ι → ℝ) (ε : ℝ)

open Classical in
/-- Focus windows on the set `I` of axes. Supported on `ball I x ε`
(when all `I` are face axes) and unchanged on
`ball A.face x (ε/4)`. -/
@[instance_reducible]
def focus (A : Aster ι G) (I : Finset ι) (x : ι → ℝ) (ε : ℝ) : Aster ι G :=
  { A with wind i g :=
      if i ∈ I then (A.wind i g).focus (x i - x A.root) ε else A.wind i g }

@[simp] lemma face_focus : (A.focus I x ε).face = A.face := rfl
@[simp] lemma root_focus : (A.focus I x ε).root = A.root := rfl
@[simp] lemma leaf_focus (i) : (A.focus I x ε).Leaf i ↔ A.Leaf i := Iff.rfl

lemma wind_focus [DecidableEq ι] (i) :
    (A.focus I x ε).wind i =
      if i ∈ I then (fun g => (A.wind i g).focus (x i - x A.root) ε)
      else A.wind i := by
  split <;> simp_all [focus]

lemma wind_focus_le (i) : (A.focus I x ε).wind i ≤ A.wind i := by
  classical
  rw [wind_focus]; split
  · exact fun _ => Window.focus_le _ _ _
  · exact le_rfl

lemma le_focus [Group G] : A ≤ A.focus I x ε :=
  le_root Finset.Subset.rfl rfl (fun _ _ => A.wind_focus_le I x ε _)

lemma wind_focus_palette (p : Palette G) {i} (h : p.good (A.wind i)) :
    p.good ((A.focus I x ε).wind i) := by
  classical
  rw [wind_focus]; split
  · exact p.map h (fun w => w.focus _ _)
  · exact h

variable {ε}

lemma wind_focus_eq {t} (ht : t ∈ ball A.face x (ε/4)) {i} (hi : i ∈ A.face) (g) :
    (A.focus I x ε).wind i g (t i - t A.root) = A.wind i g (t i - t A.root) := by
  classical
  rw [wind_focus]; split
  · exact Window.focus_eq _ (ht _ hi _ A.root_mem)
  · rfl

variable {I}

lemma times_focus (hI : I ⊆ A.face) (hε : 0 < ε) :
    (A.focus I x ε).times ⊆ ball I x ε := by
  classical
  intro t ht i hi j hj
  have w : ∀ i ∈ I, |(t i - t A.root) - (x i - x A.root)| < ε / 2 := by
    intro k hk
    by_cases e : k = A.root
    · simpa [e]
    obtain ⟨g, pos⟩ := ht k ⟨hI hk, e⟩
    rw [wind_focus, _root_.ite_eq_left hk] at pos
    exact Window.focus_pos _ hε pos
  obtain ⟨li, ui⟩ := abs_lt.mp (w i hi)
  obtain ⟨lj, uj⟩ := abs_lt.mp (w j hj)
  rw [abs_lt]
  constructor <;> linarith

variable {A}

lemma focus_le [Group G] {B : Aster ι G} (h : A ≤ B)
    (hs : B.times ⊆ ball A.face x (ε/4)) :
    A.focus I x ε ≤ B := by
  refine ⟨h.1, fun b hb => ⟨(h.2 hb).1, fun i hi => ?_⟩⟩
  rw [root_focus, wind_focus_eq _ _ _ (hs (B.mem_times_of_mem hb)) hi.1]
  exact (h.2 hb).2 i hi

lemma focus_le_focus [Group G] {B : Aster ι G} (h : A ≤ B) (hε : 0 < ε) :
    A.focus A.face x ε ≤ B.focus B.face x (ε/4) :=
  focus_le x (h.trans (B.le_focus _ _ _))
    ((B.times_focus x Finset.Subset.rfl (by positivity)).trans
     (ball_mono h.1 le_rfl))

lemma Arithmetic.focus {A : Aster ι GQ} (h : A.Arithmetic) (I x ε) :
    (A.focus I x ε).Arithmetic :=
  fun _ hi => A.wind_focus_palette I x ε Spoke.palette (h _ hi)

@[simp] lemma uniform_focus (A : Aster ι Unit) (I y r) :
    (A.focus I y r).uniform = A.uniform.focus I y r := rfl

end Aster

namespace Base
variable {b : Base ι G} {A : Aster ι G}

lemma Valid.focus (h : b.Valid A) (I x ε) :
    b.Valid (A.focus I x ε) :=
  ⟨h.1, fun _ => A.wind_focus_palette _ _ _ _ (h.2 _)⟩

lemma Short.focus {ℓ : ℝ} (h : b.Short ℓ A) (I x ε) :
    b.Short ℓ (A.focus I x ε) :=
  ⟨h.1.focus I x ε, fun _ hi => (h.2 _ hi).of_le (A.wind_focus_le _ _ _ _)⟩

end Base

end P3.Stars

namespace P4.Ribbon

variable (r : Ribbon) (I : Finset ℝ) (x : ℝ → ℝ) (ε : ℝ)

/-- Focus star windows on the set `I` of axes. -/
@[instance_reducible]
def focus : Ribbon := { r with star := r.star.focus I x ε }

@[simp] lemma star_focus : (r.focus I x ε).star = r.star.focus I x ε := rfl
@[simp] lemma base_focus : (r.focus I x ε).base = r.base := rfl
@[simp] lemma coeff_focus : (r.focus I x ε).coeff = r.coeff := rfl
@[simp] lemma scale_focus : (r.focus I x ε).scale = r.scale := rfl
@[simp] lemma word_focus : (r.focus I x ε).word = r.word := rfl
@[simp] lemma leaves_focus : (r.focus I x ε).leaves = r.leaves := rfl
@[simp] lemma width_focus : (r.focus I x ε).width = r.width := rfl

lemma shrink_focus : r.Shrink (r.focus I x ε) :=
  ⟨rfl, rfl, rfl, rfl, rfl, fun _ _ => r.star.wind_focus_le I x ε _⟩

lemma clip_focus : r.Clip (r.focus I x ε) (ball r.star.face x (ε/4)) :=
  ⟨r.shrink_focus I x ε, .ball,
    fun _ ht _ hi => r.star.wind_focus_eq I x ht.2 (r.mem_leaves.mp hi).1⟩

variable {I ε}

lemma times_focus (hI : I ⊆ r.star.face) (hε : 0 < ε) :
    (r.focus I x ε).times ⊆ ball I x ε :=
  r.star.times_focus x hI hε

variable {r}

lemma Good.focus {d : Pole} {s : Set ℝ} (h : r.Good d s) (I t ε) :
    (r.focus I t ε).Good d s :=
  (r.shrink_focus I t ε).good h (h.arithmetic.focus I t ε)

lemma Short.focus {ℓ : ℝ} (h : r.Short ℓ) (I t ε) :
    (r.focus I t ε).Short ℓ :=
  h.shrink (r.shrink_focus I t ε)

end P4.Ribbon
end OAI.NumberTheory.BirchSwinnertonDyer.BSD

module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Grid.Kernel

/-!
# Slim twist for a fresh mark
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Grid

open Function Studio
open scoped ENNReal

variable {P S : Type} [AddCommGroup P] [AddCommGroup S]

variable {x y : ℕ} {m : P} {d e : Twist P S}
variable {s : Space P S}

theorem Parallel.width [PartialOrder S] [Turn S] (h : Parallel x d e) {i : ℕ} (hi : i ≠ x) :
    s.bed.w d i = s.bed.w e i := by
  rw [h.eq, Space.w_cut_ne hi]

namespace Space

theorem Null.parallel (he : s.Null e) (h : Parallel x d e) : s.Null d := by
  rw [h.eq]
  exact he.sub_mark

variable [PartialOrder S] [Turn S]

/-- High away from x, no condition on the width there. -/
def Broad (s : Space P S) (x : ℕ) (d : Twist P S) : Prop :=
  s.Null d ∧ ∀ i ≠ x, 0 ≤ s.bed.w d i

theorem High.broad (hd : s.High d) : s.Broad x d := ⟨hd.1, fun i _ ↦ hd.2 i⟩

theorem Broad.parallel (he : s.Broad x e) (h : Parallel x d e) : s.Broad x d :=
  ⟨he.1.parallel h, fun i hi ↦ (h.width hi).symm ▸ he.2 i hi⟩

theorem Broad.high (hd : s.Broad x d) (h : 0 ≤ s.bed.w d x) : s.High d := by
  refine ⟨hd.1, fun i ↦ ?_⟩
  by_cases hi : i = x
  · exact hi.symm ▸ h
  exact hd.2 i hi

variable (s)

def bill (x : ℕ) (d : Twist P S) : ℝ :=
  s.bed.b x + Bills.total (d.2.mapRange s.bed.charges (map_zero _)) x

theorem w_bill :
    s.bed.w d x = s.bill x d + s.bed.pole (d.1 x) := by
  rw [bill, add_assoc, add_comm (Bills.total _ x)]
  rfl

variable {s}

theorem bill_eq (h : ∀ r, x ∈ r.ends → d.2 r = e.2 r) :
    s.bill x d = s.bill x e := by
  refine congrArg (s.bed.b x + ·) (Bills.total_congr fun r hr ↦ ?_)
  simp [h r hr]

variable [Lattice P]

structure Thin (s : Space P S) (x : ℕ) (m : P) (d : Twist P S) : Prop where
  high : s.High d
  width : s.bed.w d x = s.bed.pole m
  fresh : Agree x m d 0

theorem Thin.cut (h : s.Thin x m d) : s.High (d - mark x m) := h.high.cut h.width.ge

theorem Thin.nonneg (h : s.Thin x m d) : 0 ≤ m := h.fresh.off.right

theorem OK.pole_nonneg (ok : s.OK) (hm : 0 ≤ m) : 0 ≤ s.bed.pole m := by
  simpa using ok.bed.pole_mono hm

theorem OK.broad_mono (ok : s.OK) (hd : s.Broad x d) (he : s.Null e) (h : d ≤ e) :
    s.Broad x e :=
  ⟨he, fun i hi ↦ (hd.2 i hi).trans (ok.bed.w_mono h i)⟩

variable (s)

def hire (m : P) (v : ℝ) : P :=
  Classical.epsilon fun a ↦ s.bed.pole a = v ∧ Off |a| m

def slim (x : ℕ) (m : P) (d : Twist P S) : Twist P S :=
  d - mark x (d.1 x - s.hire m (s.bed.pole m - s.bill x d))

variable {s}

theorem slim_par : Parallel x (s.slim x m d) d := .cut

theorem slim_fst : (s.slim x m d).1 x = s.hire m (s.bed.pole m - s.bill x d) := by
  simp [slim]

theorem slim_fst_eq (h : ∀ r, x ∈ r.ends → d.2 r = e.2 r) :
    (s.slim x m d).1 x = (s.slim x m e).1 x := by
  rw [slim_fst, slim_fst, bill_eq h]

theorem slim_eq (h : Parallel x d e) :
    s.slim x m d = s.slim x m e := by
  have h' : Parallel x (s.slim x m d) (s.slim x m e) :=
    slim_par.trans (h.trans slim_par.symm)
  refine Prod.ext (Finsupp.ext fun i ↦ ?_) h'.2
  by_cases hi : i = x
  · rw [hi]
    exact slim_fst_eq fun _ _ ↦ by rw [h.2]
  exact h'.1 i hi

theorem slim_cut (h : x ≠ y) (p : P) :
    s.slim x m (d - mark y p) = s.slim x m d - mark y p := by
  have he : s.bill x (d - mark y p) = s.bill x d := bill_eq fun _ _ ↦ by simp
  simp [slim, he, Ne.symm h]
  exact sub_right_comm ..

theorem slim_idem : s.slim x m (s.slim x m d) = s.slim x m d :=
  slim_eq slim_par

namespace OK

variable [IsOrderedAddMonoid P]
variable (ok : s.OK)
include ok

theorem hire_spec (hm : 0 ≤ m) (v : ℝ) :
    s.bed.pole (s.hire m v) = v ∧ Off |s.hire m v| m := by
  refine Classical.epsilon_spec (p := fun a ↦ s.bed.pole a = v ∧ Off |a| m) ?_
  rcases le_total 0 v with hv | hv
  · obtain ⟨a, ha, h⟩ := ok.fresh hm hv
    exact ⟨a, h, by rwa [abs_of_nonneg ha.left]⟩
  · obtain ⟨a, ha, h⟩ := ok.fresh hm (neg_nonneg.mpr hv)
    exact ⟨-a, by simp [h], by rwa [abs_neg, abs_of_nonneg ha.left]⟩

theorem slim_width (hm : 0 ≤ m) :
    s.bed.w (s.slim x m d) x = s.bed.pole m := by
  have he : s.bill x (s.slim x m d) = s.bill x d := bill_eq fun _ _ ↦ by simp [slim]
  rw [s.w_bill, slim_fst, he, (ok.hire_spec hm _).1, add_sub_cancel]

theorem slim_fresh (hm : 0 ≤ m) : Agree x m (s.slim x m d) 0 := by
  simp only [Agree, Prod.fst_zero, Finsupp.coe_zero, Pi.zero_apply, sub_zero, slim_fst]
  exact (ok.hire_spec hm _).2

theorem slim_thin (hd : s.Broad x d) (hm : 0 ≤ m) : s.Thin x m (s.slim x m d) :=
  ⟨(hd.parallel slim_par).high (by rw [ok.slim_width hm]; exact ok.pole_nonneg hm),
    ok.slim_width hm, ok.slim_fresh hm⟩

end OK
end Space

end OAI.NumberTheory.Langlands.BlochKato.TP.Grid

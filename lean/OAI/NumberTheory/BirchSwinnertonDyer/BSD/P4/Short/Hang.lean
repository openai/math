module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Short.Coast
public import Mathlib.Data.Sum.Order

/-!
# The spare axis
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Short
open P2 _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

abbrev Plus (I : Type) := I ⊕ₗ Unit

variable {I : Type}

namespace Plus

def old : I ↪ Plus I := ⟨Sum.inlₗ, Sum.inl_injective⟩
def new : Plus I := Sum.inrₗ ()
def fresh : Unit ↪ Plus I := ⟨fun _ => new, fun _ _ _ => rfl⟩

@[simp] theorem old_ne_new (i : I) : old i ≠ new := by intro h; cases h
@[simp] theorem new_ne_old (i : I) : new ≠ old i := (old_ne_new i).symm

@[simp] theorem new_not_old : (new : Plus I) ∉ Set.range old :=
  fun ⟨i,h⟩ => old_ne_new i h

@[simp] theorem fresh_apply (a) : fresh a = (new : Plus I) := rfl

@[elab_as_elim] def cases {motive : Plus I → Sort*} (old : ∀ i, motive (old i))
    (new : motive new) (j : Plus I) : motive j :=
  Sum.rec old (fun _ => new) j

def ends (x : I) : Ends (Plus I) := ⟨old x,new,old_ne_new x⟩

@[simp] theorem ends_x (x : I) : (ends x).x = old x := rfl
@[simp] theorem ends_y (x : I) : (ends x).y = new := rfl

end Plus
open Plus

variable {α β : Type} {u v : α → ℝ}

def append (c : Profile u I) (e : Ctrl u ℝ) : Profile u (Plus I) :=
  Plus.cases c e

@[simp] theorem append_old (c : Profile u I) (e : Ctrl u ℝ) (i) :
    append c e (old i) = c i := rfl

@[simp] theorem append_new (c : Profile u I) (e : Ctrl u ℝ) :
    append c e new = e := rfl


theorem Temper.append {c : Profile u I} (hc : Temper v c) {e} (he : Small v e) :
    Temper v (append c e) := by
  intro i; cases i using Plus.cases
  · exact hc _
  · exact he

/-- Extend a twist by a spare unary axis. -/
def hang (D : Tw u I) (e : Ctrl u ℝ) : Tw u (Plus I) :=
  D.extend old + heft u new e

namespace hang
variable (D : Tw u I) (e : Ctrl u ℝ)

@[simp] theorem old_seam (i j) :
    (hang D e).seam (old i) (old j) = D.seam i j := by simp [hang]

@[simp] theorem new_seam (i) :
    (hang D e).seam i new = 0 := by simp [hang]

@[simp] theorem new_seam_left (i) :
    (hang D e).seam new i = 0 := by simp [hang]

theorem add (F : Tw u I) (d : Ctrl u ℝ) :
    hang (D+F) (e+d) = hang D e + hang F d := by
  simp [hang]
  abel

theorem sub (F : Tw u I) (d : Ctrl u ℝ) :
    hang (D-F) (e-d) = hang D e - hang F d := by
  simp [hang]
  abel

theorem add_old (F : Tw u I) :
    hang (D+F) e = hang D e + F.extend old := by simp [hang, add_right_comm]

theorem add_new (d : Ctrl u ℝ) :
    hang D (e+d) = hang D e + heft u new d := by simp [hang, add_assoc]

theorem reindex {w : β → ℝ} (r : β → α) (hr : Lin w (u ∘ r)) :
    (hang D e).reindex r hr = hang (D.reindex r hr) (Ctrl.reindex r hr e) := by simp [hang]


theorem sub_old (F : Tw u I) :
    hang (D-F) e = hang D e - F.extend old := by simp [hang, sub_add_eq_add_sub]

theorem sub_new (d : Ctrl u ℝ) :
    hang D (e-d) = hang D e - heft u new d := by simp [hang, sub_eq_add_neg, add_assoc]

variable [Fintype I]

@[simp] theorem old_width (i) :
    (hang D e).width (old i) = D.width i := by simp [hang]

@[simp] theorem new_width :
    (hang D e).width new = e := by simp [hang]

theorem width : (hang D e).width = append D.width e := by
  funext i; cases i using Plus.cases <;> simp

theorem wide_iff (m : Profile u I) (d : Ctrl u ℝ) :
    (hang D e).WideWith (append m d) ↔ D.WideWith m ∧ d ≤ e := by
  have hs : (hang D e).seam = D.seam.extend old := by simp [hang]
  unfold Twist.WideWith Twist.BigOn
  rw [width, hs, SeamTuple.fits_extend_iff, Set.preimage_univ]
  apply and_congr Iff.rfl
  constructor
  · intro h; simpa using h new trivial new_not_old
  · intro h i _ hi
    cases i using Plus.cases
    · exact (hi ⟨_,rfl⟩).elim
    · simpa

end hang

variable [Fintype I]
variable {D : Tw u I} {m c : Profile u I} {d : Ctrl u ℝ}

theorem Air.hang (h : Air v D c) (hd : Small v d) :
    Air v (hang D d) (append c d) :=
  ⟨(hang.wide_iff ..).mpr ⟨h.wide,le_rfl⟩,
    by rw [hang.width]; exact h.width.append hd,
    h.temper.append hd⟩

variable {x : I}

/-- An edge ready to admit a carrier via the old end, with the new
end empty. m is the target margin. -/
structure Gate (v : α → ℝ) (E : Edge u) (x : I) (D : Tw u I)
    (m : Profile u I) : Prop where
  room : ∃ c, Air v D c ∧ m ≤ c ∧ m x + E.ε + E.ε ≤ c x

namespace Gate
variable {E : Edge u}

theorem vacant (h : Gate v E x D m) :
    Vacant v (ends x).flip E.flip (hang D E.w) (append m 0) := by
  obtain ⟨c,hc,hle,hx⟩ := h.room
  refine Vacant.mk₀ (hc.hang (E.w_mild v))
    (by simp) (by simp) ?_ hx ?_
  · simpa using mul_nonneg E.ε_nonneg E.w_nonneg
  · intro i hi
    cases i using Plus.cases
    · exact hle _
    · simp [Ends.set] at hi


omit [Fintype I] in
theorem wide (h : Gate v E x D m) : D.WideWith m :=
  let ⟨_,ha,hm,_⟩ := h.room
  ha.wide.mono hm

theorem add (h : Gate v E x D m)
    {d : Ctrl u ℝ} (hd : Small v d) (hn : 0 ≤ d) :
    Gate v E x (D + heft u x d) m := by
  obtain ⟨c,hc,hle,hx⟩ := h.room
  refine ⟨_,hc.add rfl (temper_heft hd x),
    hle.trans (le_add_of_nonneg_right
      (Twist.width_nonneg (map_nonneg _ hn))),?_⟩
  simpa using hx.trans (le_add_of_nonneg_right hn)

end Gate

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Short

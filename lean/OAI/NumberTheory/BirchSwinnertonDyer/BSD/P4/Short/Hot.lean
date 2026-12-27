module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Mark
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Short.Room
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SlotDefs

/-!
# Corner width budgets
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Short
open P2 _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Filter SharedCat

variable {α β : Type} {u v : α → ℝ}

abbrev Span (u : α → ℝ) := Cut (Ctrl u ℝ)

/-- Raising parameter. -/
abbrev Dose (u v : α → ℝ) := {d : Ctrl u ℝ // 0 ≤ d ∧ Small v d}

namespace Dose

instance : Nonempty (Dose u v) := ⟨0,le_rfl,Small.zero⟩

instance : IsDirectedOrder (Dose u v) :=
  ⟨fun d e => ⟨⟨d.val ⊔ e.val, d.2.1.trans le_sup_left, d.2.2.sup e.2.2⟩,
    show d.val ≤ d.val ⊔ e.val from le_sup_left,
    show e.val ≤ d.val ⊔ e.val from le_sup_right⟩⟩

theorem eventually {x : Ctrl u ℝ} (hx : Small v x) :
    ∀ᶠ d : Dose u v in atTop, x ≤ d.val :=
  (eventually_ge_atTop (⟨x ⊔ 0, le_sup_right, hx.sup .zero⟩ : Dose u v)).mono
    fun _ hd => le_sup_left.trans hd


def place : Place ℚ := .finite (ratPlace ⟨2,Nat.prime_two⟩)

def pin (d : Dose u v) : Cut (Ctrl u Pole) :=
  ⟨heftPole u place d.val, map_nonneg _ d.2.1⟩

@[simp] theorem mass_pin (d : Dose u v) : mass d.pin.val = d.val :=
  mass_heftPole ..

variable {I : Type}

open scoped Classical in
def raise (d : Dose u v) (V : Set I) : Cut (Tw u I) :=
  ⟨Twist.rectangle (fun i => if i ∈ V then d.pin.val else 0), by
    apply Twist.rectangle_nonneg
    intro i
    simp only [Pi.zero_apply]
    split
    · exact d.pin.2
    · exact le_rfl⟩

variable {d : Dose u v} {V : Set I} {i : I}

@[simp] theorem seam_raise : (d.raise V).val.seam = 0 := rfl

@[simp] theorem width_mem (hi : i ∈ V) : (d.raise V).val.width i = d.val := by
  simp [raise,hi]

@[simp] theorem width_out (hi : i ∉ V) : (d.raise V).val.width i = 0 := by
  simp [raise,hi]

theorem temper (d : Dose u v) (V : Set I) : Temper v (d.raise V).val.width := by
  intro i
  by_cases h : i ∈ V
  · rw [width_mem h]; exact d.2.2
  · rw [width_out h]; exact .zero

end Dose

variable {I : Type} [Finite I]
variable {D E : Tw u I} {V W : Set I} {m n : Profile u I}

theorem Room.raise (h : Room v V D m) (hm : Temper v m) :
    ∀ᶠ d : Dose u v in atTop, Air v (D + (d.raise V).val) m := by
  obtain ⟨c,h,h'⟩ := h
  filter_upwards [eventually_all.mpr fun i => Dose.eventually ((hm i).sub (h.temper i))] with d hd
  refine (h.add (by simp) (d.temper V)).mono hm fun i => ?_
  rw [Pi.add_apply]
  by_cases hi : i ∈ V
  · rw [d.width_mem hi]
    exact sub_le_iff_le_add'.mp (hd i)
  · rw [d.width_out hi, add_zero]
    exact h' i hi

theorem temper_heft {x : Ctrl u ℝ} (hx : Small v x) (i : I) : Temper v (heft u i x).width :=
  temper_unary _ (by simpa using hx)


theorem Room.heft (h : Room v V D m) {i} (hi : i ∈ V) {x : Ctrl u ℝ}
    (hx : Small v x) : Room v V (D + heft u i x) m :=
  h.add_unary hi (by simpa using hx)

theorem Room.mark (h : Room v V D m) {i} (hi : i ∈ V) {d : Span u}
    (hd : Small v d.val) : Room v V (D-(archMark i d).val) m := by
  simpa [sub_eq_add_neg] using h.heft hi hd.neg

/-- Corner condition. -/
def Hot (v : α → ℝ) (V : Set I) (D : Tw u I) (m : Profile u I)
    (ps : List (Cut (Tw u I))) : Prop :=
  Corners ps D (fun C => Room v V C m)

variable {ps qs : List (Cut (Tw u I))} {p : Cut (Tw u I)}
open scoped List

namespace Hot

omit [Finite I] in
@[simp] theorem nil [Finite I] {D : Tw u I} {V : Set I} {m : Profile u I}
    : Hot v V D m [] ↔ Room v V D m := Corners.nil

omit [Finite I] in
@[simp] theorem cons [Finite I] {D : Tw u I} {V : Set I} {m : Profile u I}
    {ps : List (Cut (Tw u I))} {p : Cut (Tw u I)} :
    Hot v V D m (p::ps) ↔ Hot v V D m ps ∧ Hot v V (D-p.val) m ps :=
  Corners.cons _

theorem tail (h : Hot v V D m (p::ps)) : Hot v V D m ps := (cons.mp h).1

theorem sub (h : Hot v V D m (p::ps)) : Hot v V (D-p.val) m ps := (cons.mp h).2

omit [Finite I] in
theorem room [Finite I] {D : Tw u I} {V : Set I} {m : Profile u I}
    {ps : List (Cut (Tw u I))} (h : Hot v V D m ps) :
    Room v V D m := Corners.self (P := fun C => Room v V C m) h

omit [Finite I] in
theorem subperm [Finite I] {D : Tw u I} {V : Set I} {m : Profile u I}
    {ps qs : List (Cut (Tw u I))} (h : Hot v V D m ps) (hq : qs <+~ ps) :
    Hot v V D m qs :=
  Corners.subperm h hq

theorem mono (h : Hot v V D m ps) (hn : ∀ i ∉ V, n i ≤ m i) : Hot v V D n ps :=
  fun _ hp => (h _ hp).mono hn


theorem enlarge (h : Hot v V D m ps) (hv : V ⊆ W) : Hot v W D m ps :=
  fun _ hp => (h _ hp).enlarge hv

theorem heft (h : Hot v V D m ps) {i} (hi : i ∈ V) {x : Ctrl u ℝ}
    (hx : Small v x) : Hot v V (D + heft u i x) m ps := by
  intro _ hp
  rw [add_sub_right_comm]
  exact (h _ hp).heft hi hx

theorem mark (h : Hot v V D m ps) {i} (hi : i ∈ V) {d : Span u}
    (hd : Small v d.val) : Hot v V D m (archMark i d :: ps) :=
  cons.mpr ⟨h, by simpa [sub_eq_add_neg] using h.heft hi hd.neg⟩

theorem add (h : Hot v V D m ps) (hs : E.seam = 0) (he : Temper v E.width)
    (hv : ∀ i ∉ V, 0 ≤ E.width i) : Hot v V (D+E) m ps := by
  intro _ hp
  rw [add_sub_right_comm]
  exact (h _ hp).add hs he hv

theorem rise (h : Hot v V D m ps) (d : Dose u v) (W : Set I) :
    Hot v V (D+(d.raise W).val) m ps :=
  h.add rfl (d.temper W) (fun i _ => Twist.width_nonneg (d.raise W).2 i)

theorem raise (h : Hot v V D m ps) (hm : Temper v m) :
    ∀ᶠ d : Dose u v in atTop, Hot v ∅ (D+(d.raise V).val) m ps := by
  induction ps generalizing D with
  | nil =>
    filter_upwards [(nil.mp h).raise hm] with d hd
    exact nil.mpr (hd.room _)

  | cons p ps ih =>
    filter_upwards [ih h.tail, ih h.sub] with d h₁ h₂
    rw [cons, add_sub_right_comm]
    exact ⟨h₁,h₂⟩

theorem wide (h : Hot v ∅ D m ps) :
    Corners ps D (fun C => C.WideWith m) := fun _ hp => (h _ hp).wide

theorem join {p q : Cut (Tw u I)} (h : Hot v V D m (p :: ps))
    (h' : Hot v V (D-p.val) m (q :: ps)) :
    Hot v V D m ((p+q) :: ps) :=
  cons.mpr ⟨h.tail, by simpa [sub_sub] using h'.sub⟩

end Hot

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Short

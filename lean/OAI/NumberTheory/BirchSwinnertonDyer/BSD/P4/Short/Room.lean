module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Short.Fare
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PolesControl
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Twist.Wide

/-!
# Two-budget width profiles

Width and allowance costs are usually measured at the *old* scale v even
though the divisors themselves require the *expanded* scale u.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Short
open P2 _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

variable {α β : Type} {u v : α → ℝ}

/-- Moderate at the given scale. -/
def Small (v : α → ℝ) (x : Ctrl u ℝ) : Prop := ExpLin v x

namespace Small
variable {x y : Ctrl u ℝ}

theorem refl (x : Ctrl u ℝ) : Small u x := x.2

theorem comp (hx : Small v x) (r : β → α) :
    Small (fun j => v (r j)) (sub r x) := ExpLin.comp hx r

theorem zero : Small v (0 : Ctrl u ℝ) := ExpLin.const v 0

theorem one : Small v (1 : Ctrl u ℝ) := ExpLin.const v 1

theorem const (a : ℝ) : Small v (Ctrl.const u a) := ExpLin.const v a

theorem add (hx : Small v x) (hy : Small v y) : Small v (x+y) := ExpLin.add hx hy

theorem sub (hx : Small v x) (hy : Small v y) : Small v (x-y) := ExpLin.sub hx hy

theorem neg (hx : Small v x) : Small v (-x) := ExpLin.neg hx

theorem mul (hx : Small v x) (hy : Small v y) : Small v (x*y) := ExpLin.mul hx hy

theorem sup (hx : Small v x) (hy : Small v y) : Small v (x ⊔ y) := ExpLin.max hx hy


theorem inf (hx : Small v x) (hy : Small v y) : Small v (x ⊓ y) := ExpLin.min hx hy

theorem le (hy : Small v y) (hx : 0 ≤ x) (h : x ≤ y) : Small v x :=
  ExpLin.of_le' hy fun i => (abs_of_nonneg (hx i)).le.trans (h i)

end Small

variable {I J : Type}

abbrev Profile (u : α → ℝ) (I : Type) := I → Ctrl u ℝ

def Temper (v : α → ℝ) (c : Profile u I) : Prop :=
  ∀ i, Small v (c i)

namespace Temper
variable {a b : Profile u I}

theorem zero : Temper v (0 : Profile u I) := fun _ => Small.zero

theorem add (ha : Temper v a) (hb : Temper v b) : Temper v (a+b) :=
  fun i => (ha i).add (hb i)

theorem sup (ha : Temper v a) (hb : Temper v b) : Temper v (a ⊔ b) :=
  fun i => (ha i).sup (hb i)

theorem sub (ha : Temper v a) (hb : Temper v b) : Temper v (a-b) :=
  fun i => (ha i).sub (hb i)

theorem neg (ha : Temper v a) : Temper v (-a) := fun i => (ha i).neg

end Temper

abbrev Tw (u : α → ℝ) (I : Type) := Twist I (Ctrl u Pole) (Ctrl u Seam)

/-- A bill fitting even after allowing for a margin c, of controlled cost. -/
structure Air (v : α → ℝ) (D : Tw u I) (c : Profile u I) : Prop where
  wide : D.WideWith c
  width : Temper v D.width
  temper : Temper v c

/-- A bill meeting width requirements off V, of controlled cost. -/
def Room (v : α → ℝ) (V : Set I) (D : Tw u I) (m : Profile u I) : Prop :=
  ∃ c, Air v D c ∧ ∀ i ∉ V, m i ≤ c i

variable [Finite I]
variable {D E : Tw u I} {c c' m m' : Profile u I}
variable {V V' : Set I}

namespace Air

theorem small {I : Type} [Finite I] {D : Tw u I} {c : Profile u I}
    (h : Air v D c) (i) : Small v (D.width i) := h.width i

theorem room_of_le {I : Type} [Finite I] {D : Tw u I} {c m : Profile u I} {V : Set I}
    (h : Air v D c) (hm : ∀ i ∉ V, m i ≤ c i) : Room v V D m :=
  ⟨_,h,hm⟩

theorem room (h : Air v D c) (V : Set I) : Room v V D c :=
  h.room_of_le fun _ _ => le_rfl

theorem mono {I : Type} [Finite I] {D : Tw u I} {c c' : Profile u I}
    (h : Air v D c) (hc' : Temper v c') (hc : c' ≤ c) : Air v D c' :=
  ⟨h.wide.mono hc, h.width, hc'⟩

theorem zero {I : Type} [Finite I]
    : Air v (0 : Tw u I) 0 := ⟨by simp, by simpa using Temper.zero, Temper.zero⟩

theorem change {I : Type} [Finite I] {D E : Tw u I} {c c' : Profile u I}
    (h : Air v D c) (hc' : Temper v c') (he : Temper v E.width)
    (hs : E.seam = D.seam) (hn : D.width - c ≤ E.width - c') :
    Air v E c' :=
  ⟨by
    unfold Twist.WideWith Twist.BigOn
    rw [hs]
    exact SeamTuple.Fits.mono h.wide (fun i _ => hn i), he, hc'⟩


theorem add (h : Air v D c) (hs : E.seam = 0) (he : Temper v E.width) :
    Air v (D+E) (c+E.width) :=
  h.change (h.temper.add he) (by rw [Twist.width_add]; exact h.width.add he)
    (by simp [hs]) (by simp)

theorem sub_rect (h : Air v D c) (hs : E.seam = 0) (he : Temper v E.width) :
    Air v (D-E) (c-E.width) := by
  simpa only [sub_eq_add_neg, Twist.width_neg] using
    h.add (E := -E) (by simp [hs]) (by simpa using he.neg)

theorem reindex (h : Air v D c) {u' : β → ℝ} (r : β → α) (hr : Lin u' (u ∘ r)) :
    Air (v ∘ r) (D.reindex r hr) (fun i => Ctrl.reindex r hr (c i)) :=
  ⟨h.wide.reindex r hr,
    fun i => by rw [Twist.width_reindex]; exact ExpLin.comp (h.width i) r,
    fun i => ExpLin.comp (h.temper i) r⟩

theorem of_wide {I : Type} [Finite I] {D : Tw u I} {c : Profile u I}
    (h : D.WideWith c) : Air u D c :=
  ⟨h, fun _ => Small.refl _, fun _ => Small.refl _⟩

end Air


namespace Room

theorem width {I : Type} [Finite I] {D : Tw u I} {m : Profile u I} {V : Set I}
    (h : Room v V D m) : Temper v D.width :=
  let ⟨_,h,_⟩ := h; h.width

theorem wide {I : Type} [Finite I] {D : Tw u I} {m : Profile u I}
    (h : Room v ∅ D m) : D.WideWith m :=
  let ⟨_,h,h'⟩ := h; h.wide.mono (fun i => h' i id)

theorem air (h : Room v ∅ D m) (hm : Temper v m) : Air v D m :=
  ⟨h.wide, h.width, hm⟩

theorem enlarge (h : Room v V D m) (hV : V ⊆ V') : Room v V' D m :=
  let ⟨_,h,h'⟩ := h; h.room_of_le fun i hi => h' i (mt (@hV i) hi)

theorem mono (h : Room v V D m) (hle : ∀ i ∉ V, m' i ≤ m i) : Room v V D m' :=
  let ⟨_,h,h'⟩ := h; h.room_of_le fun i hi => (hle i hi).trans (h' i hi)

theorem reindex (h : Room v V D m) {u' : β → ℝ} (r : β → α) (hr : Lin u' (u ∘ r)) :
    Room (v ∘ r) V (D.reindex r hr) (fun i => Ctrl.reindex r hr (m i)) :=
  let ⟨_,h,h'⟩ := h; (h.reindex r hr).room_of_le fun i hi _ => h' i hi _

theorem add (h : Room v V D m) (hs : E.seam = 0) (he : Temper v E.width)
    (hv : ∀ i ∉ V, 0 ≤ E.width i) :
    Room v V (D+E) m :=
  let ⟨_,h,h'⟩ := h
  (h.add hs he).room_of_le fun i hi => (h' i hi).trans (le_add_of_nonneg_right (hv i hi))

end Room


theorem temper_unary {I : Type} [Finite I] (i : I) {p : Ctrl u Pole} (h : Small v (mass p)) :
    Temper v (Twist.unary i p : Tw u I).width := by
  classical
  intro j
  rw [Twist.width_unary]
  split
  · exact h
  · exact Small.zero

theorem Room.add_unary (h : Room v V D m) {i : I} (hi : i ∈ V)
    {p : Ctrl u Pole} (hp : Small v (mass p)) :
    Room v V (D + Twist.unary i p) m := by
  refine h.add (by simp) (temper_unary i hp) ?_
  intro j hj
  simp [show j ≠ i from by rintro rfl; contradiction]

/-- A seam with moderately priced allowances and moderate masses. -/
structure Ticket (v : α → ℝ) (s : Ctrl u Seam) (a b : Ctrl u ℝ) : Prop where
  fare : Fare s a b
  a_small : Small v a
  b_small : Small v b
  left : Small v (mass s)
  right : Small v (mass (rev s))

variable {s : Ctrl u Seam} {a b : Ctrl u ℝ} {x y : I}

namespace Ticket

theorem neg (t : Ticket v s a b) : Ticket v (-s) a b :=
  ⟨t.fare.neg, t.a_small, t.b_small,
    by simpa using t.left.neg, by simpa using t.right.neg⟩

theorem rev (t : Ticket v s a b) : Ticket v (SeamFlip.rev s) b a :=
  ⟨t.fare.rev, t.b_small, t.a_small, t.right, by simpa using t.left⟩

theorem width {I : Type} [Finite I] {s : Ctrl u Seam} {a b : Ctrl u ℝ} {x y : I}
    (t : Ticket v s a b) (ne : x ≠ y) :
    Temper v (Twist.pair x y s : Tw u I).width := by
  classical
  intro i
  rw [Twist.width_pair ne]
  split_ifs
  · exact t.left
  · exact t.right
  · exact Small.zero


theorem surcharge {I : Type} [Finite I] {s : Ctrl u Seam} {a b : Ctrl u ℝ}
    [DecidableEq I] (t : Ticket v s a b) (x y : I) :
    Temper v (Fare.surcharge x y a b) := by
  intro i
  unfold Fare.surcharge
  split_ifs
  · exact t.a_small
  · exact t.b_small
  · exact Small.zero

theorem comp (t : Ticket v s a b) (r : β → α) :
    Ticket (v ∘ r) (sub r s) (sub r a) (sub r b) :=
  ⟨t.fare.comp r, t.a_small.comp r, t.b_small.comp r, t.left.comp r, t.right.comp r⟩

end Ticket

theorem Air.edge [DecidableEq I] (h : Air v D c) (ne : x ≠ y) (t : Ticket v s a b)
    (hn : D.seam x y = 0) :
    Air v (D + Twist.pair x y s)
      (c + (Twist.pair x y s : Tw u I).width - Fare.surcharge x y a b) :=
  ⟨by
    unfold Twist.WideWith Twist.BigOn
    rw [Twist.width_add, sub_sub_eq_add_sub, add_right_comm, add_sub_add_right_eq_sub,
      add_sub_right_comm]
    exact t.fare.add_pair ne h.wide (by simp [hn]),
   by rw [Twist.width_add]; exact h.width.add (t.width ne),
   (h.temper.add (t.width ne)).sub (t.surcharge x y)⟩

theorem Room.edge (h : Room v V D m) (ne : x ≠ y) (hx : x ∈ V) (hy : y ∈ V)
    (t : Ticket v s a b) (hn : D.seam x y = 0) :
    Room v V (D + Twist.pair x y s) m := by
  classical
  obtain ⟨_,h,h'⟩ := h
  refine (h.edge ne t hn).room_of_le fun i hi => ?_
  have xi := (ne_of_mem_of_not_mem hx hi).symm
  have yi := (ne_of_mem_of_not_mem hy hi).symm
  simpa [xi, yi] using h' i hi

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Short

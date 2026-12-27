module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops.Presentation
public import Mathlib.Data.Finset.Lattice.Fold


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops

structure Gauge (A L : Type*) [Ring A] [Lattice L] [OrderBot L] where
  /-- Finite cuts. -/
  fin : L → Prop
  /-- Only specified where finite. -/
  size : L → ℝ
  push : A → L → L

  fin_bot : fin ⊥
  fin_down {x y} : x ≤ y → fin y → fin x
  fin_sup {x y} : fin x → fin y → fin (x ⊔ y)
  size_bot : size ⊥ = 0
  size_lt {x y} : x < y → fin y → size x < size y
  valuation {x y} : fin x → fin y → size (x ⊓ y) + size (x ⊔ y) = size x + size y

  push_zero (x) : push 0 x = ⊥
  push_one (x) : push 1 x = x
  push_add (a b x) : push (a + b) x ≤ push a x ⊔ push b x
  push_neg (a x) : push (-a) x = push a x
  push_mul (a b x) : push (a * b) x = push a (push b x)
  push_sup (a x y) : push a (x ⊔ y) = push a x ⊔ push a y
  fin_push (a) {x} : fin x → fin (push a x)
  size_push_le (a) {x} : fin x → size (push a x) ≤ size x

structure Board {d : Type} (D : Finset d) (A L : Type*) [Ring A] [Lattice L] [OrderBot L]
    extends Gauge A L where
  density : ℝ
  density_nonneg : 0 ≤ density
  W : Box d → L
  W_compare {B C} : (∀ i ∈ D, B i ≤ C i) → W B ≤ W C
  fin_W (B) : fin (W B)
  size_W (B) : size (W B) = density * B.volOn D
  W_separate {B C : Box d} {i} : i ∈ D → (B i).snd ≤ (C i).fst → W B ⊓ W C = ⊥

variable {d : Type} {D : Finset d} {A L : Type*} [Ring A] [Lattice L] [OrderBot L]

/-- Operator bound (`C` is its box shift). -/
def Board.Bounds (b : Board D A L) (a : A) (C : Box d) : Prop :=
  ∀ B, b.push a (b.W B) ≤ b.W (B+C)

open MvPolynomial

/-- Realization of the portion of `P` live in coordinates `D`. It suffices to give
operators for live letters (the other letters can be represented by zero); our
interface takes a hom on all letters and makes assertions only on live ones. -/
structure Model (P : Presentation d) (D : Finset d)
    (A L : Type*) [Ring A] [Lattice L] [OrderBot L] extends Board D A L where
  eval : P.Poly →+* A
  eval_rel {e} : P.EqLive D e → eval (P.rel e) = 0
  bounds_X {l} : P.Live D l → toBoard.Bounds (eval (X l)) (P.shift l)

namespace Gauge

attribute [simp] fin_bot size_bot push_zero push_one push_sup push_neg

variable (g : Gauge A L) {x y : L} {a : A}

lemma size_mono (h : x ≤ y) (hy : g.fin y) : g.size x ≤ g.size y := by
  rcases h.eq_or_lt with rfl|hlt
  · exact le_rfl
  · exact (g.size_lt hlt hy).le

lemma eq_of_size (h : x ≤ y) (hy : g.fin y) (hsize : g.size y ≤ g.size x) : x = y :=
  h.eq_or_lt.resolve_right fun hlt => (g.size_lt hlt hy).not_ge hsize

lemma size_nonneg (hx : g.fin x) : 0 ≤ g.size x :=
  g.size_bot ▸ g.size_mono bot_le hx

lemma eq_bot (hx : g.fin x) (h : g.size x ≤ 0) : x = ⊥ :=
  (g.eq_of_size bot_le hx (g.size_bot.symm ▸ h)).symm

lemma size_sup_le (hx : g.fin x) (hy : g.fin y) : g.size (x ⊔ y) ≤ g.size x + g.size y := by
  rw [← g.valuation hx hy]
  exact le_add_of_nonneg_left (g.size_nonneg (g.fin_down inf_le_left hx))

lemma push_mono (a : A) : Monotone (g.push a) :=
  fun _ _ h => sup_eq_right.mp (by rw [← g.push_sup, sup_eq_right.mpr h])

@[simp]
lemma push_bot (a : A) : g.push a ⊥ = ⊥ := by
  conv_lhs => rw [← g.push_zero ⊥, ← g.push_mul, mul_zero]
  simp

/-- Pushing by a unit gives an order isomorphism. -/
def pushUnit (u : Aˣ) : L ≃o L :=
  OrderIso.ofHomInv
    (⟨g.push ↑u, g.push_mono ↑u⟩ : L →o L)
    ⟨g.push ↑u⁻¹, g.push_mono ↑u⁻¹⟩
    (by ext; simp [← g.push_mul])
    (by ext; simp [← g.push_mul])

@[simp]
lemma pushUnit_apply (u : Aˣ) : (g.pushUnit u) x = g.push ↑u x := rfl

lemma size_push (ha : IsUnit a) (hx : g.fin x) : g.size (g.push a x) = g.size x := by
  obtain ⟨u,rfl⟩ := ha
  apply le_antisymm (g.size_push_le _ hx)
  simpa [← g.push_mul] using g.size_push_le (u⁻¹:Aˣ) (g.fin_push u hx)

lemma push_inf (ha : IsUnit a) : g.push a (x ⊓ y) = g.push a x ⊓ g.push a y :=
  (g.pushUnit ha.unit).map_inf x y

lemma push_le_push_iff (ha : IsUnit a) : g.push a x ≤ g.push a y ↔ x ≤ y :=
  (g.pushUnit ha.unit).le_iff_le

variable {ι : Type*} {s : Finset ι} {f : ι → L}

lemma fin_sup₀ (h : ∀ i ∈ s, g.fin (f i)) : g.fin (s.sup f) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sup_insert]
    exact g.fin_sup (h _ (Finset.mem_insert_self ..)) (ih fun _ hj => h _ (Finset.mem_insert_of_mem hj))

lemma size_sup₀_le (h : ∀ i ∈ s, g.fin (f i)) :
    g.size (s.sup f) ≤ ∑ i ∈ s, g.size (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sup_insert, Finset.sum_insert hi]
    have hs : ∀ i ∈ s, g.fin (f i) := fun _ hj => h _ (Finset.mem_insert_of_mem hj)
    refine (g.size_sup_le (h _ (Finset.mem_insert_self ..)) (g.fin_sup₀ hs)).trans ?_
    exact add_le_add_right (ih hs) _

lemma push_sum (s : Finset ι) (r : ι → A) (x : L) :
    g.push (∑ i ∈ s, r i) x ≤ s.sup (fun i => g.push (r i) x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sup_insert, Finset.sum_insert hi]
    exact (g.push_add ..).trans (sup_le_sup_left ih _)

end Gauge

namespace Board

attribute [simp] fin_W

variable (b : Board D A L) {B C : Box d} {a a' : A}

lemma W_mono : Monotone b.W :=
  fun _ _ h => b.W_compare fun i _ => h i

lemma W_congr (h : ∀ i ∈ D, B i = C i) : b.W B = b.W C :=
  le_antisymm (b.W_compare fun _ hi => (h _ hi).le) (b.W_compare fun _ hi => (h _ hi).ge)

lemma W_eq_bot_of_volume (h : B.volOn D = 0) : b.W B = ⊥ :=
  b.eq_bot (b.fin_W B) (by rw [b.size_W, h, mul_zero])

lemma bounds_zero (B) : b.Bounds 0 B := by simp [Bounds]
lemma bounds_one : b.Bounds 1 0 := by simp [Bounds]

variable {b}

lemma Bounds.mono (h : b.Bounds a B) (hle : B ≤ C) : b.Bounds a C :=
  fun E => (h E).trans (b.W_mono (add_le_add_right hle E))

lemma Bounds.mul (h : b.Bounds a B) (h' : b.Bounds a' C) :
    b.Bounds (a*a') (B+C) := by
  intro E
  rw [b.push_mul, add_comm B C, ← add_assoc]
  exact (b.push_mono _ (h' E)).trans (h _)

lemma Bounds.add (h : b.Bounds a B) (h' : b.Bounds a' B) :
    b.Bounds (a+a') B :=
  fun E => (b.push_add ..).trans (sup_le (h E) (h' E))

lemma Bounds.neg (h : b.Bounds a B) : b.Bounds (-a) B :=
  fun E => by simpa using h E

lemma Bounds.push_point {x : d → ℝ} (h : b.Bounds a (pointBox x)) (ha : IsUnit a)
    (B : Box d) : b.push a (b.W B) = b.W (B + pointBox x) := by
  refine b.eq_of_size (h B) (b.fin_W _) ?_
  rw [b.size_push ha (b.fin_W _), b.size_W, b.size_W, Box.volOn_add_pointBox]

lemma Bounds.push_eq (h : b.Bounds a 0) (ha : IsUnit a) (B : Box d) :
    b.push a (b.W B) = b.W B := by
  simpa using Bounds.push_point (x:=0) h ha B

variable (b) {T : Finset d}

/-- Freeze `D \ T` at a fixed box `F`, rescaling density; push remains unchanged. -/
def freeze [DecidableEq d] (h : T ⊆ D) (F : Box d) : Board T A L where
  toGauge := b.toGauge
  density := b.density * F.volOn (D \ T)
  density_nonneg := mul_nonneg b.density_nonneg (F.volOn_nonneg _)
  W B := b.W (Box.mix T B F)
  W_compare hx := b.W_compare fun i _ => by
    by_cases hi : i ∈ T
    · simpa [hi] using hx i hi
    · simp [hi]
  fin_W _ := b.fin_W _
  size_W _ := by rw [b.size_W, Box.volOn_mix h, mul_right_comm, ← mul_assoc]
  W_separate hi he := b.W_separate (h hi) (by simpa [hi])

@[simp] lemma freeze_gauge [DecidableEq d] {h : T ⊆ D} {F} :
    (b.freeze h F).toGauge = b.toGauge := rfl
@[simp] lemma freeze_density [DecidableEq d] {h : T ⊆ D} {F} :
    (b.freeze h F).density = b.density * F.volOn (D \ T) := rfl
@[simp] lemma freeze_W [DecidableEq d] {h : T ⊆ D} {F} :
    (b.freeze h F).W B = b.W (Box.mix T B F) := rfl

lemma Bounds.freeze [DecidableEq d] {b : Board D A L}
    (h : b.Bounds a C) (hC : ∀ i ∉ T, C i = 0) (hT : T ⊆ D) (F : Box d) :
    (b.freeze hT F).Bounds a C := by
  intro B
  have he : Box.mix T (B+C) F = Box.mix T B F + C := by
    funext i; by_cases hi : i ∈ T
    · simp [hi]
    · simp [hi, hC i hi]
  simpa [he] using h (Box.mix T B F)

end Board

namespace Model

variable {P : Presentation d} (m : Model P D A L) {p q : P.Poly}

lemma eval_eq (h : P.Relates D p q) : m.eval p = m.eval q := by
  obtain ⟨e,hl,h⟩ := h
  exact sub_eq_zero.mp (by rw [← map_sub, ← h, m.eval_rel hl])

lemma commute (p q : P.Poly) : Commute (m.eval p) (m.eval q) :=
  (Commute.all p q).map _

variable [DecidableEq d] {T : Finset d}

/-- Localization by freezing. All operators are unchanged; fewer are live. -/
def freeze (h : T ⊆ D) (F : Box d) : Model P T A L where
  toBoard := m.toBoard.freeze h F
  eval := m.eval
  eval_rel hl := m.eval_rel (hl.mono h)
  bounds_X hl := (m.bounds_X (hl.mono h)).freeze hl h F

@[simp] lemma freeze_board {h : T ⊆ D} {F} :
    (m.freeze h F).toBoard = m.toBoard.freeze h F := rfl

@[simp] lemma freeze_eval {h : T ⊆ D} {F} :
    (m.freeze h F).eval = m.eval := rfl

end Model

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops

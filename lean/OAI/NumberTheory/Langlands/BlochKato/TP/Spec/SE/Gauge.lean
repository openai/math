module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Spec.SE.Sky
public import OAI.NumberTheory.Langlands.BlochKato.TP.Spec.SE.Normal

/-!
# The two gauge families of the contact algebra

* `Tick c a`: order at c at least −a.
* `Bound p u b`: confined to frequency u ≤ b on page p.

Both are increasing budgets, additive and compatible with products.
For an **open** frequency bound u < b use `Edge`. Note the complementary
piece for the cut at b satisfies an open bound as well (`−u<−b`).
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Spec.SE


/-- A submultiplicative budget. -/
structure Gauge (R B : Type*) [Ring R] [AddCommMonoid B] [Preorder B] where
  cell : B → AddSubgroup R
  growing : Monotone cell
  unit : (1 : R) ∈ cell 0
  prod {a b x y} : x ∈ cell a → y ∈ cell b → x * y ∈ cell (a+b)

namespace Gauge

variable {R B : Type*} [Ring R] [AddCommMonoid B] [Preorder B]

def Cap (g : Gauge R B) (a : B) (x : R) : Prop := x ∈ g.cell a

namespace Cap

variable {g : Gauge R B} {a b : B} {x y : R}

theorem mem (h : g.Cap a x) : x ∈ g.cell a := h

theorem mono (h : g.Cap a x) (hab : a ≤ b) : g.Cap b x := g.growing hab h

theorem zero : g.Cap a 0 := (g.cell a).zero_mem

theorem add (hx : g.Cap a x) (hy : g.Cap a y) : g.Cap a (x+y) :=
  (g.cell a).add_mem hx hy

theorem neg (hx : g.Cap a x) : g.Cap a (-x) := (g.cell a).neg_mem hx

theorem sub (hx : g.Cap a x) (hy : g.Cap a y) : g.Cap a (x-y) :=
  (g.cell a).sub_mem hx hy

theorem one : g.Cap 0 1 := g.unit

theorem int (n : ℤ) : g.Cap 0 (n : R) := by
  simpa [Cap] using (g.cell 0).zsmul_mem g.unit n

theorem mul (hx : g.Cap a x) (hy : g.Cap b y) : g.Cap (a+b) (x*y) :=
  g.prod hx hy

theorem pow (hx : g.Cap a x) (n : ℕ) : g.Cap (n • a) (x ^ n) := by
  induction n with
  | zero => simpa only [zero_smul, pow_zero] using (one (g := g))
  | succ n ih =>
    rw [succ_nsmul, pow_succ]
    exact ih.mul hx

theorem pow' {g : Gauge R ℝ} {a : ℝ} (hx : g.Cap a x) (n : ℕ) :
    g.Cap (n * a) (x ^ n) := by simpa only [nsmul_eq_mul] using hx.pow n

theorem sum {I : Type*} {s : Finset I} {f : I → R}
    (h : ∀ i ∈ s, g.Cap a (f i)) : g.Cap a (∑ i ∈ s, f i) :=
  (g.cell a).sum_mem h

theorem prod {R : Type*} [CommRing R] {g : Gauge R B} {I : Type*}
    {s : Finset I} {f : I → R} {w : I → B}
    (h : ∀ i ∈ s, g.Cap (w i) (f i)) :
    g.Cap (∑ i ∈ s, w i) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.prod_empty]; exact one
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi]
    exact (h _ (by simp)).mul (ih fun _ hj => h _ (Finset.mem_insert_of_mem hj))

end Cap
end Gauge

open NNReal

variable {ι : Type}

namespace Sky

variable (X : Sky ι)

def time (c : ℝ≥0) : Gauge X.R ℝ where
  cell a := X.v c (-a)
  growing := fun _ _ h => X.tick_mono c (neg_le_neg h)
  unit := by simpa using X.tick_unit c 1
  prod := by
    intro a b x y hx hy
    simpa only [neg_add] using X.tick_mul hx hy

/-- Order at least −a. -/
abbrev Tick (c : ℝ≥0) := (X.time c).Cap

def wall (p : Page ι) (u : Ray ι) (b : ℝ) : AddSubgroup X.R :=
  X.face p u.dir (b * u.scale)

/-- Open frequency constraint u < b. -/
def Edge (p : Page ι) (u : Ray ι) (b : ℝ) (x : X.R) : Prop :=
  x ∈ X.wall p u b

namespace Edge
variable {X} {p : Page ι} {u : Ray ι} {b b' : ℝ} {x y : X.R}

theorem mono (h : X.Edge p u b x) (hb : b ≤ b') : X.Edge p u b' x :=
  X.mono p u.dir (mul_le_mul_of_nonneg_right hb u.scale.pos.le) h

theorem zero : X.Edge p u b 0 := (X.wall ..).zero_mem

theorem add (hx : X.Edge p u b x) (hy : X.Edge p u b y) : X.Edge p u b (x+y) :=
  (X.wall p u b).add_mem hx hy

theorem neg (hx : X.Edge p u b x) : X.Edge p u b (-x) :=
  (X.wall p u b).neg_mem hx

theorem sub (hx : X.Edge p u b x) (hy : X.Edge p u b y) : X.Edge p u b (x-y) :=
  (X.wall p u b).sub_mem hx hy

theorem one (hb : 0 < b) : X.Edge p u b 1 := by
  rw [← map_one (algebraMap ℚ X.R)]
  exact X.unit _ _ (mul_pos hb u.scale.pos)

theorem mul (hx : X.Edge p u b x) (hy : X.Edge p u b' y) :
    X.Edge p u (b+b') (x*y) := by
  rw [Edge, wall, add_mul]
  exact X.prod p u.dir hx hy

theorem away (hx : X.Edge p u b x) (hb : b < 0) : X.away x :=
  ⟨p, u.dir, _, mul_neg_of_neg_of_pos hb u.scale.pos, hx⟩

end Edge

def hull (p : Page ι) (u : Ray ι) : Gauge X.R ℝ where
  cell b := {
    carrier := {x | ∀ d, b < d → X.Edge p u d x}
    zero_mem' := fun _ _ => .zero
    add_mem' := fun hx hy d hd => (hx d hd).add (hy d hd)
    neg_mem' := fun hx d hd => (hx d hd).neg }
  growing := fun _ _ hb _ hx d hd => hx d (hb.trans_lt hd)
  unit := fun _ hd => .one hd
  prod := by
    intro a b x y hx hy d hd
    obtain ⟨r,har,hr⟩ := exists_between (show a < d - b by linarith)
    exact ((hx r har).mul (hy (d-r) (by linarith))).mono (by linarith)

/-- Closed frequency constraint u ≤ b. -/
abbrev Bound (p : Page ι) (u : Ray ι) := (X.hull p u).Cap

variable {X} {p : Page ι} {u : Ray ι} {b : ℝ} {x : X.R}

theorem bound_iff : X.Bound p u b x ↔ ∀ d > b, X.Edge p u d x := Iff.rfl

theorem Edge.bound (h : X.Edge p u b x) : X.Bound p u b x :=
  fun _ hd => h.mono hd.le

theorem tick_iff {c : ℝ≥0} : X.Tick c b x ↔ x ∈ X.v c (-b) := Iff.rfl

theorem tick_zero {c : ℝ≥0} : X.Tick c 0 x ↔ x ∈ X.v c 0 := by rw [tick_iff, neg_zero]

theorem tick_neg {c : ℝ≥0} : X.Tick c (-b) x ↔ x ∈ X.v c b := by rw [tick_iff, neg_neg]

theorem tick_root' {c : ℝ≥0} {n : ℕ} (hn : 0 < n) (h : X.Tick c (n*b) (x^n)) :
    X.Tick c b x := by
  rw [tick_iff]
  apply X.tick_root hn
  rwa [mul_neg]

theorem tick_closed' {c : ℝ≥0} (h : ∀ a > b, X.Tick c a x) :
    X.Tick c b x := by
  rw [tick_iff]
  apply X.tick_closed
  exact fun d hd => tick_neg.mp (h _ (by linarith))

namespace Moves

variable {Y Z : Sky ι} {f : X.R →+* Y.R}

theorem edge (hf : Moves f) (hx : X.Edge p u b x) : Y.Edge p u b (f x) :=
  hf.face (p := p) (d := u.dir) hx

theorem bound (hf : Moves f) (hx : X.Bound p u b x) : Y.Bound p u b (f x) :=
  fun d hd => hf.edge (hx d hd)

theorem tick (hf : Moves f) {c : ℝ≥0} (hx : X.Tick c b x) : Y.Tick c b (f x) :=
  hf.value hx

theorem id : Moves (RingHom.id X.R) := ⟨fun h => h, fun h => h⟩

theorem comp {g : Y.R →+* Z.R} (hg : Moves g) (hf : Moves f) : Moves (g.comp f) :=
  ⟨fun h => hg.value (hf.value h), fun h => hg.face (hf.face h)⟩

end Moves
end Sky

namespace Gauge.Cap
variable {X : Sky ι} {p : Page ι} {u : Ray ι} {b b' : ℝ} {x : X.R}

theorem edge (h : X.Bound p u b x) (hb : b < b') : X.Edge p u b' x :=
  h b' hb

theorem away (h : X.Bound p u b x) (hb : b < 0) : X.away x :=
  let ⟨_, h₁, h₂⟩ := exists_between hb
  (h.edge h₁).away h₂

theorem better {c : ℝ≥0} (h : X.Tick c b x) (hb : b' < -b) : X.better c b' x :=
  ⟨-b,hb,h⟩

end Gauge.Cap
end OAI.NumberTheory.Langlands.BlochKato.TP.Spec.SE

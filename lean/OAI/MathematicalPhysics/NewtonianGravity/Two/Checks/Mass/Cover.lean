module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.Checks.Mass.Regular
public import OAI.MathematicalPhysics.NewtonianGravity.Two.Checks.Interval
import OAI.MathematicalPhysics.NewtonianGravity.Est

@[expose] public section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Checks.Mass

open Set Euler Wall Iv

/-! ## Boxes -/

def unit := 2 ^ bits

@[simp] theorem val_zero : val 0 = 0 := by simp [val]

def liftFactor := 2 ^ (Grid.bits - bits)

def grid (x : ℕ) : Grid := ⟨x * liftFactor, 0⟩

def exactIv (x : ℕ) := point (grid x)

theorem grid_val (x : ℕ) : (grid x).val = val x := by
  have e : Grid.unit = 2 ^ bits * liftFactor := rfl
  have p : (liftFactor : ℝ) ≠ 0 := by unfold liftFactor; positivity
  rw [grid, Grid.val_mk, e, Nat.cast_zero, sub_zero, Nat.cast_mul, Nat.cast_mul,
    mul_div_mul_right _ _ p, Nat.cast_pow, Nat.cast_ofNat, val]

theorem exact_mem (x : ℕ) : (exactIv x).Mem (val x) := grid_val x ▸ mem_point _

structure Span where
  lo : ℕ
  hi : ℕ

def Span.Mem (s : Span) (x : ℝ) : Prop := x ∈ Icc (val s.lo) (val s.hi)

def Span.iv (s : Span) := Iv.interval (grid s.lo) (grid s.hi)

theorem Span.Mem.iv {s : Span} {x : ℝ} (h : s.Mem x) : s.iv.Mem x :=
  mem_interval (by rw [grid_val]; exact h.1) (by rw [grid_val]; exact h.2)

/-- Try projecting back to the coarser dyadic grid. -/
def span (i : Iv) : Span :=
  ⟨i.lo.up / liftFactor, i.hi.up / liftFactor + 1⟩

def good (i : Iv) : Bool :=
  (exactIv (span i).lo).le i && i.le (exactIv (span i).hi)

theorem span_mem {i : Iv} {x : ℝ} (h : i.Mem x) (g : good i = true) : (span i).Mem x :=
  let t := Bool.and_eq_true _ _ |>.mp g
  ⟨(exact_mem _).le h t.1, h.le (exact_mem _) t.2⟩

structure Box where
  a : Span
  b : Span
  c : Span

structure Box.Mem (b : Box) (m : Wedge) (d : ℝ) : Prop where
  pos : 0 < d
  x : b.a.Mem (m 0 / d)
  y : b.b.Mem (m 1 / d)
  z : b.c.Mem (m 2 / d)

/-! ## Enclosing the ratio -/

def residualIv (b : Box) (q : Iv) :=
  b.b.iv * (1 - q ^ 3) + b.c.iv * (1 + q * (1 - q ^ 2 / (1 + q) ^ 2)) -
    b.a.iv * (q ^ 3 + q ^ 2 * (1 - 1 / (1 + q) ^ 2))

def ratioTest (b : Box) (q : Span) :=
  let x := exactIv q.lo
  let y := exactIv q.hi
  Iv.lt 0 x && Iv.lt 0 y && Iv.le 0 (residualIv b x) && Iv.le (residualIv b y) 0

variable {m : Wedge} {d : ℝ} {b : Box}

theorem residual_mem (h : b.Mem m d) (n : ℕ) :
    (residualIv b (exactIv n)).Mem (m.residual A (val n) / d) := by
  rw [Wedge.residual, sub_div, add_div, mul_div_right_comm, mul_div_right_comm (m.mass _),
    mul_div_right_comm (m.mass _)]
  have i := mem_one
  have q := exact_mem n
  have s := q.pow 2
  have t := q.pow 3
  have u := (i.add q).pow 2
  exact ((h.y.iv.mul (i.sub t)).add (h.z.iv.mul (i.add (q.mul (i.sub (s.div u)))))).sub
    (h.x.iv.mul (t.add (s.mul (i.sub (i.div u)))))

theorem ratio_mem (hm : m.Pos) (h : b.Mem m d) {q : Span} (t : ratioTest b q = true) :
    q.Mem (m.ratio A) := by
  simp only [ratioTest, Bool.and_eq_true] at t
  obtain ⟨⟨⟨xp, yp⟩, l⟩, u⟩ := t
  have x := mem_zero.lt (exact_mem _) xp
  have y := mem_zero.lt (exact_mem _) yp
  have anti := hm.strictAntiOn_residual_div A
  constructor
  · apply (anti.le_iff_ge (hm.ratio_pos A) x).mp
    rw [hm.ratio_eqn, zero_div]
    have s := mem_zero.le (residual_mem h _) l
    rw [le_div_iff₀ h.pos, zero_mul] at s
    exact div_nonneg s x.le
  · apply (anti.le_iff_ge y (hm.ratio_pos A)).mp
    rw [hm.ratio_eqn, zero_div]
    have s := (residual_mem h _).le mem_zero u
    rw [div_le_iff₀ h.pos, zero_mul] at s
    exact div_nonpos_of_nonpos_of_nonneg s y.le

/-! ## Enclosing passage parameters -/

def enclose (a b c q : Iv) : Params Iv :=
  let r := a / b
  let s := a / c
  let j := (q - s) / (s + r * (1 + q))
  let t := 1 + q⁻¹
  let h := q / (1 + r * t) * (1 + j * (1 - r - r * j))
  let k := (q * (1 + j))⁻¹
  let p := j / t
  let f := r / t
  let w := (1 + q * s + f)⁻¹
  let u := Iv.interval 0 1
  ⟨h⁻¹, h, k, w,
    w * (1 - f * p * (1 - p * k) / (1 + p * u)),
    h / (1 + (1 + h * u ^ 2).sqrt)⟩

namespace Params

def test (i : Params Iv) :=
  good i.L && good i.H && good i.K && good i.A && good i.B && good i.C

def slow (i : Params Iv) : Params ℕ :=
  let j := i.map span
  ⟨j.L.hi, j.H.hi, j.K.hi, j.A.lo, j.B.lo, j.C.lo⟩

def fast (i : Params Iv) : Params ℕ :=
  let j := i.map span
  ⟨j.L.lo, j.H.lo, j.K.lo, j.A.hi, j.B.hi, j.C.hi⟩

def extreme (i : Params Iv) (upper : Bool) := bif upper then i.fast else i.slow

def Covers (i : Params Iv) (p : Params ℝ) :=
  Below (i.slow.map val) p ∧ Below p (i.fast.map val)

def CoversWall (i : Params Iv) (m : Wedge) (w : Wall) :=
  ∀ u ∈ Ioo 0 1, i.Covers (params m w u)

private theorem posSpan {s : Span} {x : ℝ} (h : s.Mem x) : 0 ≤ x :=
  (val_nonneg _).trans h.1

theorem covers {i : Params Iv} {p : Params ℝ} (ok : i.test = true)
    (l : i.L.Mem p.L) (h : i.H.Mem p.H) (k : i.K.Mem p.K)
    (a : i.A.Mem p.A) (b : i.B.Mem p.B) (c : i.C.Mem p.C) : i.Covers p := by
  simp only [test, Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨t, u⟩, v⟩, x⟩, y⟩, z⟩ := ok
  have l := span_mem l t
  have h := span_mem h u
  have k := span_mem k v
  have a := span_mem a x
  have b := span_mem b y
  have c := span_mem c z
  have hp : p.Ok := ⟨posSpan l, posSpan h, posSpan k, posSpan a, posSpan b, posSpan c⟩
  exact ⟨⟨ok_val _, hp, l.2, h.2, k.2, a.1, b.1, c.1⟩,
    ⟨hp, ok_val _, l.1, h.1, k.1, a.2, b.2, c.2⟩⟩

end Params

theorem enclose_sound (hm : m.Pos) (hd : 0 < d) {W : Wall} {a b c x : Iv}
    (ha : a.Mem (m.mass W / d)) (hb : b.Mem (m 1 / d))
    (hc : c.Mem (m.mass W.other / d)) (q : x.Mem (m.ratio W))
    (ok : (enclose a b c x).test = true) : (enclose a b c x).CoversWall m W := by
  have r : (a / b).Mem (massR m W) := by
    have t := ha.div hb
    rw [div_div_div_cancel_right₀ hd.ne'] at t
    exact t
  have s : (a / c).Mem (massS m W) := by
    have t := ha.div hc
    rw [div_div_div_cancel_right₀ hd.ne'] at t
    exact t
  have i := mem_one
  have j := (q.sub s).div (s.add (r.mul (i.add q)))
  have t := i.add q.inv
  have h := (q.div (i.add (r.mul t))).mul (i.add (j.mul ((i.sub r).sub (r.mul j))))
  have n := q.mul (i.add j)
  have p := j.div t
  obtain ⟨h', n', p'⟩ := tight W hm
  rw [← h'] at h
  rw [← n'] at n
  rw [← p'] at p
  have k := n.inv
  have f := r.div t
  have w := ((i.add (q.mul s)).add f).inv
  intro u hu
  have z : (Iv.interval 0 1).Mem u := mem_interval
    (by rw [Grid.val_zero]; exact hu.1.le)
    (by rw [Grid.val_one]; exact hu.2.le)
  exact Params.covers ok h.inv h k w
    (w.mul (i.sub (((f.mul p).mul (i.sub (p.mul k))).div (i.add (p.mul z)))))
    (h.div (i.add (i.add (h.mul (z.pow 2))).sqrt))

/-! ## The passages and leaf test -/

/-- Interface for checking one leg (to allow optimizing separately). -/
abbrev LegTest := Bool → Bool → Params ℕ → ℕ → ℕ → Bool

/-- Codes for two successive passages. Each Nat supplies Bernstein
control increments for two legs of one passage, little-endian,
`bits` bits per increment. -/
structure Word where
  fst : ℕ
  snd : ℕ

def tailCode (x : ℕ) := x >>> (bits * (degPred + 1))

def stop (start x : ℕ) := endLeg (endLeg start x) (tailCode x)

def through (leg : LegTest) (upper : Bool) (i : Params Iv) (start x : ℕ) :=
  let p := i.extreme upper
  leg false upper p start x && leg true upper p (endLeg start x) (tailCode x)

def Word.mid (w : Word) := stop 0 w.fst
def Word.last (w : Word) := stop w.mid w.snd

def itinerary (leg : LegTest) (upper : Bool) (i j : Params Iv) (w : Word) :=
  through leg upper i 0 w.fst && through leg upper j w.mid w.snd

theorem through_sound (hm : m.Pos) {W : Wall} {i : Params Iv} (hi : i.CoversWall m W)
    {u v : ℝ} (r : m.ScalarRun W u v) {upper : Bool} {start x : ℕ}
    (t : through checkLeg upper i start x = true) :
    orders upper (val start) (u + 1) → orders upper (val (stop start x)) (v + 1) := by
  obtain ⟨a, b⟩ := (Bool.and_eq_true ..).mp t
  have h : Passage upper (fun _ => (i.extreme upper).map val) (val start) (val (stop start x)) :=
    ⟨_, checkLeg_sound a, checkLeg_sound b⟩
  cases upper
  · exact h.compare (regular W hm true r) fun t ht => (hi t ht).1
  · exact (regular W hm false r).compare h fun t ht => (hi t ht).2

theorem itinerary_sound (hm : m.Pos) {W V : Wall} {i j : Params Iv}
    (hi : i.CoversWall m W) (hj : j.CoversWall m V)
    {u v : ℝ} (r : m.ScalarRun W (-1) u) (s : m.ScalarRun V u v)
    {upper : Bool} {w : Word} (t : itinerary checkLeg upper i j w = true) :
    orders upper (val w.mid) (u + 1) ∧ orders upper (val w.last) (v + 1) := by
  obtain ⟨a, b⟩ := (Bool.and_eq_true ..).mp t
  have z : orders upper (val 0) (-1 + 1) := by
    rw [val_zero, neg_add_cancel]
    cases upper <;> exact le_rfl
  have y := through_sound hm hi r a z
  exact ⟨y, through_sound hm hj s b y⟩

def high (x y : ℕ) := Nat.ble (unit + unit + 1) (x + y)
def low (x y : ℕ) := Nat.ble (x + y + 1) (unit + unit)

def strictTest (leg : LegTest) (i j : Params Iv) (ab lo hi : Word) :=
  itinerary leg false i j ab &&
  (high ab.mid ab.last ||
   (itinerary leg true j i hi && low hi.mid hi.last &&
    itinerary leg false j i lo && high ab.last lo.last))

def Goal (m : Wedge) : Prop :=
  ∀ x y xy yx, m.ScalarRun A (-1) x → m.ScalarRun B x xy →
    m.ScalarRun B (-1) y → m.ScalarRun A y yx →
    0 < x + xy ∨ (y + yx < 0 ∧ 0 < xy + yx)

theorem val_lt {a b c d : ℕ} (h : Nat.ble (a + b + 1) (c + d) = true) :
    val a + val b < val c + val d := by
  rw [Nat.ble_eq] at h
  unfold val
  rw [← add_div, ← add_div, ← Nat.cast_add, ← Nat.cast_add]
  exact div_lt_div_of_pos_right (Nat.cast_lt.mpr h) (pow_pos zero_lt_two _)

theorem val_unit : val unit = 1 := by simp [val, unit]

theorem high_sound {a b : ℕ} {x y : ℝ}
    (u : val a ≤ x + 1) (v : val b ≤ y + 1) (h : high a b = true) : 0 < x + y := by
  have h := (val_lt h).trans_le (add_le_add u v)
  est [h, val_unit]

theorem low_sound {a b : ℕ} {x y : ℝ}
    (u : x + 1 ≤ val a) (v : y + 1 ≤ val b) (h : low a b = true) : x + y < 0 := by
  have h := (add_le_add u v).trans_lt (val_lt h)
  est [h, val_unit]

theorem strict_sound (hm : m.Pos) {i j : Params Iv}
    (ha : i.CoversWall m A) (hb : j.CoversWall m B) {ab lo hi : Word}
    (t : strictTest checkLeg i j ab lo hi = true) : Goal m := by
  intro x y xy yx r s p q
  simp only [strictTest, Bool.and_eq_true, Bool.or_eq_true] at t
  obtain ⟨u, v⟩ := itinerary_sound hm ha hb r s t.1
  rcases t.2 with h | ⟨⟨⟨t₁, z⟩, t₂⟩, h⟩
  · exact .inl (high_sound u v h)
  · obtain ⟨g, k⟩ := itinerary_sound hm hb ha p q t₁
    have j := (itinerary_sound hm hb ha p q t₂).2
    exact .inr ⟨low_sound g k z, high_sound v j h⟩

abbrev Tester := Box → Span → Word → Word → Word → Bool

def test (leg : LegTest) : Tester := fun b q ab lo hi =>
  let i := enclose b.a.iv b.b.iv b.c.iv q.iv
  let j := enclose b.c.iv b.b.iv b.a.iv q.iv⁻¹
  ratioTest b q && i.test && j.test && strictTest leg i j ab lo hi

theorem test_sound (hm : m.Pos) (h : b.Mem m d) {q : Span} {ab lo hi : Word}
    (t : test checkLeg b q ab lo hi = true) : Goal m := by
  simp only [test, Bool.and_eq_true] at t
  obtain ⟨⟨⟨r, a⟩, b⟩, s⟩ := t
  have qa := (ratio_mem hm h r).iv
  have qb : q.iv⁻¹.Mem (m.ratio A.other) := by
    rw [m.ratio_other]
    exact qa.inv
  exact strict_sound hm
    (enclose_sound hm h.pos h.x.iv h.y.iv h.z.iv qa a)
    (enclose_sound hm h.pos h.z.iv h.y.iv h.x.iv qb b)
    s

/-! ## Adaptive subdivision -/

inductive Axis where
  | x | y | z

def Span.mid (s : Span) := (s.lo + s.hi) / 2
def Span.left (s : Span) : Span := ⟨s.lo, s.mid⟩
def Span.right (s : Span) : Span := ⟨s.mid, s.hi⟩

theorem Span.Mem.split {s : Span} {x : ℝ} (h : s.Mem x) :
    s.left.Mem x ∨ s.right.Mem x :=
  (le_total x (val s.mid)).imp (fun k => ⟨h.1, k⟩) (fun k => ⟨k, h.2⟩)

def Box.update (b : Box) (axis : Axis) (f : Span → Span) : Box :=
  match axis with
  | .x => ⟨f b.a, b.b, b.c⟩
  | .y => ⟨b.a, f b.b, b.c⟩
  | .z => ⟨b.a, b.b, f b.c⟩

theorem Box.Mem.split (h : b.Mem m d) (axis : Axis) :
    (b.update axis Span.left).Mem m d ∨ (b.update axis Span.right).Mem m d := by
  obtain ⟨p, x, y, z⟩ := h
  cases axis
  · exact x.split.imp (fun k => ⟨p, k, y, z⟩) (fun k => ⟨p, k, y, z⟩)
  · exact y.split.imp (fun k => ⟨p, x, k, z⟩) (fun k => ⟨p, x, k, z⟩)
  · exact z.split.imp (fun k => ⟨p, x, y, k⟩) (fun k => ⟨p, x, y, k⟩)

inductive Tree where
  | leaf (q : Span) (ab lo hi : Word)
  | node (axis : Axis) (l r : Tree)

def check (t : Tester) : Tree → Box → Bool
  | .leaf q ab lo hi, b => t b q ab lo hi
  | .node axis l r, b =>
      check t l (b.update axis Span.left) && check t r (b.update axis Span.right)

theorem check_sound (hm : m.Pos) {s : Tree}
    (t : check (test checkLeg) s b = true) (h : b.Mem m d) : Goal m := by
  induction s generalizing b with
  | leaf =>
    rw [check] at t
    exact test_sound hm h t
  | node axis _ _ hl hr =>
    rw [check, Bool.and_eq_true] at t
    exact (h.split axis).elim (hl t.1) (hr t.2)

/-! ## Initial boxes and coverage -/

/-- A span in 32nds. -/
def seg (i j : ℕ) : Span := ⟨i * 2 ^ 19, j * 2 ^ 19⟩

def box1 : Box := ⟨seg 32 32, seg 32 33, seg 32 160⟩
def box2 : Box := ⟨seg 32 32, seg 36 160, seg 32 160⟩
def box3 : Box := ⟨seg 32 32, seg 33 36, seg 33 160⟩
def box4 : Box := ⟨seg 32 36, seg 32 32, seg 32 33⟩

private theorem seg_mem (p : 0 < d) {i j : ℕ} {x : ℝ}
    (l : i * d ≤ 32 * x) (r : 32 * x ≤ j * d) :
    (seg i j).Mem (x / d) := by
  constructor
  · apply (le_div_iff₀ p).mpr
    simp only [seg, val, bits, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    est [l]
  · apply (div_le_iff₀ p).mpr
    simp only [seg, val, bits, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    est [r]

private theorem seg_self (p : 0 < d) : (seg 32 32).Mem (d / d) :=
  seg_mem p (by rw [Nat.cast_ofNat]) (by rw [Nat.cast_ofNat])

private theorem initial (hm : m.Pos) (h : Region (m 0) (m 1) (m 2)) :
    box1.Mem m (m 0) ∨ box2.Mem m (m 0) ∨ box3.Mem m (m 0) ∨ box4.Mem m (m 1) := by
  rcases h with ⟨x, y, z, w, hr⟩ | ⟨x, y, z, w⟩
  · have p := hm 0
    have c : (seg 32 160).Mem (m 2 / m 0) := seg_mem p (by est [z]) (by est [w])
    by_cases a : 32 * m 1 ≤ 33 * m 0
    · exact .inl ⟨p, seg_self p, seg_mem p (by est [x]) (by est [a]), c⟩
    right
    by_cases f : 9 * m 0 ≤ 8 * m 1
    · exact .inl ⟨p, seg_self p, seg_mem p (by est [f]) (by est [y]), c⟩
    have g := (hr.resolve_left a).resolve_left f
    exact .inr (.inl ⟨p, seg_self p, seg_mem p (by est [not_le.mp a]) (by est [not_le.mp f]),
      seg_mem p (by est [g]) (by est [w])⟩)
  · have p := hm 1
    right; right; right
    exact ⟨p, seg_mem p (by est [x]) (by est [y]), seg_self p,
      seg_mem p (by est [z]) (by est [w])⟩

theorem complete {s₁ s₂ s₃ s₄ : Tree}
    (h₁ : check (test checkLeg) s₁ box1 = true)
    (h₂ : check (test checkLeg) s₂ box2 = true)
    (h₃ : check (test checkLeg) s₃ box3 = true)
    (h₄ : check (test checkLeg) s₄ box4 = true) : Spec := by
  intro m x y xy yx hm hr
  suffices g : Goal m from g x y xy yx
  rcases initial hm hr with h | h | h | h
  · exact check_sound hm h₁ h
  · exact check_sound hm h₂ h
  · exact check_sound hm h₃ h
  · exact check_sound hm h₄ h

end OAI.MathematicalPhysics.NewtonianGravity.Two.Checks.Mass

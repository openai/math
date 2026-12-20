module
public import OAI.NumberTheory.HeckeWeil.Flats.Press.Meter

/-! The sign jobs on validated paths.

Prove correct reading (in particular, cable reads through live plugs agree with payload
tape), time bounds, dictionary reservation; `Point.result` gives verdict on a consistent
scratch.
-/

set_option autoImplicit false
@[expose] public section
noncomputable section

open Finset

namespace OAI.NumberTheory.HeckeWeil.Flats.Press

open scoped Circuit

namespace Index.Point

variable {c : Scale} {f : Format c} {k : Index f}
variable (x : k.Point) (key : Panel f → c.TaskKey) (ext : c.Exterior) (u : c.Scratch)
variable (see : x.files = k.stage.view u) (v : f.B)

local notation "w" => panel x.front v

/-- Incident cable. -/
def cable (p : f.Side) (i : f.X) : Cable f.D f.B f.X :=
  let e := arc x.front v p
  ((e.1, (w).turn p + i), e.2)

lemma feed_eq (b) (p : f.Side) (i) :
    x.row.graph.feed b (v, i) p = b (x.cable v p i) := by
  rcases p with ⟨d, _ | _⟩
  · simp [Frame.feed, cable, panel, arc, origin]
  · rfl

lemma size_eq (p : f.Side) (i) :
    (x.row.gate (v, i)).w p = x.row.width (x.cable v p i) := by
  rcases p with ⟨d, _ | _⟩
  · simp [cable, panel, arc, origin]; rfl
  · exact x.ok.1.good.2 (v, i) (d, true)

/-- Actual evaluation job inputs. -/
def data : Inbox c := (k.job key x.front v).input ext u

local notation "y" => x.data key ext u v

lemma access (n) (h : (w).on n) :
    (y) ((w).ports.number n) = fetch ext u (k.sources x.front v n) :=
  Ports.input _ (key w) _ _ _ ((w).live n |>.mpr h)

lemma letter (i : f.X) :
    (w).letter i y = x.front.1.lines.ext (air ext) (v, i) := by
  funext j
  cases h : socket x.front v (i.1, j) with
  | none =>
    unfold socket at h
    simp [Panel.letter, panel, Lines.ext, Lines.spot, socket, h]
  | some o =>
    obtain ⟨_, inp, shift⟩ := input_ok x.front v (i.1, j) o.1 o.2 h
    have on : (w).on (line (i.1, j)) := by simp [line, Panel.on, shift]
    have src : (y) ((w).ports.number (line (i.1, j))) = ext o.1 := by
      rw [x.access _ _ _ _ _ on, ← inp]
      exact outer_get ..
    unfold socket at h
    simp only [Panel.letter, shift, Option.elim_some, Lines.ext, Lines.spot, h,
      Option.map_some, air]
    unfold Panel.airBit; rw [src]

include see

lemma gate (i) : (w).gate k i y = x.row.gate (v, i) := by
  rw [Panel.gate, x.access _ _ _ _ main trivial]
  change k.s.gate (k.s.o.see (fetch ext u (inner _)) i) = k.s.gate (x.files.1 (v, i))
  rw [see, inner_get]; rfl

lemma start (p) (i) (j) :
    (w).start k i p y + j = x.off (arc x.front v p) ((w).turn p + i) j := by
  rw [off, ← x.offset, see, Panel.start, x.access _ _ _ _ (index p) trivial]
  have : fetch ext u (k.sources x.front v (index p)) =
      u (k.p.loc (arc x.front v p).1) := inner_get ..
  rw [this]; rfl

/-- Feed is exactly from payload tape. -/
lemma feed (i) :
    (w).feed k i y = x.row.graph.feed (x.payload.get u).val (v, i) := by
  funext p
  rw [Panel.feed, x.gate _ _ _ see, size_eq, Panel.strip, feed_eq, get]
  apply Ribbon.parse_eq
  intro j hj
  rw [x.start _ _ _ see, Panel.stripBit]
  have g := (x.part_valid (arc x.front v p) ((w).turn p + i) j hj).1
  rw [x.access _ _ _ _ (plug p _) g]
  exact congrFun (inner_get _ _ _) (x.loc (x.cable v p i) j).2

lemma lap (i) : (w).time k i y ≤ maxLap c := by
  rw [Panel.time, x.gate _ _ _ see]
  have h : (∑ p, (x.row.gate (v, i)).w p) ≤ f.loadCap := x.ok.1.load _
  oom [Panel.ext_time_le]

/-- Cable reads on a side, summed over lanes, fit in plug allowance. -/
lemma per_side (p) : (∑ i, ((w).gate k i y).w p) ≤ ((w).want p).val * c.q := by
  calc
    _ = claim x.front (arc x.front v p) := by
      rw [← x.bits_sum]
      apply Fintype.sum_equiv (Equiv.addLeft ((w).turn p))
      intro i
      rw [x.gate _ _ _ see, size_eq, x.bits_eq]; rfl
    _ ≤ _ := by
      change _ ≤ (chunks x.front (arc x.front v p)).val * _
      rw [x.chunks_eq]
      exact ((Nat.div_lt_iff_lt_mul (by oom)).mp (Nat.lt_succ_self _)).le

/-- Also charge metadata and exterior; covered by arity × q. -/
lemma total_time :
    (∑ i, (w).time k i y) ≤ 8 * ((w).ports.size.val + 1) * c.q := by
  rw [mul_assoc]
  apply le_trans _ (Nat.le_mul_of_pos_left _ (by decide))
  unfold Panel.time
  rw [sum_add_distrib, sum_add_distrib, Panel.ext_time_sum, Panel.arity, add_mul, add_mul]
  exact add_le_add (add_le_add (by oom) le_rfl) (by
    rw [sum_comm, sum_mul]
    exact sum_le_sum fun _ _ => x.per_side _ _ _ see _ _)

omit see

/-- Gate factor on cable data. -/
def factor (b) (z : f.Pos) :=
  (x.row.gate z).sign (x.front.1.lines.ext (air ext) z) (x.row.graph.feed b z)

lemma cast (i : ℤ) (h : |i| ≤ 1) : (SignType.sign i : ℚ) = (i : ℚ) := by
  rw [abs_le] at h
  rcases (show i = -1 ∨ i = 0 ∨ i = 1 by omega) with rfl | rfl | rfl <;> norm_num

include see in
lemma sign (d : c.Dictionary)
    (works : (w).Computes k (d (w).ports.size (key w))) :
    ((k.job key x.front v).eval d ext u : ℚ) =
      ∏ i, (x.factor ext (x.payload.get u).val (v, i) : ℚ) := by
  change ((d (w).ports.size (key w)).eval ((w).ports.size.val + 1) y : ℚ) = _
  rw [works y (x.lap _ _ _ see _) (x.total_time _ _ _ see _), cast_sign_prod]
  refine prod_congr rfl fun i _ => ?_
  rw [Panel.sign, x.gate _ _ _ see, x.letter, x.feed _ _ _ see]
  exact cast _ (x.ok.1.small _ _ _)

/-- Product on cable assignment. -/
def product (b : ↥(x.row.input)) := ∏ z, (x.factor ext b.val z : ℚ)

lemma value : k.stage.value x.front x.files ext =
    2 ^ x.front.1.exponent.val * ∑ b, x.product ext b := by
  change _ * ((x.row.eval _) : ℚ) = _
  rw [Row.eval, ← sum_attach, attach_eq_univ, Int.cast_sum]
  simp only [Int.cast_prod]; rfl

end OAI.NumberTheory.HeckeWeil.Flats.Press.Index.Point

namespace OAI.NumberTheory.HeckeWeil.Flats.Press.Index

open scoped Circuit

variable {c : Scale} {f : Format c} (k : Index f)

/-- Dictionary obligation for evaluation jobs. -/
def Works (key : Panel f → c.TaskKey) (d : c.Dictionary) : Prop :=
  ∀ w i, Panel.Computes w k (d i (key w))

lemma reserve {n} (no : n < c.p) :
    ∃ key, Reserved n (n + 1) (k.Works key) :=
  dedicate (fun w => Panel.Computes w k) (fun w => w.computes k)
    (short_of_width _ _ (by oom)) no

lemma Point.result {k : Index f} (x : k.Point) {key d} (h : k.Works key d)
    (ext : c.Exterior) (u : c.Scratch) (see : x.files = k.stage.view u) :
    verdict d ext u (k.job key x.front) = x.product ext (x.payload.get u) := by
  rw [product, Fintype.prod_prod_type]
  exact prod_congr rfl fun _ _ => x.sign key ext u see _ d (h _ _)

end OAI.NumberTheory.HeckeWeil.Flats.Press.Index

module
public import OAI.NumberTheory.HeckeWeil.Flats.Press.Cache

/-! Checking the cells: payload synthesis, digit totals.

Third verification job family in layer, after survey and cashier.
-/

set_option autoImplicit false
@[expose] public section
noncomputable section

open Finset

namespace OAI.NumberTheory.HeckeWeil.Flats.Press

open scoped Circuit Classical

namespace Turn

variable {c : Scale} {f : Format c} (t : Turn f)

/-- Digit report. -/
@[oom_inline] abbrev Returns := Form c t.Cells Unit

/-- Intended digit report. -/
def returns (j : t.Digits) : t.Returns := fill c fun w _ => (j w).val

lemma returns_eq (j w k) : (t.returns j w k).val = ∑ y, (j (w, y)).val :=
  fill_eq c (fun w _ => (j w).val) _ _ (by oom)

lemma roll_returns (j) : roll (t.returns j) () = ∑ w, (j w).val :=
  roll_eq (fun w _ => (j w).val) _ (t.returns_eq j) ()

/-- Parameters to job: mode, plus shifts and sites for pulls. -/
@[oom_inline] abbrev Card := Bool × (t.g.C → t.Y × t.g.S)

/-- Validator for cell jobs. -/
abbrev Builder := Validator c t.Card (Option t.g.C) Unit

namespace Memory

variable {t : Turn f} {P : t.Protocol} {s : Stock f} (m : Memory P s)

/-- Local test: check pulled data parses, check cell word canonical given this data, and
contribute recovered digit. -/
def check (a : t.Card) (w : Word c) (file : t.g.C → Word c) : Mark Unit :=
  (∃ v : t.g.C → t.Cache, m.save ∘ v = file ∧
    w = m.write ((a.1, fun k => ((a.2 k).2, v k)), m.digit w), fun _ => (m.digit w).val)

lemma check_save (a w v) :
    m.check a w (m.save ∘ v) =
      (w = m.write ((a.1, fun k => ((a.2 k).2, v k)), m.digit w), fun _ => (m.digit w).val) := by
  unfold check
  have e (v') : m.save ∘ v' = m.save ∘ v ↔ v' = v :=
    ⟨fun h => funext fun k => m.save.injective (congrFun h k), by rintro rfl; rfl⟩
  simp [e]

/-- One lap's test: cell chunk and one box chunk per pull. -/
def construct (a : t.Card) (y : t.Y) (z : Option t.g.C → Bits c.q) :=
  m.check a (m.o.see (z none) y) fun k => m.o.see (z (some k)) ((a.2 k).1 + y)

lemma builder :
    ∃ v : t.Builder, Reserved (m.n + 2) (m.n + 3) (v.Need m.construct) := by
  refine Validator.build _ (fun a y l => ?_) (by oom) (by oom)
    (short_of_width _ _ (by oom)) (by oom) (by have := m.room; omega)
  exact (Read.map ((m.o.read (l none) y).pair
      (Read.array fun k => m.o.read (l (some k)) ((a.2 k).1 + y)))
    (fun p => m.check a p.1 p.2)).le (by intro; oom)

/-- Cell file chunk by base. -/
def loc : t.Cells → c.Inner := m.cell.p.loc

/-- Issue jobs: batch lookup addresses for pulled boxes. -/
def build (v : t.Builder) (p : t.Pat) (mode : Bool) (r : t.Returns) :=
  let pull := (p.plan mode).pull
  let source := batch m.box.loc (fun q : t.Cells × t.g.C => (pull q.1 q.2).1)
  v.jobs (fun w => (mode, fun k => (pull w k).2)) r fun w k =>
    if h : k.isSome then source (w, k.get h) else m.loc w

@[wire_rule] lemma build_gates (v : t.Builder) :
    Gates (fun p : t.Pat × Bool × t.Returns => m.build v p.1 p.2.1 p.2.2)
      (toll c ⌜210000⌝) := by
  unfold build
  wire [v.jobs_gates (I := t.Cells) (by oom) (by oom)]; oom

end Memory

namespace Point

variable {t : Turn f} {P : t.Protocol} {s : Stock f} (x : Point P s) (m : Memory P s)

lemma sum_inject {I J : Type} [Fintype I] [Fintype J] (g : J → ℕ)
    {e : I → J} (he : Function.Injective e) :
    ∑ i, g (e i) ≤ ∑ j, g j := by
  rw [← sum_image (f := g) (s := univ) he.injOn]
  exact sum_le_sum_of_subset (subset_univ _)

/-- Per-page charge: use injectivity at base level to bound across all pulls. -/
lemma build_uses (v : t.Builder) (mode r a) :
    (∑ w, (m.build v x.net mode r w).uses a) ≤ rent c := by
  simp only [Memory.build, Validator.jobs, v.uses, Fintype.sum_option, sum_add_distrib]
  have le := sum_inject
    (fun z : t.Boxes × t.g.S => if (m.box.loc z.1).1 = a then 1 else 0)
    ((x.net.plan mode).base_inj (x.valid.bij mode).1)
  rw [Fintype.sum_prod_type] at le
  conv_rhs at le => rw [Fintype.sum_prod_type_right]
  exact le_trans (Nat.add_le_add (m.cell.p.charge a)
    (le.trans (sum_le_sum fun _ _ => m.box.charge a))) (by oom)

/-- Given box file correct, jobs verify exactly cell file and returns (relative to digits
read). -/
lemma built (v : t.Builder) (d e u) (need : v.Need m.construct d)
    (z) (hb : m.saved.get u = x.boxes m z) (b : t.CellFile) (get : m.cell.tape.get u = b)
    (j) (tj : m.digits b = j) (r) :
    verdict d e u (m.build v x.net (x.mode z) r) =
      yes (b = x.cells m z j ∧ r = t.returns j) := by
  let g (w) : Mark Unit := (b w = x.cells m z j w, fun _ => (j w).val)
  dsimp only [Memory.build]
  rw [need.eval _ _ _ _ _ (fun i y => g (i, y))]
  · rw [claims_iff _ (t.returns j) (t.returns_eq j)]
    simp only [g, ← funext_iff]
  · intro i y
    let seat := (x.net.plan (x.mode z)).pullNode
    let arg : t.Card := (x.mode z, fun k => ((x.net.plan (x.mode z)).pull i k).2)
    change m.check arg (m.cell.tape.get u (i, y))
      (fun k => m.saved.get u (seat ((i, y), k)).1) = _
    rw [hb, get]
    subst j
    exact m.check_save arg (b (i, y)) (fun k => x.cache z (seat ((i, y), k)).1)

end OAI.NumberTheory.HeckeWeil.Flats.Press.Turn.Point

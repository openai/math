module
public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Hem
public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Registry.Token
public import OAI.NumberTheory.Langlands.BlochKato.TP.Spike.Lift
public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Desk.Carriage
public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Desk.Evaluator

/-! # Passenger interface -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Script.Registry
open Spike ED Poles ArithmeticGeometry.Langlands.Script Compiler
open scoped Scalar

variable {C : Ac.{0}} [Abel C] {α P V : Type} [AddCommGroup P] [Lattice P]
  {b : Board C α P V} [Scalar C] [Division] [TorsionData] [Module ℝ P] [Poles P]
  {D : Desk b} [AddCommGroup V]
  {h : V → ℝ} {n : ℕ}

/-- Driver kit for all axes. -/
structure Motor (D : Desk b) (h : V → ℝ) (n : ℕ) where
  mv : ∀ i, D.Carriage i
  ev : ∀ i, D.Evaluator i h n

namespace Motor
variable (m : Motor D h n)

def tag (i : α) (p : P) (v : V) (d : ℚ) (f : Torsion.P → K0) : D.R :=
  (m.ev i).eval v d f * (m.mv i).t p

theorem tag_fine (i p v d f) :
    D.Fine (axial i (cover (offset p) + ((d : ℚ) * h v, 0))) (m.tag i p v d f) := by
  rw [add_comm, map_add]
  exact ((m.ev i).fine v d f).mul ((m.mv i).fine p)

def key (i : α) (p : P) : (col : Option (Lens V)) → Block.Coord col → D.R
  | none, _ => (m.mv i).t p
  | some l, j => m.tag i p l.v l.width (l.theta j)

def driver (e : Bool ↪ α) (a : Block P V) : a.Index → D.R :=
  m.key (e a.axis) a.p a.col
end Motor

/-- Padded solubility on this board at the given pair. -/
def Bookable (b : Board C α P V) (e : Bool ↪ α) (c : Champ P V) : Prop :=
  c.Valid ∧ ∀ ε : ℝ, 0 < ε → ∃ x, c.Solves (liftAllowed b e ε) x ∧ x c.sel ≠ 0

/-- Extension from a pair by zero. -/
def flat {α T : Type} [Zero T] (e : Bool ↪ α) (q : Bool → T) : α → T :=
  Function.extend e q 0

/-- Bundle of stencils for one request. -/
structure Coach (D : Desk b) (c : Champ P V) where
  x : c.Index → Stencil α D.R
  z : Fin c.n → Stencil α D.R
  inv : Stencil α D.R

structure Carries (m : Motor D h n) (e : Bool ↪ α) (d : Ruler) (c : Champ P V)
    (w : Coach D c) : Prop where
  x (j) : D.Hem d (flat e (xFee (c.block j.1))) (w.x j)
  z (i) : D.Hem d (flat e (zFee h (c.block i))) (w.z i)
  inv : D.Hem d (flat e (invFee c)) w.inv
  inverse : (w.x c.sel).total * w.inv.total = 1
  linear (r k i) : ∑ j, c.eqn i j • (w.x j).slice r k = 0
  block (i j r k) (hr : r ≠ e (c.block i).axis) :
    m.driver e (c.block i) j * (w.z i).slice r k = (w.x ⟨i,j⟩).slice r k

section
variable {β T : Type} [Zero T]

omit [Division] [TorsionData] in
@[simp] theorem flat_apply (e : Bool ↪ β) (q : Bool → T) (i) :
    flat e q (e i) = q i := e.injective.extend_apply _ _ _

omit [Division] [TorsionData] in
@[simp] theorem flat_of_notMem (e : Bool ↪ β) (q : Bool → T) {i} (hi : i ∉ Set.range e) :
    flat e q i = 0 := Function.extend_apply' q (0 : β → T) i hi

end

omit [AddCommGroup V]

theorem pair_hem {d : Ruler} {e : Bool ↪ α} {q} {s}
    (hs : D.Hem d (flat e q) s) (a) : s.OnPair (e a) (e (!a)) := by
  refine hs.onPair (fun r hr hr' => flat_of_notMem _ _ ?_)
  rintro ⟨b,rfl⟩
  cases a <;> cases b <;> contradiction

theorem thin_hem [Nonempty α] {d : Ruler} {e : Bool ↪ α} {q} {s}
    (hs : D.Hem d (flat e q) s) (hq : ∀ j, -(q j).2 = (q j).1) :
    s.Thin := by
  apply hs.thin
  intro i
  by_cases hi : i ∈ Set.range e
  · obtain ⟨_, rfl⟩ := hi
    simp [hq]
  · simp [flat_of_notMem _ _ hi]

end OAI.NumberTheory.Langlands.BlochKato.TP.Script.Registry

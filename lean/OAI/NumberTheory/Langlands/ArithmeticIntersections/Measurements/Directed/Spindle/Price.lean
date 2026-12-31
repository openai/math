module
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Spindle.StarBound.Rigidity
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Spindle.Motion
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Plus

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Spindle
open Curvature Pricing.Prism Spool
open scoped Ac

variable {I : Type} {c : Clock I} {D : Ac.{0}} [Tensor D] [Abel D] [Measured D]
  [LengthComplete D] [TensorMeasured D] {F : Frame c D} {h : F.Valid}

/-! D:curve register motion: powered wires and measured squared displacement.
-/

/-- Nonempty lists of registers, bracketed. -/
inductive Row
| tip
| ch (s t : Row)

namespace Row

def shape : Row → Shape :=
  Row.rec (motive := fun _ => Shape) .leaf (fun _ _ => .pair)

abbrev pos (r : Row) := r.shape.pos

instance (r : Row) : Nonempty r.pos := by
  induction r with
  | tip => exact ⟨()⟩
  | ch _ _ ih _ => exact ⟨Sum.inl (Classical.choice ih)⟩

/-- Any positive finite number of registers. -/
theorem coverage (l : ℕ) (hl : 0 < l) : ∃ r : Row, Nonempty (r.pos ≃ Fin l) := by
  induction l with
  | zero => omega
  | succ k ih =>
    by_cases hk : k = 0
    · subst k
      exact ⟨tip, ⟨Equiv.ofUnique Unit (Fin 1)⟩⟩
    obtain ⟨r, ⟨e⟩⟩ := ih (by omega)
    exact ⟨ch r tip, ⟨(e.sumCongr (Equiv.ofUnique Unit (Fin 1))).trans finSumFinEquiv⟩⟩

variable (c)

lemma total (a : Letter) (i : I) :
    Nat.card (full c.timer a i) * Real.exp (-spend c.timer a i) = 1 := by
  have : 0 < Nat.card a.sym := Nat.card_pos
  unfold spend full day
  rw [Nat.card_fun, Nat.card_fin, a.size_eq, Real.exp_neg, Real.exp_nat_mul,
      Real.exp_log (by positivity), Nat.cast_pow]
  exact mul_inv_cancel₀ (by positivity)

def cell (a : Letter) : PureWire c where
  idx := full c.timer a
  energy := spend c.timer a
  bounded_energy := ⟨a.size, .of_forall fun i => by
    have h : 0 ≤ a.size := by
      rw [a.size_eq]
      apply Real.log_nonneg
      exact_mod_cast (show 0 < Nat.card a.sym from Nat.card_pos)
    refine ⟨(neg_nonpos.mpr h).trans ?_, ?_⟩
    · unfold spend
      positivity
    · unfold spend
      rw [Nat.cast_pow, mul_comm]⟩
  bounded_mass := ⟨1, .of_forall fun i => (total c a i).le⟩

variable {c}

def bus (c : Clock I) (r : Row) : (r.pos → Letter) → PureWire c :=
  Row.rec (motive := fun r => (r.pos → Letter) → PureWire c)
    (fun d => cell c (d ())) (fun _ _ l r d =>
      (l (d ∘ Sum.inl)).tensor (r (d ∘ Sum.inr))) r

/-- The total motion flag is the external product of the flags
on the powered registers. -/
def flag (r : Row) : ∀ (d : r.pos → Letter), (r.pos → Vapor h) → F.Flag (bus c r d) :=
  Row.rec (motive := fun r =>
      ∀ (d : r.pos → Letter), (r.pos → Vapor h) → F.Flag (bus c r d))
    (fun d x => (x ()).read.flag (cell c (d ())))
    (fun _ _ l r d x => F.pack _ _
      (l (d ∘ Sum.inl) (x ∘ Sum.inl)) (r (d ∘ Sum.inr) (x ∘ Sum.inr))) r

/-- Bus coordinates, unbracketed. -/
def channel (c : Clock I) (r : Row) :
    ∀ (d : r.pos → Letter) (i), (bus c r d).idx i ≃ tape c.timer d i :=
  Row.rec (motive := fun r =>
      ∀ (d : r.pos → Letter) (i), (bus c r d).idx i ≃ tape c.timer d i)
    (fun d i => (Equiv.piUnique (fun j : Unit => full c.timer (d j) i)).symm)
    (fun s t l r d i =>
      ((l (d ∘ Sum.inl) i).prodCongr (r (d ∘ Sum.inr) i)).trans
        (Equiv.sumPiEquivProdPi
          (fun j : s.pos ⊕ t.pos => full c.timer (d j) i)).symm)
    r

variable (c) (r : Row) (d : r.pos → Letter)

/-- One-copy alphabet. -/
abbrev word := ∀ j, (d j).sym

/-- Read the letters along the copies. -/
def paths : Layout (copies c) (r.word d) (bus c r d) := fun i =>
  (channel c r d i).trans ⟨(fun x j k => x k j), (fun y k j => y j k),
    fun _ => rfl, fun _ => rfl⟩

variable {c} [Fintype (r.word d)] [DecidableEq (r.word d)]

/-- V of the curvature proposition: squared displacement under the involution
on the powered registers. -/
def excursion (x : r.pos → Vapor h) (T : Matrix (r.word d) (r.word d) ℚ)
    (u : T * T = 1) :=
  displacement (paths c r d) T h.toLaw (r.flag d x) u

end Row

/-- A generic rational price satisfying the full quantitative
curvature inequality and the width metric formula. -/
structure ArcPrice (h : F.Valid) (p : Tensor.Price (Vapor h × ℝ) ℚ) : Prop where
  law : p.Law .trivial
  iso (x y : Vapor h) (s t : ℝ) :
    p.gap .trivial (x, s) (y, t) = √(x.read.d y.read ^ 2 + (s-t)^2)
  curve (r : Row) (d : r.pos → Letter) [Fintype (r.word d)] [DecidableEq (r.word d)]
      (x : r.pos → Vapor h) (T : Matrix (r.word d) (r.word d) ℚ) (u : T * T = 1) :
    Curved (d := fun j => (d j).sym) p T (fun t i => (x i, t)) (r.excursion d x T u)

theorem ArcPrice.cost {p} (hp : ArcPrice h p)
    (r : Row) (d : r.pos → Letter) [Fintype (r.word d)] [DecidableEq (r.word d)]
    (T : Matrix (r.word d) (r.word d) ℚ) (u : T * T = 1) (x y : r.pos → Vapor h × ℝ) :
    p.eval (ratFormat (fun j => (d j).sym) x y) (fun ab => T ab.2 ab.1)
      = (ratCost (d := fun j => (d j).sym) p T x y : WithBot ℝ) := by
  unfold ratCost
  cases e : p.eval (ratFormat (fun j => (d j).sym) x y) (fun ab => T ab.2 ab.1) with
  | coe z => rfl
  | bot =>
    have hz : T = 0 := Matrix.ext fun i j => congrFun (hp.law.bot_iff.mp e) (j, i)
    rw [hz, zero_mul] at u
    exact (zero_ne_one u).elim

structure Arc (h : F.Valid) : Prop where
  price : ∃ p, ArcPrice h p
  star : StarBound h
  /-- In particular: the angle wedge exists for any such pair. -/
  pair {x y : Assignment F} {v w} (hx : x.Gaussian v) (hy : y.Gaussian w) :
    x.PairLaw y v w
  rays {x y : Assignment F} {v w} (hx : x.Gaussian v) (hy : y.Gaussian w)
      (a : Assignment.Wedge x y) : ‖a.u‖^2 = v ∧ ‖a.v‖^2 = w
  read {x : Assignment F} {v} (hx : x.Gaussian v) : (Vapor.encode h x).read = x
  /-- Any recovered family: antipodality and the motion constant. -/
  recovered {m} {x : Fin m → Assignment F} (hx : Recovered h.toLaw x) :
    (∀ i j, i ≠ j → x i + x j = 0) ∧
    (2 ≤ m → ∀ i, (x i).cost h.toLaw = Real.log 2)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Spindle

module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.NonlinearStack.Stock


open OAI.Analysis.AsymptoticField.GaugeSpace
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.NonlinearStack

open Analysis.AsymptoticField DifferentialLayer
open scoped Matrix.Norms.Elementwise

abbrev Slot (J : ℕ) := Fin (J+1)
abbrev Node (J : ℕ) := Fin (J+2)

/-- Numerical parameters.

* `ell` is the wavelength (end value at last node is a dummy).
* `w` is its minus log norm.
* `a` is a precision set by the wavelength separation from
  the preceding slot.
* `h` is a precision ≤ `a`, setting how far apart the seed
  and frozen knob can be.
* `p` bounds costs in a cell.
* `q` bounds costs for stress transmission in frozen systems.
-/
structure Terms [Scale] (J : ℕ) where
  ell : Node J → 𝓡
  w : Node J → ℝ
  a : Node J → ℝ
  h : Slot J → ℝ
  p : Slot J → ℝ
  q : ℝ

variable {J : ℕ} {A : Type}

namespace Terms

variable [Scale] (t : Terms J)

def total : ℝ := (J + 2 : ℝ) * t.q

def b (i : Slot J) : ℝ := t.a i.succ + 20 * tax (t.p i)

structure OK : Prop where
  norm_ell (j) : ‖t.ell j‖ = Real.exp (-t.w j)
  p_pos (i) : 0 < t.p i
  q_pos : 0 < t.q
  floor (j) : 100000 * t.total ≤ t.a j
  amp_lo (i : Slot J) : t.a i.succ + 50 * tax (t.p i) ≤ t.h i
  amp_hi (i) : t.h i ≤ t.a i.castSucc
  gap (i : Slot J) : t.a i.succ + 100 * tax (t.p i) ≤ t.w i.succ - t.w i.castSucc

end Terms

/-! ## Slot pivots -/

def KPred (P : A → Prop) (k : LayerSplice.Knob A) : Prop := VPred P k.1 ∧ SPred P k.2

/-- A frozen state with inverse pivot. -/
structure Seat (A : Type) where
  F : Defo A
  m : Vec A
  X : State A
  /-- Linear right inverse. Usually only corrects the state; also
  corrects the source when tuning against a growing mode. -/
  back : State A → LayerSplice.Knob A

namespace Seat

variable (u : Seat A)

def knob : LayerSplice.Knob A := (u.m, u.X)

section
variable [CommRing A] (c : Cell A)

def sigma : Mat3 A := c.fStress u.F 0 u.X.1

variable [Algebra ℚ A]

def pivot (k : LayerSplice.Knob A) : State A := c.lin u.F u.X.1 0 0 k.1 k.2

/-- Admissible knob correction (round trip test). -/
def latch (k : LayerSplice.Knob A) : Prop := u.back (u.pivot c k) = k

/-- Response to child stress. -/
def shift (S : Mat3 A) : LayerSplice.Knob A := u.back (-(c.lin u.F u.X.1 0 S 0 0))

/-- Stress transmitted to parent level. -/
def send (S : Mat3 A) : Mat3 A :=
  c.linStress u.F u.X.1 0 S (u.shift c S).2.1

end

section
variable [Scale] [CommRing A] [Algebra ℚ A] [Module 𝓡 A]
variable (s : LayerSplice.Stock A) (c : Cell A) (P : A → Prop)

/-- Hypotheses on the right inverse. `P` is a locality constraint
at the child node: compactness, apertures and independence of
later angles. -/
structure Pivot (p : ℝ) : Prop where
  right ⦃x r⦄ :
    SPred P x → (s.res c).B x r → u.pivot c (u.back x) = x
  localize ⦃x r⦄ :
    SPred P x → (s.res c).B x r → KPred P (u.back x)
  cost ⦃x r⦄ :
    SPred P x → (s.res c).B x r → s.knob.B (u.back x) (r+p)
  add ⦃x y r⦄ :
    SPred P x → SPred P y → (s.res c).B x r → (s.res c).B y r →
    u.back (x+y) = u.back x + u.back y
  smul (a : 𝓡) ⦃x r⦄ :
    SPred P x → (s.res c).B x r → u.back (a • x) = a • u.back x

/-- Frozen solution and transmission bounds (local price p; stress
price q). -/
structure Ready (p q : ℝ) : Prop extends u.Pivot s c P p where
  fRes : c.fRes u.F 0 u.m u.X = 0
  knob_loc : KPred P u.knob
  knob_bound : s.knob.B u.knob p
  F_bound : s.F.B u.F p
  sigma_bound : s.S.B (u.sigma c) q
  send_cost ⦃S r⦄ : MPred P S → s.S.B S r → s.S.B (u.send c S) (r+q)

end

end Seat

/-- Family condition on a right inverse. -/
def Mark.Back [Scale] [CommRing A] (m : Mark A) (s : LayerSplice.Stock A) (c : Cell A)
    (P : A → Prop) (f : 𝓡 → State A → LayerSplice.Knob A) : Prop :=
  ∀ ⦃x r⦄, m.state.ok x →
    (∀ t : 𝓡, ‖t‖ < 1 → SPred P (x t) ∧ (s.res c).B (x t) r) →
    m.knob.ok (fun t => f t (x t))

/-! ## Full stack -/

def knobAt (z : Run A J) (i : Slot J) : LayerSplice.Knob A := (z.m i, z.X i)

def dataAt [CommRing A] (w : Stack A J) (z : Run A J) (i : Slot J) : LayerSplice.Inputs A :=
  (z.F i.castSucc, w.supplied z i, knobAt z i)

/-- Frozen stack and actual inputs. -/
structure Batch (A : Type) (J : ℕ) extends Frame A J where
  back : Slot J → State A → LayerSplice.Knob A
  root : Defo A
  /-- Seed knob, to be corrected by latch elements. -/
  seed : Slot J → LayerSplice.Knob A

def Batch.seat (b : Batch A J) (i : Slot J) : Seat A where
  F := b.F i.castSucc
  X := b.X i
  m := b.m i
  back := b.back i

section

variable [Scale] [NormedCommRing A] [IsUltrametricDist A] [Algebra ℚ A]
  [NormedAlgebra 𝓡 A]
variable (w : Stack A J) (s : LayerSplice.Stock A) (t : Terms J) (b : Batch A J) (k : Node J)

/-- Ambient hypotheses. -/
structure Setup : Prop extends w.Structure where
  stock : (Stock.OK s)
  terms : t.OK
  constants (j) (k : 𝓡) : w.pref j (algebraMap 𝓡 A k)
  ell_eq (j) : w.ell j = algebraMap 𝓡 A (t.ell j)
  cell (i) : CellLaw s (w.cell i) (t.p i) (t.a i.castSucc)

/-- Hypotheses up through k. -/
structure Ready : Prop where
  F_loc (j) : j ≤ k → DPred (w.pref j) (b.F j)
  seat (i : Slot J) : i.succ ≤ k →
    (b.seat i).Ready s (w.cell i) (w.compactAt i.succ) (t.p i) t.q
  seam (i : Slot J) : i.succ ≤ k →
    s.F.B ((w.cell i).fChild (b.F i.castSucc) (b.X i).1 - b.F i.succ) (-t.a i.succ)
  root_loc : DPred (w.pref 0) b.root
  root_close : s.F.B (b.root - b.F 0) (-t.a 0)
  seed_loc (i : Slot J) : i.succ ≤ k → KPred (w.compactAt i.succ) (b.seed i)
  seed_close (i : Slot J) : i.succ ≤ k →
    s.knob.B (b.seed i - (b.seat i).knob) (-t.h i)

end

section

variable [CommRing A] [Algebra ℚ A] [TopologicalSpace A]
variable (w : Stack A J)

/-- Stack equations through k. -/
structure Done (k : Node J) (z : Run A J) : Prop where
  F (i : Slot J) : i.succ ≤ k →
    z.F i.succ = (w.cell i).child (z.F i.castSucc) (z.X i).1
  S (i : Slot J) : i.succ ≤ k →
    z.S i.castSucc = (w.cell i).stress (z.F i.castSucc) (w.supplied z i) (z.X i).1
  last : z.S k = 0
  res (i : Slot J) : i.succ ≤ k →
    (w.cell i).res (z.F i.castSucc) (w.supplied z i) (z.m i) (z.X i) = 0

variable [Scale] (s : LayerSplice.Stock A) (t : Terms J) (b : Batch A J) (k : Node J) (z : Run A J)

/-- Solution criterion (unique). -/
structure Solved : Prop extends Done w k z where
  region : w.Region z
  tail (j) : k < j → z.F j = 0 ∧ z.S j = 0
  blank (i : Slot J) : k < i.succ → knobAt z i = 0
  root : z.F 0 = b.root
  latch (i : Slot J) : i.succ ≤ k → (b.seat i).latch (w.cell i) (knobAt z i - b.seed i)
  F_near (j) : j ≤ k → s.F.B (z.F j - b.F j) (-t.a j)
  knob_near (i : Slot J) : i.succ ≤ k →
    s.knob.B (knobAt z i - (b.seat i).knob) (-t.b i)
  S_bound (j) : s.S.B (z.S j) t.q

/-- Additional conclusions. -/
structure Yield : Prop extends Solved w s t b k z where
  symm (j) : (z.S j).transpose = z.S j
  bound (i : Slot J) : i.succ ≤ k → s.ins.B (dataAt w z i) (t.p i)
  latch_cost (i : Slot J) : i.succ ≤ k →
    (s.res (w.cell i)).B ((b.seat i).pivot (w.cell i) (knobAt z i - b.seed i))
      (-t.b i + tax (t.p i))
  /-- Sharper estimate if seeding along a mode at the last active slot. -/
  seed_est (i : Slot J) : i.succ = k →
    (b.seat i).pivot (w.cell i) (b.seed i - (b.seat i).knob) = 0 →
    s.knob.B (knobAt z i - b.seed i)
      (10 * tax (t.p i) - min (2 * t.h i) (t.a i.castSucc))

end

/-! ## Solver

Define it by the actual Picard iteration. This makes clear its
dependency on inputs and independence of gauges.
-/

abbrev Sheet (A : Type) (J : ℕ) :=
  (Node J → Defo A) × (Node J → Mat3 A) × (Slot J → LayerSplice.Knob A)

def write (z : Run A J) : Sheet A J :=
  (z.F, z.S, knobAt z)

def parse (x : Sheet A J) : Run A J where
  F := x.1
  S := x.2.1
  m i := (x.2.2 i).1
  X i := (x.2.2 i).2

section

open Filter

variable [CommRing A] [Algebra ℚ A] [TopologicalSpace A]
variable (w : Stack A J) (b : Batch A J) (k : Node J)

def start : Sheet A J :=
  ((fun j => if j ≤ k then b.F j else 0),
   0, fun i => if i.succ ≤ k then (b.seat i).knob else 0)

/-- Picard step: pass deformation forward, stress backward, and update
the knob using `back` applied to pivot-of-correction-so-far minus residual. -/
def sweep (x : Sheet A J) : Sheet A J :=
  let out (i : Slot J) := LayerSplice.result (w.cell i) (dataAt w (parse x) i)
  (Fin.cases b.root (fun i => if i.succ ≤ k then (out i).1 else 0),
   Fin.lastCases 0 (fun i => if i.succ ≤ k then (out i).2.1 else 0),
   fun i => if i.succ ≤ k then b.seed i + b.back i
     ((b.seat i).pivot (w.cell i) (x.2.2 i - b.seed i) - (out i).2.2)
   else 0)

/-- Boundary-value solver for the full stack through the given node,
by Picard iteration. -/
def solve : Run A J :=
  parse (limUnder atTop fun n => (sweep w b k)^[n] (start b k))

/-- Total solver stress at the root in stack units. -/
def stress : Mat3 A := w.stress (solve w b k) 0

/-- Normalized stress increment on adding slot i. -/
def coin (i : Slot J) : Mat3 A :=
  (w.ei i.castSucc)^2 • (stress w b i.succ - stress w b i.castSucc)

/-- Leading term propagated to node j. -/
def leadAt (i : Slot J) (j : Node J) : Mat3 A :=
  Fin.reverseInduction 0 (fun l S =>
    if l < i then (b.seat l).send (w.cell l) S
    else if l = i then (b.seat i).sigma (w.cell i)
    else 0) j

/-- Leading term of `coin`. -/
def lead (i : Slot J) : Mat3 A := leadAt w b i 0

end

section

variable [Scale] (m : Mark A)

/-- The mark on solver outputs. -/
def Mark.runs (J : ℕ) : Mark (Run A J) where
  ok z := (∀ j, m.defo.ok (fun t => (z t).F j)) ∧
    (∀ j, m.mat.ok (fun t => (z t).S j)) ∧
    (∀ i, m.knob.ok (fun t => knobAt (z t) i))

variable [CommRing A] [Algebra ℚ A] [Module 𝓡 A] [TopologicalSpace A]

/-- A family of inputs with the mark. -/
structure Family (w : Stack A J) (s : LayerSplice.Stock A) (b : 𝓡 → Batch A J)
    (k : Node J) : Prop where
  cell (i) : m.CellOK (w.cell i)
  root : m.defo.ok (fun t => (b t).root)
  F (j) : j ≤ k → m.defo.ok (fun t => (b t).F j)
  knob (i : Slot J) : i.succ ≤ k → m.knob.ok (fun t => ((b t).seat i).knob)
  seed (i : Slot J) : i.succ ≤ k → m.knob.ok (fun t => (b t).seed i)
  back (i : Slot J) : i.succ ≤ k →
    m.Back s (w.cell i) (w.compactAt i.succ) (fun t => (b t).back i)

end

section

variable [Scale] [CommRing A] [Algebra ℚ A] [TopologicalSpace A]
variable (w : Stack A J) (s : LayerSplice.Stock A) (t : Terms J)

/-- Changes on inserting slot i. -/
structure Change (z z₀ : Run A J) (i : Slot J) : Prop where
  F (j) : j ≤ i.castSucc →
    s.F.B (z.F j - z₀.F j) (2 * (t.w j - t.w i.castSucc) - t.a j)
  S (j) : j ≤ i.castSucc →
    s.S.B (z.S j - z₀.S j) (2 * (t.w j - t.w i.castSucc) + t.total)
  knob (l) : l < i →
    s.knob.B (knobAt z l - knobAt z₀ l)
      (2 * (t.w l.castSucc - t.w i.castSucc) + t.total + 2 * tax (t.p l))

/-- Stress estimate, location and symmetry. -/
structure Cheap (x : Mat3 A) : Prop where
  loc : MPred (w.compactAt 0) x
  symm : x.transpose = x
  bound : s.S.B x t.total

/-- Telescope conclusion. -/
structure Telescope (b : Batch A J) (i : Slot J) : Prop where
  change : Change s t (solve w b i.succ) (solve w b i.castSucc) i
  coin_bound : Cheap w s t (coin w b i)
  lead_bound : Cheap w s t (lead w b i)
  error : s.S.B (coin w b i - lead w b i) (-(t.h i)/3)

end

/-! ## Solver theorem specification -/

/-- Given the Setup, the solver works on all Ready inputs. -/
structure SolverFacts [Scale] [NormedCommRing A]
    [Algebra ℚ A] [NormedAlgebra 𝓡 A] (w : Stack A J) (s : LayerSplice.Stock A) (t : Terms J) :
    Prop where
  yield ⦃b k⦄ : Ready w s t b k → Yield w s t b k (solve w b k)
  unique ⦃b k z⦄ : Ready w s t b k → Solved w s t b k z → z = solve w b k
  telescope ⦃b⦄ ⦃i : Slot J⦄ : Ready w s t b i.succ → Telescope w s t b i
  marked ⦃m b k⦄ :
    (∀ x : 𝓡, ‖x‖ < 1 → Ready w s t (b x) k) → Family m w s b k →
    (m.runs J).ok (fun x => solve w (b x) k)
  /-- A strengthening in the spirit of symbolic estimates (not separately
  needed): even the predicted leading term preserves marks. -/
  lead_marked ⦃m b⦄ ⦃i : Slot J⦄ :
    (∀ x : 𝓡, ‖x‖ < 1 → Ready w s t (b x) i.succ) → Family m w s b i.succ →
    m.mat.ok (fun x => lead w (b x) i)
  tendsto ⦃b k⦄ : Ready w s t b k →
    Filter.Tendsto (fun n => (sweep w b k)^[n] (start b k)) Filter.atTop
      (nhds (write (solve w b k)))

class SolverTheory : Prop where
  facts [Scale] {A : Type} [NormedCommRing A] [IsUltrametricDist A] [CompleteSpace A]
    [Algebra ℚ A] [NormedAlgebra 𝓡 A] {J : ℕ} {w : Stack A J}
      {s : LayerSplice.Stock A} {t : Terms J} :
    Setup w s t → SolverFacts w s t

theorem Setup.facts [Scale] [NormedCommRing A] [IsUltrametricDist A] [CompleteSpace A]
    [Algebra ℚ A] [NormedAlgebra 𝓡 A] [SolverTheory]
    {w : Stack A J} {s : LayerSplice.Stock A} {t : Terms J}
    (h : Setup w s t) : SolverFacts w s t :=
  SolverTheory.facts h

/-! ## Bookkeeping lemmas for truncated stacks -/

variable {k l : Node J} {b b' : Batch A J}

section
variable [CommRing A] {w w' : Stack A J}

/-- Inputs agree up through a cut. -/
structure Agree (w w' : Stack A J) (b b' : Batch A J) (k : Node J) : Prop where
  cell : w.cell = w'.cell
  ell : w.ell = w'.ell
  ei : w.ei = w'.ei
  root : b.root = b'.root
  seat (i : Slot J) : i.succ ≤ k → b.seat i = b'.seat i
  seed (i : Slot J) : i.succ ≤ k → b.seed i = b'.seed i

variable [Algebra ℚ A] [TopologicalSpace A]

private theorem sweep_eq (h : Agree w w' b b' k) {x y : Sheet A J}
    (hF : ∀ i : Slot J, i.succ ≤ k → x.1 i.castSucc = y.1 i.castSucc)
    (he : x.2 = y.2) :
    sweep w b k x = sweep w' b' k y := by
  have hd (i : Slot J) (hi : i.succ ≤ k) :
      dataAt w (parse x) i = dataAt w' (parse y) i := by
    simp only [dataAt, Stack.supplied, Stack.ratio, h.ell, h.ei, knobAt, parse, hF i hi, he]
  unfold sweep
  rw [h.cell, h.root]
  dsimp only
  congr 1
  · funext j; congr 1
    funext i
    split
    · rw [hd i ‹_›]
    · rfl
  · congr 1
    · funext j; congr 1
      funext i
      split
      · rw [hd i ‹_›]
      · rfl
    · funext i
      split
      · have hb : b.back i = b'.back i := congrArg Seat.back (h.seat i ‹_›)
        rw [hd i ‹_›, hb, h.seat i ‹_›, h.seed i ‹_›, he]
      · rfl

theorem solve_congr (h : Agree w w' b b' k) : solve w b k = solve w' b' k := by
  have hf : sweep w b k = sweep w' b' k := funext fun _ => sweep_eq h (fun _ _ => rfl) rfl
  have hs : sweep w b k (start b k) = sweep w' b' k (start b' k) := by
    apply sweep_eq h
    · intro i hi
      simp only [start, ite_eq_left ((Fin.castSucc_lt_succ.le).trans hi)]
      exact congrArg Seat.F (h.seat i hi)
    · dsimp only [start]
      congr 1
      funext i
      split
      · rw [h.seat i ‹_›]
      · rfl
  unfold solve Filter.limUnder
  apply congrArg
  apply congrArg
  apply Filter.map_congr
  filter_upwards [Filter.eventually_gt_atTop 0]
  rintro (_|n) hn
  · exact (lt_irrefl _ hn).elim
  · rw [Function.iterate_succ_apply, Function.iterate_succ_apply, hs, hf]

theorem stress_congr (h : Agree w w' b b' k) : stress w b k = stress w' b' k := by
  unfold stress Stack.stress
  rw [h.ell, solve_congr h]

end

variable [Scale]

theorem Family.mono [CommRing A] [Algebra ℚ A] [Module 𝓡 A] [TopologicalSpace A]
    {m : Mark A} {w : Stack A J} {s : LayerSplice.Stock A} {b : 𝓡 → Batch A J}
    (h : Family m w s b k) (e : l ≤ k) : Family m w s b l :=
  { h with
    F j h' := h.F j (h'.trans e)
    knob i h' := h.knob i (h'.trans e)
    seed i h' := h.seed i (h'.trans e)
    back i h' := h.back i (h'.trans e) }

variable {t : Terms J}

namespace Terms.OK

variable (h : t.OK)
include h

theorem ell_ne (j) : t.ell j ≠ 0 :=
  norm_pos_iff.mp ((h.norm_ell j).symm ▸ Real.exp_pos _)

theorem norm_inv_ell (j) : ‖(t.ell j)⁻¹‖ = Real.exp (t.w j) := by
  rw [_root_.norm_inv, h.norm_ell, ← Real.exp_neg, neg_neg]

theorem norm_ratio (i : Slot J) :
    ‖(t.ell i.castSucc)⁻¹ * t.ell i.succ‖ = Real.exp (t.w i.castSucc - t.w i.succ) := by
  rw [norm_mul, h.norm_inv_ell, h.norm_ell, ← Real.exp_add]
  rfl

theorem q_le_total : t.q ≤ t.total :=
  le_mul_of_one_le_left h.q_pos.le (by linarith [(Nat.cast_nonneg (α := ℝ) J)])

theorem total_pos : 0 < t.total := h.q_pos.trans_le h.q_le_total

theorem a_pos (j) : 0 < t.a j :=
  (mul_pos (by norm_num) h.total_pos).trans_le (h.floor j)

variable (i : Slot J)

theorem p_le_tax : t.p i ≤ tax (t.p i) := le_mul_of_one_le_left (h.p_pos i).le (by norm_num)

theorem tax_pos : 0 < tax (t.p i) := (h.p_pos i).trans_le (h.p_le_tax i)

theorem next_lt_b : t.a i.succ < t.b i :=
  lt_add_of_pos_right _ (mul_pos (by norm_num) (h.tax_pos i))

theorem b_lt_h : t.b i < t.h i := by
  unfold Terms.b
  linarith [h.amp_lo i, h.tax_pos i]

theorem b_pos : 0 < t.b i := (h.a_pos _).trans (h.next_lt_b i)

theorem tax_lt_a : tax (t.p i) < t.a i.castSucc := by
  linarith [h.amp_hi i, h.amp_lo i, h.tax_pos i, h.a_pos i.succ]

theorem a_decreasing : StrictAnti t.a :=
  Fin.strictAnti_iff_succ_lt.mpr fun j =>
    (h.next_lt_b j).trans ((h.b_lt_h j).trans_le (h.amp_hi j))

theorem w_increasing : StrictMono t.w :=
  Fin.strictMono_iff_lt_succ.mpr fun j => by
    linarith [h.gap j, h.tax_pos j, h.a_pos j.succ]

end Terms.OK

variable [NormedCommRing A] [Algebra ℚ A] [NormedAlgebra 𝓡 A]
         {w : Stack A J} {s : LayerSplice.Stock A}

theorem Ready.mono (h : Ready w s t b k) (e : l ≤ k) : Ready w s t b l :=
  { h with
    F_loc j h' := h.F_loc j (h'.trans e)
    seat i h' := h.seat i (h'.trans e)
    seam i h' := h.seam i (h'.trans e)
    seed_loc i h' := h.seed_loc i (h'.trans e)
    seed_close i h' := h.seed_close i (h'.trans e) }

namespace Setup

variable [IsUltrametricDist A] (h : Setup w s t)
include h

theorem ei_eq (j) : w.ei j = algebraMap 𝓡 A (t.ell j)⁻¹ := by
  calc
    _ = algebraMap 𝓡 A ((t.ell j)⁻¹ * t.ell j) * w.ei j := by
      rw [inv_mul_cancel₀ (h.terms.ell_ne j), map_one, one_mul]
    _ = _ := by rw [map_mul, ← h.ell_eq, mul_assoc, h.inv, mul_one]

theorem ratio_eq (i) :
    w.ratio i = algebraMap 𝓡 A ((t.ell i.castSucc)⁻¹ * t.ell i.succ) := by
  rw [Stack.ratio, h.ei_eq, h.ell_eq, map_mul]

theorem supply_fee (i) {X r} (fee : s.S.B X r) :
    s.S.B (w.ratio i ^ 2 • X) (2 * (t.w i.castSucc - t.w i.succ) + r) := by
  intro a b
  rw [h.ratio_eq, ← map_pow, Matrix.smul_apply, smul_eq_mul, ← Algebra.smul_def]
  refine h.stock.smul ?_ (fee a b)
  rw [norm_pow, h.terms.norm_ratio, sq, ← Real.exp_add, two_mul]

theorem est [CompleteSpace A] [CellTheory] (i : Slot J) :
    CellEst s (w.cell i) (t.p i) (t.a i.castSucc) :=
  CellTheory.est h.stock (h.cell i) (h.terms.tax_lt_a i)

theorem stress_step (b : Batch A J) (i : Slot J) :
    stress w b i.succ - stress w b i.castSucc = (t.ell i.castSucc)^2 • coin w b i := by
  unfold coin
  rw [← algebraMap_smul A, map_pow, ← h.ell_eq, smul_smul, ← mul_pow, h.inv, one_pow, one_smul]

variable [CompleteSpace A] [SolverTheory]

theorem stress_zero (r : Ready w s t b 0) : stress w b 0 = 0 := by
  unfold stress Stack.stress
  rw [(h.facts.yield r).last, smul_zero]

end Setup
end PressureFeedback.NonlinearStack

end

end OAI.MathematicalPhysics.NavierStokes

module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Piecewise
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Stripe
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.LambdaBand

/-!
Bounded noncentral vertical stripes and rates.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

namespace Parapet

open Assembly Model Filter MeasureTheory

variable {p : ℕ} [Fact p.Prime] {N L : Type}

structure Ribbon where
  l : ℝ
  u : ℝ
  lt : l < u
  away : 0 < l ∨ u < 0

namespace Ribbon
variable (r : Ribbon)

lemma l_ne : r.l ≠ 0 := r.away.elim ne_of_gt (fun h => (r.lt.trans h).ne)
lemma u_ne : r.u ≠ 0 := r.away.elim (fun h => (h.trans r.lt).ne') ne_of_lt

def cell : Cell Plane := stripe r.l_ne r.u_ne
lemma mem {q} : q ∈ r.cell ↔ r.l < q.im ∧ q.im < r.u := mem_stripe
lemma band : r.cell.CompactVert := compactVert_stripe ..
lemma nc : ¬r.cell.IsCentral := by
  intro h; have k := r.mem.mp h; rw [Complex.zero_im] at k
  exact r.away.elim k.1.asymm k.2.asymm

abbrev vol : Measure Plane := (Λ Plane).restrict r.cell

lemma mass_lt_top : Λ Plane r.cell < ⊤ := Λ_lt_top (Cell.not_mem_closure r.nc)
lemma int_const (b : ℝ) : Integrable (fun _ => b) r.vol :=
  integrableOn_const r.mass_lt_top.ne

end Ribbon

/-- Continuous piecewise price integrable on ribbons. -/
structure Rate (F : Plane → ℝ) : Prop where
  pp : PiecewisePrice F
  cont : Continuous F
  int (r : Ribbon) : Integrable F r.vol

namespace Rate

variable {F G : Plane → ℝ}

lemma affine (f : Price) : Rate (eval f) where
  pp := .affine f
  cont := by unfold eval; fun_prop
  int r := by
    obtain ⟨_,k⟩ := r.band
    exact (Λ_integrableOn_inner_band _ (Cell.not_mem_closure r.nc) _ k _).add (r.int_const _)

lemma const (b : ℝ) : Rate (fun _ => b) :=
  ⟨.const b,continuous_const,fun r => r.int_const b⟩

lemma max (h : Rate F) (k : Rate G) : Rate (fun q => max (F q) (G q)) :=
  ⟨h.pp.max k.pp,h.cont.max k.cont,fun _ => (h.int _).sup (k.int _)⟩

lemma min (h : Rate F) (k : Rate G) : Rate (fun q => min (F q) (G q)) :=
  ⟨h.pp.min k.pp,h.cont.min k.cont,fun _ => (h.int _).inf (k.int _)⟩

lemma add (h : Rate F) (k : Rate G) : Rate (fun q => F q + G q) :=
  ⟨h.pp.add k.pp,h.cont.add k.cont,fun _ => (h.int _).add (k.int _)⟩

end Rate

/-- One clause of a minimum of maxima. -/
structure Clause where
  rules : Finset Price
  filled : rules.Nonempty

namespace Clause
variable (s : Clause)

def high : Plane → ℝ := s.rules.sup' s.filled eval
def ask (d : ℝ) (q : Plane) := max d (s.high q)

lemma rate_high : Rate s.high :=
  Finset.sup'_induction _ _ (fun _ h _ k => h.max k) (fun _ _ => Rate.affine _)

lemma rate (d) : Rate (s.ask d) := .max (.const d) s.rate_high
lemma le_ask (d q) : d ≤ s.ask d q := le_max_left ..
lemma eval_le {f} (hf : f ∈ s.rules) (q) : eval f q ≤ s.high q :=
  (Finset.le_sup' eval hf) q

lemma highest (q : Plane) : ∃ f ∈ s.rules, s.high q = eval f q := by
  rw [high,Finset.sup'_apply]
  exact Finset.exists_mem_eq_sup' _ _

end Clause

end Parapet

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

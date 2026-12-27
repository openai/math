module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Primary.Prepare.Stage.Brush

/-!
# Cost estimates for the showcase

Prices from Thread. Sharp costs on tiny boxes by Stock. Only
rough costs are needed for the wide boxes, at comparisons from
the low end.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Primary.Prepare
open Finset Filter Real
open scoped Classical Topology

variable {ι : Type} [Fintype ι]

open Showcase

variable [LinearOrder ι] {p : Problem ι} {A : Agenda p} {N : ℕ}

variable {s : Stock A N} {D : Stage s}

/-- An equipped stage (quantified by Prep.Ready). -/
structure Equipped (D : Stage s) where
  w : World (p.scale D.F) D.F
  e : w.Display (p.coords D.F) p.W
  g : Layout D.ink (CategoryTheory.Subobject (w.tape (p.coords D.F) p.W))ᵒᵈ
  disp : w.Displays A.r A.k e
  thread : D.μ.loom.Thread A.r A.k w p.W e g

namespace Equipped
variable (q : Equipped D) {a : Blob D.ink} {X : Tuple p}

def Cheap (a : Blob D.ink) (z : ℝ) := q.e.cheap (q.g.simplex a) z

lemma mono {x y} (h : q.Cheap a x) (le : x ≤ y) : q.Cheap a y :=
  q.e.cheap_mono (q.g.simplex_nonneg a) le h

lemma rough (dy : D.Dyed a X) (h : a.Wide p.W N)
    {u : ℝ} (hu : a.B.x ≤ u+1) : q.Cheap a (exp u * A.rough N X) := by
  have e : exp a.B.y ≤ exp u * exp 2 := by
    rw [← exp_add,exp_le_exp]
    linarith only [hu,a.B.len_le]
  refine q.mono (q.thread.cheap h.toOK dy.valid dy.settles dy.wide) ?_
  rw [Agenda.rough, ← mul_assoc, Loom.bill,mul_div_assoc]
  have pr := price_nn (A.tag X) A.k
  have w := p.W_pos
  have c : 0 ≤ ∑ i, A.rate 1 X i := sum_nonneg fun i _ ↦ A.rate_nn zero_le_one X i
  have hp := a.B.pos
  have len := a.B.len_pos
  gcongr
  exact D.wide_ratio h

lemma fine (dy : D.Dyed a X) (h : a.TinyBox p.W N)
    (deg : ∀ i, ((p.P i).stamp (X i)).degree ≤ s.M)
    {V} (v : total p X ≤ (1+s.ε)*V) :
    q.Cheap a (exp a.B.y * ((1+s.ε)^2 * V)) := by
  refine q.mono (q.thread.cheap h.toOK dy.valid dy.settles (dy.sharp h)) ?_
  rw [Loom.bill]
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  have pr := price_nn (A.tag X) A.k
  refine le_trans ?_ ((s.sharp X deg).trans ?_)
  · apply add_le_add le_rfl
    rw [div_le_iff₀ a.B.len_pos,div_mul_eq_mul_div,mul_div_assoc]
    exact mul_le_mul_of_nonneg_left h.thin pr
  · rw [sq,mul_assoc]
    exact mul_le_mul_of_nonneg_left v (add_nonneg zero_le_one s.εpos.le)

lemma low_cost (h : a.TinyBox p.W N) (lo : D.booth.Low a) :
    q.Cheap a (exp a.B.y * ((1+s.ε)^2 * p.W)) := by
  obtain ⟨X,dy,hx⟩ := D.low lo
  exact q.fine dy h (fun i ↦ s.degree i _ (hx i)) (s.small X hx)

lemma at_zone (h : a.TinyBox p.W N) (hx : D.booth.AtZone N a)
    {V} (v : 0 < V) (cheap : q.Cheap a (exp a.B.y * ((1+s.ε)^2 * V))) :
    q.Cheap a ((exp D.zone * V) * (1 + rel N (save ι A.k))) := by
  refine q.mono cheap ?_
  have ub : a.B.x - D.zone ≤ 1 / N := (abs_le.mp hx).2
  have ub' : a.B.y - a.B.x ≤ 1 / N := h.short
  have e : exp a.B.y ≤ exp D.zone * (1+s.ε) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left s.near (exp_pos D.zone).le)
    rw [← exp_add,exp_le_exp]
    rw [show 2/(N:ℝ) = 1/N + 1/N by ring]
    linarith only [ub,ub']
  calc
    _ ≤ exp D.zone * (1+s.ε) * ((1+s.ε)^2 * V) :=
      mul_le_mul_of_nonneg_right e (by positivity)
    _ = (exp D.zone * V) * (1+s.ε)^3 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left s.triple (by positivity)

lemma fresh (h : a.TinyBox p.W N) (hx : D.booth.AtZone N a) (lo : D.booth.Low a) :
    q.Cheap a (D.booth.bandM * (1 + rel N (save ι A.k))) :=
  q.at_zone h hx p.W_pos (q.low_cost h lo)

lemma midnight (h : a.TinyBox p.W N) (hx : a.B.x ≤ -(Showcase.range ι N / 2))
    (lo : D.booth.Low a) : q.Cheap a (tiny ι N) := by
  refine q.mono (q.low_cost h lo) (le_trans ?_ s.dark)
  have w := p.W_pos
  have ep := s.εpos
  calc
    _ ≤ 2 * exp a.B.x * ((1+1)^2 * p.W) := by
      gcongr
      · exact a.B.exp_lt.le
      · exact s.εle
    _ = exp a.B.x * (8*p.W) := by ring
    _ ≤ _ := by gcongr

lemma launch (h : a.Wide p.W N) (hx : Launch N a) (hl : D.booth.Low a ∨ D.booth.Test a) :
    q.Cheap a (D.booth.bandM * tiny ι N) := by
  obtain ⟨X,dy,u⟩ : ∃ X, D.Dyed a X ∧ ∀ i, X i ∈ s.page i := by
    rcases hl with l|t
    · obtain ⟨X,dy,b⟩ := D.low l
      exact ⟨X,dy,fun i ↦ s.low_page i (b i)⟩
    · obtain ⟨X,dy,b⟩ := D.test t
      exact ⟨X,dy,fun i ↦ s.test_page i (b i)⟩
  exact q.mono (q.rough dy h ((abs_le.mp hx).2.trans (le_add_of_nonneg_right zero_le_one)))
    (D.launch X u)

lemma old (i) (h : a.Wide p.W N) (hx : D.booth.AtZone N a) (o : D.booth.Old i a) :
    q.Cheap a (D.booth.M i * tiny ι N) := by
  obtain ⟨X,dy,pre⟩ := D.old o
  have ub : a.B.x ≤ D.zone + 1 :=
    sub_le_iff_le_add'.mp ((abs_le.mp hx).2.trans ((div_le_one s.Npos).mpr s.large.le))
  refine q.mono (q.rough dy h ub) ?_
  exact (mul_le_mul_of_nonneg_left ((D.step i).old X pre).1 (exp_pos D.zone).le).trans_eq
    (mul_assoc ..).symm

lemma new (i) (h : a.TinyBox p.W N) (hx : D.booth.AtZone N a) (t : D.booth.New i a) :
    q.Cheap a (D.booth.M i * (1 + rel N (save ι A.k))) := by
  obtain ⟨X,dy,post⟩ := D.new t
  refine q.at_zone h hx (D.step i).pos (q.fine dy h (fun j ↦ ?_) ((D.step i).total post))
  rcases post j with l|⟨_,e⟩
  · exact s.degree j _ l
  · rw [e]; exact (D.step j).degree

end Equipped
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Primary.Prepare

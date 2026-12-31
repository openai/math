module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Oscillator.Plan
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Oscillator.Osc.Chart
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Oscillator.Tame

/-!
At each event, choose the coordinate chart on row-facing wires.
The power-facing coordinates expressed in this chart give substitution
polynomials W, live and triangular; across consecutive participating
events (in row-to-power order), these give the next row-facing coordinates.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Oscillator

open OC Literal Filter

variable {p : ℕ} [Fact p.Prime] {s : Scale} {N L : Type} {D : ProbeData.{1}}

namespace Plan

variable {f : Frame s} {M : Osc p L} {d : Penalty} {R : Rack s p L} {l : L}
variable (P : Plan f M d l R)

open MvPolynomial

def after (e : P.E) (o : Var) : Bool :=
  if P.row o then decide (P.cut o < e) else decide (e < P.cut o)

/-- Replacing local variables by the coordinates carried on row-facing
wires. At tie with that oscillator's cut, the row coordinate. -/
def expand (e : P.E) : PolyEnd p Var :=
  bind₁ fun o ↦
    if P.after e o then
      M.power o l
    else X o

variable (e : P.E) (o : Var)

lemma expand_X : P.expand e (X o) =
    if P.after e o then M.power o l else X o :=
  bind₁_X_right ..

lemma triangular :
    Triangular (fun o ↦ (M.port o).level) (P.expand e) := by
  intro x
  rw [expand_X]
  split
  · rw [Osc.power,add_sub_cancel_left]
    exact (P.valid.prior x l).mono fun _ ho ↦ ho.2
  · rw [sub_self]; exact uses_zero

/-- Express in the row-facing event chart. -/
def chart : PolyEnd p Var :=
  (AlgEquiv.ofBijective _ (P.triangular e).bijective).symm.toAlgHom

lemma expand_chart (Q) : P.expand e (P.chart e Q) = Q :=
  (AlgEquiv.ofBijective _ (P.triangular e).bijective).apply_symm_apply Q

lemma chart_expand (Q) : P.chart e (P.expand e Q) = Q :=
  (AlgEquiv.ofBijective _ (P.triangular e).bijective).symm_apply_apply Q

lemma triangular_chart :
    Triangular (fun o ↦ (M.port o).level) (P.chart e) :=
  (P.triangular e).triangular_inv (P.chart_expand e)

lemma gauss_chart {Q : Poly p Var} {r} (h : Gauss M.base Q r) :
    Gauss (P.depth e) (P.chart e Q) r := by
  have hg (x) : Gauss M.base (P.expand e (X x)) (M.base x) := by
    rw [expand_X]
    split
    · exact P.valid.gauss_power
    · exact gauss_X x
  have := h.map ((P.triangular e).gauss_inv (P.chart_expand e) hg)
  exact this.mono_weight (P.base_le e)

lemma tame_chart {S : s.ι → Set (Poly p Var)} (h : Tame s S) :
    Tame s (fun i ↦ P.chart e '' S i) := by
  apply h.map_cofinite (d := M.dom)
  intro x hx
  have hfix : P.expand e (X x) = X x := by simp [expand_X,Osc.power,Osc.delta_outside hx]
  simpa [hfix] using P.chart_expand e (X x)

private lemma expand_ne {o : Var} (ho : o ∈ M.dom)
    (hne : P.time e ≠ (M.port o).cut) :
    P.expand e (X o) = M.coord (P.time e) false o l := by
  rw [expand_X]
  rcases hne.lt_or_gt with h|h
  · have hc := P.mono.reflect_lt (h.trans_eq (P.time_cut _ ho).symm)
    cases hr : (M.port o).rowFirst <;>
      simp [Osc.coord,Osc.row,Port.shifted,after,row,hr,h.not_gt,hc,hc.not_gt]
  · have hc := P.mono.reflect_lt ((P.time_cut _ ho).trans_lt h)
    cases hr : (M.port o).rowFirst <;>
      simp [Osc.coord,Osc.row,Port.shifted,after,row,hr,h,hc,hc.not_gt]

private lemma here_expand {o : Var} (ho : o ∈ M.active (P.time e)) :
    Uses (M.chart (P.time e) l (P.expand e (X o))) (M.active (P.time e)) := by
  by_cases h : P.time e = (M.port o).cut
  · have hd : Uses (M.chart (P.time e) l (M.delta o l)) (M.active (P.time e)) := by
      rw [h]; exact P.valid.here o l
    have hx : Uses (M.chart (P.time e) l (X o)) (M.active (P.time e)) := by
      unfold Osc.chart
      rw [← sub_add_cancel (M.chartSide _ _ _ _) (X o), P.valid.lower.chartSide_sub]
      apply Uses.add _ (uses_X.mpr ho)
      split
      · exact hd.neg
      · exact uses_zero
    rw [expand_X]
    split
    · rw [Osc.power,map_add]; exact hx.add hd
    · exact hx
  rw [P.expand_ne e ho.1 h, P.valid.lower.chart_coord]
  exact uses_X.mpr ho

lemma uses_chart {Q} (h : M.Here (P.time e) l Q) :
    Uses (P.chart e Q) (P.part e) := by
  have tri : Triangular (fun o ↦ (M.port o).level)
      ((M.chart (P.time e) l).comp (P.expand e)) :=
    P.valid.lower.triangular_inv.comp (P.triangular e)
  have hinv : Function.LeftInverse ((P.chart e).comp (M.fromChart (P.time e) l))
      ((M.chart (P.time e) l).comp (P.expand e)) := by
    intro; rw [AlgHom.comp_apply, AlgHom.comp_apply,
      P.valid.lower.from_chart, P.chart_expand]
  have := Uses.map h (tri.uses_inv hinv (fun _ ↦ P.here_expand e))
  rw [AlgHom.comp_apply,P.valid.lower.from_chart] at this
  exact this.mono P.active_part

/-- Power-facing coordinates expressed in the event chart. -/
def W : Poly p Var :=
  X o + if P.cut o = e then P.chart e (M.delta o l) else 0

lemma uses_W (ho : o ∈ P.part e) : Uses (P.W e o) (P.part e) := by
  refine (uses_X.mpr ho).add ?_
  split
  next he =>
    subst e
    apply P.uses_chart
    rw [P.time_cut _ (P.part_dom ho)]
    exact P.valid.here o l
  exact uses_zero

lemma deps_W :
    Uses (P.W e o) {x | x = o ∨ (M.port x).level < (M.port o).level} := by
  unfold W
  apply Uses.add
  · exact uses_X.mpr (Or.inl rfl)
  split
  · have h : Uses (M.delta o l) {x | (M.port x).level < (M.port o).level} :=
      (P.valid.prior o l).mono fun _ hx ↦ hx.2
    exact ((P.triangular_chart e).uses_image_lt h).mono fun _ hx ↦ Or.inr hx
  exact uses_zero

lemma gauss_W : Gauss (P.depth e) (P.W e o) (P.depth e o) := by
  refine (gauss_X o).add ?_
  split
  · exact (P.gauss_chart e (P.valid.gauss o l)).mono
      ((P.depth_le e o).trans (by linarith))
  exact gauss_zero

private lemma expand_W :
    P.expand e (P.W e o) =
      if P.after e o ∨ P.cut o = e then M.power o l else X o := by
  by_cases he : P.cut o = e
  · subst e
    simp [W,expand_chart,expand_X,after,Osc.power]
  · simp [he,W,expand_X]

variable {o}

lemma row_coord (ho : o ∈ M.dom) : P.expand (P.rowEnd o) (X o) = X o := by
  cases h : P.row o
  · simp [expand_X,rowEnd,endpoint,after,h,(P.cut_lt_hi ho).not_gt]
  · simp [expand_X,rowEnd,endpoint,after,h,(P.lo_lt_cut ho).not_gt]

lemma power_coord (ho : o ∈ M.dom) :
    P.expand (P.powerEnd o) (P.W (P.powerEnd o) o) = M.power o l := by
  rw [expand_W]
  cases h : P.row o
  · simp [powerEnd,power,endpoint,after,h,P.lo_lt_cut ho]
  · simp [powerEnd,power,endpoint,after,h,P.cut_lt_hi ho]

variable {P}

lemma Edge.coord (g : P.Edge) :
    P.expand g.near (P.W g.near g.var) = P.expand g.far (X g.var) := by
  rw [expand_W,expand_X]
  suffices (P.after g.near g.var ∨ P.cut g.var = g.near) ↔ P.after g.far g.var by
    simp only [this]
  cases h : P.row g.var <;>
    simp [after, Edge.near, Edge.far, Edge.event, power, h]
  · rw [eq_comm (a := P.cut g.var), ← le_iff_lt_or_eq]
    exact ⟨g.cover.lt.trans_le, g.cover.ge_of_gt⟩
  · rw [← le_iff_lt_or_eq]
    exact ⟨(·.trans_lt g.cover.lt), g.cover.le_of_lt⟩

end Plan
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Oscillator

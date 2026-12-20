module

public import OAI.NumberTheory.BSD.RADCOM.C10.Rec.Base
public import OAI.NumberTheory.BSD.RADCOM.C10.Qry.Law
public import OAI.NumberTheory.BSD.RADCOM.C10.Stage.Variation
public import OAI.NumberTheory.BSD.RADCOM.C03.Slope.Sorted
import OAI.NumberTheory.BSD.RADCOM.C10.Stage.Degree
import OAI.NumberTheory.BSD.RADCOM.Pressure.PinLimit

/-!
# Reading degrees in runs

Consequences of the finite pressure identity for realized templates.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.C10

open Filter Topology OAI.NumberTheory.HeckeWeil.AR

variable {s : Kit} [s.Law] {Ω : Samples} {D C : Type} {a : D → C}

namespace Stage

lemma Bare.le_h [s.CostLimit] {S : Stage s Ω a} {Z U x g}
    (h : S.Bare Z U x g) (hZ : Z ∈ S.dom) : g ≤ S.h Z x U := by
  by_contra! hlt
  obtain ⟨f, hc, hr, ha⟩ := h _ hlt
  apply ha.not_ge
  refine div_le_div_of_nonneg_right ?_ S.r_pos.le
  exact MeasureTheory.integral_mono (Samples.integrable hc) (S.integrable_h hZ _ U)
    (fun ω => (hr ω).le_h (S.cov_legal hZ ω))

lemma Strong.le_h [s.CostLimit] {S : Stage s Ω a} {Z U Q}
    (h : S.Strong Z U Q) (hZ : Z ∈ S.dom) (x) :
    Q.quad x ≤ S.h Z x U :=
  (h.bare x).le_h hZ

end Stage
namespace Run

variable {L : Type*} [ValLat L] [OrderBot L]
  {r : Run s Ω a L} {R : Reading D L} {host : L}
  {S : Stage s Ω a} {f : S.Tpl → L}

section
variable [TopologicalSpace L]

lemma Contains.pressure (h : r.Contains S f) (hr : r.Law R host)
    {ι : Type} [Fintype ι] (x) {p : Pens ι S.Tpl} (hp : p.Nonneg) (t) :
    (R.h x).P (p.map f) t = S.W 0 x p t := by
  obtain ⟨i, e, he⟩ := h
  have hf : r.eval i ∘ e.lift = f := funext he
  rw [← e.W_lift (r.stage i).zero_mem_dom x hp, ← hr.pressure i x (hp.map e.lift), ← hf]
  rfl

lemma Contains.pin (h : r.Contains S f) (hr : r.Law R host)
    (U x) {t v : ℝ} (ht : 0 ≤ t) (hv : 0 ≤ v) :
    (R.h x).pinCost (f U) t v = S.F 0 x U t v := by
  rw [S.F_def S.zero_mem_dom _ _ ht hv, Deg.pinCost, h.rank hr,
    ← h.pressure hr x ((Pens.single_nonneg _ _).mpr (add_nonneg ht hv))]
  rfl

lemma Law.pin (hr : r.Law R host)
    (i U x) {t v : ℝ} (ht : 0 ≤ t) (hv : 0 ≤ v) :
    (R.h x).pinCost (r.eval i U) t v = (r.stage i).F 0 x U t v :=
  (r.contains_eval i).pin hr U x ht hv
end

variable [s.CostLimit] [LenZero L] [PseudoMetricSpace L] [DistRank L]

lemma Contains.reg_deg (h : r.Contains S f) (hr : r.Law R host) (U x) :
    (R.h x).Reg (f U) ∧ (R.h x).deg (f U) = S.h 0 x U := by
  have ht : Tendsto (fun t => (R.h x).pinCost (f U) t t) atTop (𝓝 (-S.h 0 x U)) :=
    (S.tendsto_F S.zero_mem_dom x U).congr'
      ((eventually_ge_atTop 0).mono fun _ ht => (h.pin hr U x ht ht).symm)
  obtain ⟨hr, he⟩ := (hr.full x).closedLaw.tendsto_pinCost_diag_iff.mp ht
  exact ⟨hr, neg_injective he⟩

lemma Contains.ok (h : r.Contains S f) (hr : r.Law R host) (U) : R.OK (f U) :=
  ⟨h.visible hr U, fun x => (h.reg_deg hr U x).1⟩

lemma Contains.deg (h : r.Contains S f) (hr : r.Law R host) (U x) :
    (R.h x).deg (f U) = S.h 0 x U :=
  (h.reg_deg hr U x).2

lemma Law.ok (hr : r.Law R host) (i U) : R.OK (r.eval i U) :=
  (r.contains_eval i).ok hr U

lemma Law.deg (hr : r.Law R host) (i U x) :
    (R.h x).deg (r.eval i U) = (r.stage i).h 0 x U :=
  (r.contains_eval i).deg hr U x

end Run
end OAI.NumberTheory.BSD.RADCOM.C10

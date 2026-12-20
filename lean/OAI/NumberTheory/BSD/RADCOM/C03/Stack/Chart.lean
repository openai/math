module
public import OAI.NumberTheory.BSD.RADCOM.C03.Stack.Amp
public import OAI.NumberTheory.BSD.RADCOM.C09.Chart.CohDefs
public import OAI.NumberTheory.BSD.RADCOM.C09.Chart.Shapes
public import OAI.NumberTheory.BSD.RADCOM.C09.Chart.Restriction

/-!
# Stack and column bridge with chart language

Using `Coh.ChartTheory`.

* `chart_stable`, `chart_isom`
* `ampChart` is a restriction of `chart`, lawful with columns,
  compatible with box products.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Coh
open Sheet

variable (W : Coh) [W.Strict]
variable {A B C : W.C.Ob} {X Y Z : W.G.Ob}

/-! ## Bundle chart -/

section
variable [ChartTheory]

theorem chart_stable {ι : Type*} [Finite ι] {s : W.G.Stack ι} {a : ι → W.C.Ob} :
    W.chart.Stable s a A ↔ W.Stable s a A := by
  constructor
  · intro h
    have hi : ∀ i, W.Integral (a i) A (s.inc i) :=
      fun i => (chart_integral W).mp (h.inc i)
    exact ⟨⟨h.ok, h.total.symm⟩,
      fun i => (hi i).form_left (s.inc_on i).src,
      hi, fun i => (chart_integral W).mp (h.pr i)⟩
  · intro h
    exact ⟨h.bundle, h.eta.symm, fun i => (chart_integral W).mpr (h.inc i),
      fun i => (chart_integral W).mpr (h.pr i)⟩

theorem chart_isom {f : W.G.Arr} :
    W.chart.Isom A B f ↔ W.Isom A B f := by
  constructor
  · intro h
    have hi := (chart_integral W).mp h.toIntegral
    have e : W.deg A f.ker + W.deg B f.im = W.deg A (W.η.ob A).full := h.deg_ker_im
    rw [h.iso.mono.ker, h.iso.epi.im, hi.on.tgt, hi.left.deg_bot,
      W.deg_full, W.deg_full, zero_add] at e
    exact hi.isom h.iso e.le
  · intro h
    refine ⟨⟨(chart_integral W).mpr h.toIntegral, ?_⟩, h.iso⟩
    change W.deg A f.ker + W.deg B f.im = W.deg A (W.η.ob A).full
    rw [h.iso.mono.ker, h.iso.epi.im, h.on.tgt, h.left.deg_bot,
      W.deg_full, W.deg_full, zero_add, h.d]

end

/-! ## Column chart -/

omit [W.Strict] in
@[simp] theorem ampChart_D (p : X.Col) :
    (W.ampChart X A).D p = W.D (W.amp p A) := rfl

omit [W.Strict] in
theorem ampChart_reg (p : X.Col) :
    (W.ampChart X A).Reg p = W.Reg (W.amp p A) := rfl

omit [W.Strict] in
theorem ampChart_deg (p : X.Col) :
    (W.ampChart X A).deg p = W.deg (W.amp p A) := rfl

namespace Form
variable {W} (h : W.Form A X)
include h

theorem ampChart_row :
    (W.ampChart X A).row = W.D A := by
  rw [Chart.row, W.ampChart_D, h.amp_oneCol]

theorem ampChart_restriction :
    (W.ampChart X A).Restriction W.chart (fun p => W.amp p A) where
  ok {p} := ⟨fun _ => trivial, fun _ => (h.amp p).bundle⟩
  eta p := (h.amp p).eta
  plus p q := h.amp_plus p q
  D _ := rfl

variable [ChartTheory]

theorem ampChart_integral {p q : X.Col} {f : W.G.Arr} :
    (W.ampChart X A).Integral p q f ↔ W.Integral (W.amp p A) (W.amp q A) f :=
  h.ampChart_restriction.integral.symm.trans (chart_integral W)

theorem ampChart_isom {p q : X.Col} {f : W.G.Arr} :
    (W.ampChart X A).Isom p q f ↔ W.Isom (W.amp p A) (W.amp q A) f :=
  h.ampChart_restriction.isom.symm.trans (chart_isom W)

theorem ampChart_law :
    (W.ampChart X A).Law :=
  h.ampChart_restriction.law (chart_law W)

theorem ampChart_columns :
    (W.ampChart X A).Columns where
  inc p i := by
    rw [h.ampChart_integral, h.amp_oneCol]
    exact (h.stable_amp p).inc i
  pr p i := by
    rw [h.ampChart_integral, h.amp_oneCol]
    exact (h.stable_amp p).pr i

theorem ampChart_closed [W.Metric] :
    (W.ampChart X A).Closed :=
  h.ampChart_restriction.closed (chart_closed W)

theorem ampChart_boxed (k : W.Form B Y)
    {f : W.G.Arr} (hf : f :ₒ Z ⟶ X * Y) (hi : f.Iso)
    (e : W.Isom C (A * B) f) :
    (W.ampChart X A).Boxed (W.ampChart Y B) (W.ampChart Z C) (columnBox hf hi) := by
  refine h.ampChart_restriction.boxed k.ampChart_restriction
    (e.form_left hf.src).ampChart_restriction ?_ (chart_monoidal W).toBoxed
  intro p q
  exact (e.amp_repart (p.tensor q) hf hi).trans (h.amp_tensor k p q)

end Form
end OAI.NumberTheory.BSD.RADCOM.Coh

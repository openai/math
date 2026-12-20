module
public import OAI.NumberTheory.BSD.RADCOM.C09.Chart.CohDefs
public import OAI.NumberTheory.BSD.RADCOM.C03.Envelope.Realization
public import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Tensor
public import OAI.NumberTheory.BSD.RADCOM.C03.Cyl.Saturation
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.CohLaw
import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.Structural
import OAI.NumberTheory.BSD.RADCOM.Cat.Structural.Plus
import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Plus

/-!
# The tautological chart on bundles

Proof of `Coh.ChartTheory` and some consequences, including a strips
calculation. No service dependencies.

`ChartTheory` delegated by #100 to #55.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Coh
open Sheet Sheet.Ob Sheet.Arr

/-! ## Strips -/

section
variable {W : Coh} {A B : W.C.Ob} {U U' V V' : W.C.Cut}

theorem Saturated.strips (h : W.Saturated A U) (k : W.Saturated B V)
    (h' : W.Saturated A U') (k' : W.Saturated B V') (hu : U' ≤ U) (kv : V' ≤ V)
    (a : W.Bundle A) (b : W.Bundle B) :
    W.Saturated (A * B) (U' * V ⊔ U * V') :=
  h'.bend h hu k' k kv a b

variable [W.Strict] {X X' Y Y' : W.G.Cut}

theorem Reg.sat_strips (x : W.Reg A X) (y : W.Reg B Y)
    (x' : W.Reg A X') (y' : W.Reg B Y') (hx : X' ≤ X) (hy : Y' ≤ Y) :
    W.sat (A * B) (X' * Y ⊔ X * Y') =
      W.sat (A * B) (X' * Y) ⊔ W.sat (A * B) (X * Y') := by
  rw [x'.sat_mul y, x.sat_mul y']
  exact x'.sat_bend x hx y' y hy

theorem Reg.strips (x : W.Reg A X) (y : W.Reg B Y)
    (x' : W.Reg A X') (y' : W.Reg B Y') (hx : X' ≤ X) (hy : Y' ≤ Y) :
    W.deg (A * B) (X' * Y') + W.deg (A * B) (X' * Y ⊔ X * Y') =
      W.deg (A * B) (X' * Y) + W.deg (A * B) (X * Y') := by
  rw [x'.deg_bend x hx y' y hy, add_comm, sub_add_cancel]

end

/-! ## The tautological chart -/

variable (W : Coh) [W.Strict] {A B : W.C.Ob} {g : W.G.Arr}

def tautological :
    Envelope.Realization W W.chart W.shellBox (1 : W.C.Ob) where
  send := id
  bundle := id
  eta _ := rfl
  plus _ _ := rfl
  box _ _ := rfl
  unit := rfl
  reg _ := Iff.rfl
  deg _ := rfl

theorem chart_integral_iff :
    W.chart.Integral A B g ↔ W.Integral A B g :=
  ⟨W.tautological.integral,
   fun h => (W.tautological.integral_iff h.left h.right).mp h⟩

theorem chart_rational_iff :
    W.chart.Rational A B g ↔ W.Rational A B g :=
  ⟨W.tautological.rational,
   fun h => (W.tautological.rational_iff h.left h.right).mp h⟩

theorem chart_pole (A B g) : W.chart.pole A B g = W.pole A B g := by
  change W.deg A (W.η.ob A).full - W.deg (A ⊞ B) g.graph = _
  rw [deg_full]; rfl

theorem chart_tight_iff :
    W.chart.Tight A B g ↔ W.Integral A B g ∧ W.Saturated B (W.lift A B g).im :=
  ⟨fun h => (W.tautological.tight_iff h.ok_src h.ok_tgt).mp h,
   fun h => (W.tautological.tight_iff h.1.left h.1.right).mpr h⟩

theorem chart_isom_iff :
    W.chart.Isom A B g ↔ W.Isom A B g :=
  ⟨W.tautological.isom,
   fun h => (W.tautological.isom_iff h.left h.right).mp h⟩

theorem tight {f : W.C.Arr} (a : W.Bundle A) (b : W.Bundle B)
    (hf : f :ₒ A ⟶ B) (e : W.η.arr f = g) (s : W.Saturated B f.im) :
    W.chart.Tight A B g :=
  W.chart_tight_iff.mpr ⟨W.integral a b hf e, by rwa [W.lift_eq a b hf e]⟩

theorem Isom.chart_match {W : Coh} [W.Strict] {A B g} (h : W.Isom A B g) :
    W.chart.Match A B g := by
  refine ⟨h.left, h.right, h.on, h.iso, ?_, ?_⟩
  · intro X x
    refine ⟨h.reg_map, fun y => ?_⟩
    have s := h.reg_comap y
    rw [h.iso.mono.comap_map (by rw [h.on.src]; exact x)] at s
    exact s
  · intro X x
    have e := Reg.deg_map_of_iso x (W.lift_on ..) h.iso_lift
    rw [h.eta_lift] at e; exact e

theorem bundle_law : W.chart.Law where
  ok := fun x => Reg.toHost x |>.bundle
  le := fun x => Reg.toHost x |>.le
  full := Bundle.reg_full
  law := Bundle.law
  reg_box_iff _ _ := W.reg_box_iff
  deg_box := Reg.deg_box
  integral_id a := W.chart_integral_iff.mpr (W.integral_id a)
  match_swap {A B} a b := by
    simp only at *
    exact (W.isom (a.plus b) (by wt) (iso_plusSwap A B) (W.η.arr_plusSwap (by wt) (by wt))).chart_match
  match_assoc {A B C} a b c := by
    simp only at *
    exact (W.isom ((a.plus b).plus c) (by wt) (iso_plusAssoc A B C)
      (W.η.arr_plusAssoc (by wt) (by wt) (by wt))).chart_match
  match_swap23 {A B C} a b c := by
    simp only at *
    exact (W.isom (a.plus (b.plus c)) (by wt)
      ((iso_id A).plus (iso_plusSwap B C))
      (by rwₒ [W.η.arr_plusT, W.η.arr_idT, W.η.arr_plusSwap])).chart_match

theorem bundle_full : W.chart.Full W.shapes where
  incl {A X} x := by
    change W.Reg A X at x
    exact W.tight x.bundle_pre x.bundle (W.inc_on ..) x.eta_inc x.saturated_inc
  proj {A X} x := by
    change W.Reg A X at x
    apply W.tight x.bundle x.bundle_post (W.proj_on ..) x.eta_proj
    rw [(W.epi_proj ..).im, tgt_proj]; exact W.saturated_full _
  move a s i := W.chart_isom_iff.mpr (W.transport_isom a s i)

theorem bundle_closed [W.Metric] : W.chart.Closed :=
  fun _ a => Bundle.good a

theorem bundle_monoidal : W.chart.Monoidal W.shellBox (1 : W.C.Ob) where
  reg_mul := Reg.mul
  deg_mul h k := (Reg.deg_mul h k).trans (add_comm ..)
  strips x' x hx y' y hy := Reg.strips x y x' y' hx hy
  plusMul {A B C} a b c := by
    simp only [shellBox_box] at *
    exact (W.isom ((a.plus b).mul c) (by wt) (iso_plusMul A B C)
      (W.η.arr_plusMul (by wt) (by wt) (by wt))).chart_match
  mulPlus {A B C} a b c := by
    simp only [shellBox_box] at *
    exact (W.isom (a.mul (b.plus c)) (by wt) (iso_mulPlus A B C)
      (W.η.arr_mulPlus (by wt) (by wt) (by wt))).chart_match
  ok := W.bundle_one
  eta := W.η.ob_one
  left a := by
    simp only [shellBox_box, one_mul]
    exact W.chart_isom_iff.mpr (W.isom_id a)
  right a := by
    simp only [shellBox_box, mul_one]
    exact W.chart_isom_iff.mpr (W.isom_id a)
  swap {A B} a b := by
    simp only [shellBox_box] at *
    exact W.chart_isom_iff.mpr
      (W.isom (a.mul b) (by wt) (iso_swap A B) (W.η.arr_swapT _ _))
  assoc {A B C} a b c := by
    simp only [shellBox_box] at *
    rw [← mul_assoc, ← W.η.ob_mulT, ← W.η.ob_mulT]
    exact W.chart_isom_iff.mpr (W.isom_id ((a.mul b).mul c))

theorem chartTheory : ChartTheory where
  chart_law := bundle_law
  chart_full := bundle_full
  chart_closed := bundle_closed
  chart_monoidal := bundle_monoidal
  chart_integral W := W.chart_integral_iff
  chart_tight W := W.chart_tight_iff
  chart_isom_eq W _ _ _ h := (W.chart_isom_iff.mp h).eq

end OAI.NumberTheory.BSD.RADCOM.Coh

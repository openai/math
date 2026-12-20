module
public import OAI.NumberTheory.BSD.RADCOM.C11.Palette.Bridge
public import OAI.NumberTheory.BSD.RADCOM.C11.Ferry.Unload
public import OAI.NumberTheory.BSD.RADCOM.C09.Chart.CohDefs
import OAI.NumberTheory.BSD.RADCOM.C11.Ferry.Load
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Saturation
import OAI.NumberTheory.BSD.RADCOM.C09.Chart.Basic
import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Basic

/-!
# Bridge reduction via chest
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C11.Ferry
open Sheet OAI.NumberTheory.HeckeWeil.AR

open Arr

variable [Coh.ChartTheory]

section
variable {D : Coh} [D.Strict]

theorem retract_neutral {A B : D.C.Ob} {i r : D.G.Arr}
    (hi : D.Integral A B i) (hr : D.Integral B A r) (eq : r ⊚ i = (D.η.ob A).id)
    (h : D.Neutral B) :
    D.Neutral A := by
  have m : i.Mono := mono_of_left_inv (g := r) (by rw [eq, hi.on.src])
  have e : r.Epi := epi_of_right_inv (g := i) (by rw [eq, hr.on.tgt])
  have I := (Coh.chart_integral _).2 hi
  have R := (Coh.chart_integral _).2 hr
  have l := Coh.chart_law D
  have nonpos {x} (hx : D.Reg A x) : D.deg A x ≤ 0 :=
    (I.deg_map_mono l m hx).trans (h.le (I.map l hx))
  refine ⟨hi.left, ?_, fun hx => (nonpos hx).trans (zero_mul _).symm.le⟩
  rw [zero_mul, ← Coh.deg_full]
  refine (nonpos (l.full hi.left)).antisymm ?_
  have k : 0 ≤ D.chart.deg B r.ker + D.chart.deg A r.im :=
    (show D.chart.d B = 0 from (D.deg_full B).trans h.eq).symm.le.trans (R.deg_ker_im_ge l)
  rw [e, hr.on.tgt] at k
  exact k.trans (add_le_of_nonpos_left (h.le (R.ker l)))

theorem Display.retract_neutral {S : Shell D.G} {c : Chart S ℝ} {Q} {d}
    (hd : Display Q c d) {A B}
    (h : Retracted c A B) (hb : D.Neutral (d B)) :
    D.Neutral (d A) := by
  obtain ⟨i, r, hi, hr, eq⟩ := h
  refine Ferry.retract_neutral (hd.integral hi) (hd.integral hr) ?_ hb
  rw [← id_mul_comp Q (hi.on.tgt.trans hr.on.src.symm), eq,
    (hd.form hi.ok_src).eta, Tensor.id_mul]

end

public theorem bridge [Unload] : Bridge where
  realize hP _ _ _ _ _ _ he _ hb _ hp hn := by
    obtain ⟨k, hk, hre⟩ := Load.loaded hP he hb
    exact Unload.realize hp hk fun m => (hp.unary m).retract_neutral (hre _) (hn m)

end OAI.NumberTheory.BSD.RADCOM.C11.Ferry

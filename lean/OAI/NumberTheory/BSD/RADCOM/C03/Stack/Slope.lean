module
public import OAI.NumberTheory.BSD.RADCOM.C03.Stack.Amp
public import OAI.NumberTheory.BSD.RADCOM.C03.Slope.CohLaw
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.Functorial
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.LawTail

/-! # Slope of a stable stack -/

public section

namespace OAI.NumberTheory.BSD.RADCOM.Coh
open Sheet
variable {W : Coh} [W.Metric] {A : W.C.Ob}
variable {I : Type*} {a : I → W.C.Ob}

theorem Stable.hi [Finite I] {s : W.G.Stack I} (h : W.Stable s a A) (t) :
    W.hi A t = s.box (fun i => W.hi (a i) t) :=
  le_antisymm
    ((s.le_box_iff (h.eta ▸ h.bundle.hi_le_full t)).mpr fun i => (h.pr i).map_hi t)
    (s.box_le_iff.mpr fun i => (h.inc i).map_hi t)

theorem Stable.lo [Finite I] {s : W.G.Stack I} (h : W.Stable s a A) (t) :
    W.lo A t = s.box (fun i => W.lo (a i) t) :=
  le_antisymm
    ((s.le_box_iff (h.eta ▸ h.bundle.lo_le_full t)).mpr fun i => (h.pr i).map_lo t)
    (s.box_le_iff.mpr fun i => (h.inc i).map_lo t)

theorem Stable.slope [Fintype I] {s : W.G.Stack I} (h : W.Stable s a A) :
    W.slope A = ∑ i, W.slope (a i) := by
  have H (t) : (W.slope A).μ.real (Set.Ici t) = (∑ i, W.slope (a i)).μ.real (Set.Ici t) := by
    rw [h.bundle.slope_Ici, h.hi, s.len_box (fun i =>
      (h.part i).eta ▸ (h.part i).bundle.hi_le_full t)]
    let f : SLaw →+ ℝ := {
      toFun b := b.μ.real (Set.Ici t)
      map_zero' := by simp
      map_add' := by intros; rw [SLaw.μ_add, MeasureTheory.measureReal_add_apply] }
    exact (Finset.sum_congr rfl fun i _ => ((h.part i).bundle.slope_Ici t).symm).trans
      (map_sum f _ _).symm
  exact SLaw.TailLE.antisymm (fun t => (H t).le) (fun t => (H t).ge)

theorem Form.slope_amp [W.Strict] {X : W.G.Ob} (h : W.Form A X) (p : X.Col) :
    W.slope (W.amp p A) = Nat.card p.I • W.slope A := by
  let := Fintype.ofFinite p.I
  rw [(h.stable_amp p).slope]
  simp [Nat.card_eq_fintype_card]

end OAI.NumberTheory.BSD.RADCOM.Coh

module

public import OAI.Geometry.PlaneColoring.Fan.HexagonalReadings
public import OAI.Geometry.PlaneColoring.OrdinaryPhases
import OAI.Geometry.PlaneColoring.Fan.ColorSetSemantics

/-! # Fan rules at ordinary phases -/

open OAI.Tactic

public section

namespace OAI.Geometry.PlaneColoring.Fan

open FiniteModel Words

variable {H : Cover}

lemma Frame.split_rule {l} (f : Frame H l) {d : D} (hd : d.ok l) {p : ℝ → Prop}
    (hp : ∀ ⦃x y⦄, ray x = ray y → p x → p y) (hs : Split p (f.angle d))
    (h : f.InBin d.even p) :
    f.InInner d.even p ∧ f.InInner d.opp.even p := by
  obtain ⟨hn, v, hv, hv'⟩ := hs (f.inBin_even.mp h)
  rw [f.inInner_iff hd hp, f.inInner_iff hd.opp hp]
  refine ⟨hn, v, ?_, hv'⟩
  rwa [f.ray_angle_opp hd, inner_neg_right, neg_neg_iff_pos]

namespace Model

variable {s : Stage} (m : Model H s) {i : s.Slot} {d : D} (hd : d.ok s.lot)
    (ho : H.Ordinary m.base ((m.frame i).phase d.j).α)

include hd ho

lemma ordinaryY (c : C) :
    m.view.Y i rootV d.even c →
    m.view.innerY i rootV d.even c ∧ m.view.innerY i rootV d.opp.even c := by
  simp only [view, point_root]
  apply (m.frame i).split_rule hd (fun _ _ e h => Cover.Tangent.congr h e)
  exact (ho.dir_nat _).tangent _

lemma ordinaryH (c : C) :
    m.view.H i rootV d.even c →
    m.view.innerH i rootV d.even c ∧ m.view.innerH i rootV d.opp.even c := by
  simp only [view, point_root]
  apply (m.frame i).split_rule hd (fun _ _ e h => Cover.ThroughTangent.congr h e)
  exact (ho.dir_nat _).through _

lemma ordinaryR (p : Mask) :
    m.view.E i rootV p → ¬ m.view.R i (rootV.step d) p := by
  simp only [view, m.point_step i rootV_safe hd, point_root]
  rintro he ⟨a,b,_,e,h⟩
  exact (ho.dir_nat d.k.toNat).noR _ _ (he.getEdge e) h

end Model
end OAI.Geometry.PlaneColoring.Fan

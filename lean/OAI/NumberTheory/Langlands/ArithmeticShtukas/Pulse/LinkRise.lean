module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Cube
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Link
public import OAI.NumberTheory.Langlands.LatticeModifications.Length
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.TurnPath
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Screen
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Voice
import OAI.NumberTheory.Langlands.LatticeModifications.Period.Whole

/-!
# Each lag link is an exact rise up to the endpoint change
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse



open EN Lab ArithmeticIntersections.Meters LatticeModifications Period Real

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] {E : GField}
  {A : Lab finiteKit} {s : Scene ι E κ} {z : Watch s.Λ A}

open Compression Digit

lemma link_rise [GaugeRefineAPI] [PlaceTower.LensAPI] (D : Arena E) [D.Good]
    {j : Post E} {l h : Scene ι E κ} {t δ : ℝ}
    (link : l.Link h j.2 t δ) (ht : 0 ≤ t) :
    ∃ (Z : Sheet ι κ) (L : V ι ≃ₗ[ℝ] V ι), h.S.Near Z δ ∧
      (∀ x, ‖L x - x‖ ≤ δ * ‖x‖) ∧ D.Rise l (h.change Z) j t L := by
  obtain ⟨r,d,k⟩ := link
  let Z := l.S.lengthen d (logP j.1.val)
  obtain ⟨a,ha⟩ := (k.low.fine D.P t).exists
  have g := k.high.change Z
  obtain ⟨b,hb,bot⟩ := ((g.fine D.P t).and (fine_le (castQ _ r * a))).exists
  exact ⟨Z,lin (l.Λ.trans h.Λ r),k.near,k.arch,k.low,g,a,b,ha,hb,
    GaugeRefineAPI.point (Arena.Good.player j) (l.env a) ((h.change Z).env b) ht ha hb r
      (fun q _ hq => (same_iff_lat_eq ..).mp (k.away q hq))
      k.inclusion bot (k.paths D.P).1 (k.paths D.P).2⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse

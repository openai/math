module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.SS.ExteriorEllSS

/-!
# Kinematic and work rows on regular fields

Complements `SS.KinToolsTheory` (price control).
Here and in that theory stationarity etc of the perturbations are
not needed. Time `T` can be an arbitrary evaluation time.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.SS

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc

class RowsTheory : Prop where
  kin_reg [Zoom] {p : Pilot} {w} :
    Okay p w → ∀ {h : Ten} {b : Knob},
    RegAF w h → RegularZ w b.1 Set.univ →
    ∀ T, RegularZ w (Kin.clin p h b T) Set.univ ∧
      RegularZ w (Kin.reply p h b T).1 Set.univ
  kin_add [Zoom] {p : Pilot} {w} :
    Okay p w → ∀ {h g : Ten} {a b : Knob},
    RegAF w h → RegularZ w a.1 Set.univ →
    RegAF w g → RegularZ w b.1 Set.univ →
    ∀ T, Kin.clin p (h+g) (a+b) T = Kin.clin p h a T + Kin.clin p g b T ∧
      Kin.reply p (h+g) (a+b) T = Kin.reply p h a T + Kin.reply p g b T
  kin_smul [Zoom] {p : Pilot} {w} :
    Okay p w → ∀ {h : Ten} {b : Knob},
    RegAF w h → RegularZ w b.1 Set.univ →
    ∀ c : K, ∀ T, Kin.clin p (c • h) (c • b) T = c • Kin.clin p h b T ∧
      Kin.reply p (c • h) (c • b) T = c • Kin.reply p h b T
  kin_congr [Zoom] {p : Pilot} {w} :
    Okay p w → ∀ {h g : Ten},
    Set.EqOn h g (extAF w) →
    ∀ b T, Kin.clin p h b T = Kin.clin p g b T ∧
      Kin.reply p h b T = Kin.reply p g b T
  kin_lifts [Zoom] {p : Pilot} {w} :
    Okay p w → ∀ {I R : Type} [Reps I R] {s : Set I}
      {h : I → Ten} {b : I → Knob} {T : I → K} {d q},
    (∀ i ∈ s, RegAF w (h i) ∧ RegularZ w (b i).1 Set.univ ∧
      BoundAF w 0 d q (h i) ∧ BoundK 0 q (b i)) →
    LiftsOn (fun a => h a.1 a.2) (s ×ˢ extAF w) →
    LiftsOn (fun a => (b a.1).point a.2) (s ×ˢ Set.univ) →
    LiftsOn T s →
    LiftsOn (fun a => Kin.clin p (h a.1) (b a.1) (T a.1) a.2) (s ×ˢ Set.univ) ∧
      LiftsOn (fun a => (Kin.reply p (h a.1) (b a.1) (T a.1)).point a.2) (s ×ˢ Set.univ)

alias Okay.kin_reg := RowsTheory.kin_reg
alias Okay.kin_add := RowsTheory.kin_add
alias Okay.kin_smul := RowsTheory.kin_smul
alias Okay.kin_congr := RowsTheory.kin_congr
alias Okay.kin_lifts := RowsTheory.kin_lifts

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.SS

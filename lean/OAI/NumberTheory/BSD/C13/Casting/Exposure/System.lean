module

public import OAI.NumberTheory.BSD.C13.Casting.Exposure.Studio
public import OAI.NumberTheory.BSD.C07.Payload.Kit

/-!
# Raw coupled system in a layout

Check bridges (in particular, defeq of widths).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.C13
open C07

variable {d : ℕ}

section

variable (X : Case)

theorem vView_fit {a : Fin d → ℚ} (ha : ∀ i, 0 < a i) :
    (vView X d).Fit a := View.fit_all _ ha

theorem vView_wt (a : Fin d → ℚ) :
    (vView X d).wt a = vWidth X a 0 :=
  (vWidth_diagW ..).symm

end

namespace Layout

variable [RFClosed] {S : ArithSys} {X : Case} {G : PhaseGroup}
    (L : Layout X d) (B : Box) (D : Kit S X.E G (Fin d))

/-- Raw coupled system in this layout. -/
abbrev coupled := (L.studio B B.m).pair D

theorem coupled_wt (a c) : (L.coupled B D).wt a c = L.wt a c := rfl

theorem coupled_e (i : Fin d) :
    (L.coupled B D).view.e ⟨y X i, y_mem X i⟩ = i :=
  vView_e_y X d i

theorem coupled_z (i : Fin d) : (L.coupled B D).z i = ⟨L.z i, L.z_mem i⟩ :=
  Subtype.ext (L.zEquiv_symm i)

theorem coupled_fit {a c : Fin d → ℚ} (ha : ∀ i, 0 < a i) (hc : ∀ i, 0 < c i) :
    (L.coupled B D).Fit a c :=
  ⟨vView_fit X ha, hc⟩

theorem coupled_valid {D : Kit S X.E G (Fin d)} {K} (h : D.Valid K) :
    (L.coupled B D).Valid :=
  (L.studio_valid ..).pair h

end Layout
end OAI.NumberTheory.BSD.C13

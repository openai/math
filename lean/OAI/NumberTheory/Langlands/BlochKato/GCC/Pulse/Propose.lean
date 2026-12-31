module

public import OAI.NumberTheory.Langlands.BlochKato.GCC.Pulse.Thermal
public import OAI.NumberTheory.Langlands.BlochKato.GCC.Pulse.Semi
public import OAI.NumberTheory.Langlands.BlochKato.GCC.Gallery

/-! # The value proposed for Φ (or for another element of W) -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.GCC.Pulse

set_option autoImplicit false
open Module FRep Semi

variable {p : ℕ} [Fact p.Prime] [PeriodRings] {ι : QpBar p ≃+* ℂ}
  {W : Type} [Group W] [TopologicalSpace W] [GalCompact W]
  (D : Wall ι W)
  {F : Type} [Field F] [NumberField F] {e : ClosureHom ℚ F}

open Classical in
/-- Transport wall k action to Ω, after restoring weight (z^w on weight w). -/
def propose (k : KF W e) (z : (QpBar p)ˣ) (X : FRep (QpBar p) (AbsGal F)) : End (QpBar p) X :=
  if h : Original ι (X.map ι.toRingHom) then
    (across ι X).symm.toLinearMap.comp
      ((D.see e ⟨_,h⟩ k).val.comp
        ((across ι X).toLinearMap.comp (heat ι z X).toLinearMap))
  else 0

def home (g : W) : KF W (.id ℚ) :=
  ⟨g, (mem_KF ..).mpr ⟨_,ClosureHom.id_galMap_apply _⟩⟩

end OAI.NumberTheory.Langlands.BlochKato.GCC.Pulse

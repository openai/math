module
public import OAI.NumberTheory.BSD.C10.Query.W
public import OAI.NumberTheory.BSD.C08.Slot.Defs
import OAI.NumberTheory.BSD.C10.DSL.SpectatorTwo
import OAI.NumberTheory.BSD.C10.Outer.GrowLim
import OAI.NumberTheory.BSD.Cat.IsoCut
import OAI.NumberTheory.BSD.C08.Slot.Pair
import OAI.NumberTheory.BSD.C08.Slot.Action
import OAI.NumberTheory.BSD.C08.Slot.CoreProof

/-!
Finite mask and projection at spectator slots.
-/
set_option autoImplicit false
open OAI.NumberTheory.ShaFiniteness Stage Obj OAI.NumberTheory.HeckeWeil.AR
open scoped NNReal

namespace OAI.NumberTheory.ShaFiniteness.Stage.Slot

variable {C : Stage} [C.Tensor] [Core C] {E F A S X Y : C.Obj}

theorem of_tens_id' (e : E ⊗ₒ S ≅ₒ F) :
    (of e).tens (id A) = of ((E.rightComm A S).trans (e.tens (.refl A))) := by
  rw [← iso_comp_left, ← iso_comp_left]
  apply ext_lr <;> simp [rightComm]

variable [C.Strict] [C.TensorVol] (f : X ⟶ₒ Y ⊗ₒ A) (p : Slot E F)

theorem passR_map (U : (X ⊗ₒ E).Cut) :
    (f.passR F).map (((id X).tens p).cut U) =
      ((id Y).tens (p.tens (id A))).cut ((f.passR E).map U) := by
  obtain ⟨S,e,rfl⟩ := p.rep
  rw [of_tens_id', ← map_incR, ← map_incR, (f.passR_sq e.hom).w_map, f.passR_map_incR,
    ← Hom.comp_map, flipR_hom, Hom.tens_comp_tens, Hom.id_comp]
  rfl

theorem pullR_cut [C.TensorFlat] (U : (Y ⊗ₒ E).Cut) :
    f.pullR (((id Y).tens p).cut U) =
      ((id X).tens p).cut (f.pullR U) := by
  obtain ⟨S,e,rfl⟩ := p.rep
  have h₁ : Function.Surjective (X.id ⊗ₕ e.hom) := ((Iso.refl X).tens e).surjective
  have h₂ : Function.Injective (Y.id ⊗ₕ e.hom) := ((Iso.refl Y).tens e).injective
  rw [← map_incR, ← map_incR, ← Hom.map_comap_of_surjective h₁ (f.pullR _),
    f.comap_pullR, Hom.comap_map_of_injective h₂, f.pullR_incR]

end OAI.NumberTheory.ShaFiniteness.Stage.Slot

public section
namespace OAI.NumberTheory.BSD.C10.Engine

variable (e : Engine) (c : Cfg) (q : Shot.At c.A) (d : ℝ) (i : Ind)
  {E F : e.C.Obj} (s : Slot E F)

theorem pullFin_slot {c c' : Cfg} {r : Pack palette}
    (f : Face c c' r) (x : Exit r) (U : ((e.sec c).fin i ⊗ₒ E).Cut) :
    e.pullFin f x i (((Slot.id _).tens s).cut U) =
      ((Slot.id _).tens s).cut (e.pullFin f x i U) :=
  s.pullR_cut ((e.exit f x).fin i) U

theorem exitRFin_map_slot {c c' : Cfg} {r : Pack palette}
    (f : Face c c' r) (x : Exit r) (U : ((e.sec c').fin i ⊗ₒ E).Cut) :
    (e.exitRFin f x i F).map (((Slot.id _).tens s).cut U) =
      ((Slot.id _).tens (s.tens (.id _))).cut ((e.exitRFin f x i E).map U) :=
  s.passR_map ((e.exit f x).fin i) U

theorem maskFin_slot (P : Tags ((e.sec c).fin i ⊗ₒ E).Cut) :
    e.maskFin c q d i (P.on ((Slot.id _).tens s).cut) =
      ((Slot.id _).tens s).cut (e.maskFin c q d i P) := by
  simp only [maskFin, Tags.meet_on, pullFin_slot]
  rw [Tags.map_meet _ (Slot.cut_top _) (Slot.cut_inf _)]

theorem projectFin_slot (P : Penalty ((e.sec c).fin i ⊗ₒ E).Cut) (l : ℝ≥0) :
    e.projectFin c q d i (P.push ((Slot.id _).tens s).cut) l =
      ((Slot.id _).tens (s.tens (.id _))).cut (e.projectFin c q d i P l) := by
  rw [projectFin, Penalty.tags_push, maskFin_slot, exitRFin_map_slot, projectFin]

end OAI.NumberTheory.BSD.C10.Engine

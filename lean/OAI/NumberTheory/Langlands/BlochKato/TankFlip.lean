module

public import OAI.NumberTheory.Langlands.BlochKato.SR.FleetFlip
public import OAI.NumberTheory.Langlands.BlochKato.Hydrated
public import OAI.NumberTheory.Langlands.BlochKato.Mirror
import OAI.NumberTheory.Langlands.BlochKato.PhaseScript
import OAI.NumberTheory.Langlands.CAT0RadialCalculus
import OAI.NumberTheory.Langlands.BlochKato.Tone.ToneBasic

/-!
# Swapping axes in engine hydration
-/

public section

namespace OAI.NumberTheory.Langlands.BlochKato

open Analysis.Langlands

open Lab EN SR

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {A : Lab finiteKit}

lemma Script.Wrapped.flip {σ : Script B.D A} {f : Age G} (h : σ.Wrapped f) :
    σ.flip.Wrapped f.check := by
  intro a b
  obtain ⟨C,hC⟩ := h a b
  refine ⟨C, fun z => ?_⟩
  rw [Script.flip_rel, Age.check_apply]
  change |Age.u z⁻¹ * _| ≤ _
  rw [abs_mul, abs_of_pos (Age.u_pos _), mul_left_comm C]
  exact mul_le_mul_of_nonneg_left (hC _) (Age.u_pos _).le

namespace Engine

variable (E : Engine B)

lemma strength_flip [IsCone E.X] {σ : Script B.D A} (h : σ.Valid) (z) :
    E.flip.strength σ z = E.strength σ.flip z⁻¹ / Age.u z ^ 2 := by
  have pos := Age.u_pos z
  rw [strength, strength, Script.flip_rel, inv_inv, Tone.state_smul _ (h.rel_good z) pos.le,
    dist_dilate_zero _ pos.le, mul_pow, mul_div_cancel_left₀ _ (pow_pos pos 2).ne']
  rfl

lemma readInc_flip (σ : Script B.D A) (x y z) :
    E.flip.readInc σ x y z = E.readInc σ.flip x y z⁻¹ / Age.u z := by
  simp only [readInc, flip, Eye.change, Age.u_inv, inv_inv, Script.flip_rel]
  ring

lemma delta_paper_flip (f : Age G) (x y : State E.X A) (z) :
    E.flip.rel.δ x y (f z) z = E.rel.δ x y (f.check z⁻¹) z⁻¹ / Age.u z := by
  simp only [flip, Eye.change, Age.u_inv, Mint.check_inv, div_inv_eq_mul]
  rw [mul_comm (f z), inv_mul_eq_div]

variable {E}

theorem Tank.flip (t : Mint.Turn B.score) [IsCone E.X]
    {P : Plan E.remote.flip A}
    (hp : E.flip.obj P = (E.obj P.unflip).swap)
    {c F} (h : E.Tank P.unflip c F) :
    E.flip.Tank P c (F.flip t) where
  ready := by
    rw [hp,flip_cost]
    exact h.ready.flip t
  sees hf := by
    simp only [delta_paper_flip, ← mul_div_assoc, div_pow]
    exact Fleet.Sees.flip t h.ready.law hf (h.sees (hf.check t.sound))
  swims hf σ hv ho hw := by
    rw [flip_cost, show Plan.unflip { P with rel := σ } = { P.unflip with rel := σ.flip } from rfl]
    simp only [strength_flip E hv, readInc_flip, ← mul_div_assoc]
    have hflip := Fleet.Swims.flip t h.ready.law hf
      (h.swims (hf.check t.sound) hv.flip (by rw [Script.flip_relOnly,ho]) hw.flip)
    exact hflip

theorem Hydrated.flip_of [IsCone E.X] (hs : B.score.Sound)
    (hp : ∀ {A} (P : Plan E.remote.flip A), E.flip.obj P = (E.obj P.unflip).swap)
    (h : E.Hydrated) : E.flip.Hydrated := by
  obtain ⟨t⟩ := Mint.turn hs
  intro A P hv hz c hc
  change Plan E.remote.flip A at P
  obtain ⟨F,hF⟩ := h P.unflip hv.unflip (by
    change P.rel.flip = 0
    rw [hz,Script.flip_zero]) c hc
  exact ⟨_,Tank.flip t (hp P) hF⟩

end Engine
end OAI.NumberTheory.Langlands.BlochKato

module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Armor.Sonar
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.MaskCost
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Tack

/-!
# Color detection beyond the singleton
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Armor

open Studio

open Fabric

variable {K R : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K] [Ring R]
variable {F : Fabric R (Paint K)} {x y : ℕ} {e : Seam K}

section
omit [MeasurableSpace K] [BorelSpace K]

/-- A sash, eliding the bounds. -/
structure Neat (e : Seam K) : Prop where
  sash : ∃ l h b, e.Sash l h b

section
omit [GalCompact K]

lemma neat {l h b} (he : e.Sash l h b) : Neat e := ⟨_, _, _, he⟩

lemma Neat.flip (he : Neat e) : Neat e.flip := by
  obtain ⟨_,_,_,s⟩ := he.sash
  exact neat s.flip

lemma Neat.nonneg (he : Neat e) : 0 ≤ e := by
  obtain ⟨_,_,_,s⟩ := he.sash
  exact s.nonneg

end

lemma Neat.compact (he : Neat e) : HasCompactSupport e := by
  obtain ⟨_,_,_,s⟩ := he.sash
  exact s.compact

lemma Neat.piece (he : Neat e) (L : GField) (σ : L.G) : Neat (e.piece L σ) := by
  obtain ⟨_,_,_,s⟩ := he.sash
  exact neat (s.piece ..)

end

def Hued (F : Fabric R (Paint K)) (x y : ℕ) (e : Seam K) (L : GField)
    (C : Set (Paint K)) : Prop :=
  ∃ σ, F.Covers {seam x y (e.piece L σ)} C


structure Echo (F : Fabric R (Paint K)) : Prop where
  listen {x y : ℕ} (hne : x ≠ y) {e : Seam K} (he : Neat e) {C}
    (hv : F.Covers {seam x y e} C) (L : GField)
    (hm : ∀ b : ℝ, 0 ≤ b → F.Monic C (tack K x (maskPin L b))) :
    Sonar F C (Hued F x y e L)

/-- All pins are regular. -/
def Ringing (F : Fabric R (Paint K)) (C : Set (Paint K)) : Prop :=
  ∀ x (g : Pin), 0 ≤ g → F.Monic C (tack K x g)

lemma Echo.hears (ha : Echo F) (hne : x ≠ y) (he : Neat e)
    {C} (hv : F.Covers {seam x y e} C) (hm : Ringing F C) (L : GField) :
    Sonar F C (Hued F x y e L) :=
  ha.listen hne he hv L (fun _ hb => hm _ _ (maskPin_nonneg _ hb))


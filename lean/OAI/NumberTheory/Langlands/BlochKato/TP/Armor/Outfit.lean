module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Armor.Fort
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Stage.Ready
public import OAI.NumberTheory.Langlands.BlochKato.TP.Armor.Breath
public import OAI.NumberTheory.Langlands.BlochKato.TP.Armor.Surface
public import OAI.NumberTheory.Langlands.PlacesContactSum
import OAI.NumberTheory.Langlands.BlochKato.TP.Armor.Ward
import OAI.NumberTheory.Langlands.BlochKato.TP.Armor.Cycler.SpinWind

/-!
# A1 from Stage Chromatic and shield
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Armor

open Studio

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
    [MeasurableSpace K] [BorelSpace K]
    [SecondCountableTopology K] [Stabilizers K] [HasContact K] [ArtinContact K]

lemma outfit [LocalContactSum] {S : Stage K} (hr : S.Ready)
    (hc : ∀ U, (S.F U).Chromatic) (hs : ∀ U, (S.F U).ShieldRule) : Fort S := by
  have cy (U) : Cycler (S.F U) :=
    ⟨echo (hc U), fan (hs U), fun x p q he =>
      (hr.loom U).covered x (show Pole.pin K p ⊓ Pole.pin K q = 0 by rw [← Pole.pin_inf,he,map_zero])⟩
  have hp U := prism (hc U)
  refine {
    spark := fun U => (hp U).toSpark
    echo := fun U => (cy U).echo
    prism := hp
    backed := fun U _ => (hr.loom U).reg
    chevron := ?_
    clips_digit := clips_digit S
    mantle := ?_
    cyclone := (cy _).cyclone
    cycler := cy }
  · intro U
    constructor
    intro x y z xy yz xz e f g he hf hg ht
    have w := (hr.weft U).triangle xy.symm yz xz
      he.flip.nonneg hf.nonneg hg.nonneg he.flip.compact hf.compact hg.compact ht
    rw [Seam.seam_flip] at w
    intro d
    rw [Fabric.den_singleton _ w.nonneg]
    exact (w.le _).trans_eq (congrArg ((S.F U).den _) (sub_add_cancel _ _))
  · intro p hp' D hs I _ _ ρ hρ
    exact (hρ.duty hs).mono fun C hC => ward_mantle hC (fun _ => hp _) (clips_digit S p)

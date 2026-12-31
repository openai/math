module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gauss.Speak
import OAI.NumberTheory.Langlands.LatticeModifications.TrajBasic

/-! Change frames of the played trajectory families -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Gauss

open CategoryTheory.Langlands
open LatticeModifications EN Compression

variable [GenericKit.{0}] [VelocityKit.{0}] [BT.AptAPI.{0}]
variable {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
variable [LocalCore C] [SemTensor C] [TailTensor C]
variable {K : LabelKit} {R : RateAtlas K} {p : Nat.Primes} {G : Geo K}
variable {ρ : KitRep K (FB C)} {vol : Vocal ρ G} (good : vol.Good)
variable {Leg : Type} [Fintype Leg] {c : ClockData Leg}
variable {h : Chassis c} {x : Chip} {m : Micro} {l : m.Leaf}
variable {Q : Choir R G p} {t : Tuner}


variable (air : (vol.vox Q t).OnAir h x m)

include good air

variable [ShellAPI]
variable [PlayedAPI] [SpliceAPI] [FiniteAPI] [ThermalNaturalAPI] [ActAPI]
variable [Digit.ShellAPI] [Fr.API p]

lemma playback (hq : Q.Valid) (sw : SwapBound G)
    {Z : Type} [Nonempty Z] {bits : ℕ → Z → AinfC p} {Y : Z → h.Songs p m l}
    (hy : ∀ z, (Y z).Clear)
    (hs : ∀ r, ∃ T, Session bits T ∧ ∀ z, (T z).Sane ∧ (T z).Fully (Y z r) 1) (s : ℝ) :
    Hailer vol Q.model bits (debris m) ((m.peak^2+s)/m.peak) (h.leafLab R x m l)
      (fun z => (vol.vox Q t).leaf x (Y z) s) := by
  choose S st f using hs
  let A (z) : h.Songs p m l := fun r => S r z
  have clear z : (A z).Clear := by
    refine fun r => ⟨(f r z).1, ?_⟩
    have h := ((f r z).2 1).symm
    rw [inv_one] at h
    exact h.bounded_one one_pos (f r z).1.step (hy z r).2
  have vibe z : (vol.vox Q t).vibe (A z) = (vol.vox Q t).vibe (Y z) := by
    unfold Vox.vibe Choir.vibe
    exact congrArg Vibe.mk (funext fun r =>
      congrArg (fun a => RateAtlas.Family.beamTens a _) (hq.sing_eq _ (air.ripe l r).valid
        (f r z).1 (hy z r).1 (f r z).2))
  have eq z : (vol.vox Q t).leaf x (A z) s = (vol.vox Q t).leaf x (Y z) s := by
    unfold Vox.leaf Vox.signal
    rw [vibe]
  rw [← funext eq]
  exact speak good air hq sw clear st s

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Gauss

module

public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Lab.API
public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Aglow
public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Crop
import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Lab.Gig
import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Lab.Field
import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Lab.Priming

/-!
# Kernel theorem on decoded cap diagrams

See `Lab.API`.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Lab

open Studio CMP Local BKF

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K]
  {p : ℕ} [Fact p.Prime]
  {ι : Type} [Fintype ι] [DecidableEq ι]

public theorem BandSet.plays
    (S : Stage K) (B : BandSet (S.spools.warp p) p ι)
    (sound : B.wing.Sound.{0})
    (card : B.J.card = 4)
    (near : B.g.Vicinal)
    (detect : Aglow.Detect S B.g)
    (horizontal : Aglow.Horizontal S B.g)
    (vital : ∀ x ∈ B.J, Vital (S.spools.warp p) p B.J {x}) :
    B.Plays := by
  unfold Plays
  filter_upwards [rider p, B.starts (B.first S detect) (B.second S card horizontal)] with b r h
  apply Gig.played
  exact {
    sound := sound
    card := card
    rider := r
    racks := B.racks near (fun x m => (vital x m).green) r.placed (r.maxRoot_pos.trans r.big)
    cool e n := by
      obtain ⟨t, c, f⟩ := (vital _ e.x.property).at_m n
      exact ⟨t, c, f _ e.y.property (by simpa using e.val_ne.symm)⟩
    full e := ⟨r, near.fit e.val_ne (r.sash card e K) r.maxRoot_pos⟩
    thin e := ⟨r, near.fit e.val_ne (r.dot_sash card e K) r.dotPos⟩
    starts := h r
  }

end OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Lab

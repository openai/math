module

public import OAI.NumberTheory.Langlands.BlochKato.Cal.Hearing

import OAI.NumberTheory.Langlands.BlochKato.Cal.Docking
import OAI.NumberTheory.Langlands.BlochKato.Cal.Rings
import OAI.NumberTheory.Langlands.BlochKato.Cal.Album.Fulfill

/-!
# Hearing

Assembly of wiring results.
-/

namespace OAI.NumberTheory.Langlands.BlochKato.Cal

open Filter

variable {K I : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {C : Reel K} {D : Hub} {P : Pattern C D}
  {U : UFrame I} {k : I → ℕ} {pick : Crayon D k}

private theorem links (F : Atlas U.f (fun i => D.W (k i)) P.shape)
    (hb : BaseTable P k U.f pick (fun S T => F.Link S T)) : F.IdLinks := by
  have step (a) {s t} (lt : s < t) :
      F.Link (P.stamp a s) (P.stamp a t) 1 1 :=
    F.link_congr (hb.fixed a lt 1)
      (.of_forall fun _ => by rw [map_one, one_smul]; rfl) (by rw [map_one, one_smul])
  have any (a s) : F.Link (P.stamp a s) (P.stamp a s) 1 1 := by
    obtain ⟨t,ht⟩ : ∃ t, F.Link (P.stamp a s) (P.stamp a t) 1 1 := by
      rcases (Fin.zero_le s).eq_or_lt with h|h
      · exact ⟨1,step a (by rw [← h]; decide)⟩
      · exact ⟨0, F.link_inv (step a h)
          (.of_forall fun _ => ⟨one_mul _, one_mul _⟩) (one_mul _) (one_mul _)⟩
    exact F.id_of_link_iso (B := 1) (N := 1) ht
      (.of_forall fun _ => ⟨one_mul _, one_mul _⟩) (one_mul _) (one_mul _)
  apply F.idLinks_of_single
  rintro ⟨a,s⟩ d
  convert any a s <;> rfl

public theorem hearing : Hearing where
  heard := by
    intro K I _ _ _ X Ω C D P U k r pick c e w L h
    have g : Capture U r c e w := ⟨h.resolves,h.weighs,h.atSite⟩
    let F := Album.atlas g.sound g.word
    have hb : BaseTable P k U.f pick (fun S T => F.Link S T) :=
      h.base.imp (fun he => (Album.link_wire g.sound g.word).mpr (g.wire (g.rings he)))
    let G := F.circuit (links F hb)
    have hg : Tunes P U k pick L G :=
      ⟨hb,fun mem => (h.leg mem).imp (fun he => (Album.link_wire g.sound g.word).mpr (g.wire he))⟩
    have ha := Album.fulfills g.sound g.word (P.circuit U k pick L) (fun hw => hw G hg)
    exact {
      fulfills := ha
      dock S := g.dock ha S
      dock_right S _ x := g.dock_right ha S x
      dock_gate S _ _ x k := g.dock_gate ha S x k
    }

end OAI.NumberTheory.Langlands.BlochKato.Cal

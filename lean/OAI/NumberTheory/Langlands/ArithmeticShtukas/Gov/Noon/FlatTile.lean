module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gov.Platform
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gov.Court

/-!
# Projecting a palette tile to a sector
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications Filter Topology

variable {F : Type} [Field F] [NumberField F]
variable {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
variable {I J : Type} {U : UFrame I} {V : UFrame J}

open Supply Emission

variable {W : Type} {L : Ac.{0}} [Tensor L]

variable {H : Gov g W L} {q : Fuel} {d e : District g W I}
variable {x y z : Palette g.clock U} {n : ℕ} {A : Face} {i j : H.Pad U}



namespace Gov

open _root_.CategoryTheory Travel

variable {a b c : H.Stop U}

namespace Noon

variable (h : H.Noon U q d)
include h

lemma flatTile {m} (u : (H.realm U d n).Tile a b m) :
    (((H.bureau.patch d b.pal.toRamp).sector U a.pal.shape b.pal.shape).zone ⊤).Tile
      (H.flat a) (H.flat b) m := by
  have sub : a.pal.shape ⊆ b.pal.shape := u.pal.sub
  exact {
    src := h.expand (flat_at u.src).pal.eligible (flat_at u.tgt).pal.eligible
      u.pal (flat_at u.src).apt
    tgt := flat_apt u.tgt sub
    step := u.step
    pal := sub
    ne := u.ne
    station := {
      pal := ⟨sub, le_rfl⟩
      valid := u.station.valid
      time := u.station.time
      top := u.station.top
      small := by
        classical
        intro c hc
        rcases Finset.mem_insert.mp hc with rfl | hz
        · exact ⟨a.pal.shape, ⟨subset_rfl, sub⟩, sub, rfl⟩
        · rw [Finset.mem_singleton.mp hz]
          exact ⟨b.pal.shape, ⟨sub, subset_rfl⟩, le_rfl, rfl⟩
      works := u.station.works
    }
    agree₁ := u.agree₁
    agree₂ := u.agree₂
  }

end Noon
end Gov
end OAI.NumberTheory.Langlands.ArithmeticShtukas

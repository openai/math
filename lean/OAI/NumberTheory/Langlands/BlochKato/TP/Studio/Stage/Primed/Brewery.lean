module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Orchestra
public import OAI.NumberTheory.Langlands.BlochKato.TP.House
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Stage.Primed
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Spools.SpoolsWarp
public import OAI.NumberTheory.Langlands.BlochKato.TP.Armor.Strong
import OAI.NumberTheory.Langlands.BlochKato.TP.Armor.Fee.Stamp

/-!
# Scalar input for coefficient constructions on a stage

For the vertical digit system, the assumptions House and Orchestra
are available from the usual stage-level hypotheses (including scalar
chord and ordinary armor).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

namespace Studio.Stage.Primed

open ENV Armor

section

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
    [MeasurableSpace K] [BorelSpace K] {S : Stage K}

theorem house (h : S.Primed) (p : ℕ) [Fact p.Prime] (ch : ∀ U, (S.F U).Chord) :
    House (S.spools.warp p) p S.bed where
  flat := h.vertical.warp_flat _
  loom m := h.loom (digit p m)
  boost m := h.boost (digit p m)
  paddle m := (ch (digit p m)).paddle ..
  cotuned m := (ch (digit p m)).cotuned _
  chord m := ch (digit p m)

end

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K] {S : Stage K}
  {p : ℕ} [Fact p.Prime] {I : Type} [Fintype I] [DecidableEq I]
  {ρ : AbsGal ℚ →* Matrix I I ℤ_[p]} {D : Finset (Place ℚ)}

theorem orchestra (h : S.Primed) (a : Strong S) (sf : Safe p D) (s : Sound ρ D) :
    Orchestra (S.spools.warp p) ρ D where
  sound := s
  clips m := a.clips_digit _ _
  spark m := a.spark (digit p m)
  echo m := a.echo (digit p m)
  chevron m := a.chevron (digit p m)
  edge m _ _ _ ne e := (LoomTree.edge ne e.nonneg e.compact e.flip.compact).silent (h.loom (digit p m))
  stamp m _ _ _ ne e := by
    obtain ⟨C,hC⟩ := (a.mantle sf s).exists
    obtain ⟨_,_,b,e⟩ := e.sash
    refine ⟨max 0 (C*b*(m+1)),le_max_left ..,?_⟩
    rw [tariff,mul_one]
    exact hC m ne e (.stamp sf (le_max_left ..) (le_max_right ..))

end Studio.Stage.Primed
end OAI.NumberTheory.Langlands.BlochKato.TP

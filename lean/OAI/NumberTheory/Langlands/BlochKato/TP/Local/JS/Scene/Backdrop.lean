module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.JS.Scene
public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.JS.Spend.Cold

/-!
# Geometric backdrop
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Local.JS

namespace Scene
open Studio DuoLight
open Real (exp)

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K] {E : Point} {p : ℕ} [Fact p.Prime]
  {F : Fabric E.R (Paint K)} (s : Scene p F)

structure Backdrop : Prop extends s.Runs where
  pos : F.Pos
  finite0 {e} (he : s.zone e) (d) :
    E.length ((F.slot (s.edge e) d).cycles 0) ≠ ⊤
  finite1 {e} (he : s.zone e) (d) :
    E.length ((F.slot (s.edge e) d).H 1) ≠ ⊤
  spend : ∃ (P : Packets K) (a : ℕ → ℝ) (C : ℝ), 0 ≤ C ∧
    ∀ {e}, s.zone e → Spend F (P.bed a) s.x s.y (s.u e) C

end Scene
end OAI.NumberTheory.Langlands.BlochKato.TP.Local.JS

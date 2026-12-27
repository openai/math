module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.Sky
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.Badge
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.VHS.Frames
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.SkyAccessor

/-!
# Sky lemmas for packet ingredients
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo

open Common.TruncPath Plate Plate.Sing Ad.Door VHS Filter _root_.Topology Topology Matrix

namespace Sky

variable {L : Latch} {n : ℕ} {F : Flower L (2*n)}
  {t : Tip L.U} {a : Arc t.base L.one}

variable (S : Sky F t a)

theorem band : BandFits S.seed n := by
  exact S.laws.band

theorem bud : Bud S.seed := by
  exact S.laws.bud

theorem polar : LeafForm S.seed.leaf S.seed.B := by
  exact S.laws.polar

theorem fertile {u : ℂ → Univ t.base} {m N : ℕ}
    (h : FullJet m N (fun z ↦ S.omega (u z))) :
    Fertile S.seed u m N := by
  refine ⟨S.bud,n,fun x ↦ ⟨_,S.top x⟩,?_,_,.of_forall fun z ↦ ?_,h⟩
  · intro x q hq
    exact eq_bot_iff.mpr (((S.seed.ortho x).toFrames.antitone
      (show (n:ℤ)+1 ≤ q by omega)).trans (S.band x).le)
  · rw [S.top]
    exact Submodule.mem_span_singleton_self _

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.Sky

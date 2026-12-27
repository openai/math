module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.Sky
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.GlobPer
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.ToScene
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Kahler.Polarize
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.SkyAccessor

/-!
# Sky: primitive column for an invariant Kähler metric
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo

open Common.TruncPath Plate Plate.Sing Ad.Door VHS Filter _root_.Topology Topology Matrix
open scoped Common.Analytic

namespace Sky

variable {L : Latch} {n : ℕ} {F : Flower L (2*n)}
  {t : Tip L.U} {a : Arc t.base L.one}

variable (S : Sky F t a)

theorem eval_prim {z : L.U} (p : Arc t.base z)
    {g} (hg : Ortho S.seed.w S.seed.BC (S.seed.F ⟨_,p⟩) g) (i : S.ι)
    [CompactSpace (F.Y.space.pt (L.minus.atPoint z))] (k : Kahler (F.Y.scene (L.minus.atPoint z)))
    (h : (F.Y.scene (L.minus.atPoint z)).pull (F.Y.scene (L.minus.atPoint z))
      (F.deck.pt (L.minus.atPoint z)).hom k.ω = k.ω) :
    ∃ u, (F.Y.scene (L.minus.atPoint z)).per u = (S.basis ℂ p).eval (g.col i) ∧
      k.Prim (n + S.seed.w i) (n - S.seed.w i) u ∧
      k.L2 (k.rep u).val = 1 := by
  exact S.laws.eval_prim p hg i k h

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.Sky

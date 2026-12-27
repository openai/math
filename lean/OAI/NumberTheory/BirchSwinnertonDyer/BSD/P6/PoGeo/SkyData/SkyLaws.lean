module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.SkyData
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.Badge
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.MotionOne
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.Flower.FlowerThread
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.Woven.Tread
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.CyclTwo
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door.Tangent
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.GlobPer
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.ToScene
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Kahler.Polarize
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.Specimen.Good.Prism

/-!
# Properties of Sky data
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo

open Common.TruncPath Plate Plate.Sing Ad.Door VHS Filter _root_.Topology Topology Matrix
open scoped Common.Analytic

variable {L : Latch} {n : ℕ} {F : Flower L (2*n)}
  {t : Tip L.U} {a : Arc t.base L.one}

structure SkyData.Laws (D : SkyData F t a) : Prop where
  band : BandFits D.seed n
  bud : Bud D.seed
  polar : LeafForm D.seed.leaf D.seed.B
  eval_motion (A : Type) [Field A] [CharZero A] {z z' : L.U}
      (p : Arc t.base z) (q : Arc z z') (v) :
      F.threaded.motionQ A q ((D.basis A p).eval v) =
        (D.basis A (p.trans q)).eval v
  eval_gal (g : L.G) (v) :
      (D.basis ℚ_[2] (.refl _)).eval (extendMat ℚ_[2] (D.seed.gal g) *ᵥ v) =
        cycl₂ g.val ^ n • F.woven.tread L.webBase ℚ_[2] (L.tangent t g)
          ((D.basis ℚ_[2] (.refl _)).eval v)
  eval_prim {z : L.U} (p : Arc t.base z)
      {g} (hg : Ortho D.seed.w D.seed.BC (D.seed.F ⟨_,p⟩) g) (i : D.ι)
      [CompactSpace (F.Y.space.pt (L.minus.atPoint z))] (k : Kahler (F.Y.scene (L.minus.atPoint z)))
      (h : (F.Y.scene (L.minus.atPoint z)).pull (F.Y.scene (L.minus.atPoint z))
        (F.deck.pt (L.minus.atPoint z)).hom k.ω = k.ω) :
      ∃ u, (F.Y.scene (L.minus.atPoint z)).per u = (D.basis ℂ p).eval (g.col i) ∧
        k.Prim (n + D.seed.w i) (n - D.seed.w i) u ∧
        k.L2 (k.rep u).val = 1
  eval_omega {z : L.U} (p : Arc t.base z) :
      (D.basis ℂ p).eval (D.omega ⟨z,p⟩) = (F.spec_good z).volClass

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo

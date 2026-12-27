module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Dia.Web
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.GalCup
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Dia.MotionCup

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Dia

open CategoryTheory

variable {R : Type} [CommRing R]

/-- Diagram external cup as a web morphism. -/
@[instance_reducible]
def webCup (D E : Dia (QP R)) (w : D.Woven) (v : E.Woven)
    (A : Type) [CommRing A] [GalTag A] :
    (D.web w A).prod (E.web v A) ⟶ (D.tensor E).web (w.tensor v) A where
  app b x := D.ptCup E b A x.1 x.2
  tr p x := (w.universal.motionQ_cup v.universal A (.mk p) x.1 x.2).symm
  gal r σ τ x := (D.gal_ptCup E r σ τ A x.1 x.2).symm

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Dia

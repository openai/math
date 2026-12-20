module
public import OAI.NumberTheory.HeckeWeil.Flats.Press.FeedbackAPI
public import OAI.NumberTheory.HeckeWeil.Flats.Press.Iteration
public import OAI.NumberTheory.HeckeWeil.Flats.Press.Finale

set_option autoImplicit false
public section

namespace OAI.NumberTheory.HeckeWeil.Flats.Press

instance [Technique] [Stamp.API] [Scale.DeployAPI] : FeedbackAPI where
  feedback k _ fail :=
    ((Tune.compressed k fail).and (Scale.DeployAPI.large k)).mono
      fun _ _ h => feedback h.1 h.2

end OAI.NumberTheory.HeckeWeil.Flats.Press

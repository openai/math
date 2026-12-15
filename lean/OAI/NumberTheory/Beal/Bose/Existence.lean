module

public import OAI.NumberTheory.Beal.Bose.Gauss
public import OAI.NumberTheory.Beal.Cone.Costs
import OAI.NumberTheory.Beal.Bose.Zoom
import OAI.NumberTheory.Beal.Bose.Universality

set_option autoImplicit false

public section
namespace OAI.NumberTheory.Beal

open LocalModel.BoseImpl

theorem bose [Cone.Costs] : Bose where
  laws := boseLaws
  tends_μ L I hb _ hf := tends_μ I L hb hf
  tends_seed_loss := tends_seed_loss

theorem univBose [Cone.Costs] : UnivBose := universality

end OAI.NumberTheory.Beal

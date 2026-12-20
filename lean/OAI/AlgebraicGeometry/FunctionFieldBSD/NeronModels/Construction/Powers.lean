module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.NeronModels.Construction.Model
public import OAI.AlgebraicGeometry.FunctionFieldBSD.NeronModels.Construction.Sample
import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.GenericConnected

/-! Integrality of powers from the generic fiber. -/

@[expose] public section
noncomputable section

open CategoryTheory Limits _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Neron

open SFT

namespace Model

variable {B : Base} {X : SFT B.X} [Smooth X.π]

private lemma integral_cart {G : SFT (Sp B.K)} (c : Cart B.η.hom G X)
    [ConnectedSpace G.X] : IsIntegral X.X := by
  have := B.η.hom.isDominant_of_flat
  have := Scheme.Hom.isDominant_baseChange_of_isOpenMap c.pb.flip X.π.isOpenMap
  have := c.hom.connectedSpace_target
  exact (X.π ≫ B.π).isIntegral_of_smooth

variable {A : AGp (Sp B.K)} [GeometricallyConnected A.alg.π]

lemma integral (m : Model A X) : IsIntegral X.X := by
  have := GeometricallyConnected.connectedSpace_of_subsingleton A.alg.π
  exact integral_cart m.toCart

lemma power_integral (m : Model A X) (n : ℕ) : IsIntegral (X.power n).X := by
  suffices ∃ G, ConnectedSpace G.X ∧ Nonempty (Cart B.η.hom G (X.power n)) by
    obtain ⟨_,_,⟨c⟩⟩ := this
    exact integral_cart c
  -- cart recursion as in Deep.PBC.ProperBC
  induction n with
  | zero => exact ⟨base _,inferInstanceAs (ConnectedSpace (Sp B.K)),⟨Cart.base _⟩⟩
  | succ n ih =>
    obtain ⟨G,_,⟨c⟩⟩ := ih
    exact ⟨_,inferInstanceAs (ConnectedSpace ↥(pullback A.alg.π G.π)),⟨m.toCart.prod c⟩⟩

end OAI.AlgebraicGeometry.FunctionFieldBSD.Neron.Model

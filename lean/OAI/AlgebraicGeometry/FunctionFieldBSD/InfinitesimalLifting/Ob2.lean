module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.InfinitesimalLifting.Prob
public import OAI.AlgebraicGeometry.FunctionFieldBSD.InfinitesimalLifting.HopSpec
import OAI.AlgebraicGeometry.FunctionFieldBSD.InfinitesimalLifting.AVHop
import OAI.AlgebraicGeometry.FunctionFieldBSD.InfinitesimalLifting.Trivial
import OAI.AlgebraicGeometry.FunctionFieldBSD.InfinitesimalLifting.Detect

/-! # The second obstruction is primitive. -/

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry CategoryTheory Function OAI.NumberTheory.Transcendence

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Lift

open Cb SFT Bundle AVtan
namespace Prob


variable {B A k : Type} [CommRing B] [CommRing A] [Field k] [IsLocalRing B]
    {s : Step B A k} {G : AGp (Sp k)} {X : SchFT A} {Y : SchFT B}

variable [Smooth X.π] [Smooth Y.π] {i : X.X ⟶ Y.X} [IsClosedImmersion i]
    (e : i ≫ Y.π = X.π ≫ Sp.map s.q)
    (a : Cart (Sp.map s.r) G.alg X) (m : sq X ⟶ X)


private def to_fst : (three e G a m).Map (one e G a) where
  Y := fst _ _ ≫ fst _ _
  X := fst _ _
  Z := fst _ _
  sq := (graph_fst_assoc e m _).trans (square_fst e)
  red := (Cart.prod_fst a a).symm

private def to_snd : (three e G a m).Map (one e G a) where
  Y := fst _ _ ≫ snd _ _
  X := snd _ _
  Z := snd _ _
  sq := (graph_fst_assoc e m _).trans (square_snd e)
  red := (Cart.prod_snd a a).symm

private def to_add (pl : IsPlus G a m) : (three e G a m).Map (one e G a) where
  Y := snd _ _
  X := m
  Z := G.addHom
  sq := graph_snd e m
  red := pl

variable [IsArtinianRing B]

lemma ob2_zero [AGp.RigidTheory] [AVLower] (av : G.AbVar)
    (pl : IsPlus G a m) : (one e G a).ob2 = 0 := by
  refine detect (F := (one e G a).T) (trivIso G) _ fun j => primitive_zero av _ ?_
  let P := one e G a
  let Q := three e G a m
  let θ : P.T.Hom (unit _) := form G j
  let x := toO _ 2 (θ.H 2 P.ob2)
  let ev (α : Q.T.Hom (unit _)) := toO _ 2 (α.H 2 Q.ob2)
  have pull (f : Q.Map P) : f.Z.hom.pullO 2 x = ev (traceForm G j f.Z) := by
    dsimp only [x]
    rw [toO_pull, ← Bundle.Hom.H_pull, f.ob2_pull, ← Bundle.Hom.comp_H]
    rfl
  exact (pull (to_add e a m pl)).trans
    ((show ev (traceForm G j G.addHom) = ev (traceForm G j (fst _ _)) +
        ev (traceForm G j (snd _ _)) from by
      rw [trace_add]; dsimp only [ev]; rw [Bundle.Hom.add_H,map_add]).trans
        (congrArg₂ _ (pull (to_fst e a m)).symm (pull (to_snd e a m)).symm))

end Prob
end OAI.AlgebraicGeometry.FunctionFieldBSD.Lift

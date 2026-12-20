module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.GlobalFunctionFields.Window
public import OAI.AlgebraicGeometry.FunctionFieldBSD.NeronModels.Volume
public import OAI.AlgebraicGeometry.FunctionFieldBSD.WeilRestriction.Definition

/-! # Volume transfer: API -/

@[expose] public section
noncomputable section

open CategoryTheory Limits _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence

namespace OAI.AlgebraicGeometry.FunctionFieldBSD

class VolumeTransfer : Prop where
  eq {B C : Base} {f : BaseCover B C} {s : Window B} {t : Window C}
    (u : OverCover f s t) {G : AGp B.X} {H : AGp C.X}
    [Smooth G.alg.π] [Smooth H.alg.π]
    (w : WeilRes f.hom H G) :
    C.volume H t.ends = B.volume G s.ends

end OAI.AlgebraicGeometry.FunctionFieldBSD

module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Scope
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Wires
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.MapTensor

/-!
# Scope of generic neutral wires
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac

variable (R : Arith) [R.NeutralTensor]

abbrev scopeF := R.nInclT.seq R.genT

lemma scopeF_mul (X Y) : R.scopeF.mul X Y = .refl (R.scopeF X ⊗ₒ R.scopeF Y) :=
  IsoA.ext ((Mor.aid_seq _).trans (R.genT.map_aid (R.nInclT (X ⊗ₒ Y))))

@[implicit_reducible]
def scopeInk : R.scopeF.Ink where
  fst := bip.fst
  snd := bip.snd
  inl := bip.inl
  inr := bip.inr
  map f g := f ⊗ₐ g
  assoc X Y Z := tAssoc (R.scopeF X) (R.scopeF Y) (R.scopeF Z)
  braid X Y := tBraid (R.scopeF X) (R.scopeF Y)
  left X := tLUnit (R.scopeF X)
  right X := tRUnit (R.scopeF X)

lemma scopeInk_ok : R.scopeInk = R.scopeF.ink := by
  symm
  apply TFun.Ink.ext
  · funext X Y; exact Bundle.map_fst (R.ofN X) (R.ofN Y)
  · funext X Y; exact Bundle.map_snd (R.ofN X) (R.ofN Y)
  · funext X Y; exact Bundle.map_inl (R.ofN X) (R.ofN Y)
  · funext X Y; exact Bundle.map_inr (R.ofN X) (R.ofN Y)
  · funext X X' Y Y' f g
    change R.scopeF.tm f g = f ⊗ₐ g
    rw [STFun.tm,R.scopeF_mul,R.scopeF_mul]
    exact (Mor.aid_seq _).trans (Mor.seq_aid _)
  · funext X Y Z
    exact IsoA.ext (Bundle.map_tAssoc_hom (R.ofN X) (R.ofN Y) (R.ofN Z))
  · funext X Y; exact IsoA.ext (Bundle.map_tBraid_hom (R.ofN X) (R.ofN Y))
  · funext X; exact IsoA.ext (Bundle.map_tLUnit_hom (R.ofN X))
  · funext X; exact IsoA.ext (Bundle.map_tRUnit_hom (R.ofN X))

/-- The generic scope. Category definitionally NG; wire system definitionally wires. -/
@[implicit_reducible]
def view : _root_.OAI.NumberTheory.Langlands.HeckeLFunctions.Scope R.N where
  D := R.G
  F := R.scopeF
  ink := R.scopeInk
  match_ := R.scopeInk_ok

theorem view_cat : R.view.cat = R.NG := rfl

theorem view_tensor : (inferInstance : Tensor R.view.cat) =
    (inferInstance : Tensor R.NG) := rfl

theorem view_sys : R.view.sys = R.wires := rfl

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

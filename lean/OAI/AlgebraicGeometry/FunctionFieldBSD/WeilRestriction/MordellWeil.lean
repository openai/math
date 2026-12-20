module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.Heights.MWSpec
public import OAI.AlgebraicGeometry.FunctionFieldBSD.WeilRestriction.Spec
public import OAI.AlgebraicGeometry.FunctionFieldBSD.Heights.Weak
public import OAI.AlgebraicGeometry.FunctionFieldBSD.AbelianVarieties.DualSpec
public import OAI.AlgebraicGeometry.FunctionFieldBSD.NeronModels.Identity
public import OAI.AlgebraicGeometry.FunctionFieldBSD.GlobalFunctionFields.Spec
import OAI.AlgebraicGeometry.FunctionFieldBSD.Heights.Northcott
import OAI.AlgebraicGeometry.FunctionFieldBSD.Heights.RegAPI
import OAI.AlgebraicGeometry.FunctionFieldBSD.WeilRestriction.Weak

/-! Assemble Mordell–Weil. -/

open _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence

namespace OAI.AlgebraicGeometry.FunctionFieldBSD

variable [AGp.DualTheory] [Neron] [NeronIdentity] [WeilTheory] [WeakMW] [BaseTools]

private lemma mw {B : Base} (A : AGp (Sp B.K)) (a : A.AbVar) :
    Module.Finite ℤ A.ratPt := by
  obtain ⟨D,P,d⟩ := AGp.DualTheory.exists_dual a
  obtain ⟨_,⟨G⟩⟩ := identityModel a
  obtain ⟨_,⟨J⟩⟩ := identityModel d.right
  obtain ⟨h,H⟩ := (G.height J d.bi).exists
  obtain ⟨f,n⟩ := H.northcott G J d
  exact qHt.finite h (f.pt _) n (Res.weak B A a)

public instance : MWPackage where
  finite _ := mw
  height _ _ _ _ d := by
    obtain ⟨_,⟨G⟩⟩ := identityModel d.left
    obtain ⟨_,⟨J⟩⟩ := identityModel d.right
    exact G.height J d.bi
  witness _ _ _ _ d := by
    obtain ⟨_,⟨G⟩⟩ := identityModel d.left
    obtain ⟨_,⟨J⟩⟩ := identityModel d.right
    exact G.heightWitness J d.bi
  regulator _ _ _ _ d h H := by
    obtain ⟨_,⟨G⟩⟩ := identityModel d.left
    obtain ⟨_,⟨J⟩⟩ := identityModel d.right
    obtain ⟨_,n⟩ := H.northcott G J d
    obtain ⟨_,m⟩ := H.swap.northcott J G d.swap
    have := mw _ d.left
    have := mw _ d.right
    have left := qHt.kernel _ _ n
    have right := qHt.kernel _ _ m
    obtain ⟨r,R⟩ := regulator_exists h
      (le_antisymm (rank_le_of_pairing _ left) (rank_le_of_pairing _ right))
    exact ⟨r,R,R.pos left⟩

end OAI.AlgebraicGeometry.FunctionFieldBSD

module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.InfinitesimalLifting.Contract
public import OAI.AlgebraicGeometry.FunctionFieldBSD.InfinitesimalLifting.HopSpec
public import OAI.AlgebraicGeometry.FunctionFieldBSD.AbelianVarieties.RigidSpec
public import OAI.NumberTheory.Transcendence.MixedTate.AV.Product
import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.EulerBasic
import OAI.NumberTheory.Transcendence.Geo.QC.Free
import OAI.AlgebraicGeometry.FunctionFieldBSD.InfinitesimalLifting.Global
import OAI.NumberTheory.Transcendence.Geo.Smooth.DimensionSmooth

/-! # Coherent cohomology of an abelian variety -/

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry CategoryTheory OAI.AlgebraicGeometry.FunctionFieldBSD.Lift

namespace OAI.NumberTheory.Transcendence.AGp

variable {k : Type} [Field k] {A : AGp (Sp k)} (a : A.AbVar)

include a in
private lemma proper : IsProper A.alg.π := by
  have := a.projective
  exact IsProjective.isProper _

include a in
private lemma vanish (x : A.alg.X) (i : ℤ) (h : A.alg.π.rdim x < i) :
    Subsingleton (A.alg.X.OH i) := by
  have := a.geo
  have := a.smooth
  have := GeometricallyConnected.connectedSpace A.alg.π A.alg.π.isOpenMap
  have := A.alg.π.noetherian_dom
  refine A.alg.X.𝒪.self.H_vanish ?_ h
  rw [A.alg.π.rdim_eq_dim x, Scheme.topologicalKrullDim_eq]

include a in
private lemma finite :
    letI := A.alg.π.osc
    Module.Finite k (A.alg.X.OH 1) := by
  have := proper a
  exact A.alg.X.𝒪.vb_self.fp.finite_H A.alg.π 1

variable [RigidTheory]

include a in
lemma AbVar.spSections_bijective : Function.Bijective A.alg.π.spSections :=
  A.alg.π.spSections_bijective_iff.mpr (RigidTheory.appTop a)

def AbVar.table (a : A.AbVar) : Table A.alg.π where
  Z := (A.prod A).alg.X
  p := (A.fst A).alg.hom
  q := (A.snd A).alg.hom
  m := (copair (𝟙 A) (𝟙 A)).alg.hom
  L := (A.inl A).alg.hom
  R := (A.inr A).alg.hom
  z := A.zeroHom.hom
  w := by simp
  Lp := by rw [← SFT.comp_hom, ← comp_alg, inl_fst, id_alg]; rfl
  Lq := by rw [← SFT.comp_hom, ← comp_alg, inl_snd, zero_alg]; rfl
  Rp := by rw [← SFT.comp_hom, ← comp_alg, inr_fst, zero_alg]; rfl
  Rq := by rw [← SFT.comp_hom, ← comp_alg, inr_snd, id_alg]; rfl
  Lm := by rw [← SFT.comp_hom, ← comp_alg, inl_copair, id_alg]; rfl
  Rm := by rw [← SFT.comp_hom, ← comp_alg, inr_copair, id_alg]; rfl
  connected := a.spSections_bijective
  kun := by
    have := A.alg.π.noetherian_dom
    have pb : IsPullback (A.fst A).alg.hom (A.snd A).alg.hom A.alg.π A.alg.π := by
      rw [fst_alg,snd_alg]
      exact .of_hasPullback _ _
    exact Scheme.OKunneth.qcqs pb pb.w

include a in
lemma AbVar.upper_bound (x : A.alg.X) :
    A.alg.X.𝒪.self.h A.alg.π 1 ≤ A.alg.π.rdim x :=
  a.table.bound (vanish a x) (finite a)

instance : AVUpper where
  bound a x := a.upper_bound x

section Lower

variable [AVLower]
include a

lemma AbVar.h_one (x : A.alg.X) :
    A.alg.X.𝒪.self.h A.alg.π 1 = A.alg.π.rdim x :=
  (AVUpper.bound a x).antisymm (AVLower.bound a x)

lemma AbVar.primitive_zero (y : A.alg.X.OH 2) (p : a.table.Primitive y) : y = 0 := by
  obtain ⟨x⟩ : Nonempty A.alg.X := ⟨A.zeroHom.hom (Classical.arbitrary (Sp k))⟩
  exact a.table.primitive_zero (vanish a x) (finite a)
    (AVLower.bound a x) (by decide) p

lemma AbVar.generate (S : AddSubgroup (A.alg.X.OH 2))
    (cup : ∀ x y, A.alg.X.𝒪.self.cup (show 1+1=2 by decide) x y ∈ S)
    (z : A.alg.X.OH 2) : z ∈ S := by
  obtain ⟨x⟩ : Nonempty A.alg.X := ⟨A.zeroHom.hom (Classical.arbitrary (Sp k))⟩
  exact a.table.generate (vanish a x) (finite a) (AVLower.bound a x)
    (by decide) _ S cup z

end Lower
end OAI.NumberTheory.Transcendence.AGp

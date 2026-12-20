module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.FrameDual
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.Module
public import Mathlib.AlgebraicGeometry.Properties
import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.Pi

/-! # Subframes -/

@[expose] public section

open _root_.AlgebraicGeometry CategoryTheory Function

namespace OAI.NumberTheory.Transcendence.ModSh

variable {X : Scheme.{0}}

/-- Generically invertible map to r copies. -/
def Subframe [IrreducibleSpace X] (M N : X.Mod) (r : ℕ) : Prop :=
  ∃ u : M.Hom (pi (fun _ : Fin r => N)), Bijective (u (genericPoint X))

variable [IrreducibleSpace X] {M M' N N' : X.Mod} {r : ℕ}

lemma Generated.subframe {L : X.Line} (h : (M.dual.twist L).Generated)
    (hm : M.VBOfRank r) :
    M.Subframe L.toMod r := by
  obtain ⟨f,hf⟩ := h.dual_frame_at hm (genericPoint X)
  exact ⟨Hom.pi f,hf⟩

lemma Subframe.of_equiv (h : M.Subframe N r) (e : M.Equiv M') (e' : N.Equiv N') :
    M'.Subframe N' r := by
  obtain ⟨u,hu⟩ := h
  let d := Equiv.piCongrRight (fun _ : Fin r => e')
  exact ⟨d.toHom.comp (u.comp e.symm.toHom),
    (d _).bijective.comp (hu.comp (e.symm _).bijective)⟩

lemma Subframe.tensor_left (h : M.Subframe N r) (P : X.Mod) :
    (P.tensor M).Subframe (P.tensor N) r := by
  obtain ⟨u,hu⟩ := h
  let e := P.tensorPi (fun _ : Fin r => N)
  refine ⟨e.toHom.comp ((Hom.id P).tensor u), (e _).bijective.comp ?_⟩
  exact TensorProduct.map_bijective (f := LinearMap.id) bijective_id hu

lemma Subframe.twist (h : M.Subframe N r) (L : X.Line) :
    (M.twist L).Subframe (N.twist L) r := by
  obtain ⟨u,hu⟩ := h
  exact ⟨(twistPi _ L).toHom.comp (u.twist L), hu⟩

end OAI.NumberTheory.Transcendence.ModSh

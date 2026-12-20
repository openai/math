module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.LieAlgebras.Tan
public import OAI.NumberTheory.Transcendence.MixedTate.AV.Standard

/-! # Tangent of Gm over arbitrary affine rings -/

@[expose] public section
noncomputable section

open CategoryTheory _root_.AlgebraicGeometry DualNumber

namespace OAI.NumberTheory.Transcendence.AGp

variable {k K R R' : Type} [CommRing k] [CommRing K] [CommRing R] [CommRing R']
  {s : (Sp k).pt R} {s' : (Sp k).pt R'} {t : (Sp K).pt R}

lemma gmPt_redDual (x : (GmGroup k).pt (thick s)) :
    ((gmPt _ ((GmGroup k).redDual _ x)).toMul : R) =
      ((gmPt _ x).toMul : R[ε]).fst := by
  rw [redDual, gmPt_map]
  rfl

private lemma fst_tan (v : (GmGroup k).Tan s) :
    ((gmPt _ v.pt).toMul : R[ε]).fst = 1 := by
  rw [← gmPt_redDual, v.red_pt, map_zero]
  rfl

def gmTanMap (s : (Sp k).pt R) : (GmGroup k).Tan s →ₗ[R] R where
  toFun v := ((gmPt _ v.pt).toMul : R[ε]).snd
  map_add' v w := by simp [fst_tan, add_comm]
  map_smul' r v := by simp [Tan.pt_smul]

lemma gmTanMap_bijective : Function.Bijective (gmTanMap s) := by
  constructor
  · intro v w e
    apply Tan.ext
    apply (gmPt _).injective
    apply Additive.toMul.injective
    exact Units.ext <| TrivSqZeroExt.ext (by rw [fst_tan, fst_tan]) e
  · intro r
    let z : R[ε] := ⟨1,r⟩
    have unit : IsUnit z :=
      TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr (isUnit_one)
    obtain ⟨x, hx⟩ := (gmPt (thick s)).surjective (Additive.ofMul unit.unit)
    have hx' : (GmGroup k).redDual _ x = 0 := by
      apply (gmPt _).injective
      rw [map_zero]
      apply Additive.toMul.injective
      exact Units.ext (by rw [gmPt_redDual, hx]; rfl)
    exact ⟨Tan.mk x hx', congrArg (fun a : Additive (R[ε]ˣ) => (a.toMul : R[ε]).snd) hx⟩

def gmTan (s : (Sp k).pt R) : (GmGroup k).Tan s ≃ₗ[R] R :=
  LinearEquiv.ofBijective _ gmTanMap_bijective

@[simp] lemma gmPt_tan (v : (GmGroup k).Tan s) :
    ((gmPt _ v.pt).toMul : R[ε]) = ⟨1, gmTan s v⟩ :=
  TrivSqZeroExt.ext (fst_tan v) rfl

lemma gmTan_apply (v : (GmGroup k).Tan s) :
    gmTan s v = ((gmPt _ v.pt).toMul : R[ε]).snd := rfl

@[simp] lemma gmTan_tanMap (φ : R →+* R') (e : s.map φ = s') (v : (GmGroup k).Tan s) :
    gmTan s' ((GmGroup k).tanMap φ e v) = φ (gmTan s v) := by
  rw [gmTan_apply, pt_tanMap, gmPt_map]
  rfl

@[simp] lemma gmTan_cart (u : Sp k ⟶ Sp K) (e : u.pt s = t) (v : (GmGroup k).Tan s) :
    gmTan t ((gmCart u).tanPt e v) = gmTan s v := by
  rw [gmTan_apply, Cart.pt_tan, gmPt_cart]
  rfl

@[simp] lemma gmTan_lieTan [IsLocalRing R] (v : (GmGroup k).Lie s) :
    gmTan s ((GmGroup k).lieTan s v) = gmLie s v := by
  rw [gmTan_apply, pt_lieTan, gmPt_dualPt]
  rfl

end OAI.NumberTheory.Transcendence.AGp

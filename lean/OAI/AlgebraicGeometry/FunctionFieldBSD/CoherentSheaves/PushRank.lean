module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.FinitePush
public import OAI.NumberTheory.Transcendence.Geo.ModSh.VB
public import Mathlib.AlgebraicGeometry.Morphisms.FlatRank
import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.PushBC
import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.Pi
import OAI.NumberTheory.Transcendence.Deep.ProjectiveLine.Global
import OAI.NumberTheory.Transcendence.Geo.QC.BaseChangeRank
import OAI.NumberTheory.Transcendence.Geo.Scheme.FlatRank

/-!
# Rank of a finite locally free pushforward

Fiberwise rank calculation using affine base change at a residue field
and triviality of constant-rank bundles on a discrete space.
-/

public section

open CategoryTheory _root_.AlgebraicGeometry Function

namespace OAI.NumberTheory.Transcendence.ModSh

variable {X Y : Scheme.{0}} {k : Type} [Field k]

private lemma finrank_field_sec (f : X ⟶ Sp k) [IsFinite f] (y : Sp k) :
    let α := Sp.global.trans ((Sp k).secEquiv ⊤)
    let σ := (f.app𝒪 ⊤).comp α.toRingHom
    letI := σ.toAlgebra
    Module.finrank k (X.𝒪.Sec (f ⁻¹ᵁ ⊤)) = f.finrank y := by
  intro α σ
  let := σ.toAlgebra
  have : IsAffine X := isAffine_of_isAffineHom f
  let e : Γ(X, ⊤) ≃+* X.𝒪.Sec (f ⁻¹ᵁ ⊤) := X.secEquiv ⊤
  have eσ : σ = e.toRingHom.comp (Sp.adj f) :=
    RingHom.ext fun t => (f.secEquiv_app ⊤ (Sp.global t)).symm
  let g := Sp.map e.toRingHom ≫ X.isoSpec.inv
  have hg : Sp.map σ = g ≫ f := by
    have h := Sp.adj.symm_apply_apply f
    change X.isoSpec.hom ≫ Sp.map (Sp.adj f) = f at h
    rw [eσ, Sp.map_comp, (Iso.eq_inv_comp X.isoSpec).mpr h, ← Category.assoc]
  have : IsIso g := by
    change IsIso (Spec.map e.toCommRingCatIso.hom ≫ X.isoSpec.inv)
    infer_instance
  have : Module.Finite k (X.𝒪.Sec (f ⁻¹ᵁ ⊤)) :=
    (f.finite_map𝒪_app (isAffineOpen_top _)).comp (.of_surjective _ α.surjective)
  rw [← Scheme.Hom.finrank_comp_left_of_isIso g f, ← hg]
  change _ = (Spec.map (CommRingCat.ofHom (algebraMap k (X.𝒪.Sec (f ⁻¹ᵁ ⊤))))).finrank y
  let p : PrimeSpectrum k := y
  have h := Scheme.Hom.finrank_SpecMap_algebraMap k (X.𝒪.Sec (f ⁻¹ᵁ ⊤)) p
  have hfree := congrFun (Module.rankAtStalk_eq_finrank_of_free
    (R := k) (M := X.𝒪.Sec (f ⁻¹ᵁ ⊤))) p
  exact (h.trans hfree).symm

private lemma finrank_field_self (f : X ⟶ Sp k) [IsFinite f] (y : Sp k) :
    Module.finrank ((Sp k).𝒪 y) (X.𝒪.self.fwd f y) = f.finrank y := by
  let α := Sp.global.trans ((Sp k).secEquiv ⊤)
  let R := X.𝒪.Sec (f ⁻¹ᵁ ⊤)
  let := ((f.app𝒪 ⊤).comp α.toRingHom).toAlgebra
  let := Module.compHom R (f.app𝒪 ⊤)
  let e := (X.𝒪.self.isPush_counit f).appEquiv ⊤
  let t : R →ₛₗ[α.toRingHom] (X.𝒪.self.fwd f).Sec ⊤ :=
    { e.symm.toAddEquiv with map_smul' := fun a v => e.symm.map_smul (α a) v }
  have : Nontrivial ((Sp k).𝒪 y) :=
    inferInstanceAs (Nontrivial ((Sp k).Os y))
  exact (((X.𝒪.vbOfRank_self.fp.qc.fwd f).isBC_germ (isAffineOpen_top _) y ⟨trivial⟩).comp
    (.of_bijective t α.surjective e.symm.bijective)).finrank_eq.trans
      (finrank_field_sec f y)

variable {M : X.Mod} {r : ℕ}

private lemma equiv_discrete [DiscreteTopology X] (hM : M.VBOfRank r) :
    Nonempty (M.Equiv (pi fun _ : Fin r => X.𝒪.self)) := by
  let P := pi fun _ : Fin r => X.𝒪.self
  let e (x : X) : M x ≃ₗ[X.𝒪 x] P x := (hM.exists_basis x).some.equivFun
  refine ⟨⟨e, Sheets.map_of_regAt (fun x s _ => ?_)⟩⟩
  obtain ⟨t,ht,he⟩ := P.exists_regAt (e x (s x))
  apply ht.congr
  simpa [Filter.EventuallyEq, nhds_discrete] using he

private lemma finrank_field (f : X ⟶ Sp k) [IsFinite f] (y : Sp k)
    (hM : M.VBOfRank r) :
    Module.finrank ((Sp k).𝒪 y) (M.fwd f y) = f.finrank y * r := by
  have := f.discrete_of_isFinite_field
  have := (X.𝒪.vbOfRank_self.vb.fwd f y).finite
  have := (X.𝒪.vbOfRank_self.vb.fwd f y).free
  have : Nontrivial ((Sp k).𝒪 y) :=
    inferInstanceAs (Nontrivial ((Sp k).Os y))
  let e := ((equiv_discrete hM).some.fwd f).trans (fwdPi _ f).symm
  rw [(e y).finrank_eq]
  change Module.finrank _ (Fin r → X.𝒪.self.fwd f y) = _
  rw [Module.finrank_pi_fintype]
  simp [finrank_field_self, Nat.mul_comm]

private local instance (x : (TopSite X).pt) : Nontrivial (X.𝒪 x) :=
  inferInstanceAs (Nontrivial (X.Os x))

-- Convenience wrapper; cf OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.rk_pull (Grass).
lemma Map.IsBC.finrank_eq {N : Y.Mod} {g : Y ⟶ X} {u : Map g.map𝒪 M N}
    (hu : u.IsBC) (hM : M.VB) (y : Y) :
    Module.finrank (Y.𝒪 y) (N y) = Module.finrank (X.𝒪 (g y)) (M (g y)) := by
  have := (hM (g y)).free
  exact (hu y).finrank_eq

open Limits in
lemma VB.finrank_fwd (hM : M.VB) (f : X ⟶ Y)
    [IsFinite f] [LocallyOfFinitePresentation f] [Flat f] (y : Y)
    (hr : ∀ x, f x = y → Module.finrank (X.𝒪 x) (M x) = r) :
    Module.finrank (Y.𝒪 y) (M.fwd f y) = f.finrank y * r := by
  let b : Sp (Y.residueField y) ⟶ Y := Y.fromSpecResidueField y
  let z : Sp (Y.residueField y) := IsLocalRing.closedPoint (Y.residueField y)
  let a := pullback.fst f b
  have h' : (M.pb a).VBOfRank r := by
    refine vbOfRank_iff_vb_finrank.mpr ⟨hM.pb a, fun x => ?_⟩
    rw [(M.isBC_unit a).finrank_eq hM]
    apply hr
    change f ((pullback.fst f b) x) = _
    rw [← Scheme.Hom.comp_apply, pullback.condition, Scheme.Hom.comp_apply]
    exact Scheme.fromSpecResidueField_apply ..
  have e := finrank_field (k := Y.residueField y) (pullback.snd f b) z h'
  have hy : b z = y := Scheme.fromSpecResidueField_apply ..
  have eq := ((M.fwd f).isBC_unit b).finrank_eq (hM.fwd f) z
  rw [hy] at eq
  have hrk := Scheme.Hom.finrank_pullback_snd f b z
  rw [hrk, hy] at e
  exact eq.symm.trans (((pbFwd (.of_hasPullback f b) hM.fp.qc) z).finrank_eq.trans e)

lemma VBOfRank.fwd (hM : M.VBOfRank r) (f : X ⟶ Y)
    [IsFinite f] [LocallyOfFinitePresentation f] [Flat f]
    {d : ℕ} (hd : ∀ y, f.finrank y = d) :
    (M.fwd f).VBOfRank (d * r) := by
  refine vbOfRank_iff_vb_finrank.mpr ⟨hM.vb.fwd f, fun y => ?_⟩
  rw [← hd y]
  exact hM.vb.finrank_fwd f y (fun x _ => hM.finrank x)

end OAI.NumberTheory.Transcendence.ModSh

module

public import OAI.NumberTheory.Langlands.Carta.LanglandsCorrespondence.Surface
public import OAI.NumberTheory.Langlands.CompactURep
public import OAI.NumberTheory.Langlands.FRepMatrix
public import OAI.NumberTheory.Langlands.Param.FiniteDefs
import OAI.NumberTheory.Langlands.URep.URepBasic
import OAI.NumberTheory.Langlands.FRep.SimpleBase
import OAI.NumberTheory.Langlands.RootsBase
import OAI.NumberTheory.Langlands.Param.EulerRoots
import Mathlib.LinearAlgebra.Charpoly.ToMatrix

/-!
# A matrix dictionary

Pass between a literal complex matrix-valued representation and `FRep`.
Includes recognition of unramifiedness and Euler roots. E.g., the conjugation
argument in `iso_asRep` is adapted from `Param.Composite`.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.Carta.LanglandsCorrespondence

variable {n : ℕ} {G : Type} [Group G]
variable (f : G →* GLC n)

def asRep : FRep ℂ G :=
  .ofMatrix ((Units.coeHom _).comp f)

lemma dim_asRep : (asRep f).dim = n := by
  change Module.finrank ℂ (Fin n → ℂ) = n
  simp

lemma char_asRep (g : G) : (asRep f).char g = (f g).val.trace :=
  FRep.char_ofMatrix _ _

lemma roots_asRep (g : G) : (asRep f).roots g = roots (f g) :=
  congrArg Polynomial.roots (Matrix.charpoly_toLin' _)

lemma simple_asRep (hn : n ≠ 0) : (asRep f).Simple ↔ Irreducible f := by
  rw [FRep.simple_iff, dim_asRep, and_iff_right (Nat.pos_of_ne_zero hn)]
  constructor
  · intro h V hV
    exact (h ⟨V, fun g x => hV g x⟩).imp
      (congrArg Subrepresentation.toSubmodule) (congrArg Subrepresentation.toSubmodule)
  · intro h S
    exact (h S.toSubmodule (fun g _ h => S.apply_mem_toSubmodule g h)).imp
      (fun h => Subrepresentation.toSubmodule_injective h)
      (fun h => Subrepresentation.toSubmodule_injective h)

lemma iso_asRep (f' : G →* GLC n) :
    (asRep f).Iso (asRep f') ↔ ∃ p, ∀ g, p * f g * p⁻¹ = f' g := by
  simp only [mul_inv_eq_iff_eq_mul]
  let a := Matrix.toLinAlgEquiv' (R := ℂ) (n := Fin n)
  constructor
  · rintro ⟨e⟩
    let v : (Module.End ℂ (Fin n → ℂ))ˣ :=
      LinearMap.GeneralLinearGroup.ofLinearEquiv e.toLinearEquiv
    refine ⟨Units.map a.symm.toMonoidHom v, fun g => Units.ext (a.injective ?_)⟩
    change a (a.symm v * _) = a (_ * a.symm v)
    rw [map_mul, map_mul, a.apply_symm_apply]
    exact e.isIntertwining' g
  · rintro ⟨p, hp⟩
    refine ⟨.mk (LinearMap.GeneralLinearGroup.toLinearEquiv
      (Units.map a.toMonoidHom p)) fun g => ?_⟩
    change a p * a (f g) = a (f' g) * a p
    rw [← map_mul, ← map_mul]
    exact congrArg (fun x : GLC n => a x) (hp g)

lemma ker_asRep {X : FRep ℂ G} (h : X.Iso (asRep f)) (g : G) :
    X.ρ g = 1 ↔ f g = 1 := by
  obtain ⟨e⟩ := h
  rw [← map_one X.ρ, ← map_one f, ← e.toLinearEquiv.conj.injective.eq_iff,
    e.conj_apply_self, e.conj_apply_self]
  change Matrix.toLin' (f g).val = Matrix.toLin' (f 1).val ↔ _
  rw [Matrix.toLin'.injective.eq_iff]
  exact Units.val_inj

section Unitary

variable [TopologicalSpace G]

lemma continuous_asRep (r : G →ₜ* GLC n) : (asRep r.toMonoidHom).IsContinuous := by
  unfold asRep
  apply (FRep.isContinuous_iff_matrix (FRep.ofMatrixBasis _)).mpr
  simp_rw [← FRep.toMatrix_apply, FRep.toMatrix_ofMatrixBasis]
  exact Units.continuous_val.comp r.continuous

set_option backward.isDefEq.respectTransparency.types false in
private lemma model_iso (Y : URep G) :
    Y.rep.Iso (asRep Y.ρ.toHomUnits) := by
  refine ⟨.mk (WithLp.linearEquiv 2 ℂ _) fun g => LinearMap.ext fun x => ?_⟩
  change WithLp.ofLp ((Y.ρ g).toEuclideanLin x) = Matrix.toLin' (Y.ρ g) x.ofLp
  simp

lemma exists_asRep (X : FRep ℂ G) (h : X.UNITARY) (hd : X.dim = n) :
    ∃ r : G →ₜ* GLC n, X.Iso (asRep r.toMonoidHom) ∧ ∀ g, (r g).val ∈ unitary _ := by
  obtain ⟨Y, e⟩ := h
  rw [e.dim, Y.dim_rep] at hd
  subst n
  refine ⟨⟨Y.ρ.toHomUnits, ?_⟩, e.trans (model_iso Y), Y.unitary⟩
  apply Units.continuous_iff.mpr
  refine ⟨Y.continuous_ρ, ?_⟩
  change Continuous (fun g => Y.ρ g⁻¹)
  simp_rw [Y.ρ_inv]
  exact Y.continuous_ρ.star

lemma unitary_matrix (h : (asRep f).UNITARY) :
    ∃ p : GLC n, ∀ g, (p * f g * p⁻¹).val ∈ unitary _ := by
  obtain ⟨r, i, hr⟩ := exists_asRep _ h (dim_asRep f)
  obtain ⟨p, hp⟩ := (iso_asRep _ _).mp i
  exact ⟨p, fun g => by rw [hp g]; exact hr g⟩

lemma eligible_iff (hn : n ≠ 0) (r : G →ₜ* GLC n) :
    Eligible r ↔ (asRep r.toMonoidHom).Simple ∧ (asRep r.toMonoidHom).UNITARY := by
  rw [simple_asRep _ hn]
  refine and_congr Iff.rfl ⟨?_, unitary_matrix _⟩
  rintro ⟨p, hp⟩
  let m := (MulAut.conj p).toMonoidHom.comp r.toMonoidHom
  have hm : Continuous m :=
    (continuous_const.mul r.continuous).mul continuous_const
  have i := (iso_asRep r.toMonoidHom m).mpr ⟨p, fun _ => rfl⟩
  let Y : URep G :=
    ⟨n, (Units.coeHom _).comp m, Units.continuous_val.comp hm, hp⟩
  exact ⟨Y, i.trans (model_iso Y).symm⟩

lemma conjugateUnitary_matrix (h : (asRep f).UNITARY) (g : G) :
    ConjugateUnitary (f g) := by
  obtain ⟨p, hp⟩ := unitary_matrix f h
  exact ⟨p, hp g⟩

end Unitary

section

open WeilDegree

variable {W : Type} [Group W] [TopologicalSpace W] [WeilDegree W]
  (P : Param (W × SU2)) (r : W × SU2 →* GLC n)

lemma unramified_matrix (i : P.rep.Iso (asRep r)) :
    P.Unramified ↔ ∀ g ∈ (inertia W).prod ⊤, r g = 1 :=
  ⟨fun h g hg => (ker_asRep _ i g).mp (h hg),
   fun h g hg => (ker_asRep _ i g).mpr (h g hg)⟩

lemma eulerRoots_matrix (i : P.rep.Iso (asRep r)) (h : P.Unramified) :
    P.eulerRoots = roots (r ((frob W)⁻¹, 1)) := by
  rw [h.eulerRoots_frob, Param.roots, i.roots, roots_asRep]

end

end OAI.NumberTheory.Langlands.Carta.LanglandsCorrespondence

module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.GabberTheorem.Power
public import OAI.AlgebraicGeometry.FunctionFieldBSD.GabberTheorem.Select

/-!
# On affines, a bundle with trivial tensor power has a free multiple

Input to `power_multiple`: at each point choose two global frame
candidates for the bundle and its dual, invertible at the point. The
determinant of their product then "factors" as required.
-/

@[expose] public noncomputable section

open _root_.AlgebraicGeometry Scheme TB Matrix
namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Gabber
variable {X : Scheme.{0}}
variable {i j : Type} [Fintype i] [DecidableEq i] [Fintype j] [DecidableEq j]


open OAI.NumberTheory.Transcendence

lemma affine_factors [IsAffine X] : HasFactors X := by
  intro i _ _ A h P
  obtain ⟨x,rfl⟩ := X.toSpecΓ.surjective P
  obtain ⟨p,rfl⟩ := OverPoint.center_surjective x
  obtain ⟨F,_,s,f,u⟩ := select_affine h (Set.finite_singleton p.center)
  obtain ⟨G,_,t,g,v⟩ := select_affine h.dual (Set.finite_singleton p.center)
  have gt : A.Hom (1 : X.TB i) Gᵀ := by simpa using g.dual
  obtain ⟨H,e⟩ := hom_one_one.mp (gt.mul f)
  refine ⟨H.det,?_,?_⟩
  · rw [toSpecΓ_apply]
    apply IsLocalRing.notMem_maximalIdeal.mpr
    apply (X.mem_basicOpen H.det p.center trivial).mp
    rw [← p.germ_isUnit, ← r0_gammaR0, ← rmap_det,e,←rmap_det,Matrix.map_mul]
    exact ((v p (t rfl)).transpose.mul (u p (s rfl))).det
  · have a : (1 : X.TB i).Hom 1 (Gᵀ * F).adjugate :=
      hom_one_one.mpr ⟨H.adjugate, by rw [←e]; exact RingHom.map_adjugate ..⟩
    rw [← rmap_det,e]
    refine ⟨_,_,a.mul gt,f,?_,?_⟩
    · rw [adjugate_mul_distrib,Matrix.mul_assoc,adjugate_mul,
        Matrix.mul_smul, Matrix.mul_one,Matrix.mul_smul,mul_adjugate,smul_smul,det_mul]
    · rw [Matrix.mul_assoc,adjugate_mul]

end OAI.AlgebraicGeometry.FunctionFieldBSD.Gabber

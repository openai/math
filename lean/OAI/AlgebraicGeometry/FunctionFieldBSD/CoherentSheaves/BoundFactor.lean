module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.BoundTensor
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.IHomLift

/-!
# Factor maps through finite free with regularity

If the target and dual of source have sufficiently negative regularity, then
every map is a finite sum of rank-one maps; more precisely it factors through
any surjection on sections from finite free.
-/

public section

open _root_.AlgebraicGeometry Function

namespace OAI.NumberTheory.Transcendence.LineBundle.Polarized
open ModSh

variable {X : Scheme.{0}} {L : X.Line}

lemma regular_factor_eval (pol : L.Polarized) :
    ∃ C : ℤ, 0 ≤ C ∧ ∀ {M N : X.Mod}, M.VB → M.dual.Regular L (-C) →
      N.FP → N.Regular L (-C) →
      ∀ (ι : Type) [Finite ι] (u : (X.𝒪.free ι).Hom N), Surjective u.sections →
        ∀ f : M.Hom N, ∃ v : M.Hom (X.𝒪.free ι), u.comp v = f := by
  have := pol.noetherian
  obtain ⟨a,ha,s⟩ := pol.regular_eval
  obtain ⟨b,hb,t⟩ := pol.regular_tensor
  refine ⟨a+b,by omega,?_⟩
  intro M N vm rm vn rn ι _ u hu f
  obtain ⟨sur,reg⟩ := s vn (rn.mono (by omega)) ι u hu
  have ex := u.shortExact_ker sur
  have fp := ex.fp_left (X.𝒪.vb_free ι).fp vn.qc
  exact vm.lift ex ((t vm.dual rm fp.qc reg).acyclic (by omega)) f

lemma bound_factor (pol : L.Polarized) :
    ∃ C : ℤ, 0 ≤ C ∧ ∀ {M : X.Mod} {b a : ℤ},
      M.HasBound L b → b+C ≤ a →
      ∀ f : (M.twist ((L^a)⁻¹)).Hom (M.twist (L^a)),
        ∃ (n : ℕ) (u : (X.𝒪.free (Fin n)).Hom (M.twist (L^a)))
          (v : (M.twist ((L^a)⁻¹)).Hom (X.𝒪.free (Fin n))),
          u.comp v = f := by
  obtain ⟨C,hC,q⟩ := pol.regular_factor_eval
  obtain ⟨_,_,_,p,_⟩ := pol.proper
  refine ⟨C,hC,?_⟩
  intro M b a h ha f
  have d := h.vb.fp.twistDual ((L^a)⁻¹)
  rw [inv_inv] at d
  have fp := h.vb.fp.twist (L^a)
  obtain ⟨n,u,s⟩ := fp.exists_free_sections p
  exact ⟨n,u,q (h.vb.twist _) (((h.regular_dual.twist a).mono (by omega)).of_equiv d.symm)
    fp ((h.regular.twist a).mono (by omega)) _ u s f⟩

end OAI.NumberTheory.Transcendence.LineBundle.Polarized

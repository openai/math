module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.HermitianEndpoint.JacobianSampling.Nonspecial
import OAI.AlgebraicGeometry.FunctionFieldBSD.JetCompression.CornerCodes.Exact

/-!
# Effective lines as sums of points
-/

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence Function

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Endpoint.Sample

open ModSh

attribute [local instance] IsProjective.isProper

variable {X : Scheme.{0}} {k : Type} [Field k] [IsAlgClosed k] [IsIntegral X]
  (π : X ⟶ Sp k) [Smooth π] [IsProjective π] (hd : Order.krullDim X = 1)

include hd

lemma subtract_point {A : X.Line} (eff : Nontrivial A.toMod.Sections)
    (pos : 0 < A.degree π) :
    ∃ P : Point π, Nontrivial (A * P.L⁻¹).toMod.Sections := by
  obtain ⟨t, nt⟩ := exists_ne (0 : A.toMod.Sections)
  let s : X.Raw := fun x ↦ t x ()
  have hs : A.Reg s := A.reg_sections t
  have ne : ((X.unitOpen s : Set X)ᶜ).Nonempty := by
    by_contra emp
    have hu : IsUnit s := Pi.isUnit_iff.mpr fun x ↦ hs.mem_unitOpen.mp (by_contra fun hx ↦ emp ⟨_, hx⟩)
    have hi : A.Isomorphic 1 := by
      rw [← X.pic_eq_zero]
      rw [show A = X.principalLine hu.unit from hs.eq_principalLine, Scheme.pic_principalLine]
    rw [hi.degree_eq π, LineBundle.degree_one] at pos
    exact lt_irrefl _ pos
  have := π.noetherian_dom
  obtain ⟨x, hx, c⟩ := (X.unitOpen s).isOpen.isClosed_compl.exists_closed_singleton ne
  obtain ⟨P, rfl⟩ := exists_point π hd x c
  obtain ⟨u, v, h, e⟩ := P.cutExact A
  have : v.sections t = 0 := (e t).mpr (fun z ↦ hx (hs.mem_unitOpen.mpr z))
  obtain ⟨z, hz⟩ := (h.exact_on_sections _).mp this
  exact ⟨P, z, 0, fun eq ↦ nt (by rw [←hz, eq, map_zero])⟩

theorem decompose (n : ℕ) {A : X.Line} (eff : Nontrivial A.toMod.Sections)
    (deg : A.degree π = n) :
    ∃ P : Fin n → Point π, A.Isomorphic (∏ i, (P i).L) := by
  induction n generalizing A with
  | zero =>
      obtain ⟨s, hs, ns⟩ := A.nontrivial_sections_iff.mp eff
      refine ⟨Fin.elim0, ?_⟩
      rw [Fin.prod_univ_zero]
      exact hs.isomorphic_of_degree_nonpos π hd.le (hs.isRegular ns) (by omega)
  | succ n ih =>
      obtain ⟨P, hP⟩ := subtract_point π hd eff (by omega)
      obtain ⟨P', h⟩ := ih hP (by
        rw [LineBundle.degree_mul π hd.le, LineBundle.degree_inv π hd.le, P.degree hd.le]
        omega)
      refine ⟨Fin.cons P P', ?_⟩
      simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
      rw [mul_comm P.L _, show A = A * P.L⁻¹ * P.L by group]
      exact h.mul (.refl _)

end OAI.AlgebraicGeometry.FunctionFieldBSD.Endpoint.Sample

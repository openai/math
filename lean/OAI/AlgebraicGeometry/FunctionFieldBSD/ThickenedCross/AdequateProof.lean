module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.ThickenedCross.Adequate
import OAI.AlgebraicGeometry.FunctionFieldBSD.ThickenedCross.PanelDimension
import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.BoundFactor
import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.EulerBasic
import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.Pi
import OAI.AlgebraicGeometry.FunctionFieldBSD.SurfaceFlags.Polar
import OAI.AlgebraicGeometry.FunctionFieldBSD.Gerbes.SheafSum

/-! Every panel has adequate splitting and finiteness. -/

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Panel

open _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence

private lemma factors {X : Scheme.{0}} {L : X.Line} (hp : L.Polarized) (b : ℤ) :
    ∃ a : ℕ, ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {E : X.TB ι},
      E.Neutral → E.sheaf.HasBound L b → E.Factors (L ^ (2*a)) := by
  obtain ⟨C,_,h⟩ := hp.bound_factor
  let a : ℕ := (b+C).toNat
  refine ⟨a,?_⟩
  intro ι _ _ E he hb
  rw [← zpow_natCast]
  intro f hf
  have src := he.rep.twist (L ^ ((2*a : ℕ) : ℤ))⁻¹
  have tgt := he.rep.twist (L ^ ((2*a : ℕ) : ℤ))
  obtain ⟨φ,hφ⟩ := src.toHom tgt hf
  obtain ⟨n,u,v,rfl⟩ := h hb (by omega) φ
  let i := ModSh.freePi X (Fin n)
  have mid := Scheme.TB.rep_one X (Fin n)
  obtain ⟨A,hA⟩ := mid.bc.exists_matrix (E.coords.twist _) (u.comp i.symm.toHom)
  obtain ⟨B,hB⟩ := src.bc.exists_matrix (Scheme.TB.coordOne X _) (i.toHom.comp v)
  refine ⟨n,A,B,hA.hom mid tgt,hB.hom src mid, (hA.comp hB).unique ?_ src.bc⟩
  convert hφ using 1
  ext x y
  change u x (i.symm x (i x _)) = _
  exact congrArg _ ((i x).symm_apply_apply _)

public theorem adequate [ExpansionLaw] {k : Type} [Field k] [IsAlgClosed k]
    {d : ℕ} (P : Panel k d) : P.Adequate where
  fd_sec {n} _ _ _ E h := by
    let := Module.compHom E.sheaf.Sections (P.baseD n).spSections
    have := h.vb.fp.finite_sections (P.baseD n)
    exact (h.sec (P.baseD n)).finiteDimensional
  dim_sec {n} _ _ _ E h :=
    letI := Module.compHom E.sheaf.Sections (P.baseD n).spSections
    (h.sec (P.baseD n)).finrank_eq.symm.trans (E.sheaf.finrank_sections (P.baseD n))
  fd_h h := h.vb.fp.finite_H _ _
  euler {n} _ _ _ E _ := by
    have := (P.polarized_D n).noetherian
    exact E.sheaf.euler_dim_one _ (P.dim_le_D n)
  split n T c := by
    obtain ⟨a,h⟩ := factors (P.polarized_D n) (c + |(T : ℤ)|)
    refine ⟨a,by omega,?_⟩
    intro ι _ _ E he
    constructor
    · exact P.split_of_factors _
        (h he.neutral (he.bound.mono (le_add_of_nonneg_right (abs_nonneg _))))
    · refine P.split_of_factors _ (h (he.neutral.twist _) ?_)
      have u := he.bound.twist T
      rw [zpow_natCast] at u
      exact u.of_equiv (he.neutral.twistSheaf _).symm

end OAI.AlgebraicGeometry.FunctionFieldBSD.Panel

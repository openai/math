module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.Subframe
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.Euler
public import OAI.NumberTheory.Transcendence.Geo.Proj.Defs
import OAI.NumberTheory.Transcendence.Geo.Smooth.Dimension
import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.EulerBasic
import OAI.AlgebraicGeometry.FunctionFieldBSD.UniformRankGap.Integral
import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.SectionScalar
import OAI.NumberTheory.Transcendence.PeriodRelations.GraphPeriod.Divisor.Surjections

/-! # Subframes increase top cohomology and decrease sections -/

open _root_.AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Transcendence.ModSh

variable {k : Type} [Field k] {X : Scheme.{0}} (π : X ⟶ Sp k)
    {M N : X.Mod} {r : ℕ}

private lemma h_multiple [IsProper π] (hN : N.VB) (r : ℕ) (i : ℤ) :
    (pi (fun _ : Fin r => N)).h π i = r * N.h π i := by
  rw [h_pi π (fun _ => hN.fp)]
  simp

public lemma Subframe.h_top [IsProjective π] [IrreducibleSpace X]
    (s : M.Subframe N r) (hM : M.VB) (hN : N.VB)
    {d : ℕ} (hd : Order.krullDim X ≤ d) (hd' : 0 < d) :
    r * N.h π d ≤ M.h π d := by
  have := IsProjective.isProper π
  have := π.noetherian_dom
  have := IsProjective.isQuasiProjective π
  have : X.IsSeparated := by
    constructor
    rw [Limits.terminal.hom_ext (Limits.terminal.from X) (π ≫ Limits.terminal.from _)]
    infer_instance
  obtain ⟨u,hu⟩ := s
  have surj := OAI.NumberTheory.Transcendence.PeriodRelations.GraphPeriod.Divisor.surjective_top (IsQuasiProjective.commonAffine π)
    hd' (by rwa [Scheme.topologicalKrullDim_eq]) (hM.fp.ft _) (VB.pi (fun _ => hN)).fp u hu
  rw [← h_multiple π hN]
  have := hM.fp.finite_H π d
  let := M.scalar π.spSections
  let := (pi fun _ : Fin r => N).scalar π.spSections
  exact (u.HLinear π.spSections d).finrank_le_finrank_of_surjective surj

public lemma Subframe.h_zero [IsProjective π] [AlgebraicGeometry.IsIntegral X]
    (s : M.Subframe N r) (hM : M.VB) (hN : N.VB) :
    M.h π 0 ≤ r * N.h π 0 := by
  have := IsProjective.isProper π
  obtain ⟨u,hu⟩ := s
  let := M.sectionScalar π
  let := (pi fun _ : Fin r => N).sectionScalar π
  have := (VB.pi (fun _ : Fin r => hN)).fp.finite_sections π
  rw [← h_multiple π hN, ← finrank_sections, ← finrank_sections]
  refine (u.sectionsScalar π).finrank_le_finrank_of_injective fun x y eq => ?_
  exact hM.sections_stalk_injective _ (hu.1 (congrArg (fun s => s (genericPoint X) ()) eq))

public lemma Subframe.euler_le [IsProjective π] [AlgebraicGeometry.IsIntegral X]
    (s : M.Subframe N r) (hM : M.VB) (hN : N.VB)
    (hd : Order.krullDim X ≤ 1) :
    M.euler π ≤ r * N.euler π := by
  have := IsProjective.isProper π
  have := π.noetherian_dom
  rw [euler_dim_one _ _ hd, euler_dim_one _ _ hd, mul_sub]
  refine sub_le_sub ?_ ?_
  · exact_mod_cast s.h_zero π hM hN
  · exact_mod_cast s.h_top π hM hN (d := 1) (by simpa) Nat.zero_lt_one

end OAI.NumberTheory.Transcendence.ModSh

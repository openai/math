module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.IntegralCellularCohomology.Kummer
public import OAI.AlgebraicGeometry.FunctionFieldBSD.LeadingCoefficient.Tests
public import OAI.AlgebraicGeometry.FunctionFieldBSD.SelmerComplexes.Selmer
import OAI.AlgebraicGeometry.FunctionFieldBSD.CompactSupportDuality.TameExact
import OAI.AlgebraicGeometry.FunctionFieldBSD.SelmerComplexes.Wide

/-!
# Compact comparison

For the twisted length test away from p, identify the Kummer
complex of the geometric Selmer complex (with local conditions)
with compactly supported cohomology of torsion.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.IntegralCell

open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence
open Elle La Sel

variable {p ℓ : ℕ} [Fact p.Prime]

open Cx

section
variable {S : Site} {T : Bool → Site}

private lemma wide_qiso {s : Seal S T} {n : ℕ}
    (bij : ∀ v, Function.Bijective fun x : s.D v => n • x) :
    (s.diagram.toTot.mf n).Qiso := by
  have triv : (s.diagram.allD.mf n).Acyclic := by
    refine fiber.acyclic_iff.mpr (Cx.Hom.qiso_of_bijective _ fun i => ?_)
    have aux v : Function.Bijective ((single.map 0 (n • AddMonoidHom.id (s.D v))).f i) :=
      ⟨single.map_f_injective _ _ _ (bij v).1, single.map_f_surjective _ _ _ (bij v).2⟩
    exact Function.Bijective.piMap aux
  exact (s.diagram.ses.mf n).les.bijective_f_iff.mpr triv

private lemma toFiber_square {A : Cx} {B : Cx} {n : ℕ} {f : A ⟶ₖ B}
    (ses : Cx.ShortExact f (n • Hom.id B))
    (u : A ⟶ₖ A) (v : B ⟶ₖ B)
    (h : f.comp u = v.comp f) :
    ses.toFiber.comp u = (v.mf n).comp ses.toFiber := by
  ext i x <;> simp [Hom.mf]
  exact congrArg (fun a : A ⟶ₖ B => a.f i x) h

private lemma compare {s : Seal S T} (F : s.Arrow s) {n : ℕ}
    (ses : Pocket.ShortExact (s.torsionι n) (n • Pocket.Hom.id _))
    (bij : ∀ v, Function.Bijective fun x : s.D v => n • x)
    (i : ℤ) :
    ∃ e : (s.torsion n).C.H i ≃+ (s.diagram.tot.mf n).H i,
      ∀ x, e ((F.torsion n).C.H i x) = (F.diagram.tot.mf n).H i (e x) := by
  have sk : Cx.ShortExact (s.torsionι n).C (n • Hom.id _) := by
    have eq : (n • Pocket.Hom.id s.toPocket).C = n • Hom.id _ := by
      rw [← Pocket.Hom.id_C]; exact map_nsmul (Pocket.Hom.CAdd _ _) _ _
    exact eq ▸ ses.C
  have sq : (s.torsionι n).C.comp (F.torsion n).C = F.C.comp (s.torsionι n).C := by
    rw [← Pocket.Hom.arrow_C, ← Pocket.Arrow.comp_C, ← Pocket.Arrow.comp_C]
    exact congrArg Pocket.Arrow.C (Pocket.Arrow.ext (F.U.torsion_square n).symm
      (fun v => ((F.L v).torsion_square n).symm))
  have sq' :
      ((s.diagram.toTot.mf n).comp sk.toFiber).comp (F.torsion n).C =
      (F.diagram.tot.mf n).comp ((s.diagram.toTot.mf n).comp sk.toFiber) := by
    rw [Hom.comp_assoc, toFiber_square sk _ _ sq, ← Hom.comp_assoc,
      ← Hom.comp_mf, ← F.toTot_natural, Hom.comp_mf, Hom.comp_assoc]
  refine ⟨AddEquiv.ofBijective _ (((wide_qiso bij).comp sk.qiso_toFiber) i), fun x => ?_⟩
  have := congrArg (·.H i) sq'
  rw [Hom.comp_H, Hom.comp_H (g := F.diagram.tot.mf n)] at this
  exact DFunLike.congr_fun this x

end

variable {A : AGp (Sp (G p))}

lemma Ready.compare (h : Ready A ℓ) (D : Condition A)
    (bij : ∀ v, Function.Bijective fun x : D.geo v => ℓ • x) (n : ℕ) (i : ℤ) :
    ∃ e : (A.pocketG.torsion (ℓ^n)).C.H i ≃+ (Index.T D.frame (ℓ^n)).H i,
      ∀ x, e ((A.pocketFrob.torsion (ℓ^n)).C.H i x) =
        (Index.TΦ D.frame (ℓ^n)).H i (e x) := by
  have bn v : Function.Bijective fun x : D.geo v => ℓ^n • x := by
    induction n with
    | zero => simp only [pow_zero, one_smul]; exact Function.bijective_id
    | succ n ih =>
      rw [pow_succ]
      simp only [mul_smul]
      exact ih.comp (bij v)
  exact IntegralCell.compare D.sealFrob (h n).exact_geo bn i

end OAI.AlgebraicGeometry.FunctionFieldBSD.IntegralCell

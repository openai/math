module
public import OAI.NumberTheory.BSD.RADCOM.C11.Moment.Wire
public import OAI.NumberTheory.BSD.RADCOM.C11.Moment.Evaluator
public import OAI.NumberTheory.BSD.RADCOM.C11.Fam.PosSum

/-!
# Evaluating on the binary plane
-/

public section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.RADCOM.C11.Moment
open Energy Sheet C11EC

variable {β : Beta} {C : Sheet}

lemma Ribbon.all_exact {S : Shell C} {R : Ribbon C S.F} {d : Chart S (β.Form (Fin 2))}
    (hl : ∀ z, (d.test (β.sq z)).Law)
    (he : ∀ z, R.Exact (d.test (β.sq z)))
    (X) (hX : 0 ≤ X) : R.Exact (d.test X) := by
  have law : d.MatrixLaw := fun p => by rw [← Chart.test_sq]; exact hl p.vec
  have h (p) : R.Exact (d.probe p) := by rw [← Chart.test_sq]; exact he p.vec
  exact
    { mono_a := (he 0).mono_a
      epi_f := (he 0).epi_f
      mono_g := (he 0).mono_g
      epi_b := (he 0).epi_b
      tight_a := fun i => law.tight hX (fun p => (h p).tight_a i)
      tight_f := fun i => law.tight hX (fun p => (h p).tight_f i)
      tight_g := fun i => law.tight hX (fun p => (h p).tight_g i)
      tight_b := fun i => law.tight hX (fun p => (h p).tight_b i)
      on_c := (he 0).on_c
      eq := (he 0).eq }

variable [C.Tensor] {W : C.Ob}
variable (I : Type) [Fintype I] [DecidableEq I] [Nonempty I]

lemma probe_test_sq (w : Plane β W) (z) :
    (probe I w).test (β.sq z) = w.words.chart (fun _ => ⟨1,z⟩) := by
  change (w.phase 1).map (fun g => (β.sq z).dot ((β.select Prod.snd).pull g)) =
    (w.phase 1).map (fun g => g.quad (fun ij => z ij.2))
  simp only [Beta.sq_dot, Subst.quad_pull, Beta.select_act]

variable [C.Ab] [C.Length] [C.Rectangle] [C.Linear KB]
variable {I} {P : WordOps W} {w : Plane β W}

lemma EvalHyp.word (hw : w.Law) (hp : P.Valid w.words) (p : I → PProbe) :
    EvalHyp (P.point I) (w.words.chart p) :=
  ⟨hw.law.law _, hw.law.columns _, hw.scalars _, hp.good _, hp.rational _, hp.gauged _⟩

variable [DecidableEq Γ] {A : Matrix (I × Fin 2) (Fin 2) ℤ} {p q}
    {c : Incidence A p q} {B T} {r : Realization c B T}

lemma Ribbon.Raw.probe_exact {R} (h : Ribbon.Raw R r (P.point I) (w.chart I).Reg)
    (hw : w.Law) (hp : P.Valid w.words) (hi : P.Integral w.words)
    (X) (hX : 0 ≤ X) : R.Exact ((probe I w).test X) := by
  refine Ribbon.all_exact ?_ ?_ X hX <;> intro z <;> rw [probe_test_sq]
  · exact hw.law.law _
  · exact h.exact _ rfl (EvalHyp.word hw hp _) (hi _)

end OAI.NumberTheory.BSD.RADCOM.C11.Moment

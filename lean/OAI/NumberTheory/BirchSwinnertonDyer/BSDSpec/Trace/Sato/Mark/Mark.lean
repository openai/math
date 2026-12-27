module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sato.Fan
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.TracePlusFrame
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Points.Good
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sato.Mark.Complex
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.All
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Good
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Special
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TateEuler
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.SS
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.TracePlusTate

/-!
# Tate representations in a marking
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sato.Mark

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open BSD Common CategoryTheory Abelian _root_.Matrix Matrix

variable {K : Type} [Field K] [NumberField K] [Places K] [Algebra K ℂ]
variable {A : Points K} {η : AlgebraicClosure K →ₐ[K] ℂ}

private lemma glKer {G n : Type} [Group G] [Fintype n] [DecidableEq n] (V : G →* GL n ℂ) :
    (Rho.ofGL V).ρ.ker ≤ V.ker := by
  intro g h
  rw [MonoidHom.mem_ker] at h ⊢
  apply Units.ext
  apply (Matrix.toLinAlgEquiv' (n := n) (R := ℂ)).injective
  rw [Units.val_one, map_one]
  exact h

private lemma ofAV (B : AV K) (M : Mark B.spec η) :
    Fan (standard K) M.rho (fun v => B.spec.Good ((standard K).index v)) M.formC := by
  have eq (c : View) : (B.tateRep c.ℓ).Iso (Rho.ofGL (M.rho c)) :=
    ⟨.ofLinearEquiv (basisC B M c).equivFun (fun g x => (coord_action B M c g x).symm)⟩
  exact {
    det_ne := M.det_ne_zero
    scale := fun c g => scale c M g
    cofinite := B.eventually_goodAt.mono (fun v hv => (good_spec B v).mpr hv)
    ss := fun c => (eq c).semisimple_iff.mp (B.ρVC_isSemisimple c.ℓ)
    weak := fun c => by
      rw [← (eq c).char_eq]
      exact B.weak_tateRep c.ℓ
    unram := fun v hv c ne => by
      apply le_trans _ (glKer (M.rho c))
      rw [← (eq c).ker_eq]
      exact B.unram_ρVC v ((good_spec B v).mp hv) _ ne
    pureAt := fun v hv c ne => by
      rw [← (eq c).roots_eq]
      exact B.pureAt_tateRep c.ℓ v ((good_spec B v).mp hv) ne
    agree := fun c d => by
      rw [AgreeRoots, ← (eq c).roots_eq, ← (eq d).roots_eq]
      exact B.agreeRoots_tateRep c.ℓ d.ℓ
  }

theorem fan (M : Mark A η) (h : A.IsAV) :
    Fan (standard K) M.rho (fun v => A.Good ((standard K).index v)) M.formC := by
  exact ofAV h.av M

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sato.Mark

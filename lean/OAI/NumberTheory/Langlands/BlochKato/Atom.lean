module

public import OAI.NumberTheory.Langlands.BlochKato.Focus
public import OAI.NumberTheory.Langlands.CentralBinding
public import OAI.NumberTheory.Langlands.Reel.Negatives
import OAI.NumberTheory.Langlands.Reel.Tint
import OAI.NumberTheory.Langlands.MotionRational

/-!
# Tint focus
-/

public section

namespace OAI.NumberTheory.Langlands.BlochKato
open Reel GlobalLanglandsGroup GaloisReciprocity

variable [PeriodRings] [LocalWDData]
    {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [HasLoc K]
    [Weak K] [LiftAPI K] [CentralLaw K]
    {S : Roll K} {C : Reel K} {D : Hub}
    {ℓ : ℕ} [Fact ℓ.Prime] {ι : QpBar ℓ ≃+* ℂ} {X : FRep (QpBar ℓ) (AbsGal ℚ)}

theorem atom_focus_channel (r : S.Live) (h : X.Geometric) (w : X.HasWeight ι (-1)) (s : X.Simple)
    (reads : C.Reads (fieldMask (.id ℚ)))
    {τ : C.Tint D X.dim} (a : τ.Arch)
    (c : ∀ k : galMask K (fieldMask (.id ℚ)),
      (τ.T (C.base.proj k)).trace = (fieldMask.compact _ (aut K _ ι X)).char k) :
    Channel ι X C.base.proj τ.T (C.baseScore S) ∧
    0 ≤ (X.ordL ι ∅ : ℝ) / X.dim ∧
    (C.baseScore S).AtomLaw τ.T ((X.ordL ι ∅ : ℝ) / X.dim) := by
  have p b : C.paint b = 1 := by
    obtain ⟨k,rfl⟩ := C.base.proj_surjective b
    exact (reads.paint k).mpr (((mem_galMask_fieldMask ..).mpr
      ((KF.rational K (.id ℚ)).symm k).property))
  let V : URep C.base.G :=
    ⟨_, ⟨⟨τ.T,a.T_one⟩,fun b => a.T_mul (p b)⟩,a.continuous,fun b => a.unitary (p b)⟩
  refine focus_channel r h w (centralParam.dual_simple K _ ι h s) V ?_
  intro z
  rw [centralParam.dual_char K _ h w]
  exact c ((fieldMask.toKF K _).symm z.2)

theorem atom_focus (r : S.Live) (h : X.Geometric) (w : X.HasWeight ι (-1)) (s : X.Simple)
    (reads : C.Reads (fieldMask (.id ℚ)))
    {τ : C.Tint D X.dim} (a : τ.Arch)
    (c : ∀ k : galMask K (fieldMask (.id ℚ)),
      (τ.T (C.base.proj k)).trace = (fieldMask.compact _ (aut K _ ι X)).char k) :
    0 ≤ (X.ordL ι ∅ : ℝ) / X.dim ∧
    (C.baseScore S).AtomLaw τ.T ((X.ordL ι ∅ : ℝ) / X.dim) := by
  exact (atom_focus_channel r h w s reads a c).2

end OAI.NumberTheory.Langlands.BlochKato

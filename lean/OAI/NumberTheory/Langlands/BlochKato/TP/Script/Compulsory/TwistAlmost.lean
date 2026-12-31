module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Compulsory.Almost
public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Raw.Twist
public import OAI.NumberTheory.Langlands.AF.Columns
import OAI.CategoryTheory.Langlands.TensorScaling
import OAI.NumberTheory.Langlands.AF.ScalesBasic

/-!
# Twisting produces pre-certificates
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Script

open ArithmeticGeometry.Langlands.Script Generic Filter
open scoped Ac

namespace Compulsory

open CategoryTheory.Langlands

section
variable {C : Ac.{0}} [Abel C] [Measured C] [Tensor C]
variable {J : Type} [Fintype J] {Y : C}

private theorem leak_twist {Z X : C} (f : J → Mor X (Z ⊗ₒ Y))
    (s : Sb X) (t : Sb (Vec J Y)) :
    leak (bipro.lift f) s ((tLeft Z).columns t) ≤
      leak (wrap f) s ((tLeft Z).sub t) := by
  have eq : wrap f ≫ₐ ((tLeft Z).biproIso (fun _ : J => Y)).hom = bipro.lift f := by
    apply bipro.ext_in
    intro j
    rw [Mor.seq_assoc, AF.biproIso_hom_proj]
    exact (wrap_proj f j).trans (bipro.lift_proj f j).symm
  rw [← eq]
  exact leak_post _ _ _ (Mor.push_le_iff.mp le_rfl)

private theorem score_twist [TensorMeasured C] (Z : C) (h : len C Z = 1)
    (t : Sb (Vec J Y)) (j : J) :
    (len C).sb ((proj _ j).push ((tLeft Z).columns t)) =
      (len C).sb ((proj Y j).push t) := by
  rw [AF.columns, AF.subVia, ← Mor.seq_push, proj, AF.biproIso_hom_proj,
    ← (tLeft_exact Z).sub_push, (tLeft_scales Z).sb_mul, h, one_mul]

end

variable {I : Type} {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, Measured (C i)]
variable {U : UFrame I}
variable [∀ i, Scalar (C i)]
variable {P : Type} [AddSemigroup P] [Nonempty P] {L : Type} {ar : L → Type} [∀ l, Finite (ar l)]
variable [∀ i, Tensor (C i)] [∀ i, TensorMeasured (C i)]

theorem twist_almost {valid : L → Prop} {pad : ℕ → P}
    {a : ∀ i, Raw (C i) P} {g : ∀ i, Pal ar (a i).Y}
    {m : ∀ i, Play ar (a i)}
    (hr : Ready U valid a g pad m)
    (b : ∀ i, Pal ar ((a i).twist (m i).Z).Y)
    (hb : ∀ i (j : Job ar P) u,
      j.R.sol (b i) (((a i).twist (m i).Z).w ∘ shift j u) =
        (tLeft (m i).Z).columns (j.R.sol (g i) ((a i).w ∘ shift j u))) :
    Almost U valid pad (fun i => (a i).twist (m i).Z) b := by
  refine ⟨fun i => (m i).M, fun i => (m i).commute, ?_⟩
  intro j hj pos ε hε
  have hp : Positive U a g pad j := by
    intro n
    obtain ⟨r, hr', e⟩ := pos n
    refine ⟨r, hr', ?_⟩
    filter_upwards [e] with i hi
    rw [Req.score, hb] at hi
    exact hi.trans (score_twist _ (m i).len _ _).le
  obtain ⟨p⟩ := ‹Nonempty P›
  refine ⟨(hr j hj hp p 0 ε hε).mono fun _ hi => hi.1, ?_⟩
  intro u n
  filter_upwards [hr j hj hp u n ε hε] with i hi
  rw [hb]
  exact (leak_twist _ _ _).trans hi.2

end Compulsory

end OAI.NumberTheory.Langlands.BlochKato.TP.Script

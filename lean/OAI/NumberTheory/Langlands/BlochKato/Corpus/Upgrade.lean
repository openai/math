module

public import OAI.NumberTheory.Langlands.BlochKato.Corpus.Bibliography
public import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.ReserveAPI
import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.Nullity.Prox
import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.Peel
import OAI.NumberTheory.Langlands.Surplus
import OAI.NumberTheory.Langlands.Concave.ConcaveSame
import OAI.NumberTheory.Langlands.ScoreComplete
import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.PotScene

/-!
# Upgrade the optimizer sector and both-axis regularity criterion
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Corpus

open Section S7 Sheets Transverse
open scoped NNReal

open Fam

private lemma both
    {L : Type} [CompleteLattice L] [Ranked L] [CutOK L] {S : Desk L} (h : S.Relaxation)
    (a : 0 < S.a) (b : 0 < S.b) {χ : ℝ}
    (hr : ((S.ax false).pairWith (S.ax true)).HasReserve χ) :
    Both S := by
  intro X
  let d := (S.ax false).pairWith (S.ax true)
  have ar : 0 < (S.a : ℝ) := by exact_mod_cast a
  have br : 0 < (S.b : ℝ) := by exact_mod_cast b
  have same : S.φ.Same (d.mix S.a S.b) := by
    refine ⟨(by rw [h.dom,d.mix_dom]; rfl),fun _ hx => ?_⟩
    rw [h.mix hx, d.mix_apply ar br]; rfl
  change d.HasReserve χ at hr
  have reg : S.φ.Regular X ↔ _ := ⟨same.regular, same.symm.regular⟩
  rw [reg, hr.error.regular_iff ar br]
  rw [Bool.forall_bool]; rfl


variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {F : Fam B.D}
variable [BasicAPI] [AxisAPI] [RRAPI] [ReserveAPI] [Degree.EnergyAPI.{0}] [Degree.GridAPI.{0}]

omit [BasicAPI] in
private lemma kernel [F.Sound] {i} {M : F.Model} (hm : M.Clean i) :
    KernelEffects (sector (F.Thin i)) (M.axis i).potential (M.axis (!i)).potential
      (M.axis false + M.axis true).potential := by
  have hp := Model.hasReserve_chi (M := M) (ne_of_gt ((by simp : (⊥ : EReal) < 0).trans_le hm.chi))
  have k := Nullity.kernel_of (M.axis_l2 i) (M.axis_l2 (!i)) (by rw [hm.off]; exact F.neutral _)
    (c := M.chi.toReal) (by cases i; exact hp; exact hp.swap) (t := F.Thin i)
    (by rw [hm.off]; exact fun _ => Iff.rfl)
  have ke := k.2 (EReal.toReal_nonneg hm.chi)
  cases i
  · exact ke
  rw [add_comm]; exact ke

theorem Economy.upgrade {c : Corners F} {R} (e : Economy R c) (s : Suite F)
    (n : F.NullityFacts) : Bibliography R c := by
  have : F.Sound := ⟨e.valid⟩
  have u := F.unaryLaws n e.resolution.valid.affine.toAdmFacts
  exact {
    toEconomy := e
    grid := inferInstance
    energy := inferInstance
    prox := s
    whole := fun M fin a b p q =>
      both ((s M p q).prox fin).toRelaxation p q (Model.hasReserve_chi fin)
    cell := fun M fin a b p q x y h =>
      both ((s M p q).prox_cell fin h).toRelaxation p q
        (ReserveAPI.cell (Model.reserve_chi fin) h)
    nullity := n
    unary := u
    peel := fun i => peel (u i) n s (fun _ hm => kernel ((u i).clean hm))
  }

end OAI.NumberTheory.Langlands.BlochKato.Corpus

module

public import OAI.NumberTheory.Langlands.AG.Branch.Defs
public import OAI.NumberTheory.Langlands.AG.PerfectionStage
public import OAI.NumberTheory.Langlands.AG.SpreadAPI
import OAI.NumberTheory.Langlands.AG.InvSystem.Spreading
import OAI.NumberTheory.Langlands.AG.PerfectMorph
import OAI.NumberTheory.Langlands.AG.Branch.Split.Visible
import OAI.NumberTheory.Langlands.AG.Branch.Untwist

/-! Spreading out a branch of finite presentation. -/

namespace OAI.NumberTheory.Langlands.AG.Branch

open Langlands

open _root_.CategoryTheory Space InvSystem

variable {k : Type} [CommRing k] [AffineSpreadLaw]

-- As for spreads_separated in InvSystem.SpreadLocal, with open instead of closed.
private lemma spreads : Spreads k (fun f => OpenImm (Space.diagonal f)) := by
  intro _ _ _ _ s _ _ h i _ f hf _ _ _ m hg
  have hd : FinitePresentation (Space.diagonal f) := by
    have hfst := hf.pb_fst f
    have id : Space.diagonal f ≫ pb.fst f f = 𝟙 _ := rfl
    exact .of_comp (by rw [id]; exact .of_isIso _) hfst.finiteType.1 hfst.3
  obtain ⟨_, d, _, _, _, _, _, _, mb, r, o⟩ := step_relative _ h AffineSpreadLaw.openImm
    (h.source ((hf.pb_fst f).comp hf)) (Split.sq_pair m) hd (diag_sq m.w m.app_ext) hg
  obtain ⟨_, _, _, n⟩ := takePB f (s.map d)
  let P : MorProp k := fun g => OpenImm (Space.diagonal g)
  have : BaseStable P := ⟨fun h => Diag.base _ h⟩
  apply Ev.of_step P n
  obtain ⟨w, -, e⟩ := splitPB (Split.sq_pair n) mb (𝟙 _) (Category.id_comp _)
  exact BaseStable.factor OpenImm r o (diag_sq n.w n.app_ext) w e

variable [TargetLocal (k := k) Affine]
variable (p : ℕ) [Fact p.Prime] [ZeroCast k p] [PerfectRing k p]

public lemma descend {X T : Space k} [QcqsScheme X] {w : T ⟶ X.perfection p}
    (h : Branch w) (hf : FinitePresentation w) :
    ∃ (V : Space k) (g : V ⟶ X) (b : T ⟶ V),
      b ≫ g = w ≫ perfection.proj p X ∧ PerfectEquiv p b ∧ Branch g := by
  obtain ⟨n, U, a, f, sq, fp, aff, d⟩ := AffineSpreadLaw.descend
    (perfection.isAffineLimit p X) hf (AffineSpreadLaw.affine.and spreads)
    ⟨h.finiteMap.affine, h.diagonal⟩
  have pp := PerfectEquiv.π p X n
  have pa := pp.base sq.flip
  have uc : UniversallyClosed (a ≫ f) := by
    rw [sq.w]
    exact h.finiteMap.universallyClosed.comp pp.universallyClosed
  have ui := (uc.of_surjective pa.isHomeomorph.surjective).integralMap aff
  exact untwist p sq.w pa ⟨ui.finiteMap_of fp.finiteType.1, d⟩

end OAI.NumberTheory.Langlands.AG.Branch

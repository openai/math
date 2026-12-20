module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.AbelianVarieties.ExtensionSpec
public import OAI.AlgebraicGeometry.FunctionFieldBSD.AbelianVarieties.RigidSpec
public import OAI.AlgebraicGeometry.FunctionFieldBSD.AbelianVarieties.DualSpec
import OAI.AlgebraicGeometry.FunctionFieldBSD.AbelianVarieties.BendDivide
import OAI.AlgebraicGeometry.FunctionFieldBSD.AbelianVarieties.PairAdj
import OAI.AlgebraicGeometry.FunctionFieldBSD.Biextensions.Construct

/-!
# Extension criteria via adjunction and the Weil pairing

See BendWeil (computing the pairing and constructing row lifts)
and BendDivide (lifting to divisibility).
-/

open CategoryTheory Limits _root_.AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.AGp

open OAI.NumberTheory.Transcendence.PeriodRelations.PadicHeights

variable [RigidTheory]

private lemma setup {k : Type} [CommRing k] [IsLocallyNoetherian (Sp k)]
    {A D : AGp (Sp k)} {B : Biext A D}
    (h : DualPair A D B.pic) (n : ℕ) :
    DualPair A D B.flip.pic.swap ∧
      Nonempty (SBend B.flip B.flip (n • 𝟙 D) (n • 𝟙 A)) := by
  refine ⟨by rwa [Biext.flip_pic,Bi.swap_swap], exists_bend h.right h.left ?_⟩
  exact PairAdj.iff_pull.mp (PairAdj.adj_n B.flip.isBi _)

public instance [DualTheory] : ExtensionCriteria where
  divide {_ _ _ _ _ _} h {n} hn _ _ _ hf := by
    obtain ⟨p,⟨σ⟩⟩ := setup h n
    exact σ.divide (isKernel_ι _) hf p hn
  realize {k _ _ A D B} h {n} hn c := by
    obtain ⟨p,⟨σ⟩⟩ := setup h n
    obtain ⟨y,⟨hy,hc⟩,-⟩ := σ.weil p hn (isKernel_ι _) c
    refine ⟨y,hy,?_,?_⟩
    · rintro rfl
      exact Hom.ext_local (fun s x => (Ink.toric s).injective (by rw [← hc]; simp))
    · intro E
      obtain ⟨l,hl,il⟩ := σ.lift hy E
      refine ⟨l, hl, Hom.ext_local (fun s x => E.ext_pt ?_ ?_)⟩
      · exact congr_pt (show (kernel.ι (n • 𝟙 A) ≫ l) ≫ E.p = (c ≫ E.i) ≫ E.p by
          rw [Category.assoc, hl, kernel.condition, Category.assoc, E.seq.zero, comp_zero]) x
      · rw [comp_pt, comp_pt, AddMonoidHom.comp_apply, AddMonoidHom.comp_apply,
          il, E.ink_i, hc]

end OAI.NumberTheory.Transcendence.AGp

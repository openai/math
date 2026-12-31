module

public import OAI.NumberTheory.Langlands.AG.ChowBuild.QDuality
public import OAI.NumberTheory.Langlands.AG.ChowBuild.Section
public import OAI.NumberTheory.Langlands.AG.ChowPoint

import OAI.NumberTheory.Langlands.AG.ChowBuild.Point
import OAI.NumberTheory.Langlands.AG.QC.FrameFlat
import OAI.NumberTheory.Langlands.AG.QC.MatSmooth

/-!
# Ordinary smooth duality proof
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG

namespace ChowBuild

open Space

variable {k : Type} [Field k]
variable {X Y Z S T U : Space k}


variable [ChowField k] [ChowBM k] [BMLibrary k] [Biv (Space k)] [QOps k]
variable [GPushAPI k] [CapAPI k]

private lemma charge_rr [QP X] [QP Y] (hx : Smooth (toPt X))
    {i : Y ⟶ X} {s} (hi : Holds i s) :
    Function.Bijective (fun x => (qCharge i s x).eval (rrClass X)) := by
  have e : (fun x => (qCharge i s x).eval (rrClass X)) =
      G.rr Y ∘ (dev i s) ∘ WK.gclass := by
    funext x
    rw [Op.eval,rrClass,hi.qCharge_act x (.id_horiz i) (t := s) (by ext; simp),WK.pull_id]
    rfl
  rw [e]
  exact (G.rr_bijective Y).comp (hi.dev_bijective.comp
    (WK.gclass_bijective (fun _ hm => (hm.finite.matPerfect hx).res)))

variable [GBasic k] [GLengthAPI k]
variable [HomogeneousSeeds (Space k)] [Refinement k] [RedAPI k] [SoberAPI k]
variable [ResolverAPI k] [WindowAPI k] [ChowPointAPI k]

private lemma pure_duality [QP X] (hx : Smooth (toPt X))
    {d} (hd : PureDim X d) : Duality (topClass X d) d := by
  simpa only [qFlat_pt hd, zero_sub, neg_neg] using
    (pt_duality k).strong (qFlat_strong hx ((fibers_pt d).mpr hd))

theorem qDuality : QDuality k where
  strong hf _ hd := qFlat_strong hf hd
  top hd hx := pure_duality hx hd
  iso := by
    intro X Y _ _ i s hi hx d hd
    have bij := charge_rr hx hi
    constructor
    · exact fun _ _ e => bij.injective (by rw [e])
    intro α
    obtain ⟨x,h⟩ := bij.surjective (α.eval (rrClass X))
    refine ⟨x,(pure_duality hx hd).ext ?_⟩
    obtain ⟨t,ht⟩ := (charge_rr hx (Holds.id X)).surjective (topClass X d)
    let β := qCharge (𝟙 X) _ t
    dsimp only at h
    have ex (γ : Op i) :
        γ.eval (topClass X d) = β.act (.id_vert i) (γ.eval (rrClass X)) := by
      rw [← ht]
      exact γ.exchange β (.id_horiz i) _
    rw [ex,ex,h]

end ChowBuild
end OAI.NumberTheory.Langlands.AG

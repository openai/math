module

public import OAI.NumberTheory.Langlands.AG.ChowRat.CrossProof.CrossKit

import OAI.NumberTheory.Langlands.AG.ChowDegree

import OAI.NumberTheory.Langlands.AG.Affine

/-!
# Exterior RR via projective bundle moments
-/

@[expose] public section

noncomputable section

open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG


namespace ChowRat
namespace CrossProof

open Space ChowBuild

variable {k : Type} [Field k] [ChowBM k] [Biv (Space k)]
variable [Orientation k] [ChowCharge k] [Gear k]

variable {X : Space k} [QP X] (Y : Space k) [QP Y]

lemma site_unique (x : G.all (pt k)) :
    G.rr Y (G.pull (toPt Y) _ _ x) =
      chProd (show IsPullback (𝟙 Y) (toPt Y) (toPt Y) (toPt (pt k)) from .id_horiz _)
        (rrClass Y) (G.rr _ x) := by
  have : ∃ q : ℚ, q • coherentUnit (pt k) = x := by
    refine ⟨ptDeg k (G.rr _ x), (G.rr_bijective _).1 ?_⟩
    rw [map_smul, show G.rr _ (coherentUnit _) = ptClass k from point_rr]
    exact ptDeg_spec _
  obtain ⟨q,rfl⟩ := this
  simp only [map_smul,pull_unit (flat_pt Y),
    show G.rr _ (coherentUnit _) = ptClass k from point_rr,chProd_pt]
  rfl

lemma total_value (hp : BProper (toPt X)) (ξ : G.all X) :
    push prod.snd (G.rr (X ×ₛ Y) (G.pull prod.fst _ _ ξ)) =
      push prod.snd (chProd (prod.isPullback X Y) (G.rr X ξ) (rrClass Y)) := by
  have q := prod.isPullback X Y
  rw [← rr_push (hp.base q).proper,
    ← G.pull_push (t := Set.univ) q hp.proper (flat_pt Y) (fun _ _ => trivial)
        (Set.subset_univ _) (Set.subset_univ _) (fun _ _ => trivial),
    site_unique,rr_push hp.proper,← chProd_flip q]
  exact chProd_push _ q.flip hp (g := prod.snd) (Category.comp_id _) q.w.symm _ _

lemma moment_value (hp : BProper (toPt X)) {d} (hs : Smooth (toPt X)) (hd : PureDim X d)
    (α : A X) :
    push prod.snd (A.cap prod.fst α (rrClass (X ×ₛ Y))) =
      push prod.snd (A.cap prod.fst α
        (chProd (prod.isPullback X Y) (rrClass X) (rrClass Y))) := by
  have hi := ClosedImm.of_isIso (𝟙 X)
  obtain ⟨P,rfl⟩ := (ChargeIsoAPI.iso hs hd hi.carries).2 α
  let ξ := toG (𝟙 X) P
  have w : G.push (𝟙 X) _ _ ξ = WK.gclass P := Gear.RR.dev_eq hi rfl _
  have base : (charge _ _ P).eval (rrClass X) = G.rr X ξ :=
    ChargeRRAPI.charge_rr hi rfl _ _ _ w
  have cap (x : CH (X ×ₛ Y)) :
      A.cap prod.fst (charge _ _ P) x =
        (charge _ _ P).act (vary_left (𝟙 X) Y) x := rfl
  rw [cap,pair_pull hi rfl _ _ w flat_fst, total_value Y hp, cap, ← left_eval,base]

lemma boxes_of_law {r d} {o : Op (toPt X)} {a : A X} (h : Op.ProjLaw o a r)
    (s : BSmooth (toPt X) d) : Boxes X Y := by
  apply (h.basis (prod.isPullback X Y)).detect
  intro i _
  exact moment_value Y h.proper s.smooth s.flat.pureDim (a ^ i)

end CrossProof
end ChowRat
end OAI.NumberTheory.Langlands.AG

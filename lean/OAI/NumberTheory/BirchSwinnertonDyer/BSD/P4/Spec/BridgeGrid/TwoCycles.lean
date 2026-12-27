module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.BridgeGrid.CostProxy
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Dyad.Dyad

/-!
# The Haar comparison, in cycles
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.BridgeGrid

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open _root_.CategoryTheory CategoryTheory Filter
open scoped ENNReal Topology

open P3 Vol Paired
open BSDSpec.Ports Appendix
open P3.Volumes

variable {P : Probe.{0}} [P.Saturated] {B : P.Stone}
variable (q : B.Privacy) {𝕜 : Type} [RCLike 𝕜]

open BSDSpec.Volumes

lemma LCSES_iff {X Y Z : (display B).Δ} (f : X ⟶ Y) (g : Y ⟶ Z) :
    LCSES f g ↔ Vol.LC.SES f g := by
  simp_rw [LCSES, lc]
  constructor
  · rintro ⟨x,y,z,w,h⟩
    exact ⟨x,y,z,w,h⟩
  · rintro ⟨x,y,z,w,h⟩
    exact ⟨x,y,z,w,h⟩

namespace CycleCalc

variable (X : Pair (Ban 𝕜 P) (ZMod 2))

abbrev delta := X.map (Ban.forget 𝕜 P)

abbrev sums : Sums (delta X).R :=
  fun i => (Ban.sums X.R i).image (Ban.forget 𝕜 P)

abbrev K := (delta X).complex' (sums X)

omit [P.Saturated] in
lemma edge (j) :
    (Dyad.differential X j).hom = (K X).d j (j+1) :=
  (X.blocks.map_d (Ban.forget 𝕜 P) (Ban.sums X.R) j).trans
    ((delta X).complex'_d (sums X) j).symm

lemma strict (fin : ∀ i, (X.R i).Finite) (ac : Dyad.Acyclic X) :
    Vol.LC.StrictAcyclic (K X) := by
  refine .of_acyclic ?_ ?_
  · exact (Dyad.homological_acyclic_iso ((delta X).changeSums (std _) (sums X))).mp ac
  · exact fun i => ((sums X i).ses_inl (P := Vol.LC) (fin _).1 (fin _).1).mid

abbrev cost := (haarDet P).torsion (K X)

lemma contraction_iff (fin : ∀ i, (X.R i).Finite) (ac : Dyad.Acyclic X) (v : ℝ) :
    Contracted (layout q 𝕜) (haar B) (gGrid q X) v ↔ v = cost X := by
  have h := strict X fin ac
  unfold Contracted
  rw [d0_eq, d1_eq]
  constructor
  · rintro ⟨A,C,a,b,c,d,s,t,f,g,rfl⟩
    erw [haar_defect, haar_defect]
    exact ((haarDet P).torsion_eq (K X) ((LCSES_iff ..).mp s) ((LCSES_iff ..).mp t)
      (f.trans (edge X 0)) (g.trans (edge X 1))).symm
  · rintro rfl
    exact ⟨_, _, _, _, _, _,
      (LCSES_iff ..).mpr (h.ses 0 1 rfl), (LCSES_iff ..).mpr (h.ses 1 0 rfl),
      ((K X).toCycles_i 0 1).trans (edge X 0).symm,
      ((K X).toCycles_i 1 0).trans (edge X 1).symm,
      by erw [haar_defect, haar_defect]; rfl⟩

lemma τ_eq (fin : ∀ i, (X.R i).Finite) (ac : Dyad.Acyclic X) :
    Dyad.τ X = cost X - cost (Dyad.reference X.R) :=
  (Dyad.τ_eq_haar X fin ac).trans <| (haarDet P).rel_eq_sub (delta X)
    ((strict X fin ac).of_iso ((delta X).changeSums _ (std _)))
    (fun i => (fin i).1) (sums X)

end CycleCalc
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.BridgeGrid

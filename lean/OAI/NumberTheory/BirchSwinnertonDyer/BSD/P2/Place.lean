module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.RuleShape
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Isolated
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.RefinesPole.PlacePins

/-!
# Forest and grid: application to concrete frames
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits Filter

namespace BSD.P2
open SharedCat
attribute [local instance] Abelian.hasFiniteBiproducts
open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound RefinesPole

variable {I : Type*}
variable (P : Type*) [AddCommGroup P] [Lattice P] [Mass P ℝ]
  [Apart P] [Controls P] [HasOrdinary P] [RefinesPole P]
variable {ι : Type} {u : ι → ℝ}

variable {P}

namespace Pays

lemma seam :
    Pays (I := I) (P := P) FrameRule (fun s : Cut Seam => s.val.Capped) := by
  intro i j n s hs w
  obtain ⟨_,_,_,_,a,b,r⟩ := pays_costPin P s hs w
  exact ⟨_,_,_,_, .costPin n a,.costPin n b,r⟩

lemma compact :
    Pays (I := I) (P := P) CompactRule (fun s : Cut Seam => edge s.val) := by
  intro i j n s hs w
  obtain ⟨_,_,_,_,a,b,r⟩ := pays_costPin P s (.of_edge hs) w
  exact ⟨_,_,_,_, .costPin n hs a,.costPin n hs b,r⟩

variable [ControlsMass P]

lemma ctrl :
    Pays (I := I) (P := Ctrl u P) FrameRule
      (fun s : Cut (Ctrl u Seam) => s.val.Capped) := by
  intro i j n s hs w
  obtain ⟨_,_,_,_,a,b,r⟩ := pays_costPin_ctrl P s hs w
  exact ⟨_,_,_,_, .costPin n a,.costPin n b,r⟩

lemma compact_ctrl :
    Pays (I := I) (P := Ctrl u P) CompactRule
      (fun s : Cut (Ctrl u Seam) => edge s.val) := by
  intro i j n s hs w
  obtain ⟨_,_,_,_,a,b,r⟩ := pays_costPin_ctrl P s (.of_edge hs) w
  exact ⟨_,_,_,_, .costPin n hs a,.costPin n hs b,r⟩

end Pays

namespace Isolated

variable {i j : I}

lemma places (n : i ≠ j) {v v' : Place ℚ} (h : v ≠ v') (w w' : Cut ℝ) :
    Isolated (S := Seam) FrameRule i j (pinCut P v w) (pinCut P v' w') := by
  refine ⟨_,_,le_rfl,le_rfl,fun s => ?_⟩
  obtain ⟨l,r,e,hl,hr⟩ := Seam.split_capped s
  obtain ⟨_,a⟩ := exists_costPin P l hl v w
  obtain ⟨_,b⟩ := exists_costPin P r hr v' w'
  exact ⟨l,r,_,_,e,.costPin n a,apart_pinCut P h _ _,
    .costPin n.symm b,apart_pinCut P h.symm _ _⟩

lemma places_ctrl (n : i ≠ j) {v v' : ι → Place ℚ} (h : ∀ i, v i ≠ v' i)
    (hv hv') (w w' : Cut (Ctrl u ℝ)) :
    Isolated (S := Ctrl u Seam) FrameRule i j
      (pinCutCtrl P v hv w) (pinCutCtrl P v' hv' w') := by
  refine ⟨_,_,le_rfl,le_rfl,fun s => ?_⟩
  obtain ⟨l,r,e,hl,hr⟩ := Ctrl.split_capped s
  obtain ⟨_,a⟩ := exists_costPin_ctrl P l hl v hv w
  obtain ⟨_,b⟩ := exists_costPin_ctrl P r hr v' hv' w'
  exact ⟨l,r,_,_,e,.costPin n a,apart_pinCutCtrl P h _ _ _ _,
    .costPin n.symm b,apart_pinCutCtrl P (fun i => (h i).symm) _ _ _ _⟩

end Isolated

instance : ForestSite P Seam where
  rev_edge h := (Seam.Short.const (fun _ : Unit => 0) h).rev.compact ()
  costs hs ht ha := exists_costEdges P hs ht ha
  pays s h w := pays_costPin P s (.of_edge h) w

instance [ControlsMass P] : ForestSite (Ctrl u P) (Ctrl u Seam) where
  rev_edge h := Seam.Short.rev h
  costs hs ht ha := exists_costEdges_ctrl P hs ht ha
  pays s h w := pays_costPin_ctrl P s (.of_edge h) w

end BSD.P2

end OAI.NumberTheory.BirchSwinnertonDyer

module

public import OAI.Geometry.PlaneColoring.Book.Base
public import OAI.Geometry.PlaneColoring.Band.Payoff.EdgeTests
import OAI.Geometry.PlaneColoring.Angular.BlockerGeometry
import OAI.Geometry.PlaneColoring.Band.Tree.FrameChoice
import OAI.Geometry.PlaneColoring.Band.Certificate

/-!
# From the band certificate to a valid crown tagging

Choose preferred frames along the context tree. The certificate excludes four
ways these choices could fail to define a valid tag, at a node, along a pipe,
in the spacing of two tips, or across an edge. The lemmas in `Band.Payoff`
translate these exclusions into the geometric conditions of `Cover.Tag.Valid`.

`Band.Registry` associates each finite rule with its geometric proof.
`Band.Certificate` applies those rules to the data in `Band.CertificateData`.
-/

public section

namespace OAI.Geometry.PlaneColoring.Band
open Book Pipes Cover

/-- Payoff from the Band certificate. -/
theorem exists_valid_tag {H : Cover} [H.Good] [H.HasParity] [H.ResidualPaletteSeparation] [H.CrossingCrown]
    (s : Score H) [Sound] [Census s] [base.Correct] [base.Good s] :
    Tag.ExistsValid H :=
  open Checked Checked.goal Checked.obligation in by
    have : Angular.SweepHypotheses s := Angular.prove_geometry s
    have : A.Correct := inferInstanceAs base.Correct
    have : A.Good s := inferInstanceAs (base.Good s)

    let tree : d.Cert := ⟨treeHints, treeRoot, treeChildren, treeRootK,
      treeNode, treeClosureK, treeUpK, treeMasksOK⟩
    have : d.Good := tree.good
    have : d.PriorOK := tree.priorOK
    have : CanonicalCosets.Good d normTable :=
      CanonicalCosets.good d normTable normTags canonTag canonRep canonUnique
    have : d.Capacity s := Charge.capacity chargeStart chargeSweep
    obtain ⟨p, optimal⟩ := tree.preference s

    have complete : bothD.Complete p :=
      bothD.complete p bothStepCheck bothCtxCheck bothSlotCheck

    exact Payoff.exists_valid_tag
      (PayNode H s p catalogCheck complete leaseCheck turnsCheck)
      (PayPipe H s p catalogCheck complete leaseCheck turnsCheck)
      (PaySpacing H s p catalogCheck complete leaseCheck turnsCheck)
      (PayLink H s p catalogCheck complete leaseCheck turnsCheck)

end OAI.Geometry.PlaneColoring.Band

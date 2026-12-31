module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Loom
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Theater.Tender
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Verdict
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.OfferImage
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Filmed
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Literal.Stage
import OAI.NumberTheory.Langlands.Rack.TransferClosure

/-!
# Snapshot comparison and matrix closure
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel

open CategoryTheory.Langlands


attribute [local instance] Rack.natTransferWorks

theorem snapshotAPI : SnapshotAPI := by
  exact SnapshotAPI.proved

theorem imageAPI : ImageAPI := by
  exact ImageAPI.proved

theorem loomAPI : LoomAPI := by
  exact LoomAPI.proved

theorem rich {p : ℕ} [Fact p.Prime]
    {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LocalCore C]
    [SemTensor C] [TailTensor C] [LMS.CompletionTheory.{0}]
    [Subsingleton (Eval C)] [LengthComplete C]
    {d : Shelf p (BF C)} {S : StudyOf p} {U : Region p}
    [IsAlgClosed (Ground p)] {g : Rack.Gens (FB.system C) (Ground p)} :
    d.Ready → (d.theater S U g).Valid → (d.theater S U g).Rich := by
  exact Shelf.rich

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel

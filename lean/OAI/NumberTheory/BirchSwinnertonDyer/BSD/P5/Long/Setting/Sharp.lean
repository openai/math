module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.PondBridge
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Long.Setting.Tags
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.SharpRapid
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Add
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Long.Treat

/-!
# Subquadratic estimates for long relay tags
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Long.Setting

open CategoryTheory _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Depth P4

variable {I : Type} (g : I → Setting) {n : I → ℤ}
    (hn : Lin (fun i => (g i).T) (fun i => (n i : ℝ)))
    (src dst : ∀ i, Rope.Center (n i)) (t : ∀ i, (g i).Tags)
variable {C : Type*} [Category* C] [Preadditive C] [RankCat C] [Price C]
include hn

section
variable [RankAdd C] [SharpRank C]

lemma subQ_pre {X : ∀ i, (g i).fixed ((g i).ordinary (src i)) C}
    (hX : Rack.Rapid (fun i => (g i).T) b₀ X) :
    SubQ (fun i => (g i).T)
      (fun i => ((g i).taste (n i) (src i) (dst i) (t i)).pre.eval (X i).val) := by
  exact Treat.pre g hn src dst t hX

lemma subQ_middle {X : ∀ i, (g i).fixed ((g i).probe) C}
    (hX : Rack.Rapid (fun i => (g i).T) b₀ X) :
    SubQ (fun i => (g i).T)
      (fun i => ((g i).taste (n i) (src i) (dst i) (t i)).middle.eval (X i).val) := by
  exact Treat.middle g hn src dst t hX

end

-- RankAdd and SharpRank not needed for this one; keep uniform parameters.
lemma subQ_post [RankAdd C] [SharpRank C]
    {X : ∀ i, (g i).fixed ((g i).ordinary (dst i)) C}
    (hX : Rack.Rapid (fun i => (g i).T) b₀ X) :
    SubQ (fun i => (g i).T)
      (fun i => ((g i).taste (n i) (src i) (dst i) (t i)).post.eval (X i).val) := by
  exact Treat.post g hn src dst t hX

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Long.Setting

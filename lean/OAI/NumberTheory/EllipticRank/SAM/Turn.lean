module
public import OAI.NumberTheory.EllipticRank.SAM.Balance

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.EllipticRank.SAM
open OAI.NumberTheory.RankCircuits NSA Growth Tally
set_option synthInstance.maxSize 4096

variable {G : Scale}

variable {A B C D : Obj.{0}}
variable [Testable A] [Nonempty A] [Testable B] [Nonempty B]
variable [Testable C] [Nonempty C] [Testable D] [Nonempty D]

theorem ravg_last (f : A → B → C → G.R) (l : Legal f := by legal) :
    ravg (fun a => ravg fun b => ravg (f a b)) =
      ravg fun b => ravg fun c => ravg fun a => f a b c := by
  rw [ravg_swap _]; congr; funext; rw [ravg_swap _]

theorem ravg_first (f : A → B → C → G.R) (l : Legal f := by legal) :
    ravg (fun a => ravg fun b => ravg (f a b)) =
      ravg fun c => ravg fun a => ravg fun b => f a b c := by
  symm; rw [ravg_last _]

theorem ravg_blocks (f : A → B → C → D → G.R) (l : Legal f := by legal) :
    ravg (fun a => ravg fun b => ravg fun c => ravg (f a b c)) =
      ravg fun c => ravg fun d => ravg fun a => ravg fun b => f a b c d := by
  rw [ravg_first _]; congr; funext; rw [ravg_first _]

end OAI.NumberTheory.EllipticRank.SAM

module

public import OAI.NumberTheory.Langlands.AF.AFPair
import OAI.NumberTheory.Langlands.AbelSbBasic

/-!
# Graph flags for additive images
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Virtuoso

open scoped Ac
open bip

variable {C D : Ac} [Abel D] {X Y Z R : C} (F : AF C D)

abbrev note (f : Mor X Y) : Mor X (bip X Y) := lift (aid X) f

abbrev flag (f : Mor X Y) : Sb (F (bip X Y)) := F.graphSb (F.map f)

theorem flag_eq (f : Mor X Y) : flag F f = (F.map (note f)).range := by
  refine Sb.ext ((F.forall_pair _).mpr fun x y => ?_)
  rw [Mor.mem_range, F.pair_mem_graphSb]
  simp [note, F.map_lift_apply]

theorem flag_push (f : Mor X Y) (m : Mor (bip X Y) Z) :
    (F.map m).push (flag F f) = (F.map (note f ≫ₐ m)).range := by
  rw [flag_eq, ← Mor.range_seq, F.map_seq]

theorem flag_post (f : Mor X Y) (g : Mor Y Z) :
    (F.map (lift fst (snd ≫ₐ g))).push (flag F f) = flag F (f ≫ₐ g) := by
  rw [flag_push, flag_eq, note, bip.seq_lift, lift_fst, ← Mor.seq_assoc, lift_snd]

abbrev duo (f : Mor X Y) (i : Mor (bip X Y) R) (g : Mor R Z) :=
  lift f (note f ≫ₐ i ≫ₐ g)

theorem flag_duo (f : Mor X Y) (i : Mor (bip X Y) R) (g : Mor R Z) :
    let j : Mor (bip X (bip Y Z)) (bip X Y) := lift fst (snd ≫ₐ fst)
    let k := lift (j ≫ₐ i) (snd ≫ₐ snd)
    flag F (duo f i g) =
      (F.map j).pull (flag F f) ⊓ (F.map k).pull (flag F g) := by
  dsimp only
  refine Sb.ext ((F.forall_pair _).mpr fun x => (F.forall_pair _).mpr fun y z => ?_)
  simp [flag, duo, note, F.map_lift_apply, F.map_seq]
  exact fun h => by rw [h]

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Virtuoso

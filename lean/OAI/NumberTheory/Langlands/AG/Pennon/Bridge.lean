module

public import OAI.NumberTheory.Langlands.AG.PennonBasic
public import OAI.NumberTheory.Langlands.AG.Glass
import OAI.NumberTheory.Langlands.AG.DSpace.DPull

/-!
# Changing base with image classifiers
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.AG
open _root_.CategoryTheory Space

variable {k : Type} [CommRing k] {X Y : Space k} {A B : CommAlgCat.{0} k}

variable {Z W : Space k} (p : ℕ) [Fact p.Prime] [ZeroCast k p] [PerfectRing k p]

namespace Pennon
lemma pull_pb (M : QC X) (f : Y ⟶ X) :
    IsPullback (pull M f) (π _) (π _) f :=
  (pennonD M).pull_square f

variable {p} {M : QC X} {f : Y ⟶ X} {j : Z ⟶ Pennon M} {i : W ⟶ Z} {g : W ⟶ Y}

def bridge (s : IsPullback i g (j ≫ π _) f) : W ⟶ Pennon ((QC.pull f).obj M) :=
  (pull_pb ..).lift (i ≫ j) g (by rw [Category.assoc,s.w])

variable (s : IsPullback i g (j ≫ π _) f)

@[reassoc] lemma bridge_pull : bridge s ≫ pull M f = i ≫ j := IsPullback.lift_fst ..
@[reassoc] lemma bridge_π : bridge s ≫ π _ = g := IsPullback.lift_snd ..

lemma bridge_pb : IsPullback i (bridge s) j (pull M f) :=
  .of_bot (by rw [bridge_π]; exact s) (bridge_pull s).symm (pull_pb ..)

lemma bridge_glass {H : Weather p (Pennon M)} (h : Glass H j) :
    Glass (H.pull (pull M f)) (bridge s) :=
  h.base (bridge_pb s)

lemma bridge_flag : (flag _).pull (bridge s) = (flag M).pull (i ≫ j) := by
  rw [← bridge_pull s]
  rfl

end OAI.NumberTheory.Langlands.AG.Pennon

module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.BasinPair
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rope.Taut
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rope.Whole


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P4

namespace Rope

open P3.Paired

variable {P : Config} {C D : Type*} [Category* C] [Category* D]
  [Preadditive C] [Preadditive D] {X : Sys P C} {R : ℤ → C}

/-- Rechoose representatives by projecting to the residual.
With appropriate hypotheses this gives taut lanes. -/
def Lines.trim (L : Lines X R) : Lines X R where
  give := L.give
  take n i := L.take n i ≫ X.residual 0 n i

private lemma map_trim (F : C ⥤ D) [F.Additive] (L : Lines X R) :
    L.trim.map F = (L.map F).trim := by
  simp [Lines.map, Lines.trim, X.map_residual]

lemma Lines.Taut.reflect (F : C ⥤ D) [F.Additive] [F.Faithful]
    {L : Lines X R} (h : (L.map F).Taut) : L.Taut where
  diag n i := by
    apply F.map_injective
    rw [F.map_comp, X.map_residual]
    exact h.diag ..
  off ne := by apply F.map_injective; rw [F.map_comp, F.map_zero]; exact h.off ne
  total n := by
    apply F.map_injective
    simp only [F.map_sum, F.map_comp, F.map_id]
    exact h.total n

namespace Script

variable {s : Script P} (l : X.Laws) (L : Lines X R)
include l

private lemma trim_take {n i} {A : C} (f : X.cell 0 n i ⟶ A)
    (hf : X.active 0 n i ≫ f = f) :
    L.trim.take n i ≫ f = L.take n i ≫ f := by
  rw [← hf]
  exact (Category.assoc ..).trans
    (congrArg (L.take n i ≫ ·) (l.residual_active_assoc ..))

lemma trim_blocks (hs : s.Supports X) :
    s.blocks L.trim = s.blocks L := by
  unfold blocks
  congr 1
  refine Blocks.get_ext fun t n => ?_
  rw [perturbation_get, perturbation_get]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    trim_take l L _ (hs.pre_delta_assoc ..)

lemma trim_spot (hs : s.Supports X) (S : Sums R) (k n i) :
    s.spot L.trim S k n i = s.spot L S k n i := by
  unfold spot
  congr 1
  · exact Finset.sum_congr rfl fun _ _ => trim_take l L _ (hs.pre_spotOld ..)
  · exact Finset.sum_congr rfl fun _ _ => trim_take l L _ (hs.pre_spotNew ..)

def Realizes.trim {V : Pair C ℤ} {L : Lines X V.R} (h : s.Realizes V L)
    (hs : s.Supports X) (t : L.trim.Taut) : s.Canon X where
  pair := V
  lines := L.trim
  taut := t
  realizes := ⟨t.fits,h.blocks.trans (trim_blocks l L hs).symm⟩

end Script
end Rope

namespace Basin

open Rope Shore

variable (B : Basin) (Y : Primary)

/-- Projection kills insertions, so factors through residual. -/
lemma residual_give (n i) :
    (B.rope Y).residual 0 n i ≫ (B.lines Y).give n i =
      (B.lines Y).give n i := by
  refine Sys.Laws.residual_post _ (fun j hj => ?_)
  have k : j ∈ (Petal.cell n i).leaves := Petal.mem_leaves.mpr ⟨hj.2,hj.1⟩
  have e := Petal.add k
  have u := B.graft D₀ e
  have eq : (B.rope Y).arr (Test.erase_rem hj (P₀.F_window 0)).le =
      (B.insertLeaf D₀ Y e).carry :=
    B.pond_arr_fixed Y u.le u.center.symm
  rw [eq]
  have g := congrArg Calm.Hom.carry (B.insert_give D₀ Y e)
  rw [Calm.comp_carry, Calm.zero_carry] at g
  exact g

lemma taut : (B.lines Y).trim.Taut where
  diag n i := by
    dsimp only [Lines.trim, lines]
    rw [← Category.assoc, ← Calm.comp_carry, give_take]
    exact B.weight_residual ..
  off ne := by
    dsimp only [Lines.trim, lines]
    rw [← Category.assoc, ← Calm.comp_carry, give_take_ne _ _ _ ne, Calm.zero_carry, zero_comp]
  total n := by
    simp only [Lines.trim, Category.assoc, residual_give]
    dsimp only [lines]
    simp_rw [← Calm.comp_carry, ← Calm.sum_carry, take_total, Calm.id_carry]

/-- Normalized primary recurrence (same lanes, same differential). -/
def canon : (program P₀).Canon (B.rope Y) :=
  (B.realizes Y).trim (B.rope_laws Y) (B.sound Y).supports (B.taut Y)

variable {S : Set Nat.Primes} {Y} (x : Guarded S) (y : Entry S Y)

lemma rtaut : (B.rlines x y).trim.Taut := by
  apply Lines.Taut.reflect (Restrict.forget _ _)
  rw [Rope.map_trim]
  exact B.taut Y

/-- Normalized primary recurrence in Restrict (same lanes, same differential). -/
def rcanon : (program P₀).Canon (B.rrope x y) :=
  (B.enter_realizes x y).trim (B.rrope_laws x y) (B.rsound x y).supports (B.rtaut x y)

end Basin

end BSD.P4

end OAI.NumberTheory.BirchSwinnertonDyer

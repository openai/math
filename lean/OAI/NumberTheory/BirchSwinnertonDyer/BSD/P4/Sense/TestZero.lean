module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Len
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PMat
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Sat.Basic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PMatOps
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.RayData.LocalHigh
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Cut.CutDirected

/-! # Testing a Sat map for zero by rank on sections -/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense
open P2 SharedCat _root_.CategoryTheory CategoryTheory Limits
open scoped SharedCat.Cut

variable {R : Realization} [R.World] {p : Nat.Primes} {I : Type} (S : Sense R p I)

theorem detect_on_repr {A B : Obj S.P} (ha : (reps S.P).essImage A)
    (hb : (reps S.P).essImage B) {f : A ⟶ B}
    (h : S.len.rk f = 0) : f = 0 := by
  obtain ⟨x, ⟨i⟩⟩ := ha
  obtain ⟨y, ⟨j⟩⟩ := hb
  obtain ⟨g, e⟩ := (reps S.P).map_surjective (i.hom ≫ f ≫ j.inv)
  rw [← S.len.rk_comp_mono f j.inv, ← S.len.rk_epi_comp i.hom, ← e, S.rk_reps,
    ENNReal.div_eq_zero_iff, erk_eq_zero] at h
  have gz : g = 0 := S.read.map_injective (by
    rw [Functor.map_zero]
    exact h.resolve_right ENNReal.ofReal_ne_top)
  rw [← cancel_mono j.inv, ← cancel_epi i.hom, zero_comp, comp_zero, ← e, gz, Functor.map_zero]

variable [Finite I] [LinearOrder I]
variable {T : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
variable {W : Type} [AddCommGroup W] [PartialOrder W]
  [IsOrderedAddMonoid W] [IsDirectedOrder W] {r : RayData I W T}
variable {X Y : Sh I T (Obj S.P)} {d : T}

public theorem zero_of_rk (hx : IsPMat r X) (hy : IsPMat r Y)
    {f : Sat X Y d}
    (h : ∀ t, S.len.rk ((sections I _).map (f.app t (t+d) le_rfl)) = 0) :
    f = 0 := by
  apply Function.LeftInverse.injective Sat.ofAsNat_asNat
  change f.asNat = 0
  have ty := hy.translate d
  refine hx.toIsSheaf.zero_of_high ty.toIsSheaf ?_
  filter_upwards [hx.repr_high, ty.repr_high] with t x y
  exact S.detect_on_repr x y (h t)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense

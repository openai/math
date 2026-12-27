module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.VPTensor
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Budget.BudgetLight

/-!
# At an individual index

If the plot contains all point families (equivalently all families on
finite index sets), no tameness condition is imposed at a single index.
In particular evaluation with support is full.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory
namespace BSD.Log

variable {I : Type} {R : Type*} [Ring R] {b : Budget I}

namespace Plot

class HasPoints (L : Plot R) : Prop where
  point (x : R) : L.Tame (I := Unit) ⟨0,0⟩ (fun _ => x)

variable {L : Plot R} [HasPoints L]

theorem Tame.finite [Finite I] (x : I → R) : L.Tame b x := by
  refine cover (fun i : I => {i}) (fun i => ⟨i,rfl⟩) fun i => ?_
  exact ((HasPoints.point (x i)).reindex (fun _ => ())
    (Budget.linLe_finite ..).le).congr (fun j => congrArg x (Set.mem_singleton_iff.mp j.2).symm)

theorem _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Budget.Fits.finite [Finite I] (n : I → Shape) : b.Fits n :=
  .cover (fun i : I => {i}) (fun i => ⟨i,rfl⟩) fun i =>
    (Budget.Fits.const _ (n i)).of_le fun j => (Set.mem_singleton_iff.mp j.2).symm ▸ le_rfl

theorem Good.finite [Finite I] {m n : I → Shape} (a : CMat R m n) : L.Good b a :=
  ⟨.finite _, .finite _, .finite _⟩

theorem Good.of_cofinite {m n : I → Shape} {a : CMat R m n}
    {s : Set I} (hs : sᶜ.Finite)
    (h : L.Good (b.comp Subtype.val) (a.pull (Subtype.val : s → I))) :
    L.Good b a := by
  classical
  apply cover (fun x : Bool => if x then s else sᶜ)
  · intro i
    by_cases hi : i ∈ s
    · exact ⟨true,hi⟩
    · exact ⟨false,hi⟩
  · rintro (_|_)
    · have := hs.fintype
      exact Good.finite (I := ↥(sᶜ)) _
    · exact h

end Plot
namespace VP
variable {L : Plot R} [L.HasPoints]
  {S : I → Subring R} {X Y : VP L b S}

theorem Good.finite [Finite I] {f : ∀ i, X.raw i ⟶ Y.raw i} : Good X Y f :=
  fun _ _ _ _ => .finite _

theorem Good.of_cofinite {f g : ∀ i, X.raw i ⟶ Y.raw i}
    (hf : Good X Y f) (hs : {i | f i ≠ g i}.Finite) :
    Good X Y g := by
  intro p q hp hq
  apply Plot.Good.of_cofinite (s := {i | f i = g i}) hs
  apply ((hf hp hq).comp Subtype.val).congr
  intro i
  exact congrArg _ i.2

instance (i : I) : (evalOver (L := L) (b := b) (S := S) i).Full where
  map_surjective {X Y} f := by
    classical
    refine ⟨⟨Function.update (fun _ => 0) i f.raw, ?_, ?_⟩, ?_⟩
    · intro j
      by_cases h : j = i
      · subst j; rw [Function.update_self]; exact f.raw_over
      · rw [Function.update_of_ne h]; exact .zero
    · apply Good.of_cofinite Good.zero
      exact (Set.finite_singleton i).subset fun j h => by_contradiction fun e =>
        h (by rw [Function.update_of_ne (show j ≠ i from e)])
    · apply Proj.Hom.raw_ext
      simp

end VP
end BSD.Log

end OAI.NumberTheory.BirchSwinnertonDyer

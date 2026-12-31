module

public import OAI.NumberTheory.Langlands.RawPP.Hom.PPHomBasic
public import OAI.NumberTheory.Langlands.RawPP.Closed.PPClosed
public import OAI.NumberTheory.Langlands.RawPP.Hom.HomFinset
import OAI.NumberTheory.Langlands.PP.CutsBasic

/-!
# Finite operations on predicates
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open scoped Ac

variable {C : Ac} {X Y : C} {ι : Type*}

namespace RawPP
variable {P : RawPP C}

theorem Closed.finset_inf (U : P.Closed) (s : Finset ι) (p : ι → P.pred X)
    (h : ∀ i ∈ s, U.mem (p i)) : U.mem (s.inf p) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.inf_empty]; exact U.top
  | insert _ _ _ ih =>
    rw [Finset.inf_insert]
    exact U.inf (h _ (Finset.mem_insert_self ..))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem Closed.finset_sup (U : P.Closed) (s : Finset ι) (p : ι → P.pred X)
    (h : ∀ i ∈ s, U.mem (p i)) : U.mem (s.sup p) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sup_empty]; exact U.bot
  | insert _ _ _ ih =>
    rw [Finset.sup_insert]
    exact U.sup (h _ (Finset.mem_insert_self ..))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

end RawPP

namespace PP
variable (P : PP C)

theorem pre_finset_inf (f : Mor X Y) (s : Finset ι) (p : ι → P.pred Y) :
    P.pre f (s.inf p) = s.inf (fun i => P.pre f (p i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.inf_empty, P.pre_top, Finset.inf_empty]
  | insert _ _ _ ih => rw [Finset.inf_insert, P.pre_inf, ih, Finset.inf_insert]

theorem map_finset_sup (f : Mor X Y) (s : Finset ι) (p : ι → P.pred X) :
    P.map f (s.sup p) = s.sup (fun i => P.map f (p i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sup_empty, P.map_bot, Finset.sup_empty]
  | insert _ _ _ ih => rw [Finset.sup_insert, P.map_sup, ih, Finset.sup_insert]

end PP
end OAI.NumberTheory.Langlands

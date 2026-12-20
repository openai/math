module

public import OAI.NumberTheory.BSD.C07.Melt.Rank.Make
public import OAI.NumberTheory.BSD.C07.Melt.Rank.Spec
public import OAI.NumberTheory.BSD.C12.Test.API
public import OAI.NumberTheory.BSD.Cat.Neutral.Linear
import OAI.NumberTheory.BSD.Cat.Neutral.ClosureN

/-!
# Recipe rank API

The trial recipes satisfy the specifications of `Spec`.
For pairing we require distinct trial tags; the dials may coincide.
-/

public section
set_option autoImplicit false

open OAI.NumberTheory.RankCircuits.EC (Geo)

namespace OAI.NumberTheory.BSD.C07.Trial

class RankAPI [RFClosed] : Prop where
  valid {S : ArithSys} {E : Geo} {P : Probes E S.A.N}
    (hp : P.Good S.k.N) (i : Option Index) (d : Dial) :
    (recipe S E P i d).Valid
  ranked {S : ArithSys} {E : Geo} {P : Probes E S.A.N}
    (hp : P.Good S.k.N) (i : Option Index) (d : Dial) :
    (recipe S E P i d).Ranked
  paired {S : ArithSys} {E : Geo} {P : Probes E S.A.N}
    (hp : P.Good S.k.N) {i j : Option Index} (ne : i ≠ j) (d d' : Dial) :
    (recipe S E P i d).Paired (recipe S E P j d')

end OAI.NumberTheory.BSD.C07.Trial

namespace OAI.NumberTheory.BSD.C07

variable [Probes.API] {S : ArithSys} {E : Geo} {P : Probes E S.A.N}

open Trial in
theorem Rank.make_valid (hp : P.Good S.k.N) (r : Rig) (d : Dial) :
    (make S E P r d).Valid where
  neutral _ := S.A.nb_neutral _
  rank k := by
    change ((P.one (r.test k.1)).eval r.shaft).vol = 2
    have v := hp.api.vol_diag (r.test k.1) (show 0 < (1:ℚ) + 1 by norm_num)
    rw [Rat.cast_one, one_add_one_eq_two] at v
    exact v
  flask k := by
    have h : (steam S d).Neutral :=
      AC.Bundle.Neutral.tensor (fun _ => S.coord.neutral _)
    exact h.tens (S.A.nb_neutral _)
  wt k α β _ ht := by
    obtain ⟨t, -, rfl⟩ := List.mem_map.mp ht
    exact wt_keyOut ..

theorem Trial.recipe_valid (hp : P.Good S.k.N) (i : Option Index) (d : Dial) :
    (recipe S E P i d).Valid :=
  Rank.make_valid hp _ _

end OAI.NumberTheory.BSD.C07

module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Mask.Test
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.SliceR.SliceFrac
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Rings

/-!
# Rationalization of nominal masks
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Mask.Test
open BSD.P2 _root_.CategoryTheory CategoryTheory Probe SharedCat

variable {R : Realization} {A : Finset ℝ} {U V : R.sat.C}

local notation "RatObj" => Frac.obj none R.W.disc

/-- Rationalized nominal action. -/
def qmap (t : Test R A U) : SliceHom U RatObj RatObj :=
  (SliceR.frac none).map t.nom

variable (t : Test R A U)

@[simp] theorem qmap_apply_ι (a : V ⟶ U) (x : R.W.disc V) :
    t.qmap a (Frac.ι none R.W.disc x) = Frac.ι none R.W.disc (t.nom a x) :=
  SliceR.frac_map_ι_apply none a t.nom x

@[simp] theorem res_qmap (a : V ⟶ U) :
    (t.res a).qmap = (overMap a).map t.qmap := by
  unfold qmap
  rw [res_nom, SliceR.frac_map_overMap]

theorem qmap_sum {ι : Type*} [Fintype ι] (s : ι → Test R A U)
    (e : t.op = ∑ i, (s i).op) :
    t.qmap = ∑ i, (s i).qmap := by
  unfold qmap
  rw [nom_sum t s e, Functor.map_sum]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Mask.Test

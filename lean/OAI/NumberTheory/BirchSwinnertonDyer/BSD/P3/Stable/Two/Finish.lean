module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable.Beach.Base
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable.Two.Both
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable.Two.Size
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable.Two.Leaf
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.TowerFinite
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Towers

/-!
# Two limits of the cohomology of a cutoff

In actual objects: use the right presentation.
In pro-objects: use it again, this time recovering the roof.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable.Two

open _root_.CategoryTheory CategoryTheory Limits SharedCat Stars
open Common P4 Raw Formal
open scoped Formal.Lengths
open Push Beach

variable {C : Context} {S : Finset Nat.Primes}
variable (D : Sheet C) (M : FRep (GalS ℚ S))

lemma pro_of_actual {Z : PIP C} (h : ActualProbe Z) : ProProbe Z := by
  obtain ⟨W,⟨i⟩⟩ := (admits_iff_guest _).mp h
  exact ⟨Pro.const.obj W,⟨i⟩⟩

variable (A : Sample (hub C S).Valid)

lemma y_actual (k) : ActualProbe (((A.cochain (-1)).obj (coast D M).Y).X k) :=
  cell_image (guests C) ((simplex A.block).offset (-1))
    (A.stars ⋙ (coast D M).Y) (fun i => actual_Y D M (A.stars.obj i)) k

lemma at_top (k : ℤ) : ProProbe ((⊤ : (coast D M).Cut A).Q k) :=
  fiber_image (shelf C) ((simplex A.block).offset (-1))
    ((⊤ : (coast D M).Cut A).manifest.arrow)
    (fun i => parts_image (shelf C)
      ((⊤ : (coast D M).Cut A).manifest.parts.map ((evaluation ..).obj i))
      (fun v => roof_probe D M v.val (A.stars.obj i)))
    (fun i => pro_of_actual (actual_Y D M (A.stars.obj i))) k

variable {A} (E : (coast D M).Dive A)

lemma at_center (k) :
    ((Breath.center E).fiber.coh k).Good (guests C) False := by
  refine Track.good_coh_milnor _ _ ((Breath.center E).good
    (fun v s => (leaf_good D M E v s).2) (y_actual D M A)) ?_
  intro X h
  refine Tower.acyclic_of_finite fun n => ?_
  obtain ⟨i⟩ := h n
  have f := (finite D M (E.cut n) (E.real n) (k-1)).iso i.symm
  rw [FinLen,guest_length] at f
  exact f

lemma at_roof (k) :
    ((Breath.roof E).fiber.coh k).Good (shelf C) False :=
  Track.good_coh_exact _ _ ((Breath.roof E).good
    (fun v s => (leaf_good D M E v s).1) (fun i => pro_of_actual (y_actual D M A i)))

public theorem calm : (coast D M).Calm ActualProbe ProProbe FinLen where
  small _ f := f.admitsLen
  retract _ _ r h := h.retract r
  finite := finite D M
  center A := homology_image (guests C) _ (y_actual D M A)
  roof := at_top D M
  lim_center E k := Breath.center_limit E _ k (at_center D M E k).test
  lim_roof E k := Breath.roof_limit E _ k (at_roof D M E k).test

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable.Two

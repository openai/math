module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Catalog.Extra
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.X
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Station.Bundle
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ArchWeight

/-!
# Models: short operations and designated exactness
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open P2 Log

variable {R : Realization} [R.World] (M : Model R)
variable {α I : Type} [Finite I] [LinearOrder I] (b : Budget α) (B : α → AxBlock ℝ I)

namespace Model

lemma spec : M.catalog.Spec :=
  M.catalog.extra_iff.mp M.extra

lemma shortWorks : (M.station b B).ShortWorks :=
  M.spec.shortWorks b B

lemma bleachHas : (M.station b B).BleachHas :=
  M.spec.bleachHas b B

lemma exactWorks [M.Full] : (M.station b B).ExactWorks :=
  M.spec.exactWorks b B M.full_exact

instance : (M.station b B).Basic where
  uniform hx hy _ hu hb := (M.shortWorks b B).uniform hx hy hu hb
  geo u v x _ hc g hu hv := (M.shortWorks b B).geo u v g x hc hu hv
  archWeight hx j s _ hl :=
    Station.works_archWeight (S := M.station b B)
      (fun w hv => (M.frame (b := b) (B := B) (w := w) hv).cr) hx j s hl

end Model
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

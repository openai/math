module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Purity
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.ShortWorks
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Copier
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Kiln.Certified
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Compare

/-!
# Pure comparison, closure and catalog assembly
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
open P2 Log SharedCat _root_.CategoryTheory CategoryTheory Short BSD.Bound

variable {R : Realization} [R.World]
variable {α I : Type} [Finite I] [LinearOrder I]
  {b : Budget α} {B : α → AxBlock ℝ I}
  {w v : α → Wrd I}
  {k l : Letter → ℝ}
  {u : Urn R b B w} {t : Urn R b B v}

namespace Urn.Pure

/-- Existence for scalars. -/
theorem of_scalar (R : Realization) [R.World] (B : α → AxBlock ℝ I)
    (k : Letter → ℝ) (hw : WrdCtrl b.u w) (hs : ∀ i, (w i).length = 0) :
    ∃ u : Urn R b B w, u.Pure k := by
  exact of_scalar_impl R B k hw hs

/-- Existence along weaves. -/
theorem exists_weave (hu : u.Pure k) (hv : WrdCtrl b.u v)
    (e : ∀ i, WW.Weave (w i) (v i)) :
    ∃ t : Urn R b B v, t.Pure k := by
  exact exists_weave_impl hu hv e

/-- Uniform comparison. -/
theorem uniform (hu : u.Pure k) (ht : t.Pure l) : u.Uniform t := by
  exact uniformImpl hu ht

theorem weave (hu : u.Pure k) (ht : t.Pure l) (e : ∀ i, WW.Weave (w i) (v i)) :
    u.Tints t Panel.safe_nil (fun i => Wash.weave ∅ (e i)) := by
  exact weaveImpl hu ht e

theorem bleaches (hu : u.Pure k) (x : I) {c} (hc : Lin b.u c)
    {s : Cut (Ctrl b.u ℝ)} (hs : Slate c s.val)
    {t : Urn R b B (fun i => (w i).bleach x (c i))} (ht : t.Pure l) :
    u.Bleaches x c s t := by
  exact bleachesImpl hu x hc hs ht

end Urn.Pure

namespace Catalog

variable {M : ModelPlan} {n : ℕ∞}

/-- Assemble a catalog, possibly truncated. -/
theorem of_pure
    (h : ∀ {α I : Type} [Finite I] [LinearOrder I]
      {b : Budget α} {B : α → AxBlock ℝ I} {w},
      M.OK n b B w → ∃ u : Urn R b B w, u.Pure M.cost) :
    ∃ C : Catalog R M n, C.Pure := by
  exact Kiln.catalog h

variable {C : Catalog R M ⊤}

theorem Pure.shortWorks (h : C.Pure) (b : Budget α) (B : α → AxBlock ℝ I) :
    (C.station b B).ShortWorks := by
  exact Kiln.shortWorks h b B

theorem Pure.bleachHas (h : C.Pure) (b : Budget α) (B : α → AxBlock ℝ I) :
    (C.station b B).BleachHas := by
  exact Kiln.bleachHas h b B

end Catalog
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

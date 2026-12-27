module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable.Two.Thin
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable.Beach.Impl.Sequence
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable.Beach.BeachAPI
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Formal.PanelTags.Display
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Sheet.Quote

/-!
# Size estimates by subdivision
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable.Two

open _root_.CategoryTheory CategoryTheory Limits SharedCat Stars
open Common P4 Raw Formal
open scoped Formal.Lengths
open Push Beach

variable {C : Context} {S : Finset Nat.Primes}
variable (D : Sheet C) (M : FRep (GalS ℚ S))

lemma actual_Y (a : Sky C S) : ActualProbe ((coast D M).Y.obj a) := by
  refine subdivision_image (guests C) stage.span (extend D M .b).subdiv (fun t => ?_) a
  obtain ⟨g,_,i,_⟩ := cash D M (Stars.widen stage.valid t)
  have := i t.property
  let e := asIso g
  exact ⟨_,⟨e⟩⟩

lemma thin_mer (a : Sky C S) : Thin ((Impl.mer D M .b).wide.obj a) := by
  refine subdivision_image (flimsyOut C) stage.span (Impl.mer D M .b).subdiv (fun t => ?_) a
  refine (flimsyOut C).essImage.prop_of_iso ((Impl.mer D M .b).iso.app t).symm ?_
  let m := X D M (Stars.widen stage.valid t)
  let p := (desk C).per m
  refine thin_ip (X := (p.M S).b) (flimsy_of_fac ?_)
  intro A f
  obtain ⟨i,u,e⟩ := p.stage_of_probe S (f ≫ (p.M S).ba) ⟨_,rfl⟩
  obtain ⟨g,h⟩ := p.boundedE S i.property.1 i.property.2.allowed
  let v := Wheel.valid (n := .glob S) t
  refine ⟨_,D.finite_E M.ab v i.property.1,u,g,(cancel_mono (p.M S).ba).mp ?_⟩
  erw [Category.assoc, h]
  exact e

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable.Two

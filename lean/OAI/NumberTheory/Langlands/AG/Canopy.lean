module

public import OAI.NumberTheory.Langlands.AG.Wing.Coords.Spar
public import OAI.NumberTheory.Langlands.AG.QIdeal.Stamp.Regular

/-! # Displaying paid coordinates -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.AG
open _root_.CategoryTheory QC Space
variable {k : Type} [Field k] {X Y : Space k} {G : GD X} {H : GD Y}
  {s : EStamp G} {ι : Type} {A B : CommAlgCat.{0} k}
open Wing QIdeal


structure Canopy (s : EStamp G) (ι : Type) where
  v : ι → s.L.val.sheaf.Sec
  span : ∀ ⦃A⦄ (x : X A), Submodule.span A (Set.range fun i => (v i).eval x) = ⊤

namespace Canopy
variable (d : Canopy s ι)

def pull {f : Y ⟶ X} (m : H.Map G f) : Canopy (s.pull m) ι :=
  ⟨fun i => (d.v i).pull f, fun _ x => d.span (f.app x)⟩

abbrev coords : Coords X ι := ⟨_,_,d.span⟩

abbrev cost (i) := (d.v i).map s.stamp.e

lemma carry (a : Coords X ι) (e : a.L.sheaf ⟶ unit X) (hr : s.stamp.Regular)
    (he : imageIdeal e = s.ideal) :
    ∃ d : Canopy s ι, d.coords.Same a ∧ ∀ i, d.cost i = (a.v i).map e := by
  let t : Stamp X := ⟨a.L,e⟩
  let b := hr.iso (t := t) he
  have span := (surjective_freeLift (fun i => (a.v i).map b.hom)).mp (by
    rw [← freeLift_comp]
    intro A x v
    obtain ⟨u,hu⟩ := (surjective_freeLift _).mpr a.span x (b.inv.app x v)
    exact ⟨u,(congrArg (b.hom.app x) hu).trans (congrArg (·.app x v) b.inv_hom_id)⟩)
  refine ⟨⟨_,span⟩, Coords.Same.symm ⟨b,fun _ => rfl⟩,
    fun i => ((a.v i).map_comp b.hom _).symm.trans ?_⟩
  exact congrArg (fun g => (a.v i).map g) (hr.iso_hom (t := t) he)

abbrev spar [Finite ι] : s.beam.val ⟶ mast X ι := d.coords.spar

lemma paid [Finite ι] (x : X A) (i) :
    d.spar.app x (s.ticket.eval x) i = (d.cost i).eval x := rfl


variable (d' : Canopy s (Option ι)) [Finite ι]

abbrev east : s.beam.val ⟶ mast X ι :=
  d'.spar ≫ sumLift (fun i => sumProj _ (some i))

abbrev north : s.beam.val ⟶ unit X := d'.spar ≫ sumProj _ none

end OAI.NumberTheory.Langlands.AG.Canopy

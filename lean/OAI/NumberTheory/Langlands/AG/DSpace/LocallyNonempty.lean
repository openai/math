module

public import OAI.NumberTheory.Langlands.AG.DSpace
public import OAI.NumberTheory.Langlands.AG.ZariskiDefs
import OAI.NumberTheory.Langlands.AG.SpaceNear

/-!
# Locally nonempty dependent spaces

These are the auxiliary choices which exist locally at each point:
for example a frame of a line. See descent files for criteria to
construct sections, morphisms etc. using such choices.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section
namespace OAI.NumberTheory.Langlands.AG

namespace DSpace

variable {k : Type} [CommRing k] {X Y : Space k} {D E : DSpace X}
  {A : CommAlgCat.{0} k}

/-- Witnesses exist locally on each point. -/
def LocallyNonempty (D : DSpace X) : Prop :=
  ∀ ⦃A⦄ (x : X A), ZLocal A fun φ => Nonempty (D.obj (X.map φ x))

/-- Points admitting a witness. -/
def nonemptySubsp (D : DSpace X) : Subsp X where
  mem x := Nonempty (D.obj x)
  map φ _ := Nonempty.map (D.map φ rfl)

@[simp] lemma mem_nonemptySubsp (D : DSpace X) (x : X A) :
    D.nonemptySubsp.mem x ↔ Nonempty (D.obj x) :=
  .rfl

lemma nonemptySubsp_eq_range (D : DSpace X) :
    D.nonemptySubsp = Subsp.range D.π := by
  ext A x
  constructor
  · rintro ⟨d⟩
    exact ⟨⟨x, d⟩, rfl⟩
  · rintro ⟨⟨_, d⟩, rfl⟩
    exact ⟨d⟩

lemma locallyNonempty_iff_zarSurj :
    D.LocallyNonempty ↔ ZarSurj D.π := by
  rw [ZarSurj, ← nonemptySubsp_eq_range]
  rfl

lemma LocallyNonempty.covering (h : D.LocallyNonempty) :
    D.nonemptySubsp.Covering :=
  h

lemma LocallyNonempty.zarSurj (h : D.LocallyNonempty) :
    ZarSurj D.π :=
  locallyNonempty_iff_zarSurj.mp h

lemma LocallyNonempty.nonempty (h : D.LocallyNonempty) (x : X A)
    [IsLocalRing A] : Nonempty (D.obj x) := by
  simpa only [X.map_id] using (h x).localRing

lemma LocallyNonempty.pull (h : D.LocallyNonempty) (f : Y ⟶ X) :
    (D.pull f).LocallyNonempty := by
  intro A y
  refine (h (f.app y)).mono fun φ e => ?_
  rw [← f.naturality] at e
  exact e

/-- Pair. -/
@[simps]
def pair (D E : DSpace X) : DSpace X where
  obj x := D.obj x × E.obj x
  map φ h := Prod.map (D.map φ h) (E.map φ h)
  map_id _ _ := Prod.ext (D.map_id _ _) (E.map_id _ _)
  map_map _ _ _ _ _ := Prod.ext (D.map_map ..) (E.map_map ..)

lemma LocallyNonempty.pair (h : D.LocallyNonempty) (h' : E.LocallyNonempty) :
    (D.pair E).LocallyNonempty := by
  intro A x
  refine ((h x).and (h' x)).mono ?_
  rintro B φ ⟨⟨d⟩, ⟨e⟩⟩
  exact ⟨⟨d, e⟩⟩

lemma LocallyNonempty.pi {ι : Type} [Finite ι] {F : ι → DSpace X}
    (h : ∀ i, (F i).LocallyNonempty) : (pi F).LocallyNonempty :=
  fun _ x => (ZLocal.all (fun i => h i x)).mono fun _ v => ⟨fun i => (v i).some⟩

end DSpace
end OAI.NumberTheory.Langlands.AG

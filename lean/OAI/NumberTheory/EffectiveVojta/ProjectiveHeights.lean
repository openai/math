module

public import OAI.NumberTheory.EffectiveVojta.HeightRecipes
public import OAI.NumberTheory.EffectiveVojta.PresentingProjectiveMaps
import OAI.NumberTheory.EffectiveVojta.InterpretingHeights
import OAI.NumberTheory.Transcendence.Geo.Proj.VectorLine

/-!
# Projective interpretation of heights

The generating sections determine a unique map to projective space by
their values on points over local rings. Local tuples defining this map
give a recipe for the height.
-/

public section
noncomputable section

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Vojta OAI.NumberTheory.Vojta.Comparison
open PSpace (Rep)

namespace OAI.NumberTheory.EffectiveVojta

variable {Y : Scheme.{0}}

namespace Generator
variable (G : Generator Y)

/-- The morphism defined by the generating sections. -/
@[expose] def Defines (j : Y ⟶ PSpace (Fin G.n)) : Prop :=
  ∀ {R : Type} [CommRing R] [IsLocalRing R] (y : Y.pt R) (v),
    Rep (j.pt y) v ↔ List.ofFn v ∈ G.valueLists y

theorem existsUnique_defines : ∃! j, G.Defines j := by
  obtain ⟨L, ⟨e⟩⟩ := isLine_iff_exists_representation.mp G.line
  obtain ⟨j, hj⟩ := PSpace.exists_hom (G.generates e)
  have h : G.Defines j := by
    intro R _ _ y v
    rw [G.valueLists_eq e]
    constructor
    · intro hv
      obtain ⟨u, rfl⟩ := (hj.rep y).exists_unit_smul hv
      exact ⟨u, rfl⟩
    · rintro ⟨u, hu⟩
      rw [List.ofFn_injective hu]
      exact (hj.rep y).unit_smul u
  refine ⟨j, h, fun k hk => ?_⟩
  exact k.ext_ptOs j fun y =>
    let rep := hj.rep (Y.ptOs y)
    ((hk _ _).mpr ((h _ _).mp rep)).unique rep

def map : Y ⟶ PSpace (Fin G.n) :=
  G.existsUnique_defines.exists.choose

theorem defines : G.Defines G.map :=
  G.existsUnique_defines.exists.choose_spec

/-- Height is the projective height of the image. -/
theorem height_image {F : Type} [Field F] [CharZero F] [Algebra.IsAlgebraic ℚ F]
    {y : Y.pt F} {v} (h : Rep (G.map.pt y) v) :
    G.height y = OAI.NumberTheory.Transcendence.Arith.projectiveHeight v :=
  (G.coordHeight_eq y ((G.defines _ _).mp h)).symm.trans (coordHeight_ofFn _)

end Generator

variable {K : Type} [Field K] {ρ : Y ⟶ Sp K}
variable {L : Y.Modules} (P : Presentation L)

/-- Local tuples encode a generating list. -/
theorem LocalLaws.realizes {a : Patch ρ} {α : K} {G : Generator Y} {r : Recipe}
    (h : LocalLaws a α G.map (Equiv.refl _) r) :
    G.Realizes (𝟙 Y) a α r := by
  intro F _ _ y
  rw [Scheme.pt.pt_id]
  intro hy hx
  have hv := h.eval y hx
  rw [hy, Sp.toRingHom_pt] at hv
  refine ⟨hv.1, fun v h => ?_⟩
  obtain ⟨u, hu, rfl⟩ := hv.2 h
  exact (G.defines y u).mp hu

namespace Presentation

/-- Literal height presentation: local tuples in recipe syntax. -/
@[expose] def Local (a : Patch ρ) (α : K) (c : HeightCode) : Prop :=
  LocalLaws a α P.pos.map (Equiv.refl _) c.1 ∧ LocalLaws a α P.neg.map (Equiv.refl _) c.2

theorem exists_local [NumberField K] (a : Patch ρ) {α : K} {q : Coeff}
    (hα : q.Represents α) :
    ∃ c, P.Local a α c := by
  obtain ⟨r, h⟩ := exists_localLaws a hα P.pos.map (Equiv.refl _)
  obtain ⟨r', h'⟩ := exists_localLaws a hα P.neg.map (Equiv.refl _)
  exact ⟨(r, r'), h, h'⟩

theorem Local.realizes {P : Presentation L} {a : Patch ρ} {α : K} {c : HeightCode}
    (h : P.Local a α c) :
    P.Realizes (𝟙 Y) a α c :=
  ⟨h.1.realizes, h.2.realizes⟩

end Presentation

end OAI.NumberTheory.EffectiveVojta

module
public import OAI.NumberTheory.Transcendence.Geo.Proj.Ample
public import OAI.NumberTheory.Transcendence.Geo.Point.Basic
import OAI.NumberTheory.Transcendence.Geo.QC.LineDuality
import OAI.NumberTheory.Transcendence.Geo.QC.SectionsBC
import OAI.NumberTheory.Transcendence.Geo.Proj.LineBC
import OAI.NumberTheory.Transcendence.Geo.Proj.TwistQC

open _root_.AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Transcendence.LineBundle

variable {X Y : Scheme.{0}} {k K : Type} [Field k] [Field K]
  {f : X ⟶ Sp k} {g : Y ⟶ Sp K} {p : Y ⟶ X}

public lemma globallyGenerated_of_baseChange [CompactSpace X] [QuasiSeparatedSpace X]
    {b : Sp K ⟶ Sp k} (sq : IsPullback p g f b)
    {L : X.Line} (gen : (p.lineMap L).GloballyGenerated) :
    L.GloballyGenerated := by
  have : Surjective p := MorphismProperty.of_isPullback sq.flip
    (show Surjective b from ⟨fun _ => ⟨default, Subsingleton.elim _ _⟩⟩)
  let M := p.map𝒪.lineMap L
  let := Module.compHom L.toMod.Sections f.spSections
  let := Module.compHom M.toMod.Sections g.spSections
  rw [← Sp.map_pre b] at sq
  let u := p.map𝒪.mapLine L
  have bc : IsBC (Sp.pre b) u.sections := u.isBC_sections_flat sq
    (.of_isField (Field.toIsField k) _) L.qc (p.map𝒪.isBC_mapLine L)
  intro x
  obtain ⟨y, rfl⟩ := p.surjective x
  by_contra! h
  let m := IsLocalRing.maximalIdeal (Y.Os y)
  obtain ⟨s, hs, hy⟩ := gen y
  refine (bc.induction (fun t => t y () ∈ m) ?_
    (fun _ _ a b => m.add_mem a b) (M.sectionOfReg s hs)) hy
  intro c t
  have v : (u.sections t) y () ∈ m :=
    mt (isUnit_map_iff (p.mapOs y) _).mp (h _ (L.reg_sections t))
  exact m.mul_mem_left _ v

end OAI.NumberTheory.Transcendence.LineBundle

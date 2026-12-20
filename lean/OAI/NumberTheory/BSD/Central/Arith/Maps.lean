module

public import OAI.NumberTheory.BSD.Central.Arith.Ext
public import OAI.NumberTheory.BSD.Central.Arith.Transport
public import OAI.NumberTheory.BSD.C03.Coord.Local
public import OAI.NumberTheory.BSD.C03.Coord.More
public import OAI.NumberTheory.BSD.C03.Strong.Form
public import OAI.NumberTheory.BSD.C03.Transport.Form
import OAI.NumberTheory.BSD.Central.Arith.Here
import OAI.NumberTheory.BSD.C03.Coord.Red
import OAI.NumberTheory.BSD.C03.Lit.Regional
import OAI.NumberTheory.BSD.C03.Place.Link

/-!
# Maps on literal coordinates

Extension and transport of arithmetic systems preserve global and local
matrices. Here are some tools, including the proof for local matrices.
-/

public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness Stage Obj

namespace OAI.NumberTheory.BSD
open Lit

namespace AC.Coord

variable {Ω : Amb} {r : Region Ω} {X Y : Space} {f : X.Mat Y}

/-- Clearing denominators away from the region with a fixed budget
gives uniform intertwining of the local map. -/
private theorem approx_away (t : ℝ) (h : X.grade = Y.grade) (hf : f.LocalCost r 0) :
    ∃ (g : X.Mat Y) (d : Budget Ω) (hd : 0 ≤ d) (hg : g.Cost d),
      g.Good Ω ∧ (∀ w ∈ r, d w = 0) ∧
      ∀ {A : AC} [A.Tensor] (c : A.Coord Ω) [c.HasPlaces],
        ((c.here r).red t).map (c.toTw hd (c.obj Y)).obj ∘ₒ c.lmap r t f =
          ((c.here r).red t).map (c.integral h hg).lift.obj := by
  obtain ⟨g, hg, hg0, he⟩ := approx_localCost t h hf
  obtain ⟨d, hc, hr, hn⟩ := hg.cost_with_local hg0
  have hd : 0 ≤ d := by
    intro w
    by_cases hw : w ∈ r
    · exact (hr w hw).ge
    · exact hn w hw
  refine ⟨g, d, hd, hc, hg, hr, ?_⟩
  intro A _ c _
  exact (c.models_approx hf hg hg0 he).post _ _ rfl

end AC.Coord

namespace ArithSys

variable {r : Region ⊤} {X Y : Space} {f : X.Mat Y}

namespace Ext
variable {S T : ArithSys} (e : S.Ext T)

theorem rel_unitIso :
    (e.coord .unit).relIso e.F.unitLink S.coord.unitIso T.coord.unitIso :=
  ((e.coord _).relIso_iff_fiber _).mpr e.rel_unit

theorem rel_tensIso (X Y : Space) :
    (e.coord (X.tens Y)).relIso ((e.coord X).tens (e.coord Y))
      (S.coord.tensIso X Y) (T.coord.tensIso X Y) :=
  ((e.coord _).relIso_iff_fiber _).mpr (e.rel_tens X Y)

theorem rel_line (d) :
    e.F.relForm e.F.G.unitLink (S.coord.line d) (T.coord.line d) := by
  have := (e.F.relForm_iff_link _ _ _).mpr (e.line d)
  simpa only [AC.Form.bundle_form] using this

theorem rel_scalar {s} (hs : (Space.Mat.scalar .unit s).Good ⊤) :
    e.F.G.unitLink.relHom e.F.G.unitLink (S.coord.scalar s) (T.coord.scalar s) := by
  rw [AC.Coord.scalar_def, AC.Coord.scalar_def]
  exact e.rel_unit.hom.comp ((e.rel_map hs).comp e.rel_unit.symm.hom)

theorem rel_lmap (t : ℝ) (h : X.grade = Y.grade) (hf : f.LocalCost r 0) :
    ((e.coord X).red (e.here r) t).relHom ((e.coord Y).red (e.here r) t)
      (S.coord.lmap r t f) (T.coord.lmap r t f) := by
  obtain ⟨g,d,hd,hc,hg,hr,E⟩ := AC.Coord.approx_away t h hf
  let l := (e.rel_line d).tw (e.coord Y)
  have ha : (e.coord Y).relHom l (S.coord.toTw hd (S.coord.obj Y)) (T.coord.toTw hd (T.coord.obj Y)) :=
    ((e.coord Y).relHom_iff_fiber l).mpr (e.coord Y).fiber.rel_id
  have hb : (e.coord X).relHom l (S.coord.integral h hc).lift (T.coord.integral h hc).lift :=
    ((e.coord X).relHom_iff_fiber l).mpr (e.rel_map hg)
  apply ((e.here r).red_map t ha.obj).cancel_left (T.coord.bijective_red_toTw hd hr t _).1
  rw [E, E]
  exact (e.here r).red_map t hb.obj

theorem rel_lscalar (t : ℝ) {s} (hs : (Space.Mat.scalar .unit s).LocalCost r 0) :
    (e.F.unitLink.red (e.here r) t).relHom (e.F.unitLink.red (e.here r) t)
      (S.coord.lscalar r t s) (T.coord.lscalar r t s) :=
  ((e.here r).red_map t e.rel_unitIso.hom.obj).comp
    ((e.rel_lmap t rfl hs).comp ((e.here r).red_map t e.rel_unitIso.symm.hom.obj))

end Ext

namespace Transport
variable {ι : Type*} {u : Ultrafilter ι} {S : ι → ArithSys} {T : ArithSys} (e : Transport u S T)

theorem rel_unitIso :
    (e.coord .unit).relIso e.F.unit (fun i => (S i).coord.unitIso) T.coord.unitIso :=
  AC.Transport.Link.relIso_iff_fiber.mpr e.rel_unit

theorem rel_tensIso (X Y : Space) :
    (e.coord (X.tens Y)).relIso ((e.coord X).tens (e.coord Y))
      (fun i => (S i).coord.tensIso X Y) (T.coord.tensIso X Y) :=
  AC.Transport.Link.relIso_iff_fiber.mpr (e.rel_tens X Y)

theorem rel_line (d) :
    e.F.relForm e.F.G.unitLink (fun i => (S i).coord.line d) (T.coord.line d) :=
  e.line d

theorem rel_scalar {s} (hs : (Space.Mat.scalar .unit s).Good ⊤) :
    e.F.G.unitLink.relHom e.F.G.unitLink (fun i => (S i).coord.scalar s) (T.coord.scalar s) := by
  simp only [AC.Coord.scalar_def]
  exact e.rel_unit.hom.comp ((e.rel_map hs).comp e.rel_unit.symm.hom)

theorem rel_lmap (t : ℝ) (h : X.grade = Y.grade) (hf : f.LocalCost r 0) :
    ((e.coord X).red (e.here r) t).relHom ((e.coord Y).red (e.here r) t)
      (fun i => (S i).coord.lmap r t f) (T.coord.lmap r t f) := by
  obtain ⟨g,d,hd,hc,hg,hr,E⟩ := AC.Coord.approx_away t h hf
  let l := (e.coord Y).twForm (e.rel_line d)
  have ha : (e.coord Y).relHom l (fun i => (S i).coord.toTw hd ((S i).coord.obj Y))
      (T.coord.toTw hd (T.coord.obj Y)) :=
    AC.Transport.Link.relHom_iff_fiber.mpr (e.coord Y).fiber.rel_id
  have hb : (e.coord X).relHom l (fun i => ((S i).coord.integral h hc).lift)
      (T.coord.integral h hc).lift :=
    AC.Transport.Link.relHom_iff_fiber.mpr (e.rel_map hg)
  apply (ha.red (e.here r) t).of_comp_injective (T.coord.bijective_red_toTw hd hr t _).1
  simp only [E]
  exact hb.red (e.here r) t

theorem rel_lscalar (t : ℝ) {s} (hs : (Space.Mat.scalar .unit s).LocalCost r 0) :
    (e.F.unit.red (e.here r) t).relHom (e.F.unit.red (e.here r) t)
      (fun i => (S i).coord.lscalar r t s) (T.coord.lscalar r t s) :=
  (e.rel_unitIso.hom.red (e.here r) t).comp
    ((e.rel_lmap t rfl hs).comp (e.rel_unitIso.symm.hom.red (e.here r) t))

end Transport

end ArithSys

end OAI.NumberTheory.BSD

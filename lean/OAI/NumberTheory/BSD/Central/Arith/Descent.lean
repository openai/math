module

public import OAI.NumberTheory.BSD.Central.Arith.Pull
public import OAI.NumberTheory.BSD.C04.LocalEval.Defs
import OAI.NumberTheory.BSD.Central.Arith.Reflection
import OAI.NumberTheory.BSD.Central.Arith.Arithmetic
import OAI.NumberTheory.BSD.Central.Arith.Constructor
import OAI.NumberTheory.BSD.C03.Strong.Equivalence
import OAI.NumberTheory.BSD.C03.Strong.LiftForm
import OAI.NumberTheory.BSD.C03.Form.Close
import OAI.NumberTheory.BSD.C03.Strong.HN
import OAI.NumberTheory.BSD.C03.Lit.Cost
import OAI.NumberTheory.BSD.C03.Coord.Place
import OAI.NumberTheory.BSD.C03.Place.Dense

/-!
# Descent of arithmetic systems

Given equivalence on coherents, we lift the coordinates.
First the lines can all be lifted, because they are close to the unit.
Then lift the bundles and the matrix operations (the latter via their
integrality into a twist). Relations all reflect.

Specialization is automatic for descent into a dense system.

For lifted factorization see `Reflection`.
-/

noncomputable section
open OAI.NumberTheory.ShaFiniteness Stage

namespace OAI.NumberTheory.BSD.AC

open Lit

variable {A B : AC} [A.Tensor] [B.Tensor] {Ω : Amb}

structure Clone (F : A.Strong B) (c : B.Coord Ω) where
  line : Budget Ω → A.Form A.G.unit
  line_rel (d) : F.relForm F.G.unitLink (line d) (c.line d)
  obj : Space → A.Bundle
  link (X) : F.Link (obj X) (c.obj X)
  map {X Y : Space} (f : X.Mat Y) : (obj X).fiber ⟶ₒ (obj Y).fiber
  along {X Y : Space} {f : X.Mat Y} (h : f.Good Ω) :
    (link X).fiber.relHom (link Y).fiber (map f) (c.map f)
  unitIso : obj .unit ≅ᵦ A.unit
  u : (link .unit).fiber.relIso F.G.unitLink unitIso.fiber c.unitIso.fiber
  tensIso (X Y : Space) : obj (X.tens Y) ≅ᵦ obj X ⊗ᵦ obj Y
  t (X Y : Space) :
    (link (X.tens Y)).fiber.relIso ((link X).fiber.tens (link Y).fiber)
      (tensIso X Y).fiber (c.tensIso X Y).fiber

theorem nonempty_clone (F : A.Strong B) [F.C.Full] [F.C.EssSurj] (c : B.Coord Ω) :
    Nonempty (Clone F c) := by
  have hc (d) : B.unit.form.Close (c.line d) := by
    rw [← c.line_zero]
    exact ⟨_, c.line_mono le_sup_left, c.line_mono le_sup_right⟩
  choose line rel using fun d => (Map.relForm.unit (F := F.toMap)).lift_close (hc d)
  choose obj l using fun X => F.exists_bundle (c.obj X)
  let link X := Classical.choice (l X)
  have arrows (X Y : Space) (f : X.Mat Y) :
      ∃ g, f.Good Ω → (link X).fiber.relHom (link Y).fiber g (c.map f) := by
    by_cases h : f.Good Ω
    · obtain ⟨e,d,h⟩ := h
      obtain ⟨a,ha⟩ := (link X).exists_relHom ((rel d).tw (link Y)) (c.integral e h).lift
      exact ⟨a.fiber, fun _ => ha.fiber⟩
    · exact ⟨0, fun hf => (h hf).elim⟩
  choose g along using arrows
  obtain ⟨i,u⟩ := (link .unit).exists_relIso F.unitLink c.unitIso
  choose j t using fun X Y => (link _).exists_relIso ((link X).tens (link Y)) (c.tensIso X Y)
  exact ⟨⟨line, rel, obj, link, g _ _, along _ _ _, i, u.fiber, j, fun X Y => (t X Y).fiber⟩⟩

variable {F : A.Strong B} [F.C.Full] {c : B.Coord Ω}

def Clone.coord (Q : Clone F c) : A.Coord Ω where
  U := c.U
  large := c.large
  line := Q.line
  line_mono _ _ h := ((Q.line_rel _).le_iff (Q.line_rel _)).mp (c.line_mono h)
  line_zero := ((Q.line_rel _).eq_iff .unit).mp c.line_zero
  line_add d e := ((Q.line_rel _).eq_iff ((Q.line_rel d).twist (Q.line_rel e))).mp (c.line_add d e)
  mass_line d := (Q.line_rel d).mass_eq.symm.trans (c.mass_line d)
  line_join {d e} h := by
    obtain ⟨a,b,ha,hb,j⟩ := c.line_join h
    obtain ⟨f,hf⟩ := (Q.line_rel d).link.exists_relHom F.unitLink a
    obtain ⟨g,hg⟩ := (Q.line_rel e).link.exists_relHom F.unitLink b
    exact ⟨f, g, (hf.fiber.eq_iff F.G.unitLink.rel_id).mp ha,
      (hg.fiber.eq_iff F.G.unitLink.rel_id).mp hb,
      ((hf.obj.range.sup hg.obj.range).eq_iff F.C.unitLink.rel_top).mp j⟩
  obj := Q.obj
  neutral X := (Q.link X).neutral_iff.mp (c.neutral X)
  map := Q.map
  integral {X Y f d} h hf :=
    ((Q.link X).integral_iff ((Q.line_rel d).tw (Q.link Y))
      (Q.along (hf.good h))).mp (c.integral h hf)
  len_range h := (Q.along h).range.len.symm.trans (c.len_range h)
  map_one X := ((Q.along .one).eq_iff (Q.link X).fiber.rel_id).mp (c.map_one X)
  map_add h k := ((Q.along (h.add k)).eq_iff ((Q.along h).add (Q.along k))).mp (c.map_add h k)
  map_mul h k := ((Q.along (h.mul k)).eq_iff ((Q.along h).comp (Q.along k))).mp (c.map_mul h k)
  unitIso := Q.unitIso
  tensIso := Q.tensIso
  tens_nat h k := (((Q.t _ _).hom.comp (Q.along (h.tens k))).eq_iff
    (((Q.along h).tens (Q.along k)).comp (Q.t _ _).hom)).mp (c.tens_nat h k)
  assoc X Y Z := ((((Q.link X).fiber.rel_id.tens (Q.t Y Z).hom).comp
      ((Q.t _ _).hom.comp (Q.along .assoc))).eq_iff
    (((Q.link X).fiber.rel_assoc (Q.link Y).fiber (Q.link Z).fiber).hom.comp
      (((Q.t X Y).hom.tens (Q.link Z).fiber.rel_id).comp (Q.t _ _).hom))).mp (c.assoc X Y Z)
  braid X Y := (((Q.t _ _).hom.comp (Q.along .braid)).eq_iff
    (((Q.link X).fiber.rel_braid (Q.link Y).fiber).hom.comp (Q.t _ _).hom)).mp (c.braid X Y)
  unitLeft X := ((Q.along .unitLeft).eq_iff
    ((Q.link X).fiber.rel_unitLeft.hom.comp
      ((Q.u.hom.tens (Q.link X).fiber.rel_id).comp (Q.t _ _).hom))).mp (c.unitLeft X)
  unitRight X := ((Q.along .unitRight).eq_iff
    ((Q.link X).fiber.rel_unitRight.hom.comp
      (((Q.link X).fiber.rel_id.tens Q.u.hom).comp (Q.t _ _).hom))).mp (c.unitRight X)

end OAI.NumberTheory.BSD.AC

namespace OAI.NumberTheory.BSD.ArithSys

private theorem lift [AC.BarePlace.EvalGap] (T : ArithSys) {A : AC} [A.Tensor] [A.Ambient]
    [A.Ntensor] [A.Scalable] [A.Dense] (F : A.Strong T.A) [F.C.Full] [F.C.EssSurj] :
    ∃ d : A.Arithmetic, Nonempty (ExtData d.sys T F) := by
  obtain ⟨Q⟩ := AC.nonempty_clone F T.coord
  let := Q.coord.hasPlaces
  let d := Q.coord.arithmetic (fun p => (Q.coord.place p).toPlace.data)
  obtain ⟨D,_⟩ := ExtData.exists_of_coordinates (S := d.sys) (T := T) (F := F)
    rfl Q.link Q.along Q.u Q.t Q.line_rel (fun _ => F.placeLink_of_dense F.degree)
  exact ⟨d, ⟨D⟩⟩

public theorem pull_of_eval [AC.BarePlace.EvalGap] : Pull where
  exists_pull := @lift _
  exists_factor := @Ext.reflect_factor

end OAI.NumberTheory.BSD.ArithSys

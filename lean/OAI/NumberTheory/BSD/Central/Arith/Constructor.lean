module

public import OAI.NumberTheory.BSD.Central.Arith.Diag
import OAI.NumberTheory.BSD.Central.Arith.Here
import OAI.NumberTheory.BSD.Central.Arith.TransportSector
import OAI.NumberTheory.BSD.Central.Arith.Scalars
import OAI.NumberTheory.BSD.C03.Transport.PlaceOps
import OAI.NumberTheory.BSD.C03.Coord.Place
import OAI.NumberTheory.BSD.C03.Transport.PlaceLift
import OAI.NumberTheory.BSD.C03.Place.Line

/-!
# Constructors for extension and transport

Only supply line compatibility, coordinate compatibility (ultrafilter,
spaces with matrix action, tensor and unit), and rational specialization
compatibility. Bare place compatibility follows from the lines,
spot compatibility by projection, linearity from the matrices.

Also includes tools for monoidal bare places with transport.
-/

public section
open OAI.NumberTheory.ShaFiniteness Stage Filter

namespace OAI.NumberTheory.BSD

namespace AC

section

variable {B : AC} [B.Tensor] (v w : B.BarePlace)

theorem BarePlace.ext_of_lines [v.IsMonoidal] [w.IsMonoidal]
    (h : ∀ t, v.line t = w.line t) : v = w := by
  have hn : v.n = w.n := by simpa using congrArg Form.mass (h 1)
  have hs : @ShiftDatum.shift _ v.toShiftDatum = @ShiftDatum.shift _ w.toShiftDatum := by
    funext t X M
    rw [v.shift_eq, w.shift_eq, h]
  rcases v with ⟨⟨⟩,_⟩
  rcases w with ⟨⟨⟩,_⟩
  cases hn
  cases hs
  rfl

end

namespace Transport

variable {ι : Type*} {u : Ultrafilter ι} {A : ι → AC} {B : AC}
  [∀ i, (A i).Tensor] [B.Tensor] {P : Transport u A B}

theorem relForm.of_eq_eventually {X x} {g : P.G.Link X x} {F F' f}
    (h : P.relForm g F f) (e : ∀ᶠ i in (u : Filter ι), F i = F' i) :
    P.relForm g F' f := by
  have h' : UI u (fun i => (F' i).bundle) :=
    h.link.ui.congr (e.mono fun _ => congrArg Form.bundle)
  obtain ⟨f', hf'⟩ := P.has_form g h'
  have : f = f' :=
    le_antisymm (h.le_eventually hf' (e.mono fun _ => Eq.le)) (hf'.le_eventually h (e.mono fun _ => Eq.ge))
  rwa [this]

variable {v : ∀ i, (A i).BarePlace} {w w' : B.BarePlace}

theorem BarePlaceLink.unique_monoidal [w.IsMonoidal] [w'.IsMonoidal]
    (h : P.BarePlaceLink v w) (h' : P.BarePlaceLink v w') : w = w' :=
  BarePlace.ext_of_lines _ _ fun t => (h.rel_line t).unique (h'.rel_line t)

end Transport
end AC

namespace ArithSys
open Lit

theorem TransportData.exists_of_coordinates
    {ι : Type*} {u : Ultrafilter ι} {S : ι → ArithSys} {T : ArithSys}
    {F : AC.Transport u (fun i => (S i).A) T.A}
    (u_eq : T.coord.U = u.bind (fun i => (S i).coord.U))
    (coord : ∀ X, F.Link (fun i => (S i).coord.obj X) (T.coord.obj X))
    (rel_map : ∀ {X Y : Space} {f : X.Mat Y} (_hf : f.Good ⊤),
      (coord X).fiber.relHom (coord Y).fiber (fun i => (S i).coord.map f) (T.coord.map f))
    (rel_unit : (coord .unit).fiber.relIso F.G.unitLink
      (fun i => (S i).coord.unitIso.fiber) T.coord.unitIso.fiber)
    (rel_tens : ∀ X Y : Space,
      (coord (X.tens Y)).fiber.relIso ((coord X).fiber.tens (coord Y).fiber)
        (fun i => ((S i).coord.tensIso X Y).fiber) (T.coord.tensIso X Y).fiber)
    (line : ∀ d, F.relForm F.G.unitLink (fun i => (S i).coord.line d) (T.coord.line d))
    (rat : ∀ p, F.BarePlaceLink (fun i => (S i).rat p) (T.rat p) →
      F.PlaceLink (fun i => (S i).rat p) (T.rat p)) :
    ∃ d : TransportData S T F, d.coord = coord := by
  have here (r) : F.BarePlaceLink (fun i => (S i).coord.here r) (T.coord.here r) := by
    apply AC.Transport.barePlaceLink_of_line
    intro t
    simp only [AC.Coord.line_here]
    exact line _
  have rat' (p) := rat p (here _)
  refine ⟨⟨u_eq, coord, rel_map, rel_unit, rel_tens, line, here, rat', ?_, ?_⟩, rfl⟩
  · intro K _ p v
    exact (rat' p).of_projects (.of_forall fun i => (S i).projects v)
      (T.projects v) (here _)
  apply AC.Transport.Linear.of_G_unit
  intro r
  apply F.G.unitLink.rel_scalar_of_iso (l := (coord .unit).fiber) _
    (fun i => (S i).coord.unitIso.fiber)
  simpa only [map_scalar] using rel_map (AC.Coord.good_alg r .unit)

theorem TransportData.extData_coord
    {S T : ArithSys} {F : S.A.Strong T.A}
    (d : TransportData (fun _ => S) T F.transport) (X) :
    d.extData.coord X = (d.coord X).desingle :=
  (F.accompanies_compat (d.coord X).desingle).right_eq

theorem ExtData.exists_of_coordinates
    {S T : ArithSys} {F : S.A.Strong T.A}
    (u_eq : T.coord.U = S.coord.U)
    (coord : ∀ X, F.Link (S.coord.obj X) (T.coord.obj X))
    (rel_map : ∀ {X Y : Space} {f : X.Mat Y} (_hf : f.Good ⊤),
      (coord X).fiber.relHom (coord Y).fiber (S.coord.map f) (T.coord.map f))
    (rel_unit : (coord .unit).fiber.relIso F.G.unitLink S.coord.unitIso.fiber T.coord.unitIso.fiber)
    (rel_tens : ∀ X Y : Space,
      (coord (X.tens Y)).fiber.relIso ((coord X).fiber.tens (coord Y).fiber)
        (S.coord.tensIso X Y).fiber (T.coord.tensIso X Y).fiber)
    (line : ∀ d, F.relForm F.G.unitLink (S.coord.line d) (T.coord.line d))
    (rat : ∀ p, F.BarePlaceLink (S.rat p) (T.rat p) → F.PlaceLink (S.rat p) (T.rat p)) :
    ∃ d : ExtData S T F, d.coord = coord := by
  obtain ⟨d,hd⟩ := TransportData.exists_of_coordinates (S := fun _ => S) (T := T) (F := F.transport)
    (u_eq.trans (Transport.bind_const _ _).symm)
    (fun X => (coord X).single)
    (fun h => rel_map h) rel_unit (fun X Y => rel_tens X Y) (fun d => (line d).single)
    (fun p h => (rat p ((F.transport_barePlaceLink _ _).mp h)).single)
  refine ⟨d.extData, funext fun X => ?_⟩
  rw [TransportData.extData_coord, hd]
  rfl

end ArithSys
end OAI.NumberTheory.BSD

module

public import OAI.NumberTheory.BSD.C12.Align
public import OAI.NumberTheory.BSD.C12.Diag.Spec
public import OAI.NumberTheory.BSD.C03.Strong.Accompanies
public import OAI.NumberTheory.BSD.C03.Strong.Ops
public import OAI.NumberTheory.BSD.Cat.Neutral.Strong

/-!
# Constant decoration of transported probes

Probes over the starting deck can be viewed in the limit by the diagonal
strong extension. Their componentwise lifts give trivial-through-rotations
diagrams there.
-/

public section
noncomputable section

open OAI.NumberTheory.RankCircuits.EC OAI.NumberTheory.ShaFiniteness Stage

namespace OAI.NumberTheory.BSD.Deck.Screen

open AC

variable {G : PhaseGroup} {D : Deck G} {I : Type} (s : D.Screen I)
  [DiagramAPI]

variable (F : Strong D.A s.B) (d : s.tr.Accompanies F (fun _ => .id D.A))
include d

/-- A neutral family on the diagonal, flagged by its componentwise lifts. -/
theorem flag_of_link (f : Facet) {S : LexChart} {L : LexMod S D.A.N} {M : LexMod S s.B.N}
    (l : LexMod.Link F.N L M) :
    Nonempty (s.Flag f (BLex.ofNeutral M)) := by
  let id (U : S.Obj) (_ : I) := Map.Link.id (D.A.nb (L.obj U))
  let r (U : S.Obj) := F.nbLink (l.link U)
  let m (U : S.Obj) :
      s.tr.Link (fun _ => D.A.nb (L.obj U)) (s.B.nb (M.obj U)) :=
    d.link (id U) (r U)
  have h (U : S.Obj) := s.valid_plain f (m U) (fun _ => D.A.nb_neutral _)
  refine ⟨⟨fun U => (h U).mark, fun z U => (h U).form_rep_mark z, ?_⟩⟩
  intro U V g
  apply ((h U).allows_mark (h V) _).mpr
  let k := D.A.nbMap (L.map U V g)
  exact Rep.Good.obvious (fun _ => k) (fun _ _ => k)
    (fun _ _ => Obj.Pose.Desc.full k.fiber)
    (fun _ => (d.compat_link (id U) (r U)).fiber.relHom
      (d.compat_link (id V) (r V)).fiber
      (fun _ => AddFun.Link.id_rel_map k.fiber)
      (F.nbLink_relHom _ _ (l.rel_mapObj U V g)).fiber)

theorem flagged_of_link {E : Geo} {P : Probes E D.A.N} {P' : Probes E s.B.N}
    (l : P.Link F.N P') :
    s.Flagged P' :=
  fun f t => s.flag_of_link F d f (l t)

end OAI.NumberTheory.BSD.Deck.Screen

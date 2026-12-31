module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Crown.Viewer
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Snapshot

/-!
# Film calibration data
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate

open _root_.CategoryTheory DG
attribute [local irreducible] DGCat.Obj.h DGCat.Obj.post DGCat.instCategoryObj

open LatticeModifications Supply Galley Hall

variable {K : Ac.{0}} [Tensor K] {S : Store.{0}} {I J : Type} {U : UFrame I} {V : UFrame J}
  [Serre.Available.{0}] {x : Brine K S U} {y : Brine K S V} {z : Galley.Bow x} {w : Galley.Bow y}
  {F : Face} {L : Layout S}
variable {r : Derby z w F L}
variable {g : SSP.Gate x.W y.W} {base : J → I} {core : S.Region} {Λ : Type}
  (p : SSP.Prize Λ g base core)
variable [Db.Law] {σ : Type} [Fintype σ] {d : σ → ℕ}

open Camera Replay DG.Brand ArithmeticGeometry.Langlands.Slot
open scoped Ac

variable {G : Sweep.Grid} {L' : Layout S} {b : Dock z F L'} {ap : Aperture z F d}
variable {p}


/-- Pose of a film.

`anchor` is where we want the heart meter.
`lead` is a dressed left push.
`coat` dresses each receipt arrow (it can include a boost).
`cue X` goes from `lead.a` on the wire to the coated receipt source. -/
structure Take (c : Crown p r d) (b : Dock z F L') where
  anchor : r.a.D.Obj
  lead : Passport (guild p) c.cup.venue
  coat : Enh b.D r.a.D
  cue : x.Spool → Brand r.a.D.Obj

namespace Take

variable {c : Crown p r d} (t : Take c b)

/-- Calibration from leading in color to the colored application of the coat. -/
def ripple (X : x.Spool) : Brand c.cup.C.Obj :=
  push t.lead.c (Vat.added p (x.t X)) *
  (vertex (Brine.wearing X) t.lead.blue)⁻¹ * push c.cup.j (t.cue X)

variable (s : Snapshot G b ap)

def Cued : Prop :=
  ∀ X, Fits (t.cue X) (t.lead.a.ob (Brine.wearing X)) (t.coat.ob (s.source X))

lemma rippleFits (h : t.lead.Fits) (e : t.Cued s) (X) :
    Fits (t.ripple X) (t.lead.c.ob ((rainbow p).wearing X))
      (c.cup.j.ob (t.coat.ob (s.source X))) :=
  ((((Vat.addMark p).fits _).push _).trans (h.blue.vertex _).symm).trans ((e X).push _)

end Take

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate

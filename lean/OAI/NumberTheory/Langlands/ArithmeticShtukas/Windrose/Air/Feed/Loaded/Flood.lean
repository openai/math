module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Windrose.Air.Weather
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Tally.Flood

/-!
# Lit on arbitrary apertures
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Windrose.Air

open LatticeModifications Pair Illum Emission Supply DG Aero _root_.CategoryTheory PIT

variable [Serre.Available.{0}] [Db.Law]
    {F : Type} [Field F] [NumberField F]
    {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]

variable {A : Air g K} {e : A.Spool} {M : Type} {w : Coord g}
    {Y X : Galaxy g K} {q p : Pole g K}
    {b : Spark g} {a : Pilot q p} {s : Droit}

set_option backward.isDefEq.lazyProjDelta false

lemma Feed.Loaded.lit [CoreLaw] [GridAPI] {Xf : A.Feed X} (h : Xf.Loaded) (d : A.Drift)
    {v n x z i j} (paid : Trial A.gov v n x z i j) (full : p.Full X v)
    (b : StarFinder A.f mainU x.shape i.data A.mode) (k : Mount e b.focus) (r : Lens b.focus)
    {a : (A.obj x i).Scope} (op : a.Open) (u) :
    Deal.Lit A.bank (k.hall r op) (Xf.wide p v x z i j u) :=
  let day := d.day paid
  Tally.lit day.routes (day.movie b).toPerspective (h.earns paid full Xf.c u b) k r op

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Windrose.Air

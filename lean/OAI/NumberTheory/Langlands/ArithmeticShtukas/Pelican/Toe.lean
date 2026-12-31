module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican.Fold

/-!
# Turning the T sleeve

From the design to its dynamic slot cell; includes the
spectator paid at the static Y meter.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican

set_option backward.isDefEq.lazyProjDelta false

open _root_.CategoryTheory DG LatticeModifications Supply PIT Emission Shuttle Galley Podium

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}] {S : Store} {r : S.Routes}
    {a o : Room K r} {e : Podium.Link a o} {M : Type}

variable {F G H : Face}

variable {g : SSP.Gate a.br.W o.br.W} {u : Arc e g}
    {s : ℕ → ℕ} {d : ℕ} {x y : Panel} [GeneralizedBooleanAlgebra M]

variable {c : Course M s d x y} {p : Camp c a}

open Probe DG.Brand
open scoped Fuel
variable [Db.Law]

variable [Fuel] [S.Pulls] [a.U.CI] [o.U.CI]
variable {δ : ℝ} {t : Tour c u}


open scoped Ac

abbrev Address.toe (v : Address a.bow F G (joint r)) (i : smallCell a F) :
    Bill.Cell a F :=
  ⟨v.weave.word i.y,v.weave.wire i.X⟩

namespace Camp.Good

variable (h : p.Good) (v : c.D.Addressing a) (i : smallCell a x.F)

abbrev toe := v.1.toe i

abbrev dynT : Bill.Cell a x.F :=
  ⟨(toe v i).y,(toe v i).X ⊗ₒ h.static v⟩

abbrev moveT {i j} (f : a.bow.Arrow x.F (small r) i j) :
    a.bow.Arrow x.F (big r) (h.dynT v i) (h.dynT v j) :=
  (h.bunk v).turn (v.1.weave.turn f)

abbrev hitch := sig ((h.woven v.1).grip i.y i.X)
abbrev tuck := sig ((h.laid v).grip (toe v i).y (toe v i).X)

abbrev capT : Brand (home a x.F).Obj :=
  push v.1.send (h.fold i) * h.hitch v i

abbrev cuffT : Brand (home a x.F).Obj :=
  push (h.fast v) (h.capT v i) * h.tuck v i

omit [Db.Law]

lemma capT_fits :
    Fits (h.capT v i) (v.1.send.ob (p.deflate.ob (largeVert i))) (Bill.carrier (toe v i)) :=
  ((h.fold_ok i).push _).trans (Brand.fits _)

lemma cuffT_fits :
    Fits (h.cuffT v i) ((h.designT v).ob (largeVert i)) (Bill.carrier (h.dynT v i)) :=
  ((h.capT_fits v i).push _).trans (Brand.fits _)

lemma cuffT_edge {i j} (f : a.bow.Arrow x.F (small r) i j) :
    Across (h.cuffT v i) (h.cuffT v j)
      ((h.designT v).h.map ((subStand a x.F).pass f)) ((arena a x.F).send (h.moveT v f)) := by
  rw [designT, DGCat.Obj.comp_h_map, DGCat.Obj.comp_h_map]
  refine Across.trans ((Across.trans (k := (arena a x.F).send (v.1.weave.turn f))
    ((h.fold_turns f).push _) ?_).push _) ?_
  · exact (across _ _).mpr ((h.woven v.1).turns f)
  · exact (across _ _).mpr ((h.laid v).turns _)

end Camp.Good
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican

module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican.Bill
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican.Sales
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley.WinchCost

/-! Season pass on tickets -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican

set_option backward.isDefEq.lazyProjDelta false

open _root_.CategoryTheory DG LatticeModifications Supply PIT Emission Shuttle Galley Podium

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}] {S : Store} {r : S.Routes}
    {a o : Room K r} {e : Podium.Link a o} {M : Type}

variable {F G H : Face}


omit [Serre.Available] in
lemma mb_comp {X Y Z : DGCat.{0}} [Stable X] [Stable Y] [Stable Z]
    {P : Price X.triCat} {Q : Price Y.triCat} {R : Price Z.triCat}
    {f : Enh X Y} {g : Enh Y Z}
    (h : P.MapBounded Q f.h) (k : Q.MapBounded R g.h) :
    P.MapBounded R (g.comp f).h := by
  rw [DGCat.Obj.comp_h]
  exact h.trans k

namespace Bill

open Cache

abbrev Gives (a : Room K r) (F : Face) :=
  (Winch.boost (down r)).Tight (arena a F) (a.dock F (cache r))

variable [GeneralizedBooleanAlgebra M]
    {t : Trolley (a.perch F G) M}

lemma Issued.boundedS (h : Issued t) (x : Gives a F) (p) :
    Row.Both Affordable (skuS t p) :=
  let b := h.realizes.boundedS (mem_mid F) (mem_mid G) ((a.perch F G).tX.gen.obj p)
  ⟨mb_comp (x.bounded (mem_mid F)) b.1, mb_comp (x.bounded (mem_mid F)) b.2⟩


lemma Issued.boundedT (h : Issued t) (x : Gives a F) (y : Takes a F) {q} (k : t.HotY q) :
    Row.Both Affordable (skuT t q) :=
  let b := h.realizes.boundedT (mem_mid F) (mem_mid F) q k
  let l := x.bounded (mem_mid F)
  let r := y.bounded (mem_mid F)
  ⟨mb_comp (mb_comp l b.1) r, mb_comp (mb_comp l b.2) r⟩

end Bill
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican

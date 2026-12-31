module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Based
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Saturation
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BundleMap
import OAI.NumberTheory.Langlands.AFBasic

/-! Saturation under based map. -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac

variable {R S : Arith}

namespace AddMap

variable (m : AddMap R S) {X : R.Bundle} (Y : S.Bundle)
  (i : IsoA (m.c X.obj) Y.obj)

theorem fiber_subVia (U : Sb X.obj) :
    Y.fiber (i.hom.push (m.c.sub U)) = ((m.bundle X).map Y i.hom).push (m.g.sub (X.fiber U)) := by
  rw [(m.bundle _).fiber_push]
  congr 1
  rw [← U.range_incl, m.exactC.sub_range,
    Bundle.fiber_range (m.bundle (.of U.obj)), Bundle.fiber_range (.of U.obj),
    m.bundle_map, m.exactG.sub_range]

theorem pull_subVia (U : Sb X.obj) :
    i.hom.pull (i.hom.push (m.c.sub U)) = m.c.sub U :=
  i.hom_isIso.monic.pull_push _

noncomputable def quotMapIsoVia (U : Sb X.obj) :
    IsoA (m.c U.quot) (i.hom.push (m.c.sub U)).quot :=
  (m.exactC.map_epic U.proj_epic).iso
    (i.hom_isIso.epic.seq (i.hom.push (m.c.sub U)).proj_epic) (by
      rw [Mor.ker_seq, Sb.ker_proj, m.pull_subVia Y i, ← m.exactC.sub_ker, Sb.ker_proj])

variable {p : X.Cut}

theorem isSat_subVia {U : Sb X.obj} (h : X.IsSat p U) :
    Y.IsSat (((m.bundle X).map Y i.hom).push (m.g.sub p)) (i.hom.push (m.c.sub U)) :=
  have := h.2
  ⟨by rw [m.fiber_subVia Y i, h.1], .of_iso (m.quotMapIsoVia Y i U).symm⟩

theorem rational_cutVia (hp : X.Rational p) :
    Y.Rational (((m.bundle X).map Y i.hom).push (m.g.sub p)) :=
  ⟨_, (m.isSat_subVia Y i hp.isSat).1⟩

theorem sub_satVia (hp : X.Rational p) :
    i.hom.push (m.c.sub (X.sat p)) = Y.sat (((m.bundle X).map Y i.hom).push (m.g.sub p)) :=
  (m.isSat_subVia Y i hp.isSat).sat_eq.symm

end AddMap

namespace BasedAddMap

variable {C : Ac} {F : AF C R.B} {G : AF C S.B}
    (m : BasedAddMap F G) {X : C}

theorem fiber_sub (U : Sb (F.bundle X).obj) :
    (G.bundle X).fiber (m.sub U) = m.cut ((F.bundle X).fiber U) :=
  m.fiber_subVia _ (m.ciso X) U

theorem pull_sub (U : Sb (F.bundle X).obj) :
    (m.ciso X).hom.pull (m.sub U) = m.c.sub U :=
  (m.ciso X).hom_isIso.monic.pull_push _

noncomputable def quotMapIso (U : Sb (F.bundle X).obj) :
    IsoA (m.c U.quot) (m.sub U).quot :=
  m.quotMapIsoVia _ (m.ciso X) U

variable {p : (F.bundle X).Cut}

theorem isSat_sub {U : Sb (F.bundle X).obj} (h : (F.bundle X).IsSat p U) :
    (G.bundle X).IsSat (m.cut p) (m.sub U) :=
  m.isSat_subVia _ (m.ciso X) h

theorem rational_cut (hp : (F.bundle X).Rational p) :
    (G.bundle X).Rational (m.cut p) :=
  ⟨_, (m.isSat_sub hp.isSat).1⟩

theorem sub_sat (hp : (F.bundle X).Rational p) :
    m.sub ((F.bundle X).sat p) = (G.bundle X).sat (m.cut p) :=
  (m.isSat_sub hp.isSat).sat_eq.symm

end BasedAddMap
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

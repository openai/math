module

public import OAI.NumberTheory.BSD.C06.Decor.IntegralCogen
public import OAI.NumberTheory.BSD.C06.Decor.Base

/-!
# Base criterion: integral and decorated transformations

For exact modules we can propagate integrality (and being allowed for a
decoration) to subquotients, so can detect it on the base alone. Combined
with `Extends` this allows us to construct and recognize decorated
transformations using only a generic-fiber test and diagnostics on the base.
-/

public section

open OAI.NumberTheory.ShaFiniteness Stage

namespace OAI.NumberTheory.BSD
open AG

variable {S : LexChart} {A : AC} {F G : LexMod S A.G}

namespace BLex

namespace Form

variable {m m' : Form A F} {n : Form A G} {t : F.Hom G}
variable (h : S.X.HasLines) (hm : m.Exact)
include h hm

theorem integral_iff_line (L : Line S.X) :
    m.Integral n t ↔ (m.sec L).Integral (n.sec L) (t.on L.vb) :=
  ⟨fun a => a _, (integral_propLaw hm n).of_line t h L⟩

theorem integral_iff_base :
    m.Integral n t ↔ m.base.Integral n.base t.base :=
  integral_iff_line h hm 0

theorem le_iff_line (L : Line S.X) :
    m ≤ m' ↔ m.sec L ≤ m'.sec L :=
  integral_iff_line (t := F.id) h hm L

theorem le_iff_base :
    m ≤ m' ↔ m.base ≤ m'.base :=
  le_iff_line h hm 0

variable (hm' : m'.Exact)
include hm'

theorem ext_line (L : Line S.X) (e : m.sec L = m'.sec L) : m = m' :=
  le_antisymm ((le_iff_line h hm L).mpr e.le) ((le_iff_line h hm' L).mpr e.ge)

theorem ext_base (e : m.base = m'.base) : m = m' :=
  ext_line h hm hm' 0 e

end Form

variable {B C : BLex S A} {t : B.gen.Hom C.gen}
variable (h : S.X.HasLines) (hB : B.Exact)
include h hB

theorem integral_iff_line (L : Line S.X) :
    B.Integral C t ↔ (B.sec L).Integral (C.sec L) (t.on L.vb) := by
  rw [← form_integral, Form.integral_iff_line h (B.form_exact.mpr hB) L]
  exact (B.sec L).form_integral ..

theorem integral_iff_base :
    B.Integral C t ↔ B.base.Integral C.base t.base :=
  integral_iff_line h hB 0

theorem extends_iff (f : B.base ⟶ᵦ C.base) :
    B.gen.Extends C.gen f.fiber ↔ ∃ u : B.Hom C, u.base = f := by
  constructor
  · rintro ⟨t,e⟩
    have hf : B.Integral C t := by
      rw [integral_iff_base h hB, e]
      exact f.integral
    exact ⟨hf.lift, AC.Bundle.Hom.ext_fiber e⟩
  · rintro ⟨u,rfl⟩
    exact u.gen.base_extends

theorem Hom.ext_base {u v : B.Hom C} (e : u.base = v.base) : u = v :=
  ext_gen (LexMod.Hom.ext_base h
    ((B.form_exact.mpr hB).gen) (congrArg AC.Bundle.Hom.fiber e))

end BLex

namespace AC.Decor.Lift

variable {D : A.Decor} [D.Lawful] {d d' : D.Lift F} {e : D.Lift G} {t : F.Hom G}
variable (h : S.X.HasLines)
include h

theorem allows_iff_line (L : Line S.X) :
    d.Allows e t ↔ (d.sec L).Allows (e.sec L) (t.on L.vb) :=
  ⟨fun a => a _, (d.allows_propLaw e).of_line t h L⟩

theorem allows_iff_base :
    d.Allows e t ↔ d.base.Allows e.base t.base :=
  allows_iff_line h 0

theorem le_iff_line (L : Line S.X) :
    d ≤ d' ↔ d.sec L ≤ d'.sec L :=
  allows_iff_line (t := F.id) h L

theorem le_iff_base :
    d ≤ d' ↔ d.base ≤ d'.base :=
  le_iff_line h 0

theorem ext_line (L : Line S.X) (he : d.sec L = d'.sec L) : d = d' :=
  le_antisymm ((le_iff_line h L).mpr he.le) ((le_iff_line h L).mpr he.ge)

theorem ext_base (he : d.base = d'.base) : d = d' :=
  ext_line h 0 he

end AC.Decor.Lift
end OAI.NumberTheory.BSD

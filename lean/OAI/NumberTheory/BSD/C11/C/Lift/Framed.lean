module

public import OAI.NumberTheory.BSD.C11.C.Gauge.Defs
public import OAI.NumberTheory.BSD.C11.C.Lift.Rep
import OAI.NumberTheory.BSD.Cat.Form.ChartOps

/-!
# Gauges compatible with degree structures
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C11.Gauge
open ShaFiniteness Stage AG AuxGeom

variable {ι κ : Type} [Fintype ι] [Fintype κ]
variable {C : Stage} [C.Full] {P : Palette C} {R : P.Domain} {W : C.Obj}
variable (G : Gauge W ι) (A : G.F.Rep R) (b : R.Win W)

structure Framed (D : Chart R.palette) : Prop where
  valid : A.Valid D
  isom (t) : D.Isom (A.sec (taut t)).expr b.expr (G.gauge t)

def QFramed (D : QChart κ R.palette) : Prop :=
  ∀ z, G.Framed A b (D.probe z)

variable {G A b}

namespace Framed
variable {D : Chart R.palette} (h : G.Framed A b D)
include h

lemma base :
    D.Isom A.base.expr b.expr G.gaugeBase := by
  refine Chart.Isom.trans ?_ (h.isom 0)
  suffices hh : ∀ {L M : Line (pow ι).sp} (e : L = M),
      D.Isom (A.sec L).expr (A.sec M).expr (G.lineCastIso e) from hh _
  rintro L _ rfl
  apply Chart.SatMono.isom
  change D.SatMono (A.sec L).expr (A.sec L).expr (G.F.hom (lineCast L L))
  rw [lineCast_refl, LexMod.hom_id]
  exact Chart.satMono_id ..

lemma read (t : ι → Tors) (w : ι → ℤ) (H : Line M.sp) (r : Tors) :
    D.Integral (A.on (testVB t w H)).expr b.expr (G.read t w H r) :=
  (h.isom (walk t w r)).hom.comp (h.valid.integral_hom (readVB t w H r))

end Framed

namespace QFramed
variable {D : QChart κ R.palette} (h : G.QFramed A b D)
include h

lemma valid : A.QValid D := fun z => (h z).valid

lemma scalar (t ht) : G.Framed A b (D.scalar t ht) where
  valid := h.valid.scalar t ht
  isom s := QChart.isom_scalar (fun z => (h z).isom s) t ht

lemma read (t : ι → Tors) (w : ι → ℤ) (H : Line M.sp) (r : Tors) :
    D.Integral (A.on (testVB t w H)).expr b.expr (G.read t w H r) :=
  fun z => (h z).read t w H r

end QFramed
end OAI.NumberTheory.BSD.C11.Gauge

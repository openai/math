module

import OAI.NumberTheory.BSD.Cat.Form.ChartOps
import OAI.NumberTheory.BSD.C11.C.Lift.RepPi
public import OAI.NumberTheory.BSD.C11.C.Gauge.API
public import OAI.NumberTheory.BSD.C11.C.Lift.Framed
public import OAI.NumberTheory.BSD.C06.Lex.Biprod
public import OAI.NumberTheory.BSD.C09.Chart.PiWindow

/-!
# Gauging finite samples
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.C11.Gauge
open ShaFiniteness ShaFiniteness.Stage ShaFiniteness.Stage.Obj AG Palette

variable {C : Stage} {W : C.Obj} {ι J : Type} [Fintype ι] [Fintype J] [DecidableEq J]
  (G : Gauge W ι) (t : J → ι → Tors)

/-- The piecewise gauge at a finite collection. -/
def gaugePi : G.F.on (VB.pi (fun i => (taut (t i)).vb)) ≅ₒ C.copies J W :=
  (G.F.piIso _).trans (Iso.pi (fun i => G.gauge (t i)))

lemma gaugePi_apply (x i) :
    G.gaugePi t x i = G.gauge (t i) (G.F.hom (VB.proj _ i) x) := rfl

lemma gauge_lineCast {u v : ι → Tors} (h : u = v) (x) :
    G.gauge v (G.F.hom (lineCast (taut u) (taut v)) x) = G.gauge u x := by
  subst v
  rw [lineCast_refl, LexMod.hom_id]
  rfl

variable [C.Full] {G} {P : Palette C} {R : P.Domain}
  {A : G.F.Rep R} {b : R.Win W} {D : Chart R.palette}

lemma Framed.gaugePi (h : G.Framed A b D)
    {c : R.Win (C.copies J W)} (hc : D.IsPi c.expr (fun _ => b.expr) (.refl _)) :
    D.Isom (A.on (VB.pi (fun i => (taut (t i)).vb))).expr c.expr (G.gaugePi t) :=
  (h.valid.isPi _).isom_pi hc (fun _ _ => rfl) (fun i => h.isom (t i))

open AuxGeom

lemma Framed.ev [GaugeAPI] (h : G.Framed A b D)
    {H : Line M.sp} {d : ℤ}
    (hH : Deg' H d) (hd : 0 < d) {S : Finset Tors} (hs : d < S.card)
    {c : R.Win (C.copies S W)} (hc : D.IsPi c.expr (fun _ => b.expr) (.refl _))
    (u : ι → Tors) (w : ι → ℤ) :
    D.SatMono (A.on (testVB u w H)).expr c.expr (G.ev u w H S) := by
  classical
  let z (s : S) := walk u w s
  have inj : (VB.Hom.pi (fun s : S => readVB u w H s)).Inj := by
    intro p x y hxy
    rw [VB.Hom.pi_fiber, VB.Hom.pi_fiber, (VB.piFiber _ p).symm.injective.eq_iff] at hxy
    exact GaugeAPI.readVB_joint hH hd hs fun s h => congrFun hxy ⟨s,h⟩
  convert (h.gaugePi z hc).satMono.comp (h.valid.satMono_hom inj) using 1
  ext x
  funext s
  rw [Obj.Hom.comp_apply, Obj.Iso.hom_apply, gaugePi_apply,
      ← LexMod.hom_comp_apply, VB.proj_pi]
  rfl

section
variable {R : (sheets W).Domain} {A : G.F.Rep R}
  {D : ColumnChart W} {h : R ≤ D.chart.domain}

lemma Framed.ev_columns [GaugeAPI]
    (hf : G.Framed A (Window.full R (.one W)) (D.chart.windows h))
    {H : Line M.sp} {d : ℤ}
    (hH : Deg' H d) (hd : 0 < d) {S : Finset Tors} (hs : d < S.card)
    (u : ι → Tors) (w : ι → ℤ) :
    (D.chart.windows h).SatMono (A.on (testVB u w H)).expr
      (Window.full R (.copies W S)).expr (G.ev u w H S) :=
  hf.ev hH hd hs ((D.isPi_copies S).full h) u w

end
end OAI.NumberTheory.BSD.C11.Gauge

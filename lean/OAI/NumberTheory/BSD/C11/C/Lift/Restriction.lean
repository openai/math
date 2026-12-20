module
public import OAI.NumberTheory.BSD.C06.LexCut.QuotStrict
public import OAI.NumberTheory.BSD.C11.C.Lift.Rep
public import OAI.NumberTheory.BSD.C11.Script.QWindows
import OAI.NumberTheory.BSD.Cat.Form.ChartCancel

/-!
# Restricting represented Lex families

Here are the formal constructions to restrict at regular cuts. Under
ambient validity, the subfamily inherits saturated injections; if the
subfamily is exact, the quotient inherits strict surjections. To get
full validity on both one needs more.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.LexMod.Rep

open ShaFiniteness Stage AG

variable {S : LexChart} {G : Stage} {P : Palette G} {R : P.Domain}
  {F : LexMod S G}

section

variable (A : F.Rep R) (X : F.Cut)

def Reg : Prop :=
  ∀ U, (A.obj U).Reg (X.obj U)

def sub (hr : A.Reg X) : X.sub.Rep R where
  obj U := (A.obj U).sub (X.obj U) (hr U)

def quot (hr : A.Reg X) (he : X.Exact) : (X.quotStrict he).Rep R where
  obj U := (A.obj U).quot (X.obj U) (hr U)

@[simp] lemma reg_bot : A.Reg ⊥ := fun U => (A.obj U).reg_bot

@[simp] lemma reg_top : A.Reg ⊤ := fun U => (A.obj U).reg_top

variable {A X}

lemma Reg.vb (hr : A.Reg X) (V : VB S.X) : (A.on V).Reg (X.on V) :=
  hr (.ofVB V)

lemma Reg.sec (hr : A.Reg X) (L) : (A.sec L).Reg (X.sec L) :=
  hr.vb L.vb

lemma reg_comap_incl {Y : F.Cut} (hr : A.Reg Y) (h : X ≤ Y) :
    (A.sub Y hr).Reg (Y.incl.comap X) ↔ A.Reg X := by
  apply forall_congr'
  intro U
  change ((A.obj U).sub (Y.obj U) (hr U)).Reg ((Y.obj U).incl.comap (X.obj U)) ↔ _
  rw [Palette.Window.sub,Palette.Window.mono_reg,Obj.Hom.map_comap,
    Obj.Cut.range_incl, inf_eq_right.mpr (h U)]

end

variable [G.Full] (A : F.Rep R) (X : F.Cut)

section

variable {D : Chart P} (h : R ≤ D.domain) (hr : A.Reg X) (he : X.Exact)

lemma satMono_incl (U) :
    (D.windows h).SatMono ((A.sub X hr).obj U).expr (A.obj U).expr (X.incl.app U) :=
  D.satMono_sub h (A.obj U) (X.obj U) (hr U)

lemma strictEpi_proj (U) :
    (D.windows h).StrictEpi (A.obj U).expr ((A.quot X hr he).obj U).expr
      ((X.projStrict he).app U) :=
  D.strictEpi_quot h (A.obj U) (X.obj U) (hr U)

lemma d_sub (U) :
    (D.window h ((A.sub X hr).obj U)).d ⊤ =
    (D.window h (A.obj U)).d (X.obj U) := by
  have e := (satMono_incl A X h hr U).d_eq
  rw [Cut.incl_app,Obj.Cut.range_incl] at e
  exact e

lemma d_quot (U) :
    (D.window h ((A.quot X hr he).obj U)).d ⊤ =
    (D.window h (A.obj U)).d ⊤ - (D.window h (A.obj U)).d (X.obj U) := by
  rw [eq_sub_iff_add_eq,add_comm]
  have e := (strictEpi_proj A X h hr he U).d_eq
  rw [Cut.projStrict_app,Obj.Cut.ker_proj] at e
  exact e.symm

lemma d_add (U) :
    (D.window h ((A.sub X hr).obj U)).d ⊤ + (D.window h ((A.quot X hr he).obj U)).d ⊤ =
    (D.window h (A.obj U)).d ⊤ := by
  rw [d_sub,d_quot,add_sub_cancel]

end

namespace Valid

variable {D : Chart P} {h : R ≤ D.domain} {A} (ha : A.Valid (D.windows h))
include ha

lemma sub_integral (hr : A.Reg X) (U V : S.Obj) (f : U.vb ⟶ᵥ V.vb) :
    (D.windows h).Integral ((A.sub X hr).obj U).expr ((A.sub X hr).obj V).expr
      (X.sub.map U V f) := by
  apply (satMono_incl A X h hr V).integral_comp.mp
  rw [Hom.naturality]
  exact (ha.integral U V f).comp (satMono_incl A X h hr U).integral

lemma sub_satMono (hr : A.Reg X) (U V : S.Obj) {f : U.vb ⟶ᵥ V.vb} (hf : f.Inj) :
    (D.windows h).SatMono ((A.sub X hr).obj U).expr ((A.sub X hr).obj V).expr
      (X.sub.map U V f) := by
  apply (satMono_incl A X h hr V).satMono_comp.mp
  rw [Hom.naturality]
  exact (ha.satMono U V hf).comp (satMono_incl A X h hr U)

lemma quot_integral (hr : A.Reg X) (he : X.Exact)
    (U V : S.Obj) (f : U.vb ⟶ᵥ V.vb) :
    (D.windows h).Integral ((A.quot X hr he).obj U).expr ((A.quot X hr he).obj V).expr
      ((X.quotStrict he).map U V f) := by
  apply (strictEpi_proj A X h hr he U).integral_comp.mp
  rw [← Hom.naturality]
  exact (strictEpi_proj A X h hr he V).integral.comp (ha.integral U V f)

lemma quot_strictEpi (hr : A.Reg X) (he : X.Exact)
    (U V : S.Obj) {f : U.vb ⟶ᵥ V.vb} (hf : f.Surj) :
    (D.windows h).StrictEpi ((A.quot X hr he).obj U).expr ((A.quot X hr he).obj V).expr
      ((X.quotStrict he).map U V f) := by
  apply (strictEpi_proj A X h hr he U).strictEpi_comp.mp
  rw [← Hom.naturality]
  exact (strictEpi_proj A X h hr he V).comp (ha.strictEpi U V hf)

end Valid

lemma d_comap_incl {D : Chart P} (h : R ≤ D.domain)
    (Y : F.Cut) (hr : A.Reg Y) (hx : X ≤ Y) (U) :
    (D.window h ((A.sub Y hr).obj U)).d ((Y.incl.comap X).obj U) =
    (D.window h (A.obj U)).d (X.obj U) := by
  have e := (satMono_incl A Y h hr U).d_map ((Y.incl.comap X).obj U)
  rw [Hom.comap_obj, Obj.Hom.map_comap, Cut.incl_app, Obj.Cut.range_incl,
    inf_eq_right.mpr (hx U)] at e
  exact e.symm

variable {ι : Type} [Fintype ι] {D : QChart ι P} (h : R ≤ D.domain)
  (hr : A.Reg X) (he : X.Exact)

lemma qd_sub (U) :
    (D.window h ((A.sub X hr).obj U)).d ⊤ = (D.window h (A.obj U)).d (X.obj U) :=
  QHerm.ext_eval fun z => by
    rw [← QDegree.d_probe, ← QDegree.d_probe, QChart.probe_window, QChart.probe_window]
    exact d_sub ..

lemma qd_quot (U) :
    (D.window h ((A.quot X hr he).obj U)).d ⊤ =
    (D.window h (A.obj U)).d ⊤ - (D.window h (A.obj U)).d (X.obj U) :=
  QHerm.ext_eval fun z => by
    simp only [QHerm.eval_sub, ← QDegree.d_probe, QChart.probe_window]
    exact d_quot ..

lemma qd_comap_incl (Y : F.Cut) (hr : A.Reg Y) (hx : X ≤ Y) (U) :
    (D.window h ((A.sub Y hr).obj U)).d ((Y.incl.comap X).obj U) =
    (D.window h (A.obj U)).d (X.obj U) :=
  QHerm.ext_eval fun z => by
    rw [← QDegree.d_probe, ← QDegree.d_probe, QChart.probe_window, QChart.probe_window]
    exact d_comap_incl A X _ Y hr hx U

end OAI.NumberTheory.BSD.LexMod.Rep

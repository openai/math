module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Context.Covers.ChamberArch
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.ThetaSlot
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.RailInk
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.QuotConc

/-!
# Nominal slot screens

In a placement chamber take any slot and paint, restricted to nominal
twists. Such screens inherit transactions, stacks and their compatibilities
by truncation.
-/

@[expose] public noncomputable section

set_option maxHeartbeats 30000

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Context.Covers
open P6 Motion P2 _root_.CategoryTheory CategoryTheory SharedCat _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

variable {C : Context} {k} {G : EdgeKit C.R.W.arch (Cab k)}
variable {s t z : Finset ℝ} {I J : Type} {u : I → ℝ} {v : J → ℝ}
variable {P Q R : Type*} [Category.{0} P] [Preadditive P] [Category.{0} Q] [Preadditive Q]
  [Category.{0} R] [Preadditive R]
variable (h : C.Covers G s)

abbrev ink (h : C.Covers G s) (u : I → ℝ) := h.zone.ink (mag u k)

abbrev screen (p : (h.wx u).Paint P) (x : I × Cab k → Wrd ↥s)
    (ps : List (Cut (h.wx u).T)) : Sh ↥s (NT u s) (Obj P) :=
  (h.tm u).functor ⋙ p.slot x ps

abbrev panel (h : C.Covers G s) (u : I → ℝ) := h.screen (h.ink u)

lemma screenPM (p : (h.wx u).Paint P) {x : (h.wx u).Tray} (hx : x.Blank) :
    IsPMat (nominalRays u s) (h.screen p x.w x.ps) :=
  (h.aligned u).pMat (p.trayPM hx)

lemma panelPM {x : (h.wx u).Tray} (hx : x.Blank) :
    IsPMat (nominalRays u s) (h.panel u x.w x.ps) :=
  h.screenPM _ hx

lemma screenPM_nil (p : (h.wx u).Paint P) {x} (hx : (h.wx u).Valid x) :
    IsPMat (nominalRays u s) (h.screen p x []) :=
  h.screenPM p (.nil hx _)

lemma panelPM_nil {x} (hx : (h.wx u).Valid x) :
    IsPMat (nominalRays u s) (h.panel u x []) :=
  h.screenPM_nil _ hx

abbrev onMap {B : Type*} [Category* B]
    {X Y : Sh ↥s (h.wx u).T B} (f : X ⟶ Y) :=
  Functor.whiskerLeft (h.tm u).functor f

section
variable {A B E : Type*} [Category* A] [Category* B] [Category* E]
  [Abelian A] [Abelian B] [Abelian E]

/-- Truncate any txn compatible with our step. -/
abbrev onStep {X : Sh ↥s (h.wx u).T A} {Y : Sh ↥s (h.wx v).T B} {F : A ⥤ B}
    (r : J → I) (hr : Lin v (u ∘ r)) (S : Txn F (h.step r hr).tm X Y) :=
  S.trunc (h.tm u) (h.tm v) (reindexNT s r hr) (h.step_tm r hr)

/-- Truncate any stack compatible with our split. -/
abbrev onJoin (hz : C.Covers G z) (d : SplitZone s t z)
    {X : Sh ↥s ((hz.left d).wx u).T A} {Y : Sh ↥t ((hz.right d).wx u).T B}
    {Z : Sh ↥z (hz.wx u).T E} {μ : BiAdd A B E}
    (S : Stack μ (hz.join d u) X Y Z) :=
  S.trunc ((hz.left d).tm u) ((hz.right d).tm u) (hz.tm u)
    (d.stackNT u) (hz.join_tm d)
end

abbrev inkAlong (r : J → I) (hr : Lin v (u ∘ r)) :
    (h.ink u).Along (h.ink v) (h.step r hr) (C.exactPull s (rowLin k r hr)) :=
  h.zone.inkAlong _

abbrev panelTxn (r : J → I) (hr : Lin v (u ∘ r))
    {x : (h.wx u).Tray} {y : (h.wx v).Tray} (hx : x.Blank) (hy : y.Blank)
    (e : (h.step r hr).MatchTray x y) :
    Txn (Obj.change (C.exactPull s (rowLin k r hr))) (reindexNT s r hr)
      (h.panel u x.w x.ps) (h.panel v y.w y.ps) :=
  h.onStep r hr ((h.inkAlong r hr).txn hx hy e)

abbrev inkPair (hz : C.Covers G z) (d : SplitZone s t z) (u : I → ℝ) :
    WX.Paint.Pair (hz.limbL d u) (hz.limbR d u)
      ((hz.left d).ink u) ((hz.right d).ink u) (hz.ink u)
      (hz.zone.exactTensor d (mag u k)) :=
  hz.zone.inkPair d (mag u k)

abbrev panelStack (hz : C.Covers G z) (d : SplitZone s t z)
    {x : ((hz.left d).wx u).Tray} {y : ((hz.right d).wx u).Tray} {w : (hz.wx u).Tray}
    (e : WX.Limb.QWeft (hz.limbL d u) (hz.limbR d u) (.clear _) x y w) :
    Stack (hz.zone.exactTensor d (mag u k)).day (d.stackNT u)
      ((hz.left d).panel u x.w x.ps) ((hz.right d).panel u y.w y.ps)
      (hz.panel u w.w w.ps) :=
  hz.onJoin d ((hz.inkPair d u).stack e)

open Filter

lemma epi_π (p : (h.wx u).Paint P) {x : (h.wx u).Tray} (hx : x.Blank) :
    ∀ᶠ d in (nominalRays u s).high,
      Epi ((Γmap (h.onMap (QSlot.π (p.pa x.w) x.ps))).app d) :=
  (h.aligned u).high.eventually
    ((p.regular hx).epi_high (p.isPMat hx.valid).conc_high)


end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Context.Covers

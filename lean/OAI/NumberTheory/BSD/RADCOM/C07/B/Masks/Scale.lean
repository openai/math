module
public import OAI.NumberTheory.BSD.RADCOM.C07.B.Masks.Entries
import OAI.NumberTheory.BSD.RADCOM.C04.Wall.StdOps
import OAI.NumberTheory.BSD.RADCOM.Pencil.Cut.BoxQuotmodel
import OAI.NumberTheory.BSD.RADCOM.Pencil.Cut.Place
import OAI.NumberTheory.BSD.RADCOM.Pencil.SoundProduct
import OAI.NumberTheory.BSD.RADCOM.Pencil.SoundAPI
import OAI.NumberTheory.BSD.RADCOM.C06.Euler.Coh
import OAI.NumberTheory.BSD.RADCOM.C06.Euler.Local
import OAI.NumberTheory.BSD.RADCOM.C06.QGram.Basic
import OAI.NumberTheory.BSD.RADCOM.Cat.LocLen.Objects
import OAI.NumberTheory.BSD.RADCOM.C03.Loc.Spec.Basic

/-!
# Specialized Gram of quotients

For a generic flat cut of a sound bundle pen, whose specialization is
also flat, specialized Gram (of quotient, in evaluation length)
is reduction depth times generic rank Gram.

On a model, i.e. ambient bundle pen with generic and local quotient maps
and compatible kernels, EP scales by pointwise length. To see also
Gram scales we need this on product with every fresh test pen.
Indeed such products are models via cylinder cuts: on split widths
the generic cylinder specializes to the local cylinder, and this
determines specialization throughout by stability and flatness.
-/

namespace OAI.NumberTheory.BSD.RADCOM.Pen
open Sheet Eul
variable {T : Tower} {W : Coh} [W.Coords]
  {F L : Pen T W.C} {X : HMat ℕ → W.G.Cut} {G : Pen T W.G}
  {v : W.Place} {d : ℝ} [EvalTheory]

section pointwise

open OAI.NumberTheory.HeckeWeil.AR

lemma epi_len (e : v.Extended) (hd : 0 ≤ d) (ω : v.Ev)
    {A : W.C.Ob} (ha : W.Bundle A) {X : W.G.Cut} (hx : v.Dom A X)
    {g : W.G.Arr} {B} (hg : g :ₒ W.η.ob A ⟶ B) (eg : g.Epi) (kg : g.ker = X)
    {l : W.C.Arr} {C} (hl : l :ₒ v.red d A ⟶ C) (el : l.Epi) (kl : l.ker = v.spec d A X) :
    ω.len.obj C = d * B.rk := by
  apply add_right_cancel (b := d * len X)
  calc
    _ = ω.len.obj (v.red d A) := by
      rw [← ω.len_spec hd hx, ← kl, ← hl.2, ← ω.len.arr_of_epi el, ← hl.1]
      exact ω.len.arr_add_ker l (by rw [hl.1]; exact ω.local_full (v.killed_red hd A).isLocal)
    _ = d * (W.η.ob A).rk := by
      change ω.len _ = _
      rw [← v.spec_full hd ha, ω.len_spec hd (e.dom ⟨ha, le_rfl⟩)]
      rfl
    _ = _ := by rw [← mul_add, ← kg, ← hg.2, ← eg.len_eq, g.len_add_ker, hg.1]

lemma epi_ep [T.Laws] (e : v.Extended) (hd : 0 ≤ d) (ω : v.Ev)
    (hf : F.Bun) (hg : G.Fine) (hl : L.Fine)
    {a b}
    (g : F.gen.Quotmodel X G a)
    (l : (F.red v d).Quotmodel (F.spec v d X) L b) :
    L.ep ω.len.obj = d • G.ep Ob.rk := by
  have supp : L.supp = G.supp := l.supp.symm.trans g.supp
  have sound : L.Sound (fun X => ω.len.Local X.full) :=
    ⟨hl, fun _ h => by
      have h' := l.dom.symm.subset h
      exact ω.local_full ((v.killed_red hd _).isLocal.of_epi (l.on h') (l.epi h'))⟩
  apply sound.ep_eq_of ω.len.additiveOn (by rw [supp]; exact hg.ex.shell_rank.pins.smul _)
  intro A ha
  have h : A ∈ F.dom := l.dom.symm.subset ha
  rw [Poly.smul_apply, hg.ex.ep_rank (g.dom.subset h)]
  exact epi_len e hd ω (hf h) (g.stable.domCut hf e h) (g.on h) (g.epi h) (g.ker h)
    (l.on h) (l.epi h) (l.ker h)

end pointwise

variable [T.Laws] [Laws]
  (e : v.Extended) (hd : 0 ≤ d)
  (hf : F.Sound W.Bundle) (hx : F.gen.Stable X)
  (fg : (F.gen.quot X).Fine) (fl : (F.specQ v d X).Fine)
include e hd hf hx fg fl

lemma epi_ep_prod (ω : v.Ev) {S : Pen T W.C} (hs : S.Sound W.Bundle)
    (dis : Disjoint F.supp S.supp) :
    ((F.specQ v d X).prod S).ep ω.len.obj =
      d • ((F.gen.quot X).prod S.gen).ep Ob.rk := by
  have hs' : S.gen.Fine := hs.fine.pushT W.η
  have rg := fg.ready hs' dis
  have rl := fl.ready_bundle_right hs dis
  have G := rg.fine fg hs'
  have L := rl.fine fl hs.fine

  let H := F.prod S
  have hh : H.Sound W.Bundle := hf.prod_bundle hs dis
  have h : H.Product F S := hf.product_bundle hs dis
  have hg : H.gen.Product F.gen S.gen := h.pushT W.η
  have hl := h.red_left v d

  have dom := hx.domCut hf.all e
  have g := hg.cylR_quot rg.product hf.domain hs.domain (hh.fine.pushT W.η).ex G.ex hx
  have l := hl.cylR_quot rl.product hf.domain hs.domain (hh.ex.red v d hh.all) L.ex
    (hx.spec dom hd)
  refine epi_ep e hd ω hh.all G L g.toQuotmodel (l.toQuotmodel.congr (Set.EqOn.symm ?_))

  -- Cylinder compatibility: suffices on split widths.
  have stb := g.toStable
  refine hl.cut_eq_of_split' hf.domain hs.domain
    (stb.spec (stb.domCut hh.all e) hd) l.toFlatCut ?_
  intro a b ha hb
  rw [l.split ha hb, spec, h.obj ha hb, g.split ha hb]
  exact (dom ha).spec_mul_full hd (hs.all hb)

/-- Base change of quotient Gram from generic rank to evaluation length. -/
public theorem gram_specQ (ω : v.Ev) {Y : Tests T W.N} (hy : Y.Valid) (A : HMat ℕ) :
    (F.specQ v d X).gram Y.c ω.len.obj A =
      d • (F.gen.quot X).gram Y.g Ob.rk A := by
  refine Eul.gram_smul ?_ A
  intro s hs
  exact epi_ep_prod e hd hf hx fg fl ω
    ⟨hy.valid_c.fine hs.batch, fun _ _ => (Y.neutral s _).bundle⟩ (hy.valid_c.disjoint hs)

end OAI.NumberTheory.BSD.RADCOM.Pen

/-! ## Local calibration -/

namespace OAI.NumberTheory.BSD.RADCOM.PhaseV

open Eul
variable [MaskTheory] [Pen.Laws] [GramTheory]

lemma CalPair.localCalibration [EvalTheory] {T : Tower} [T.Laws] [T.Levels] [T.Bridge]
    {W : Coh} [W.Coords] [W.TorComplete] {P : GoodSet} [W.RRegular P]
    {G} {v : PhaseV T W P G} {y c K} {Y : Tests T W.N}
    (hv : v.Local y c K) (hm : v.Masks y) (good : ∀ p ∈ P, T.E.Good p) (hy : Y.Good)
    (cal : v.Calibration Y y c)
    {p : Nat.Primes} {d : ℝ} (hp : p ∈ P) (hd : 0 ≤ d)
    {B i j e l A U} (pair : CalPair y B i j e l A)
    (hU : MeasurableSet U) (w : ℝ) :
    v.LocalCalibration Y y c B w i j e l U A p d := by
  have g := (pair.masked hv.toValid hm good hU).pec w
  have r := hm.masked_spec hv good pair.room hp hd pair.pairing pair.signed pair.valid hU w
  have scale (ω : (W.place p).Ev) :
      (v.calSpec B w i j e l U p d).gram Y.c ω.len.obj A =
        d • v.calGram Y B w i j e l U A :=
    Pen.gram_specQ (W.extended _) hd g.sound g.flat.toStable g.quotient r.quotient ω hy.toValid _
  refine ⟨r, scale, fun ω s ε h => ?_⟩
  rw [scale]
  exact pair.charge_le cal (pair.entries hv.toValid hm good hy hU w) hU hv.full.wall.nonneg hd s ε h

public theorem provideCalibrationTheory : CalibrationTheory where
  entries hv hm good hy := fun pair hU w => pair.entries hv hm good hy hU w
  extend hv hm good hy cal := cal.extend hv hm good hy
  loc hv hm good hy cal := CalPair.localCalibration hv hm good hy cal

end OAI.NumberTheory.BSD.RADCOM.PhaseV

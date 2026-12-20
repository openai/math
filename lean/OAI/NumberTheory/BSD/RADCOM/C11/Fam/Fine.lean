module
public import OAI.NumberTheory.BSD.RADCOM.C11.Fam.WordOps
public import OAI.NumberTheory.BSD.RADCOM.C11.World.Law
import OAI.NumberTheory.BSD.RADCOM.C09.Chart.FreeEmbed
import OAI.NumberTheory.BSD.RADCOM.C09.Chart.Induced
import OAI.NumberTheory.BSD.RADCOM.C09.Chart.Tight
import OAI.NumberTheory.BSD.RADCOM.C11.Fam.Integrality
import OAI.NumberTheory.BSD.RADCOM.Cat.HomExtra

/-!
# Free-chart families

* `Chart.Scalars.free`.
* `GaugeOp.Fine`: validity of a gauge operator at a column chart.
* `Chart.FamTransfer`: transfer of free families by a change of degree,
  e.g., between charts that are the same on regular cuts.
-/

public section
set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM
open Sheet
variable {C : Sheet} [C.Ab]

namespace Chart

variable {S : Shell C} {c d : Chart S ℝ}

omit [C.Ab] in
theorem Sliced.integral_sca {K : Type*} [Field K] [C.Linear K] {r : K}
    {A B} {s} (h : c.Sliced A s B) (hc : c.Law)
    (hr : c.Integral A A ((S.η A).sca r)) :
    c.Integral B B ((S.η B).sca r) := by
  obtain ⟨M,i,p⟩ := h.tight
  have hm : c.Integral M M ((S.η M).sca r) := by
    apply (i.integral_post hc h.valid.mono ((S.η M).sca_on r).tgt).mp
    rw [Arr.comp_sca r i.on.src, ← Arr.sca_comp r i.on.tgt]
    exact hr.comp hc i.toIntegral
  apply (p.integral_pre hc h.valid.epi ((S.η B).sca_on r).src).mp
  rw [Arr.sca_comp r p.on.tgt, ← Arr.comp_sca r p.on.src]
  exact p.toIntegral.comp hc hm

theorem Scalars.free [FreeTheory] {K : Type*} [Field K] [C.Linear K]
    (h : c.Scalars K) (hc : c.Law) :
    c.free.Scalars K := by
  intro A ok r
  exact (FreeTheory.sliced hc ok).integral_sca (FreeTheory.law hc)
    (hc.embed_integral.mpr (h (hc.ok ((FreeTheory.ok_iff hc _).mp ok).lo) r))

structure FamTransfer (c d : Chart S ℝ) : Prop where
  law : d.Law
  reg : c.Reg = d.Reg
  integral {A B f} : c.free.Integral A B f → d.free.Integral A B f
  tight {A B f} : c.free.Tight A B f → d.free.Tight A B f

omit [C.Ab] in
private theorem freeReg {A X} (h : c.Reg = d.Reg) :
    c.free.Reg A X ↔ d.free.Reg A X := by
  rw [free_reg, free_reg, h]

theorem Same.famTransfer [FreeTheory] (h : c.Same d) (hc : c.Law) (hd : d.Law) :
    FamTransfer c d := by
  have r : c.Reg = d.Reg := funext fun A => funext fun X => propext ((h A).iff X)
  have k : c.free.Induced d.free
      (fun A B => (S.free c.Reg).Ok A ∧ A = B) := {
    ok := fun g => (FreeTheory.law hc).ok g
    total := fun o => ⟨_,o,rfl⟩
    src := fun a => a.1
    tgt := by rintro A _ ⟨o,rfl⟩; rw [← r]; exact o
    eta := by rintro A _ ⟨_,rfl⟩; rfl
    same := by
      rintro A _ ⟨o,rfl⟩
      refine ⟨fun _ => freeReg r, ?_⟩
      intro X hx
      change c.free.deg _ _ = d.free.deg _ _
      rw [free_deg, free_deg]
      exact congrArg₂ (· - ·) ((h _).eq ((c.free_reg ..).mp hx).2.2)
        ((h _).eq ((FreeTheory.ok_iff hc _).mp o).lo)
    plus := by
      rintro A _ B _ ⟨a,rfl⟩ ⟨b,rfl⟩
      exact ⟨(S.free _).ok_plus a b,rfl⟩ }
  have l := FreeTheory.law hd
  exact ⟨hd,r,
    fun i => (k.integral l ⟨i.ok_src,rfl⟩ ⟨i.ok_tgt,rfl⟩).mp i,
    fun i => (k.tight l ⟨i.ok_src,rfl⟩ ⟨i.ok_tgt,rfl⟩).mp i⟩

namespace FamTransfer

omit [C.Ab]
variable (h : FamTransfer c d) {A B : S.Free} {f : C.Arr}
include h

theorem ok (o : (S.free c.Reg).Ok A) : (S.free d.Reg).Ok A := by
  rw [← h.reg]
  exact o

theorem rational (r : c.free.Rational A B f) : d.free.Rational A B f :=
  ⟨h.ok r.ok_src,h.ok r.ok_tgt,r.on,(freeReg h.reg).mp r.reg⟩

theorem isom (r : c.free.Isom A B f) : d.free.Isom A B f :=
  ⟨h.tight r.toTight, r.iso⟩

end FamTransfer
end Chart

namespace C11
open C11EC AG

variable [C.Linear KB] {W : C.Ob}

namespace Op
variable {X : Space KB} {S : Shell C} {c d : Chart S ℝ}

theorem obj_eq_of_reg (h : c.Reg = d.Reg) (P : Op W X) {ι : Type}
    [Fintype ι] [DecidableEq ι] (F : S.Free) (s : C.Stack ι)
    (V : Bundle X ι) (e) :
    P.obj c.famShapes F s V e = P.obj d.famShapes F s V e :=
  congrArg (fun r => (P.obj (S.freeShapes r) F s V e : S.Free)) h

theorem objL_eq_of_reg (h : c.Reg = d.Reg) (P : Op W X) (F : S.Free) (L x) :
    P.objL c.famShapes F L x = P.objL d.famShapes F L x :=
  P.obj_eq_of_reg h ..

theorem Good.famTransfer [Chart.FreeTheory] {P : Op W X} {F : S.Free}
    (h : P.Good c.free c.famShapes F) (t : c.FamTransfer d) :
    P.Good d.free d.famShapes F where
  presentable := h.presentable
  law := Chart.FreeTheory.law t.law
  full := Chart.FreeTheory.full t.law
  strict := S.freeStrict _
  ok := t.ok h.ok
  eta := h.eta
  isom_zero := by
    rw [← P.objL_eq_of_reg t.reg]
    exact t.isom h.isom_zero
  integral a b e i g := by
    rw [← P.obj_eq_of_reg t.reg, ← P.obj_eq_of_reg t.reg]
    exact t.integral (h.integral a b e i g)
  tight a b e i g j := by
    rw [← P.obj_eq_of_reg t.reg, ← P.obj_eq_of_reg t.reg]
    exact t.tight (h.tight a b e i g j)

end Op

namespace GaugeOp
variable {I : Type} [Fintype I]

structure Fine (P : GaugeOp W I) (c : Chart W.columnShell ℝ) : Prop where
  good : P.Good c.free c.famShapes W.familyBase
  rational : P.Rational c.free W.familyBase
  gauged : P.Gauged c.free c.famShapes W.familyBase

theorem Fine.transfer [Chart.FreeTheory] {P : GaugeOp W I} {c d : Chart W.columnShell ℝ}
    (h : P.Fine c) (t : c.FamTransfer d) :
    P.Fine d where
  good := h.good.famTransfer t
  rational _ := t.rational (h.rational _)
  gauged := by
    intro _
    rw [← P.objL_eq_of_reg t.reg]
    exact t.isom (h.gauged _)

variable [Chart.FreeTheory] {P : GaugeOp W I} {c : Chart W.columnShell ℝ}

theorem Fine.rational_actor (h : P.Fine c) (hc : c.Law) :
    P.Rational c W.oneCol :=
  fun a => hc.embed_rational.mp (h.rational a)

theorem Fine.rational_arrow (h : P.Fine c) (hc : c.Law) (t) :
    c.Rational W.oneCol W.oneCol (P.arrow t) := by
  apply hc.embed_rational.mp
  exact (h.gauged t).toRational.rerat_src h.good.law
    (h.rational.objL h.good.law h.good.full h.good.presentable (P.base_spec _))

theorem fine_of_integral (hc : c.Law) (hx : Presentable (mp I))
    (hp : P.Integral c.free W.familyBase)
    (hi : ∀ t, c.Integral W.oneCol W.oneCol (P.arrow t)) :
    P.Fine c := by
  have h := hp.good (Chart.FreeTheory.law hc) (Chart.FreeTheory.full hc)
    (Shell.freeStrict ..) hx
  refine ⟨h, hp.rational, fun t => ?_⟩
  have iso := (hi t).isom hc (Ob.Hom.iso_coe_unit _) le_rfl
  exact (hc.embed_isom.mpr iso).change_src h.law
    ((hp.objL h.law h.full hx (P.base_spec _)).symm h.law)

end GaugeOp

namespace WordOps

variable [C.Tensor] {U : Type} {w : Words W U} {Q : WordOps W}

theorem Valid.fine (h : Q.Valid w) {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    (p : I → U) :
    (Q.point I).Fine (w.chart p) :=
  ⟨h.good p,h.rational p,h.gauged p⟩

theorem valid_of_fine
    (h : ∀ {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] (p : I → U),
      (Q.point I).Fine (w.chart p)) :
    Q.Valid w :=
  ⟨fun p => (h p).good, fun p => (h p).rational, fun p => (h p).gauged⟩

end WordOps
end C11
end OAI.NumberTheory.BSD.RADCOM

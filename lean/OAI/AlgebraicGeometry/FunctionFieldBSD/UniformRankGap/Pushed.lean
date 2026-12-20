module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.UniformRankGap.Master
public import OAI.AlgebraicGeometry.FunctionFieldBSD.UniformRankGap.TiltPush
import OAI.AlgebraicGeometry.FunctionFieldBSD.Gerbes.ClassPushBound
import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.Functorial

/-! # Recovering classes from push data -/

public section

open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Board

open Scheme Scheme.TC

variable [EtIntegralBC.{0}] [EtIntegralBC.{1}]
    {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

lemma Pushed.cls {X Y : Scheme.{0}} {f : X ⟶ Y}
    {E : X.TB ι} {V : Y.TB κ} (h : Pushed f E V)
    (hf : f.TCFinite) {A : X.TC} (ha : A.Neutral) (e : E.cls = A) :
    V.cls = f.tcPush A := by
  have := hf.nonempty
  have nv : V.cls.Neutral := h.1
  exact nv.eq_of_equiv (ha.push hf)
    ((sheafCls h.1).trans (h.2.some.trans
      (((ha.as e).symm.fwd f).trans (ha.fwd hf).some.symm)))

variable {k : Type} [Field k] {d : ℕ} {P : Panel k d}
    {m n r : ℕ} {T : P.Tilt r}

lemma Pushed.cls_sq {f : P.D m ⟶ P.D n} {E : (P.D m).TB ι} {V : (P.D n).TB κ}
    (h : Pushed f E V) (sq : IsPullback (P.ι m) f T.hom (P.ι n))
    (hm : 0 < m) (hn : 0 < n) {A : P.X.TC}
    (ha : P.Calm A) (e : E.cls = P.tcD m A) :
    V.cls = P.tcD n (T.hom.tcPush A) := by
  have := P.nonempty_D hn
  exact (h.cls (T.tcFinite.pull sq) (ha hm) e).trans (T.tcFinite.bc sq A).symm

lemma Pushed.cls_more {E : (P.D (r*n)).TB ι} {V : (P.D n).TB κ} {t : ℕ}
    (h : Pushed (T.totalD n) (P.more t E) V)
    (hn : 0 < n) {A : P.X.TC} (ha : P.Calm A)
    (e : E.cls = P.tcD (r*n) A) :
    V.cls = P.tcD n (T.hom.tcPush (A * tag P.F.H t)) :=
  h.cls_sq (T.totalD_cart n) (Nat.mul_pos T.pos hn) hn (ha.tag _) (by
    rw [Panel.more, cls_twist, e, map_mul, Panel.tcD_tag, tag_natCast])

end OAI.AlgebraicGeometry.FunctionFieldBSD.Board

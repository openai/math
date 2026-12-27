module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Margin
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.ModelBleach
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Station
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.Designated
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.GeoMap
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.ExactPair

/-!
# Short operations and designated exactness

Specification of the unary and short-range coefficient operations
supplied by integral models, and of their designated exactness.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
open _root_.CategoryTheory CategoryTheory SharedCat P2 Log BSD.Bound
open scoped Kronecker _root_.Matrix

variable {I α : Type}

namespace WOp

/-- Map between positive primaries at common cutoff. -/
abbrev mapPlus (A B : Primary) (f : A.obj ⟶ B.obj) (x : I) (c : ℝ) :
    WOp (.ins (.plus A) x c) (.ins (.plus B) x c) :=
  (WAtom.coeff _ _ f.matrix).op

/-- Transposed map between negative primaries at common cutoff. -/
abbrev mapMinus (A B : Primary) (f : A.obj ⟶ B.obj) (x : I) (c : ℝ) :
    WOp (.ins (.minus B) x c) (.ins (.minus A) x c) :=
  (WAtom.coeff _ _ f.matrixᵀ).op

end WOp

namespace Station

variable {R : Realization} [R.World] [Finite I] [LinearOrder I] {b : Budget α}
variable {T : Type} [AddCommGroup T] [PartialOrder T] [IsOrderedAddMonoid T]
variable {B : α → AxBlock ℝ I} {D : Dial b I T}

variable (S : Station R B D)

/-- Short operations. -/
structure ShortWorks : Prop where
  uniform {w v} (hw : S.Valid w) (hv : S.Valid v)
      {f : ∀ i, Matrix (v i).ι (w i).ι ℤ}
      (hu : ∀ i, WW.Uniform (w i) (v i) (f i)) (hb : BoxMat f) :
    S.Works .glob 0 (fun i => (WAtom.coeff (w i) (v i) (f i)).op)
  geo {L M : Type} (u : WW L) (v : WW M) (f : Coeff.GeoMap u.coeff v.coeff)
      (x : I) {c} (hc : Lin b.u c)
      (hu : S.Valid (fun i => u.focus x (c i)))
      (hv : S.Valid (fun i => v.focus x (c i))) :
    S.Works .glob 0 (fun i =>
      (WAtom.coeff (u.focus x (c i)) (v.focus x (c i)) f.matrix).op)
  refocus (u : WW Unit) (x : I) {c d}
      (lc : Lin b.u c) (ld : Lin b.u d) (near : ∃ K, ∀ i, |c i - d i| ≤ K)
      (hc : S.Valid (fun i => u.focus x (c i)))
      (hd : S.Valid (fun i => u.focus x (d i)))
      (ha : ∀ i, (WAtom.coeff (u.focus x (c i)) (u.focus x (d i)) 1).op.Avail) :
    S.Works .glob 0 (fun i =>
      (WAtom.coeff (u.focus x (c i)) (u.focus x (d i)) 1).op)
  bettiOut (a : Letter) (x : I) {c : α → ℝ}
      (hv : S.Valid (fun i => .ins a x (c i)))
      (s : Cut (Ctrl b.u ℝ)) (hs : Slate c s.val) :
    S.Works (.arch x s) 0
      (fun i => (WAtom.bettiOut (.ins a x (c i)) x (s.atIndex i)).op)
  bettiIn (a : Letter) (x : I) {c : α → ℝ}
      (hv : S.Valid (fun i => .ins a x (c i)))
      (s : Cut (Ctrl b.u ℝ)) (hs : Slate c s.val) :
    S.Works (.arch x s) 0
      (fun i => (WAtom.bettiIn (.ins a x (c i)) x (s.atIndex i)).op)

/-- Simultaneous Betti operations. -/
structure BleachHas : Prop where
  bleachOut {w} (hw : S.Valid w)
      (x : I) {c} (hc : Lin b.u c)
      (s : Cut (Ctrl b.u ℝ)) (hs : Slate c s.val) :
    S.Has ((Gate.arch x s).cuts D) 0
      (fun i => (WAtom.bleachOut (w i) x (c i) (s.atIndex i)).op)
  bleachIn {w} (hw : S.Valid w)
      (x : I) {c} (hc : Lin b.u c)
      (s : Cut (Ctrl b.u ℝ)) (hs : Slate c s.val) :
    S.Has ((Gate.arch x s).cuts D) 0
      (fun i => (WAtom.bleachIn (w i) x (c i) (s.atIndex i)).op)

/-- Designated exact sequences. -/
structure ExactWorks : Prop where
  plus (A A' A'' : Primary) {f : A.obj ⟶ A'.obj} {g : A'.obj ⟶ A''.obj}
      (h : Coeff.Designated f g)
      (x : I) (c : α → ℝ) (w : α → Wrd I)
      (hA : S.Valid (fun i => Wrd.ins (.plus A) x (c i) * w i))
      (hA' : S.Valid (fun i => Wrd.ins (.plus A') x (c i) * w i))
      (hA'' : S.Valid (fun i => Wrd.ins (.plus A'') x (c i) * w i)) :
    IsSES
      (S.evalX 0 (fun i => (WOp.mapPlus A A' f x (c i)).right (w i))).nat
      (S.evalX 0 (fun i => (WOp.mapPlus A' A'' g x (c i)).right (w i))).nat
  minus (A A' A'' : Primary) {f : A.obj ⟶ A'.obj} {g : A'.obj ⟶ A''.obj}
      (h : Coeff.Designated f g)
      (x : I) (c : α → ℝ) (w : α → Wrd I)
      (hA : S.Valid (fun i => Wrd.ins (.minus A) x (c i) * w i))
      (hA' : S.Valid (fun i => Wrd.ins (.minus A') x (c i) * w i))
      (hA'' : S.Valid (fun i => Wrd.ins (.minus A'') x (c i) * w i)) :
    IsSES
      (S.evalX 0 (fun i => (WOp.mapMinus A' A'' g x (c i)).right (w i))).nat
      (S.evalX 0 (fun i => (WOp.mapMinus A A' f x (c i)).right (w i))).nat

namespace ShortWorks

variable {S}

lemma weave (h : S.ShortWorks)
    {w v} (hw : S.Valid w) (hv : S.Valid v) (e : ∀ i, WW.Weave (w i) (v i)) :
    S.Works .glob 0 (fun i => WOp.weave (e i)) :=
  h.uniform hw hv (fun i => (e i).uniform) (.weave e)

lemma hom (h : S.ShortWorks)
    (u v : WW Unit) (f : u.coeff ⟶ v.coeff)
    (x : I) {c} (hc : Lin b.u c)
    (hu : S.Valid (fun i => u.focus x (c i)))
    (hv : S.Valid (fun i => v.focus x (c i))) :
    S.Works .glob 0 (fun i =>
      (WAtom.coeff (u.focus x (c i)) (v.focus x (c i)) f.matrix).op) :=
  h.geo u v (Coeff.Hom.geo f) x hc hu hv

lemma mapPlus (h : S.ShortWorks)
    (A A' : Primary) (f : A.obj ⟶ A'.obj)
    (x : I) {c} (hc : Lin b.u c)
    (hu : S.Valid (fun i => .ins (.plus A) x (c i)))
    (hv : S.Valid (fun i => .ins (.plus A') x (c i))) :
    S.Works .glob 0 (fun i => WOp.mapPlus A A' f x (c i)) :=
  h.hom (.atom (.plus A) ()) (.atom (.plus A') ()) f x hc hu hv

lemma mapMinus (h : S.ShortWorks)
    (A A' : Primary) (f : A.obj ⟶ A'.obj)
    (x : I) {c} (hc : Lin b.u c)
    (hu : S.Valid (fun i => .ins (.minus A) x (c i)))
    (hv : S.Valid (fun i => .ins (.minus A') x (c i))) :
    S.Works .glob 0 (fun i => WOp.mapMinus A A' f x (c i)) :=
  h.hom (.atom (.minus A') ()) (.atom (.minus A) ()) f.dual x hc hv hu

end ShortWorks
end Station
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

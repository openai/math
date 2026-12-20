module

public import OAI.NumberTheory.BSD.C07.Spin.Ink
public import OAI.NumberTheory.BSD.C07.Spin.Compose
public import OAI.NumberTheory.BSD.C07.Spin.Patch
public import OAI.NumberTheory.BSD.Central.Arith.ExtOps
public import OAI.NumberTheory.BSD.Cat.Neutral.Strong
public import OAI.NumberTheory.BSD.Cat.Neutral.Linear

/-!
# Extensions with a neutral spectator

During construction of the rotation we keep a simpler structure
than a visit: just an extension and a neutral object. We place
this spectator on the left. This file handles composition,
including compatibility with integrality of motions.
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness Stage Obj Function
open OAI.NumberTheory.RankCircuits.EC (Geo)

namespace OAI.NumberTheory.BSD.Spin
open C07


structure Load (S T : ArithSys) where
  ext : S.Ext T
  J : T.A.N.Obj

namespace Load

variable {S T U : ArithSys} (V : Load S T)

@[implicit_reducible] def g : AddFun S.A.G T.A.G :=
  lift (T.A.nG.obj V.J) V.ext.F.G

@[implicit_reducible] def n : AddFun S.A.N T.A.N :=
  lift V.J V.ext.F.N

def pair : V.g.Pairing V.g V.ext.F.G :=
  liftPair (T.A.nG.obj V.J) V.ext.F.G

theorem fiber_obj (X) : T.A.nG.obj (V.n.obj X) = V.g.obj (S.A.nG.obj X) := rfl

theorem fiber_map {X Y} (f : X ⟶ₒ Y) :
    T.A.nG.map (V.n.map f) = V.g.map (S.A.nG.map f) := rfl

theorem linear : V.g.Linear S.k.G.toScalars T.k.G.toScalars :=
  (T.k.G.tensLeft_linear _).comp V.ext.linear.G

theorem vol (X) : (V.g.obj X).vol = V.J.vol * X.vol :=
  (TensorVol.vol_tens _ _).trans (by rw [AddFun.Vol.vol_obj, AddFun.Vol.vol_obj])

theorem map_written {X Y} {f} (hf : Written S.A.nG X Y f) :
    Written T.A.nG (V.n.obj X) (V.n.obj Y) (V.g.map f) := by
  obtain ⟨g,rfl⟩ := hf
  exact ⟨_, V.fiber_map g⟩

/-- Conditions besides calibration. -/
structure Standard (E : Geo) (m : Motion V.g) : Prop where
  valid : m.Valid E S.k.G.toScalars T.k.G.toScalars
  passenger : m.Passenger E S.k.G.toScalars V.pair
  integral {p} {X : ℚ → S.A.N.Obj} {v : GVoice (fun d => S.A.nG.obj (X d))}
    (hv : v.Valid E S.k.G.toScalars x p)
    (hi : IntegralVoice E p S.A.nG X v)
    {d d' s} (hd : d ∈ p) (hd' : d' ∈ p) (hs : s ∈ marks E (x.w (d'-d))) :
    Written T.A.nG (V.n.obj (X d)) (V.n.obj (X d')) ((m.run p v).op d d' s)

instance : V.g.LExact := by unfold g lift; infer_instance
instance : V.g.RExact := by unfold g lift; infer_instance

variable {E : Geo}

theorem standard_still : V.Standard E (.still V.g) where
  valid := Motion.valid_still V.linear
  passenger := Motion.passenger_still V.pair
  integral _ hi _ _ _ hd hd' hs := V.map_written (hi.op hd hd' hs)

section
variable {V} {m m' : Motion V.g}

theorem Standard.maps (hm : V.Standard E m)
    {p} {X : ℚ → S.A.N.Obj} {v : GVoice (fun d => S.A.nG.obj (X d))}
    (hv : v.Valid E S.k.G.toScalars x p)
    (hi : IntegralVoice E p S.A.nG X v) :
    IntegralVoice E p T.A.nG (fun d => V.n.obj (X d)) (m.play p v) where
  op := hm.integral hv hi
  gate A _ hd := V.map_written (hi.gate A hd)

theorem Standard.patch [MarkAPI] (hm : V.Standard E m) (hm' : V.Standard E m') (B) :
    V.Standard E (.patch B m m') where
  valid := hm.valid.patch hm'.valid B
  passenger := Motion.Passenger.patch hm.passenger hm'.passenger B
  integral hv hi _ _ _ hd hd' hs :=
    (V.map_written (hi.gate B hd)).switch (hm.integral hv hi hd hd' hs)
      (hm'.integral hv hi hd hd' hs)

end

/-! ## Composition of Loads -/

variable (W : Load T U)

def comp (W : Load T U) (V : Load S T) : Load S U where
  ext := W.ext.comp V.ext
  J := W.n.obj V.J

theorem vol_comp_J :
    (W.comp V).J.vol = W.J.vol * V.J.vol :=
  (TensorVol.vol_tens _ _).trans (by rw [AddFun.Vol.vol_obj])

def join (W : Load T U) (V : Load S T) :
    (W.g.comp V.g).NatIso (W.comp V).g :=
  collect (U.A.nG.obj W.J) W.ext.F.G (T.A.nG.obj V.J) V.ext.F.G

theorem join_over :
    Over (W.join V) (.refl _) (W.pair.comp V.pair) (W.comp V).pair :=
  collect_over (U.A.nG.obj W.J) W.ext.F.G (T.A.nG.obj V.J) V.ext.F.G

theorem join_written (X : S.A.N.Obj) :
    Written U.A.nG (W.n.obj (V.n.obj X)) ((W.comp V).n.obj X)
      ((W.join V).app (S.A.nG.obj X)).hom := by
  have ht := (Written.tensIso W.ext.F.toMap V.J (V.ext.F.N.obj X)).id_tens W.J
  have ha := (Written.assoc W.J (W.ext.F.N.obj V.J) (W.ext.F.N.obj (V.ext.F.N.obj X))).inv
  have hc := (Written.comp_target W.ext.F.toMap V.ext.F.toMap X).id_tens (W.n.obj V.J)
  erw [id_tens_id _ (W.ext.F.G.obj (V.ext.F.G.obj (S.A.nG.obj X)))] at hc
  exact hc.comp (ha.comp ht)

def compose {W : Load T U} {V : Load S T} (n : Motion W.g) (m : Motion V.g) :
    Motion (W.comp V).g :=
  (n.comp m).rebase (W.join V)

variable [MarkAPI] {V W} {m m' : Motion V.g} {n n' : Motion W.g}

theorem Standard.compose (hn : W.Standard E n) (hm : V.Standard E m) :
    (W.comp V).Standard E (compose n m) where
  valid := (hn.valid.comp hm.valid).rebase _
  passenger := Motion.Passenger.rebase
    (Motion.Passenger.comp hn.passenger hm.passenger hn.valid hm.valid) (join_over V W)
  integral {_ X _} hv hi d d' _ hd hd' hs :=
    have h := hn.integral (hm.valid.maps hv) (hm.maps hv hi) hd hd' hs
    (join_written V W (X d')).comp (h.comp (join_written V W (X d)).inv)

theorem concurrent_compose
    (hn : W.Standard E n) (hn' : W.Standard E n')
    (hm : V.Standard E m) (hm' : V.Standard E m')
    (cn : n.Concurrent n' E T.k.G.toScalars U.k.G.toScalars)
    (cm : m.Concurrent m' E S.k.G.toScalars T.k.G.toScalars) :
    (compose n m).Concurrent (compose n' m') E S.k.G.toScalars U.k.G.toScalars :=
  Motion.Concurrent.rebase (Motion.Concurrent.comp cn cm)
    (hn.valid.comp hm.valid) (hn'.valid.comp hm'.valid) _

end Load
end OAI.NumberTheory.BSD.Spin

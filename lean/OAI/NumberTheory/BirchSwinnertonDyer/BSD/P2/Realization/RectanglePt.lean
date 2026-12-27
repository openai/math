module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.MatrixRectangle
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Reduce
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Thread

/-!
# Rectangle points

Explicit calculations at rectangle twists, compatible with integral
matrix sheaf transactions.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory
namespace BSD.P2.Realization
open Log P3 SharedCat

attribute [local instance 2000] Preorder.smallCategory

variable (R : Realization) [R.World]
variable {I J K : Type} [Finite I] [Finite J] [Finite K]

section Point
variable (B : AxBlock ℝ I)

@[instance_reducible]
def rectPt (d : I → Pole) (v : Vec ((R.rectDeck B).obj d)) : Pt (R.frame.mat B) :=
  Pt.icon (R.rectIso B d) v

@[simp] theorem deg_rectPt (d : I → Pole) (v) :
    (R.rectPt B d v).deg = Twist.rectangle d := rfl

theorem rectPt_iso (d : I → Pole) (v) :
    (R.rectPt B d v).val.hom ≫ (R.rectIso B d).hom = (reps _).map v.hom :=
  Pt.icon_hom_comp (R.rectIso B d) v

theorem rectPt_injective (d) : Function.Injective (R.rectPt B d) :=
  Pt.icon_injective (R.rectIso B d)

theorem exists_rectPt (d) (x : Pt (R.frame.mat B)) (h : x.deg = Twist.rectangle d) :
    ∃ v, x = R.rectPt B d v := Pt.exists_icon (R.rectIso B d) x h


theorem rectIso_naturality {d c} (h : d ≤ c) :
    (P2.Γ (R.frame.mat B)).map (rects.map (homOfLE h)) ≫ (R.rectIso B c).hom =
      (R.rectIso B d).hom ≫ (reps _).map ((R.rectDeck B).map (homOfLE h)) :=
  (R.rectΓ B).hom.naturality _

theorem rectPt_le {d c} (h : d ≤ c) (v w) :
    R.rectPt B d v ≤ R.rectPt B c w ↔ v.ap ((R.rectDeck B).map (homOfLE h)) = w :=
  Pt.icon_le (R.rectIso B d) (R.rectIso B c) ⟨h,le_rfl⟩ _ (R.rectIso_naturality B h) v w

@[instance_reducible]
def rectAtom (d : I → Pole) (v : Vec ((R.rectDeck B).obj d)) :
    (R.cert.rectangular Seam).Atom :=
  (R.cert.rectangular Seam).localAtom (R.stitch_rect B d).onTw v

theorem thread_rectPt [LinearOrder I] (d : I → Pole) (v) :
    R.frameBoxFast.Thread B (R.rectPt B d v) (R.rectAtom B d v) := by
  have z := R.frameBoxFast.thread (R.stitch_rect B d) v
  exact z

end Point


section Coeff
variable (m : ℕ) [NeZero m] (B : AxBlock ℝ I)

@[instance_reducible]
def rectPtm (d : I → Pole) (v : Vec ((R.reduceOver m B.s).obj ((R.rectDeck B).obj d))) :
    Pt ((R.framem m).mat B) :=
  Pt.icon (R.rectIsom m B d) v

@[simp] theorem deg_rectPtm (d : I → Pole) (v) :
    (R.rectPtm m B d v).deg = Twist.rectangle d := rfl

theorem rectPtm_iso (d : I → Pole) (v) :
    (R.rectPtm m B d v).val.hom ≫ (R.rectIsom m B d).hom = (reps _).map v.hom :=
  Pt.icon_hom_comp (R.rectIsom m B d) v

theorem rectPtm_injective (d) : Function.Injective (R.rectPtm m B d) :=
  Pt.icon_injective (R.rectIsom m B d)

theorem rectIsom_naturality {d c} (h : d ≤ c) :
    (P2.Γ ((R.framem m).mat B)).map (rects.map (homOfLE h)) ≫ (R.rectIsom m B c).hom =
      (R.rectIsom m B d).hom ≫
        (reps _).map ((R.reduceOver m B.s).map ((R.rectDeck B).map (homOfLE h))) :=
  (R.rectΓm m B).hom.naturality _

theorem rectPtm_le {d c} (h : d ≤ c) (v w) :
    R.rectPtm m B d v ≤ R.rectPtm m B c w ↔
      v.ap ((R.reduceOver m B.s).map ((R.rectDeck B).map (homOfLE h))) = w :=
  Pt.icon_le (R.rectIsom m B d) (R.rectIsom m B c) ⟨h,le_rfl⟩ _
    (R.rectIsom_naturality m B h) v w


variable [LinearOrder I]

theorem reduce_rectPt (d) (v) :
    (R.reduceTxn m B).pt (R.rectPt B d v) = R.rectPtm m B d (v.push (R.reduceOver m B.s)) := by
  have z := (R.frameBoxFastm m).thread (R.stitch_rect B d) (v.push (R.reduceOver m B.s))
  refine (R.thread_rectPt B d v).rebase z (R.reduceBase m) ?_ ⟨rfl, ?_⟩
  · have g := (ScalarCore.Eqv.Sent.graph (R.reduceHom m) (R.reduceHom_supported m)
      R.frameBoxFast.toEqv).symm (.graph ..) (.graph ..)
    exact g
  · have g := Raw.Sent.graph (R.reduceHom m).f v.hom.raw
    exact g

theorem reduce_rectIso (d) :
    ((R.reduceTxn m B).app (Twist.rectangle d)).hom ≫ (R.rectIsom m B d).hom =
      (Obj.change (R.reduceOver m B.s)).map (R.rectIso B d).hom :=
  (R.reduceTxn m B).icon_sq_id (R.rectIso B d) (R.rectIsom m B d) (R.reduce_rectPt m B d)

end Coeff


section Family
variable {ι : Type} (b : Budget ι) (B : ι → AxBlock ℝ I)
variable (d : I → Ctrl b.u Pole) (hw : ∀ j, 0 ≤ mass (d j))

@[instance_reducible]
def frectPt (v : Vec ((R.frectDeck b B).obj d)) : Pt (R.frame.fmat b B) :=
  Pt.icon (R.frectIso b B d hw) v

@[simp] theorem deg_frectPt (v) : (R.frectPt b B d hw v).deg = Twist.rectangle d := rfl

theorem frectPt_iso (v) :
    (R.frectPt b B d hw v).val.hom ≫ (R.frectIso b B d hw).hom = (reps _).map v.hom :=
  Pt.icon_hom_comp (R.frectIso b B d hw) v

theorem frectPt_injective : Function.Injective (R.frectPt b B d hw) :=
  Pt.icon_injective (R.frectIso b B d hw)

theorem exists_frectPt (x : Pt (R.frame.fmat b B)) (h : x.deg = Twist.rectangle d) :
    ∃ v, x = R.frectPt b B d hw v := Pt.exists_icon (R.frectIso b B d hw) x h

variable {d} in
theorem frectPt_le {c : I → Ctrl b.u Pole} (hw' : ∀ j, 0 ≤ mass (c j))
    (h : d ≤ c) (v w) :
    R.frectPt b B d hw v ≤ R.frectPt b B c hw' w ↔
      v.ap ((R.frectDeck b B).map (homOfLE h)) = w :=
  Pt.icon_le (R.frectIso b B d hw) (R.frectIso b B c hw') ⟨h,le_rfl⟩ _
    (R.frectIso_naturality b B hw hw' h) v w


@[instance_reducible]
def frectAtom (v : Vec ((R.frectDeck b B).obj d)) (i : ι) :=
  R.rectAtom (B i) (fun j => d j i) (v.push (VP.evalOver i))

variable [LinearOrder I]

theorem thread_frectPt (v) :
    R.frameBoxFast.FThread b B (R.frectPt b B d hw v) (R.frectAtom b B d v) := by
  have z := R.frameBoxFast.fthread b B ((Twist.wide_rectangle d).mpr hw)
    (R.fitsRect b B d hw) v
  exact z

theorem eval_frectPt (i : ι) (v) :
    (R.frame.eval b B i).pt (R.frectPt b B d hw v) =
      R.rectPt (B i) (fun j => d j i) (v.push (VP.evalOver i)) :=
  ((R.thread_frectPt b B d hw v).eval i).unique (R.thread_rectPt (B i) _ _)

theorem eval_frectIso (i : ι) :
    ((R.frame.eval b B i).app (Twist.rectangle d)).hom ≫
      (R.rectIso (B i) (fun j => d j i)).hom =
      (Obj.change (VP.evalOver i)).map (R.frectIso b B d hw).hom :=
  (R.frame.eval b B i).icon_sq_id (R.frectIso b B d hw)
    (R.rectIso (B i) (fun j => d j i)) (R.eval_frectPt b B d hw i)


variable {κ : Type} {b' : Budget κ}
variable (f : κ → ι) (le : (b.comp f).Le b') (lin : Bound.Lin b'.u (b.u ∘ f))

theorem reidx_frectPt (v) :
    (R.frame.reidx B f le lin).pt (R.frectPt b B d hw v) =
      R.frectPt b' (fun i => B (f i)) (fun j => Ctrl.reindex f lin (d j))
        (fun j i => hw j (f i)) (v.push (VP.pull f le (fun _ => le_rfl))) :=
  ((R.thread_frectPt b B d hw v).reidx f le lin).eq
    (R.thread_frectPt b' _ _ _ _) (fun _ => rfl)

theorem reidx_frectIso :
    ((R.frame.reidx B f le lin).app (Twist.rectangle d)).hom ≫
      (R.frectIso b' (fun i => B (f i)) (fun j => Ctrl.reindex f lin (d j))
        (fun j i => hw j (f i))).hom =
      (Obj.change (VP.pull f le (fun _ => le_rfl))).map (R.frectIso b B d hw).hom :=
  (R.frame.reidx B f le lin).icon_sq_id (R.frectIso b B d hw)
    (R.frectIso b' _ _ _) (R.reidx_frectPt b B d hw f le lin)

end Family


section Unit
variable (B : AxBlock ℝ I)

abbrev rectBox (d : I → Pole) := Box.window R.ref B.k d

omit [R.World] in
theorem rectOn (d : I → Pole) : Box.On B.s (R.rectBox B d) :=
  (Box.window_live ..).trans B.range_subset

@[instance_reducible]
def rectUnit : Vec ((R.rectDeck B).obj (fun _ => R.ref)) :=
  Vec.mk (R.supported.unit (R.rectOn B _) (Box.window_base B.k).ge)

theorem raw_rectUnit : (R.rectUnit B).hom.raw =
    R.rep.unit.hom ≫ R.rectW.map (eqToHom (Box.window_base B.k).symm) := rfl

theorem rectAtom_unit :
    R.rectAtom B _ (R.rectUnit B) = (R.cert.rectangular Seam).unitAtom :=
  ((R.cert.rectangular Seam).unitAtom_local (R.stitch_rect B (fun _ => R.ref)).onTw
    (Twist.inflate_base ..).symm).symm

variable [LinearOrder I]

theorem unit_rectPt :
    R.frame.unitPt B = R.rectPt B (fun _ => R.ref) (R.rectUnit B) :=
  (R.frameBoxFast.thread_unit B).eq (R.thread_rectPt B _ _) (R.rectAtom_unit B).symm

theorem unit_rectIso :
    (R.frame.unitPt B).val.hom ≫ (R.rectIso B (fun _ => R.ref)).hom =
      (reps _).map (R.rectUnit B).hom := by
  have h : (R.frame.unitPt B).val = (R.rectPt B _ (R.rectUnit B)).val :=
    eq_of_heq (Pt.mk.inj (R.unit_rectPt B)).2
  rw [h]
  exact R.rectPt_iso ..


end Unit

section FamilyUnit
variable {ι : Type} (b : Budget ι) (B : ι → AxBlock ℝ I)

abbrev frectBox (d : I → Ctrl b.u Pole) :=
  Box.see (b := b) (r := R.ref) (fun i => (B i).k) d

omit [R.World] in
theorem frectFits (d : I → Ctrl b.u Pole) :
    Box.Fits b (fun i => (B i).s) (R.frectBox b B d) :=
  Box.fits_see (fun i => (B i).range_subset) d

@[instance_reducible]
def frectUnit : Vec ((R.frectDeck b B).obj (fun _ => Ctrl.const b.u R.ref)) :=
  Vec.mk (R.cert.unit (R.frectFits b B _) (fun i => (Box.window_base (B i).k).ge))

theorem eval_frectUnit (i : ι) :
    (R.frectUnit b B).push (VP.evalOver i) = R.rectUnit (B i) := rfl

variable [LinearOrder I]

theorem unit_frectPt :
    R.frame.funitPt b B = R.frectPt b B (fun _ => Ctrl.const b.u R.ref)
      (fun _ _ => R.ref_nn) (R.frectUnit b B) :=
  (R.frameBoxFast.fthread_unit b B).eq (R.thread_frectPt b B _ _ _)
    (fun i => (R.rectAtom_unit (B i)).symm)

theorem unit_frectIso :
    (R.frame.funitPt b B).val.hom ≫
      (R.frectIso b B (fun _ => Ctrl.const b.u R.ref) (fun _ _ => R.ref_nn)).hom =
        (reps _).map (R.frectUnit b B).hom := by
  have h : (R.frame.funitPt b B).val =
      (R.frectPt b B _ (fun _ _ => R.ref_nn) (R.frectUnit b B)).val :=
    eq_of_heq (Pt.mk.inj (R.unit_frectPt b B)).2
  rw [h]
  exact R.frectPt_iso ..

end FamilyUnit


section Grow

variable {B : AxBlock ℝ I} {C : AxBlock ℝ J} {d : I → Pole} {c : J → Pole}

omit [R.World] in
theorem rectBox_tw (g : R.rectBox B d = R.rectBox C c) :
    (Twist.rectangle (S := Seam) d).inflate R.ref B.k =
      (Twist.rectangle c).inflate R.ref C.k :=
  Twist.ext (congrArg Box.pole g) (by simp)

theorem rectAtom_raw (g : R.rectBox B d = R.rectBox C c)
    {v : Vec ((R.rectDeck B).obj d)} {w : Vec ((R.rectDeck C).obj c)}
    (h : v.hom.raw ≍ w.hom.raw) :
    R.rectAtom B d v = R.rectAtom C c w := by
  have ext (x y : (R.cert.rectangular Seam).Atom) (hx : x.deg = y.deg)
      (hv : x.val.hom ≍ y.val.hom) : x = y := by
    cases x; cases y; cases hx
    congr 1
    exact Vec.ext (eq_of_heq hv)
  exact ext _ _ (R.rectBox_tw g) h

@[instance_reducible]
def rectGrow (h : B.s ⊆ C.s) (g : R.rectBox B d = R.rectBox C c) :
    (RawOver.enlarge (R.palette.mono h)).obj ((R.rectDeck B).obj d) ⟶ (R.rectDeck C).obj c :=
  R.supported.move ((R.rectOn B d).trans h) (R.rectOn C c) g.le


theorem rectAtom_grow (h : B.s ⊆ C.s) (g : R.rectBox B d = R.rectBox C c) (v) :
    R.rectAtom B d v =
      R.rectAtom C c ((v.push (RawOver.enlarge (R.palette.mono h))).ap (R.rectGrow h g)) := by
  have z := (R.cert.rectangular Seam).localAtom_map ((R.stitch_rect B d).onTw.enlarge h)
    (R.stitch_rect C c).onTw (R.rectBox_tw g)
    (v.push (RawOver.enlarge (R.palette.mono h)))
  exact z.symm

variable [LinearOrder I] [LinearOrder J]
variable {u} (k : B.Sub u C) (g : R.rectBox B d = R.rectBox C c)

theorem grow_rectPt (v) :
    (R.frame.grow u k).pt (R.rectPt B d v) = R.rectPt C c
      ((v.push (RawOver.enlarge (R.palette.mono k.subset))).ap (R.rectGrow k.subset g)) :=
  ((R.thread_rectPt B d v).grow k).eq (R.thread_rectPt C c _)
    (R.rectAtom_grow k.subset g v)

include g in
theorem grow_rectPt_raw {v : Vec ((R.rectDeck B).obj d)} {w : Vec ((R.rectDeck C).obj c)}
    (h : v.hom.raw ≍ w.hom.raw) :
    (R.frame.grow u k).pt (R.rectPt B d v) = R.rectPt C c w :=
  ((R.thread_rectPt B d v).grow k).eq (R.thread_rectPt C c w)
    (R.rectAtom_raw g h)

end Grow


section FamilyGrow

variable {ι : Type} (b : Budget ι)
variable {B : ι → AxBlock ℝ I} {C : ι → AxBlock ℝ J}
variable {d : I → Ctrl b.u Pole} {c : J → Ctrl b.u Pole}

@[instance_reducible]
def frectGrow (h : ∀ i, (B i).s ⊆ (C i).s)
    (g : ∀ i, R.frectBox b B d i = R.frectBox b C c i) :
    (VP.pull id (.refl b) (fun i => R.palette.mono (h i))).obj ((R.frectDeck b B).obj d) ⟶
      (R.frectDeck b C).obj c :=
  R.cert.map ((R.frectFits b B d).enlarge h) (R.frectFits b C c) (fun i => (g i).le)

theorem eval_frectGrow (h : ∀ i, (B i).s ⊆ (C i).s)
    (g : ∀ i, R.frectBox b B d i = R.frectBox b C c i) (i : ι) :
    (VP.evalOver i).map (R.frectGrow b h g) =
      R.rectGrow (d := fun j => d j i) (c := fun j => c j i) (h i) (g i) := rfl


variable [LinearOrder I] [LinearOrder J] {u}
variable (h : ∀ i, (B i).Sub u (C i))
variable (hw : ∀ j, 0 ≤ mass (d j)) (hw' : ∀ j, 0 ≤ mass (c j))
variable (g : ∀ i, R.frectBox b B d i = R.frectBox b C c i)

theorem grow_frectPt (v) :
    (R.frame.fgrow b u h).pt (R.frectPt b B d hw v) = R.frectPt b C c hw'
      ((v.push (VP.pull id (.refl b) (fun i => R.palette.mono (h i).subset))).ap
        (R.frectGrow b (fun i => (h i).subset) g)) := by
  refine ((R.thread_frectPt b B d hw v).grow h).eq (R.thread_frectPt b C c hw' _) (fun i => ?_)
  have z := R.rectAtom_grow (d := fun j => d j i) (c := fun j => c j i)
    (h i).subset (g i) (v.push (VP.evalOver i))
  exact z

include g in
theorem grow_frectPt_raw
    {v : Vec ((R.frectDeck b B).obj d)} {w : Vec ((R.frectDeck b C).obj c)}
    (he : ∀ i, v.hom.raw i ≍ w.hom.raw i) :
    (R.frame.fgrow b u h).pt (R.frectPt b B d hw v) = R.frectPt b C c hw' w := by
  refine ((R.thread_frectPt b B d hw v).grow h).eq (R.thread_frectPt b C c hw' w) (fun i => ?_)
  exact R.rectAtom_raw (g i) (he i)

end FamilyGrow


section Stack
variable {B : AxBlock ℝ I} {C : AxBlock ℝ J} {T : AxBlock ℝ K}
variable {d : I → Pole} {c : J → Pole} {a : K → Pole}
variable (p : Forked B.s C.s T.s)
variable (g : (R.rectBox B d).plus (R.rectBox C c) = R.rectBox T a)

omit [R.World] in
theorem rectBox_plus_tw (h : (R.rectBox B d).plus (R.rectBox C c) = R.rectBox T a) :
    ((Twist.rectangle (S := Seam) d).inflate R.ref B.k).boxplus R.ref
      ((Twist.rectangle c).inflate R.ref C.k) =
    (Twist.rectangle a).inflate R.ref T.k :=
  Twist.ext (congrArg Box.pole h) (by simp)

@[instance_reducible]
def rectMul (g : (R.rectBox B d).plus (R.rectBox C c) = R.rectBox T a) :
    (R.palette.kron p).biAdd.obj ((R.rectDeck B).obj d) ((R.rectDeck C).obj c) ⟶
      (R.rectDeck T).obj a :=
  R.supported.mul p (R.rectOn B d) (R.rectOn C c) (R.rectOn T a) g.le

theorem rectAtom_mul (v w) :
    (R.cert.rectangular Seam).mulAtom (R.rectAtom B d v) (R.rectAtom C c w) =
      R.rectAtom T a ((Vec.prod (R.palette.kron p).biAdd v w).ap (R.rectMul p g)) := by
  have z := (R.cert.rectangular Seam).mulAtom_local p (R.stitch_rect B d).onTw
    (R.stitch_rect C c).onTw (R.stitch_rect T a).onTw (R.rectBox_plus_tw g) v w
  exact z


variable [LinearOrder I] [LinearOrder J] [LinearOrder K]

theorem stack_rectPt {u t}
    (h : B.Sub u T) (k : C.Sub t T) (hd : Disjoint B.s C.s)
    (g : (R.rectBox B d).plus (R.rectBox C c) = R.rectBox T a)
    (v w) :
    (R.frame.stack u t h k hd).pt (R.rectPt B d v) (R.rectPt C c w) =
      R.rectPt T a ((Vec.prod (R.palette.kron (h.fork k hd)).biAdd v w).ap
        (R.rectMul (h.fork k hd) g)) :=
  ((R.thread_rectPt B d v).stack (R.thread_rectPt C c w) h k hd).eq (R.thread_rectPt T a _)
    (R.rectAtom_mul (h.fork k hd) g v w)
end Stack

section FamilyStack
variable {ι : Type} (b : Budget ι)
variable {B : ι → AxBlock ℝ I} {C : ι → AxBlock ℝ J} {T : ι → AxBlock ℝ K}
variable {d : I → Ctrl b.u Pole} {c : J → Ctrl b.u Pole} {a : K → Ctrl b.u Pole}
variable (p : ∀ i, Forked (B i).s (C i).s (T i).s)

@[instance_reducible]
def frectMul (g : ∀ i, (R.frectBox b B d i).plus (R.frectBox b C c i) = R.frectBox b T a i) :
    (R.palette.tensor p).obj ((R.frectDeck b B).obj d) ((R.frectDeck b C).obj c) ⟶
      (R.frectDeck b T).obj a :=
  R.cert.mul p (R.frectFits b B d) (R.frectFits b C c) (R.frectFits b T a)
    (fun i => (g i).le)


theorem eval_frectMul
    (g : ∀ i, (R.frectBox b B d i).plus (R.frectBox b C c i) = R.frectBox b T a i)
    (i : ι) :
    (VP.evalOver i).map (R.frectMul b p g) =
      R.rectMul (d := fun j => d j i) (c := fun j => c j i) (a := fun j => a j i)
        (p i) (g i) := rfl

variable [LinearOrder I] [LinearOrder J] [LinearOrder K]

theorem stack_frectPt {u t}
    (h : ∀ i, (B i).Sub u (T i)) (k : ∀ i, (C i).Sub t (T i))
    (hd : ∀ i, Disjoint (B i).s (C i).s)
    (wd : ∀ j, 0 ≤ mass (d j)) (wc : ∀ j, 0 ≤ mass (c j)) (wa : ∀ j, 0 ≤ mass (a j))
    (g : ∀ i, (R.frectBox b B d i).plus (R.frectBox b C c i) = R.frectBox b T a i)
    (v w) :
    (R.frame.fstack b u t h k hd).pt (R.frectPt b B d wd v) (R.frectPt b C c wc w) =
      R.frectPt b T a wa ((Vec.prod (R.palette.tensor (fun i => (h i).fork (k i) (hd i))) v w).ap
        (R.frectMul b (fun i => (h i).fork (k i) (hd i)) g)) := by
  refine ((R.thread_frectPt b B d wd v).stack (R.thread_frectPt b C c wc w) h k hd).eq
    (R.thread_frectPt b T a wa _) (fun i => ?_)
  have z := R.rectAtom_mul (d := fun j => d j i) (c := fun j => c j i) (a := fun j => a j i)
    ((h i).fork (k i) (hd i)) (g i) (v.push (VP.evalOver i)) (w.push (VP.evalOver i))
  exact z

end FamilyStack
end BSD.P2.Realization

end OAI.NumberTheory.BirchSwinnertonDyer

module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.MatrixTransport
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.MatrixBeacon
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Atom

/-!
# Reading high points on a scalar window

A high point has a faithful reading: a global twist-tagged vector
(“atom”), or an array thereof for a family. Elementary transactions
transport these readings unchanged, or by reindexing, or by
multiplication.

These reading rules and `Beacon.test` are a calculus of coherence for
points at **all** twists.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
open CategoryTheory Log SharedCat _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound
variable {A I J : Type} [Finite I] [LinearOrder I] [Finite J] [LinearOrder J]
variable {P S R : Type*} [Ring R]
  [AddCommGroup P] [PartialOrder P] [IsOrderedAddMonoid P] [Apart P]
  [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S] [SeamFlip S]
  [Apart S] [Nulls S] [Mass P ℝ] [Mass S ℝ]
  [Controls P] [Controls S] [ControlsMass P] [ControlsMass S] [ControlsFlip S]
  [AtlasOf P]
variable {r : P} {hr : 0 ≤ mass r} {L : Plot R} {M : Support A R}


namespace ScalarCore

variable (W : ScalarCore (WideLayout A S hr) L M) [W.Framed]

section Point
variable [SeamSite S]
variable (B : AxBlock A I) {D : Twist I P S} (p : D.Wide)

abbrev VecAt := Vec ((W.shoulder B).atD p)

@[instance_reducible] def ptOf (v : W.VecAt B p) : Pt (W.mat B) :=
  (W.shoulder B).encode p v

@[instance_reducible] def atomOf (v : W.VecAt B p) : W.Atom :=
  W.localAtom (Twist.Wide.on B p hr) v

inductive Read : Pt (W.mat B) → W.Atom → Prop
| mk {D : Twist I P S} (p : D.Wide) (v : W.VecAt B p) :
  Read (W.ptOf B p v) (W.atomOf B p v)


variable {W B}

theorem Read.over {x a} (h : W.Read B x a) : a.Over B.s := by
  cases h; exact .localAtom _ _

theorem Read.eq_iff {x a} (h : W.Read B x a) {y c} (k : W.Read B y c) :
    x = y ↔ a = c := by
  obtain @⟨D,p,v⟩ := h
  obtain @⟨E,q,w⟩ := k
  have : D = E → (W.ptOf B p v = W.ptOf B q w ↔ W.atomOf B p v = W.atomOf B q w) := by
    rintro rfl
    exact ((W.shoulder B).encode_injective p).eq_iff.trans
      (W.localAtom_injective _).eq_iff.symm
  constructor
  · intro e
    exact (this (congrArg Pt.deg e)).mp e
  · intro e
    exact (this (Twist.inflate_injective r B.k (congrArg Atom.deg e))).mpr e

theorem Read.unique {x a} (h : W.Read B x a) {y} (k : W.Read B y a) :
    x = y := (h.eq_iff k).mpr rfl

variable (W B)

theorem read_wide (x : Pt (W.mat B)) (p : x.deg.Wide) :
    ∃ a, W.Read B x a := by
  obtain ⟨v,e⟩ := (W.shoulder B).exists_encode x p
  exact ⟨W.atomOf B p v, (congrArg (fun y => W.Read B y _) e).mpr (.mk p v)⟩

theorem beacon : Beacon ((atlas P).rays I S) (W.Read B) where
  weak := (W.shoulder B).weak
  enough := (W.shoulder B).often.mono fun _ h _ => W.read_wide B _ h
  faithful h k := h.unique k


theorem read_of (v : W.VecAt B p) {x a} (hx : x = W.ptOf B p v)
    (ha : W.atomOf B p v = a) : W.Read B x a := by
  rw [hx, ← ha]; exact .mk p v

variable {W B}

theorem Read.grow {x a} (h : W.Read B x a) {C : AxBlock A J}
    (e : I ↪ J) (k : B.Sub e C) :
    W.Read C ((W.grow e k).pt x) a := by
  obtain @⟨D,p,v⟩ := h
  let Mv := W.growMove e k
  refine W.read_of C (Mv.wide p) _ (Mv.pt_encode p v) ?_
  have d := Twist.Wide.on B p hr
  have d' := Twist.Wide.on C (Mv.wide p) hr
  let v' := v.push (RawOver.enlarge (M.mono k.subset))
  have z := W.localAtom_map (d.enlarge k.subset) d' (k.inflate r D).symm v'
  exact z

variable (W) in
theorem flow_grow {C : AxBlock A J} (e : I ↪ J) (h : B.Sub e C) :
    Pt.Flow ((atlas P).rays I S) ((atlas P).rays J S) (W.grow e h).pt :=
  (W.growMove e h).flow

end Point


variable [ControlsAtlas P]
variable {ι : Type} (b : Budget ι) [SeamSite (Ctrl b.u S)]
variable (B : ι → AxBlock A I) {D : Twist I (Ctrl b.u P) (Ctrl b.u S)} (p : D.Wide)

abbrev FVecAt := Vec ((W.fshoulder b B).atD p)

@[instance_reducible] def fptOf (v : W.FVecAt b B p) : Pt (W.fmat b B) :=
  (W.fshoulder b B).encode p v

@[instance_reducible] def fatomOf (v : W.FVecAt b B p) (i : ι) : W.Atom :=
  W.localAtom ((Twist.Wide.window b B p hr).on i) (v.push (VP.evalOver i))

inductive FRead : Pt (W.fmat b B) → (ι → W.Atom) → Prop
| mk {D : Twist I (Ctrl b.u P) (Ctrl b.u S)} (p : D.Wide) (v : W.FVecAt b B p) :
  FRead (W.fptOf b B p v) (W.fatomOf b B p v)

variable {W b B}

theorem FRead.over {x a} (h : W.FRead b B x a) (i : ι) : (a i).Over (B i).s := by
  cases h; exact .localAtom _ _


theorem fatomOf_injective :
    Function.Injective (W.fatomOf b B p) := by
  intro v w e
  apply Vec.ext
  apply VP.Hom.ext
  intro i
  have z := W.localAtom_injective _ (congrFun e i)
  exact congrArg (fun u => u.hom.raw) z

theorem FRead.eq_iff {x a} (h : W.FRead b B x a) {y c} (k : W.FRead b B y c) :
    x = y ↔ a = c := by
  obtain @⟨D,p,v⟩ := h
  obtain @⟨E,q,w⟩ := k
  have : D = E → (W.fptOf b B p v = W.fptOf b B q w ↔ W.fatomOf b B p v = W.fatomOf b B q w) := by
    rintro rfl
    exact ((W.fshoulder b B).encode_injective p).eq_iff.trans
      (fatomOf_injective p).eq_iff.symm
  constructor
  · intro e
    exact (this (congrArg Pt.deg e)).mp e
  · intro e
    exact (this (Twist.ext_eval fun i =>
      Twist.inflate_injective r (B i).k (congrArg Atom.deg (congrFun e i)))).mpr e

theorem FRead.unique {x a} (h : W.FRead b B x a) {y} (k : W.FRead b B y a) :
    x = y := (h.eq_iff k).mpr rfl

variable (W b B)

theorem fread_wide (x : Pt (W.fmat b B)) (p : x.deg.Wide) :
    ∃ a, W.FRead b B x a := by
  obtain ⟨v,e⟩ := (W.fshoulder b B).exists_encode x p
  exact ⟨W.fatomOf b B p v, (congrArg (fun y => W.FRead b B y _) e).mpr (.mk p v)⟩

theorem fbeacon : Beacon ((atlas (Ctrl b.u P)).rays I (Ctrl b.u S)) (W.FRead b B) where
  weak := (W.fshoulder b B).weak
  enough := (W.fshoulder b B).often.mono fun _ h _ => W.fread_wide b B _ h
  faithful h k := h.unique k


theorem fread_of (v : W.FVecAt b B p) {x a} (hx : x = W.fptOf b B p v)
    (ha : W.fatomOf b B p v = a) : W.FRead b B x a := by
  rw [hx, ← ha]; exact .mk p v

variable {W b B}



theorem FRead.grow {x a} (h : W.FRead b B x a) {C : ι → AxBlock A J}
    (e : I ↪ J) (k : ∀ i, (B i).Sub e (C i)) :
    W.FRead b C ((W.fgrow b e k).pt x) a := by
  obtain @⟨D,p,v⟩ := h
  let Mv := W.fgrowMove b e k
  refine W.fread_of b C (Mv.wide p) _ (Mv.pt_encode p v) ?_
  funext i
  have d := (Twist.Wide.window b B p hr).on i
  have d' := (Twist.Wide.window b C (Mv.wide p) hr).on i
  let v' := (v.push (VP.evalOver i)).push (RawOver.enlarge (M.mono (k i).subset))
  have z := W.localAtom_map (d.enlarge (k i).subset) d' (fgrow_same b e k D i) v'
  exact z


theorem FRead.eval [SeamSite S] {x a} (h : W.FRead b B x a) (i : ι) :
    W.Read (B i) ((W.eval b B i).pt x) (a i) := by
  obtain @⟨D,p,v⟩ := h
  let Mv := W.evalMove b B i
  refine W.read_of (B i) (Mv.wide p) _ (Mv.pt_encode p v) ?_
  exact congrArg (W.atomOf (B i) (Mv.wide p)) (Vec.ap_id (v.push (VP.evalOver i)))

variable {κ : Type} {b' : Budget κ} [SeamSite (Ctrl b'.u S)]

theorem FRead.reidx {x a} (h : W.FRead b B x a)
    (f : κ → ι) (le : (b.comp f).Le b') (lin : Lin b'.u (b.u ∘ f)) :
    W.FRead b' (fun j => B (f j)) ((W.reidx B f le lin).pt x) (a ∘ f) := by
  obtain @⟨D,p,v⟩ := h
  let Mv := W.reidxMove B f le lin
  refine W.fread_of b' (fun j => B (f j)) (Mv.wide p) _ (Mv.pt_encode p v) ?_
  exact congrArg (W.fatomOf b' (fun j => B (f j)) (Mv.wide p)) (Vec.ap_id (v.push (VP.pull f le _)))


variable (W b)

theorem flow_fgrow {C : ι → AxBlock A J} (e : I ↪ J) (h : ∀ i, (B i).Sub e (C i)) :
    Pt.Flow ((atlas (Ctrl b.u P)).rays I (Ctrl b.u S))
      ((atlas (Ctrl b.u P)).rays J (Ctrl b.u S)) (W.fgrow b e h).pt :=
  (W.fgrowMove b e h).flow

variable (B)
theorem flow_eval [SeamSite S] (i : ι) :
    Pt.Flow ((atlas (Ctrl b.u P)).rays I (Ctrl b.u S))
      ((atlas P).rays I S) (W.eval b B i).pt :=
  (W.evalMove b B i).flow

variable {b}
theorem flow_reidx (f : κ → ι) (le : (b.comp f).Le b') (lin : Lin b'.u (b.u ∘ f)) :
    Pt.Flow ((atlas (Ctrl b.u P)).rays I (Ctrl b.u S))
      ((atlas (Ctrl b'.u P)).rays I (Ctrl b'.u S))
      (W.reidx B f le lin).pt :=
  (W.reidxMove B f le lin).flow
end ScalarCore

variable {W : Scalar (WideLayout A S hr) L M} [W.Framed]
variable {K : Type} [Finite K] [LinearOrder K]

theorem ScalarCore.Read.stack [SeamSite S]
    {B : AxBlock A I} {C : AxBlock A J} {T : AxBlock A K}
    {x a} (p : W.Read B x a) {y c} (q : W.Read C y c)
    (e : I ↪ K) (f : J ↪ K) (h : B.Sub e T) (k : C.Sub f T) (hd : Disjoint B.s C.s) :
    W.Read T ((W.stack e f h k hd).pt x y) (W.mulAtom a c) := by
  obtain @⟨D,p,v⟩ := p
  obtain @⟨E,q,w⟩ := q
  let m := W.combine e f h k hd
  refine W.read_of T (m.wide p q) _ (m.pt_encode p q v w) ?_
  have z := W.mulAtom_local (h.fork k hd) (Twist.Wide.on B p hr) (Twist.Wide.on C q hr)
    (Twist.Wide.on T (m.wide p q) hr) (h.inflate_joinMap k r D E).symm v w
  exact z.symm


theorem ScalarCore.FRead.stack [ControlsAtlas P]
    {ι : Type} {b : Budget ι} [SeamSite (Ctrl b.u S)]
    {B : ι → AxBlock A I} {C : ι → AxBlock A J} {T : ι → AxBlock A K}
    {x a} (p : W.FRead b B x a) {y c} (q : W.FRead b C y c)
    (e : I ↪ K) (f : J ↪ K)
    (h : ∀ i, (B i).Sub e (T i)) (k : ∀ i, (C i).Sub f (T i))
    (hd : ∀ i, Disjoint (B i).s (C i).s) :
    W.FRead b T ((W.fstack b e f h k hd).pt x y) (fun i => W.mulAtom (a i) (c i)) := by
  obtain @⟨D,p,v⟩ := p
  obtain @⟨E,q,w⟩ := q
  let m := W.fcombine b e f h k hd
  refine W.fread_of b T (m.wide p q) _ (m.pt_encode p q v w) ?_
  funext i
  have z := W.mulAtom_local ((h i).fork (k i) (hd i))
    ((Twist.Wide.window b B p hr).on i) ((Twist.Wide.window b C q hr).on i)
    ((Twist.Wide.window b T (m.wide p q) hr).on i)
    ((h i).inflate_fjoinMap (k i) r D E i).symm (v.push (VP.evalOver i)) (w.push (VP.evalOver i))
  exact z.symm


namespace Scalar

variable (W)

section Point
variable [SeamSite S] (B : AxBlock A I)

@[instance_reducible] def unitVec : W.VecAt B (Twist.wide_base r hr) :=
  Vec.mk (W.hereUnit (Twist.Wide.on B (Twist.wide_base r hr) hr) (Twist.inflate_base ..).ge)

@[instance_reducible] def unitPt : Pt (W.mat B) := W.ptOf B _ (W.unitVec B)

@[simp] theorem deg_unitPt : (W.unitPt B).deg = Twist.base r := rfl

theorem read_unitPt : W.Read B (W.unitPt B) W.unitAtom := by
  refine W.read_of B _ (W.unitVec B) rfl ?_
  have z := W.unitAtom_local (Twist.Wide.on B (Twist.wide_base r hr) hr)
    (Twist.inflate_base ..).symm
  exact z.symm

instance : IsIso (W.unitPt B).val.hom := by
  have g {D} (d : (WideLayout A S hr).On B.s D) (e : Twist.base r = D) :
      IsIso (W.hereUnit d e.le) := by subst D; infer_instance
  exact (W.shoulder B).encode_isIso (Twist.wide_base r hr) (W.unitVec B)
    (g (Twist.Wide.on B (Twist.wide_base r hr) hr) (Twist.inflate_base ..).symm)
end Point


variable [ControlsAtlas P]
variable {ι : Type} (b : Budget ι) [SeamSite (Ctrl b.u S)] (B : ι → AxBlock A I)

-- These two helpers take the same W b B parameters as in the family-unit
-- construction for convenience, even if some parameters are unused.
theorem funitProof {A I : Type} [Finite I] [LinearOrder I] {P S R : Type*} [Ring R]
    [AddCommGroup P] [PartialOrder P] [IsOrderedAddMonoid P] [Apart P]
    [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S] [SeamFlip S]
    [Apart S] [Nulls S] [Mass P ℝ] [Mass S ℝ] [Controls P] [Controls S]
    [ControlsMass P] [ControlsMass S] [ControlsFlip S] [AtlasOf P]
    {r : P} {hr : 0 ≤ mass r} {L : Plot R} {M : Support A R}
    (W : Scalar (WideLayout A S hr) L M) [W.Framed] [ControlsAtlas P]
    {ι : Type} (b : Budget ι) [SeamSite (Ctrl b.u S)] :
    (B : ι → AxBlock A I) →
    (Twist.base (Ctrl.const b.u r) : Twist I _ (Ctrl b.u S)).Wide :=
  fun _ => Twist.wide_base _ (fun _ => hr)

theorem funitTwist {A I : Type} [Finite I] [LinearOrder I] {P S R : Type*} [Ring R]
    [AddCommGroup P] [PartialOrder P] [IsOrderedAddMonoid P] [Apart P]
    [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S] [SeamFlip S]
    [Apart S] [Nulls S] [Mass P ℝ] [Mass S ℝ] [Controls P] [Controls S]
    [ControlsMass P] [ControlsMass S] [ControlsFlip S] [AtlasOf P]
    {r : P} {hr : 0 ≤ mass r} {L : Plot R} {M : Support A R}
    (W : Scalar (WideLayout A S hr) L M) [W.Framed] [ControlsAtlas P]
    {ι : Type} (b : Budget ι) [SeamSite (Ctrl b.u S)]
    (B : ι → AxBlock A I) (i : ι) :
    Twist.base r =
      ((Twist.base (Ctrl.const b.u r) : Twist I _ (Ctrl b.u S)).eval i).inflate r (B i).k := by
  rw [Twist.eval_base]
  exact (Twist.inflate_base ..).symm

@[instance_reducible] def funitVec : W.FVecAt b B (funitProof W b B) :=
  Vec.mk (W.unit (Twist.Wide.window b B (funitProof W b B) hr)
    (fun i => (funitTwist W b B i).le))

@[instance_reducible] def funitPt : Pt (W.fmat b B) := W.fptOf b B _ (W.funitVec b B)

@[simp] theorem deg_funitPt : (W.funitPt b B).deg = Twist.base (Ctrl.const b.u r) := rfl

theorem read_funitPt : W.FRead b B (W.funitPt b B) (fun _ => W.unitAtom) := by
  refine W.fread_of b B _ (W.funitVec b B) rfl ?_
  funext i
  have z := W.unitAtom_local ((Twist.Wide.window b B (funitProof W b B) hr).on i)
    (funitTwist W b B i)
  exact z.symm


instance : IsIso (W.funitPt b B).val.hom :=
  (W.fshoulder b B).encode_isIso (funitProof W b B) (W.funitVec b B)
    (W.isIso_unit (Twist.Wide.window b B (funitProof W b B) hr)
      (fun i => (funitTwist W b B i).le) (funitTwist W b B))

end Scalar
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

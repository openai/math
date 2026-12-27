module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.MatrixFrame
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Inflate
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.MatrixMaps
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Shoulder
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Kronecker.KronBiAdd
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Families

/-!
# Elementary window transport

Transactions on the matrix sheaves for changing window (including adjoining
axes), external products, componentwise evaluation, and family reindexing or relaxation.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P2.ScalarCore

open CategoryTheory Log SharedCat _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

variable {A I J : Type} [Finite I] [LinearOrder I] [Finite J] [LinearOrder J]
variable {P S R : Type*} [Ring R]
  [AddCommGroup P] [PartialOrder P] [IsOrderedAddMonoid P] [Apart P]
  [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S] [SeamFlip S]
  [Apart S] [Nulls S] [Mass P ℝ] [Mass S ℝ]
  [Controls P] [Controls S] [ControlsMass P] [ControlsMass S] [ControlsFlip S]
  [AtlasOf P]
variable {r : P} {hr : 0 ≤ mass r} {L : Plot R} {M : Support A R}
variable (W : ScalarCore (WideLayout A S hr) L M) [W.Framed]


section
variable {X : Type*} [Preorder X] {C : Type*} [Category* C] (F : X ⥤ C)

def reroute (x y : X) (e : x = y) : F.obj x ≅ F.obj y :=
  F.mapIso (eqToIso e)

theorem reroute_square (x x' y y' : X) (p : x ≤ x') (q : y ≤ y')
    (e : x = y) (e' : x' = y') :
    F.map (homOfLE p) ≫ (reroute F x' y' e').hom =
      (reroute F x y e).hom ≫ F.map (homOfLE q) := by
  unfold reroute
  simp only [Functor.mapIso_hom, ← F.map_comp]
  exact congrArg F.map (Subsingleton.elim _ _)
end

section Point

variable [SeamSite S]

def shoulder (B : AxBlock A I) : Shoulder ((atlas P).rays I S) (W.mat B) where
  wide := Twist.Wide
  often := (atlas P).wide_high
  weak := (W.isSheaf B).toIsWeak
  conc := W.conc B
  model := W.wide B
  iso := W.wideIso B
  naturality := W.wideIso_naturality B

variable {B : AxBlock A I} {C : AxBlock A J}
variable (e : I ↪ J) (h : B.Sub e C)

def growMove : (W.shoulder B).Move (W.shoulder C)
    (RawOver.enlarge (M.mono h.subset)) (Twist.inflateMap r e) :=
  let a {D : Twist I P S} (p : D.Wide) : (WideLayout A S hr).At C.s :=
    ⟨_, (Twist.Wide.on B p hr).enlarge h.subset⟩
  let b {D : Twist I P S} (p : D.Wide) : (WideLayout A S hr).At C.s :=
    ⟨_, Twist.Wide.on C (Twist.Wide.inflate e p hr) hr⟩
  have same {D} (p) : a (D := D) p = b p := Subtype.ext (h.inflate r D).symm
  { rays := Twist.inflateMap_rays r e _
    wide := fun p => Twist.Wide.inflate e p hr
    iso := fun p => reroute (W.localDiagram C.s) (a p) (b p) (same p)
    naturality := by
      intro D D' p p' k
      have z := reroute_square (W.localDiagram C.s) (a p) (a p') (b p) (b p')
        (Twist.inflate_mono r B.k k)
        (Twist.inflate_mono r C.k (Twist.inflate_mono r e k))
        (same p) (same p')
      exact z }

def grow : Txn (Obj.change (RawOver.enlarge (M.mono h.subset)))
    (Twist.inflateMap r e) (W.mat B) (W.mat C) :=
  (W.growMove e h).txn

end Point

variable [ControlsAtlas P]
variable {ι : Type} (b : Budget ι) [SeamSite (Ctrl b.u S)]

def fshoulder (B : ι → AxBlock A I) :
    Shoulder ((atlas (Ctrl b.u P)).rays I (Ctrl b.u S)) (W.fmat b B) where
  wide := Twist.Wide
  often := (atlas (Ctrl b.u P)).wide_high
  weak := (W.fisSheaf b B).toIsWeak
  conc := W.fconc b B
  model := W.fwide b B
  iso := W.fwideIso b B
  naturality := W.fwideIso_naturality b B


section Grow

variable {B : ι → AxBlock A I} {C : ι → AxBlock A J}
variable (e : I ↪ J) (h : ∀ i, (B i).Sub e (C i))

include h in
omit [LinearOrder I] [Finite I] [LinearOrder J] [Finite J]
  [IsOrderedAddMonoid P] [Apart P] [IsOrderedAddMonoid S] [Apart S] [Nulls S]
  [Mass P ℝ] [Mass S ℝ] [ControlsMass P] [ControlsMass S] [AtlasOf P] [ControlsAtlas P]
  [SeamSite (Ctrl b.u S)] in
theorem fgrow_same (D : Twist I (Ctrl b.u P) (Ctrl b.u S)) (i : ι) :
    (D.eval i).inflate r (B i).k =
      ((D.inflate (Ctrl.const b.u r) e).eval i).inflate r (C i).k := by
  rw [Twist.eval_inflate]
  exact ((h i).inflate r (D.eval i)).symm

def fgrowMove : (W.fshoulder b B).Move (W.fshoulder b C)
    (VP.pull id (.refl b) (fun i => M.mono (h i).subset))
    (Twist.inflateMap (Ctrl.const b.u r) e) :=
  let f := Twist.inflateMap (S := Ctrl b.u S) (Ctrl.const b.u r) e
  have fw {D} (p : Twist.Wide D) : (f D).Wide := p.inflate e (fun _ => hr)
  let s := fun i => (C i).s
  let a {D} (p : (W.fshoulder b B).wide D) : (WideLayout A S hr).Window b s :=
    ⟨_, (Twist.Wide.window b B p hr).enlarge (fun i => (h i).subset)⟩
  let a' {D} (p : (W.fshoulder b B).wide D) : (WideLayout A S hr).Window b s :=
    ⟨_, Twist.Wide.window b C (fw p) hr⟩
  have same {D} (p) : a (D := D) p = a' p :=
    Subtype.ext (funext (fgrow_same b e h D))
  { rays := Twist.inflateMap_rays (Ctrl.const b.u r) e _
    wide := fw
    iso := fun p => reroute (W.diagram b s) (a p) (a' p) (same p)
    naturality := by
      intro D D' p p' k
      have z := reroute_square (W.diagram b s) (a p) (a p') (a' p) (a' p')
        (fun i => Twist.inflate_mono r (B i).k (Twist.le_iff_eval.mp k i))
        (fun i => Twist.inflate_mono r (C i).k (Twist.le_iff_eval.mp (f.monotone k) i))
        (same p) (same p')
      exact z }

def fgrow :
    Txn (Obj.change (VP.pull id (.refl b) (fun i => M.mono (h i).subset)))
      (Twist.inflateMap (Ctrl.const b.u r) e) (W.fmat b B) (W.fmat b C) :=
  (W.fgrowMove b e h).txn

end Grow

variable (B : ι → AxBlock A I)

section Eval
variable [SeamSite S] (i : ι)

def evalMove : (W.fshoulder b B).Move (W.shoulder (B i))
    (VP.evalOver i) (Twist.evalMap b.u i) where
  rays := Twist.evalMap_rays b.u i
  wide := fun h => Twist.Wide.eval h i
  iso _ := Iso.refl _
  naturality _ _ _ := (Category.comp_id _).trans (Category.id_comp _).symm

def eval : Txn (Obj.change (VP.evalOver i)) (Twist.evalMap b.u i)
    (W.fmat b B) (W.mat (B i)) :=
  (W.evalMove b B i).txn

end Eval

variable {b} {κ : Type} {b' : Budget κ} [SeamSite (Ctrl b'.u S)]
variable (f : κ → ι) (le : (b.comp f).Le b') (lin : Lin b'.u (b.u ∘ f))

def reidxMove : (W.fshoulder b B).Move (W.fshoulder b' (fun j => B (f j)))
    (VP.pull f le fun _ => le_rfl) (Twist.reindexMap f lin) where
  rays := Twist.reindexMap_rays f lin
  wide := fun h => Twist.Wide.reindex h f lin
  iso _ := Iso.refl _
  naturality _ _ _ := (Category.comp_id _).trans (Category.id_comp _).symm

def reidx : Txn (Obj.change (VP.pull f le fun _ => le_rfl)) (Twist.reindexMap f lin)
    (W.fmat b B) (W.fmat b' (fun j => B (f j))) :=
  (W.reidxMove B f le lin).txn

end BSD.P2.ScalarCore

namespace BSD.P2

open CategoryTheory Log SharedCat

section
variable {A I J K ι : Type}
  {P S R : Type*} [AddCommGroup P] [PartialOrder P]
  [AddCommGroup S] [PartialOrder S] [SeamFlip S]
  {e : I ↪ K} {f : J ↪ K}

theorem AxBlock.Sub.fork {B : AxBlock A I} {C : AxBlock A J} {T : AxBlock A K}
    (h : B.Sub e T) (k : C.Sub f T) (hd : Disjoint B.s C.s) :
    Forked B.s C.s T.s := ⟨h.subset,k.subset,hd⟩

theorem Scalar.tight_hereMul [Ring R]
    {r : P} {G : Layout A P S r} {L : Plot R} {M : Support A R}
    (W : Scalar G L M)
    {s t z} (x : Forked s t z) {D E F}
    (d : G.On s D) (e : G.On t E) (f : G.On z F) (h : D.boxplus r E = F) :
    IsIso (W.hereMul x d e f h.le) := by subst F; infer_instance

variable [Controls P] [Controls S] [ControlsFlip S] {u : ι → ℝ}

theorem Twist.eval_joinMap (i : ι) (r : Ctrl u P)
    (D : Twist I (Ctrl u P) (Ctrl u S)) (E : Twist J (Ctrl u P) (Ctrl u S)) :
    (joinMap r e f D E).eval i = joinMap (r i) e f (D.eval i) (E.eval i) := by
  rw [joinMap_apply, eval_boxplus, eval_inflate, eval_inflate]
  rfl

theorem Twist.Wide.fjoinMap
    [IsOrderedAddMonoid S] [Apart S] [Nulls S]
    [Mass P ℝ] [Mass S ℝ] [ControlsMass P] [ControlsMass S]
    {D : Twist I (Ctrl u P) (Ctrl u S)} {E : Twist J (Ctrl u P) (Ctrl u S)}
    (p : D.Wide) (q : E.Wide) {r : P} (hr : 0 ≤ mass r)
    (hd : ι → Disjoint (Set.range e) (Set.range f)) :
    (Twist.joinMap (Ctrl.const u r) e f D E).Wide := by
  cases isEmpty_or_nonempty ι
  · have z : Twist.joinMap (Ctrl.const u r) e f D E = base (Ctrl.const u r) :=
      ext_eval fun i => isEmptyElim i
    rw [z]
    exact wide_base _ (fun _ => hr)
  · rename_i w
    exact p.joinMap q (fun _ => hr) (hd w.some)

theorem AxBlock.Sub.inflate_fjoinMap {B : AxBlock A I} {C : AxBlock A J} {T : AxBlock A K}
    (h : B.Sub e T) (k : C.Sub f T) (r : P)
    (D : Twist I (Ctrl u P) (Ctrl u S)) (E : Twist J (Ctrl u P) (Ctrl u S)) (i : ι) :
    ((Twist.joinMap (Ctrl.const u r) e f D E).eval i).inflate r T.k =
      ((D.eval i).inflate r B.k).boxplus r ((E.eval i).inflate r C.k) := by
  rw [Twist.eval_joinMap]
  exact h.inflate_joinMap k r _ _

end

namespace Scalar

variable {A I J : Type} [Finite I] [LinearOrder I] [Finite J] [LinearOrder J]
variable {P S R : Type*} [Ring R]
  [AddCommGroup P] [PartialOrder P] [IsOrderedAddMonoid P] [Apart P]
  [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S] [SeamFlip S]
  [Apart S] [Nulls S] [Mass P ℝ] [Mass S ℝ]
  [Controls P] [Controls S] [ControlsMass P] [ControlsMass S] [ControlsFlip S]
  [AtlasOf P]
variable {r : P} {hr : 0 ≤ mass r} {L : Plot R} {M : Support A R}
variable (W : Scalar (WideLayout A S hr) L M) [W.Framed]
variable {K : Type} [Finite K] [LinearOrder K]

section Point
variable [SeamSite S]
  {B : AxBlock A I} {C : AxBlock A J} {T : AxBlock A K}
  (e : I ↪ K) (f : J ↪ K)
  (h : B.Sub e T) (k : C.Sub f T) (hd : Disjoint B.s C.s)

def combine : (W.shoulder B).Combine (W.shoulder C) (W.shoulder T)
    (M.kron (h.fork k hd)).biAdd (Twist.joinMap r e f) :=
  let τ := Twist.joinMap (S := S) r e f
  have wide {D E} (p : Twist.Wide D) (q : Twist.Wide E) : (τ D E).Wide :=
    p.joinMap q hr (h.disjoint k hd)
  let x := h.fork k hd
  { rays_left := Twist.joinMap_left_rays r e f _
    rays_right := Twist.joinMap_right_rays r e f _
    wide := wide
    iso := by
      intro D E p q
      have hp := Twist.Wide.on B p hr
      have hq := Twist.Wide.on C q hr
      have hw := Twist.Wide.on T (wide p q) hr
      have he := (h.inflate_joinMap k r D E).symm
      let z := @asIso _ _ _ _ _ (W.tight_hereMul x hp hq hw he)
      exact z
    naturality := by
      intro D E D' E' p q p' q' i j
      have z := W.laws.mul_nat x
        (Twist.Wide.on B p hr) (Twist.Wide.on C q hr) (Twist.Wide.on T (wide p q) hr)
        (Twist.Wide.on B p' hr) (Twist.Wide.on C q' hr) (Twist.Wide.on T (wide p' q') hr)
        (h.inflate_joinMap k r D E).ge (h.inflate_joinMap k r D' E').ge
        (Twist.inflate_mono r B.k i)
        (Twist.inflate_mono r C.k j)
        (Twist.inflate_mono r T.k (τ.monotone i j))
      exact z }

def stack :
    Stack (M.kron (h.fork k hd)).biAdd.day (Twist.joinMap r e f)
      (W.mat B) (W.mat C) (W.mat T) :=
  (W.combine e f h k hd).stack

end Point

variable [ControlsAtlas P] {ι : Type} (b : Budget ι) [SeamSite (Ctrl b.u S)]
  {B : ι → AxBlock A I} {C : ι → AxBlock A J} {T : ι → AxBlock A K}
  (e : I ↪ K) (f : J ↪ K)
  (h : ∀ i, (B i).Sub e (T i)) (k : ∀ i, (C i).Sub f (T i))
  (hd : ∀ i, Disjoint (B i).s (C i).s)

def fcombine : (W.fshoulder b B).Combine (W.fshoulder b C) (W.fshoulder b T)
    (M.tensor (fun i => (h i).fork (k i) (hd i)))
    (Twist.joinMap (Ctrl.const b.u r) e f) :=
  let τ := Twist.joinMap (S := Ctrl b.u S) (Ctrl.const b.u r) e f
  have wide {D E} (p : Twist.Wide D) (q : Twist.Wide E) : (τ D E).Wide :=
    p.fjoinMap q hr (fun i => (h i).disjoint (k i) (hd i))
  have eq := fun D E i => ((h i).inflate_fjoinMap (u := b.u) (S := S) (k i) r D E i).symm
  let x := fun i => (h i).fork (k i) (hd i)
  { rays_left := Twist.joinMap_left_rays _ e f _
    rays_right := Twist.joinMap_right_rays _ e f _
    wide := wide
    iso := by
      intro D E p q
      have hp := Twist.Wide.window b B p hr
      have hq := Twist.Wide.window b C q hr
      have hw := Twist.Wide.window b T (wide p q) hr
      let z := @asIso _ _ _ _ _
        (W.isIso_mul x hp hq hw (fun i => (eq D E i).le) (eq D E))
      exact z
    naturality := by
      intro D E D' E' p q p' q' g j
      have z := W.mul_nat x
        (Twist.Wide.window b B p hr)
        (Twist.Wide.window b C q hr)
        (Twist.Wide.window b T (wide p q) hr)
        (Twist.Wide.window b B p' hr)
        (Twist.Wide.window b C q' hr)
        (Twist.Wide.window b T (wide p' q') hr)
        (fun i => (eq D E i).le)
        (fun i => (eq D' E' i).le)
        (fun i => Twist.inflate_mono r (B i).k (Twist.le_iff_eval.mp g i))
        (fun i => Twist.inflate_mono r (C i).k (Twist.le_iff_eval.mp j i))
        (fun i => Twist.inflate_mono r (T i).k (Twist.le_iff_eval.mp (τ.monotone g j) i))
      exact z }

def fstack :
    Stack (M.tensor (fun i => (h i).fork (k i) (hd i))).day
      (Twist.joinMap (Ctrl.const b.u r) e f)
      (W.fmat b B) (W.fmat b C) (W.fmat b T) :=
  (W.fcombine b e f h k hd).stack

end Scalar
end BSD.P2

end OAI.NumberTheory.BirchSwinnertonDyer

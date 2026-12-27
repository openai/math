module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Reading
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Transit

/-!
# Transactions for change of coefficients

Package a supported plot map carrying one scalar to another. It acts
on the generated matrix sheaves (point and family), and on global
atoms strictly entrywise.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P2.Scalar
open CategoryTheory Log SharedCat ScalarCore

section Atom
variable {A P S : Type*}
  [AddCommGroup P] [PartialOrder P] [AddCommGroup S] [PartialOrder S] [SeamFlip S]
  {r : P} {G : Layout A P S r}
variable {R R' R'' : Type*} [Ring R] [Ring R'] [Ring R'']
variable {φ : R →+* R'} {ψ : R' →+* R''}
variable {L : Plot R} {L' : Plot R'} {L'' : Plot R''}
variable {M : Support A R} {M' : Support A R'} {M'' : Support A R''}

structure Rebase (W : Scalar G L M) (W' : Scalar G L' M') where
  F : PlotHom L L'
  ok : F.Supported M M'
  eq : W.baseChange F ok = W'

namespace Rebase

variable {W : Scalar G L M} {W' : Scalar G L' M'}
variable (g : Rebase W W')

def atom (x : W.Atom) : W'.Atom := by
  rcases g with ⟨F,h,rfl⟩
  exact ⟨_,x.good,x.val.push (Raw.baseChange F.f)⟩

theorem sent : ScalarOps.Sent g.F.f W.toScalarOps W'.toScalarOps := by
  rcases g with ⟨F,h,rfl⟩
  exact W.sent_baseChange F h

theorem atom_sent (x : W.Atom) : Atom.Sent g.F.f x (g.atom x) := by
  rcases g with ⟨F,h,rfl⟩
  refine ⟨rfl,?_⟩
  have t := Raw.Sent.graph F.f x.val.hom
  exact t

theorem atom_unit : g.atom W.unitAtom = W'.unitAtom :=
  (g.atom_sent _).unique g.sent.unitAtom

theorem atom_mul (x y : W.Atom) :
    g.atom (W.mulAtom x y) = W'.mulAtom (g.atom x) (g.atom y) :=
  (g.atom_sent _).unique (g.sent.mulAtom (g.atom_sent x) (g.atom_sent y))

abbrev over (s : Set A) := RawOver.baseChange g.F.f (g.ok s)

abbrev vp {ι : Type} (b : Budget ι) (s : ι → Set A) :=
  g.F.vp (b := b) (fun i => g.ok (s i))

end Rebase
end Atom

namespace Rebase

universe coeff
variable {A I J : Type} [Finite I] [LinearOrder I] [Finite J] [LinearOrder J]
variable {P S : Type*} {R R' R'' : Type coeff} [Ring R] [Ring R'] [Ring R'']
  [AddCommGroup P] [PartialOrder P] [IsOrderedAddMonoid P] [Apart P]
  [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S] [SeamFlip S]
  [Apart S] [Nulls S] [Mass P ℝ] [Mass S ℝ]
  [Controls P] [Controls S] [ControlsMass P] [ControlsMass S] [ControlsFlip S]
  [AtlasOf P]
variable {r : P} {hr : 0 ≤ mass r} {L : Plot R} {M : Support A R}
variable {L' : Plot R'} {L'' : Plot R''} {M' : Support A R'} {M'' : Support A R''}
variable {W : Scalar (WideLayout A S hr) L M} [W.Framed]
variable {W' : Scalar (WideLayout A S hr) L' M'} [W'.Framed]
variable {W'' : Scalar (WideLayout A S hr) L'' M''} [W''.Framed]
variable (g : Rebase W W')

section Moves
section Point
variable [SeamSite S] (B : AxBlock A I)

def move : (W.shoulder B).Move (W'.shoulder B) (g.over B.s) (TMap.id _) := by
  rcases g with ⟨F,h,rfl⟩
  exact {
    rays := .id _
    wide := fun p => p
    iso := fun _ => Iso.refl _
    naturality := fun _ _ _ => (Category.comp_id _).trans (Category.id_comp _).symm
  }

def txn : Txn (Obj.change (g.over B.s)) (TMap.id _) (W.mat B) (W'.mat B) :=
  (g.move B).txn

theorem flow :
    Pt.Flow ((atlas P).rays I S) ((atlas P).rays I S) (g.txn B).pt :=
  (g.move B).flow

variable {B}

theorem read {x a} (r : W.Read B x a) : W'.Read B ((g.txn B).pt x) (g.atom a) := by
  obtain ⟨p,v⟩ := r
  refine W'.read_of B p _ ((g.move B).pt_encode p v) ?_
  rcases g with ⟨F,h,rfl⟩
  let v' : (W.baseChange F h).VecAt B p := v.push (RawOver.baseChange F.f (h B.s))
  have e := congrArg ((W.baseChange F h).atomOf B p) (Vec.ap_id v')
  exact e

end Point

variable [ControlsAtlas P]
variable {ι : Type} (b : Budget ι) [SeamSite (Ctrl b.u S)] (B : ι → AxBlock A I)

def fmove : (W.fshoulder b B).Move (W'.fshoulder b B)
    (g.vp b (fun i => (B i).s)) (TMap.id _) := by
  rcases g with ⟨F,h,rfl⟩
  exact {
    rays := .id _
    wide := fun p => p
    iso := fun _ => Iso.refl _
    naturality := fun _ _ _ => (Category.comp_id _).trans (Category.id_comp _).symm
  }

def ftxn : Txn (Obj.change (g.vp b (fun i => (B i).s))) (TMap.id _) (W.fmat b B) (W'.fmat b B) :=
  (g.fmove b B).txn

theorem fflow :
    Pt.Flow ((atlas (Ctrl b.u P)).rays I (Ctrl b.u S))
      ((atlas (Ctrl b.u P)).rays I (Ctrl b.u S)) (g.ftxn b B).pt :=
  (g.fmove b B).flow

variable {b B}

theorem fread {x a} (r : W.FRead b B x a) :
    W'.FRead b B ((g.ftxn b B).pt x) (fun i => g.atom (a i)) := by
  obtain ⟨p,v⟩ := r
  refine W'.fread_of b B p _ ((g.fmove b B).pt_encode p v) ?_
  rcases g with ⟨F,h,rfl⟩
  let v' : (W.baseChange F h).FVecAt b B p := v.push (F.vp (fun i => h (B i).s))
  have e := congrArg ((W.baseChange F h).fatomOf b B p) (Vec.ap_id v')
  exact e

end Moves

/-! ### Coherence -/

variable {K : Type} [Finite K] [LinearOrder K]

section Point
variable [SeamSite S]
variable (B : AxBlock A I)

theorem unit :
    (g.txn B).pt (W.unitPt B) = W'.unitPt B :=
  ((g.read (W.read_unitPt B)).eq_iff (W'.read_unitPt B)).mpr g.atom_unit

theorem self (q : Rebase W W) (e : q.F.f = RingHom.id R)
    (x : Pt (W.mat B)) :
    (q.txn B).pt x = x := by
  refine (W.beacon B).test (W.beacon B) (q.flow B) (.id _) x ?_
  intro x a p
  refine ((q.read p).eq_iff p).mpr ?_
  have h := q.atom_sent a
  rw [e] at h
  exact h.unique (.refl _)

theorem trans (g' : Rebase W' W'') (g'' : Rebase W W'')
    (e : g'.F.f.comp g.F.f = g''.F.f) (x : Pt (W.mat B)) :
    (g'.txn B).pt ((g.txn B).pt x) = (g''.txn B).pt x := by
  refine (W.beacon B).test (W''.beacon B)
    ((g.flow B).trans (g'.flow B)) (g''.flow B) x ?_
  intro x a p
  refine ((g'.read (g.read p)).eq_iff (g''.read p)).mpr ?_
  have h := (g.atom_sent a).trans (g'.atom_sent _)
  rw [e] at h
  exact h.unique (g''.atom_sent _)

variable {B} {C : AxBlock A J} {D : AxBlock A K}

theorem grow {e} (h : B.Sub e C)
    (x : Pt (W.mat B)) :
    (g.txn C).pt ((W.grow e h).pt x) =
    (W'.grow e h).pt ((g.txn B).pt x) :=
  (W.beacon B).test (W'.beacon C)
    ((W.flow_grow e h).trans (g.flow C))
    ((g.flow B).trans (W'.flow_grow e h)) x
    fun _ _ p => (g.read (p.grow e h)).unique ((g.read p).grow e h)

theorem stack {e f}
    (h : B.Sub e D)
    (k : C.Sub f D)
    (hd : Disjoint B.s C.s)
    (x : Pt (W.mat B)) (y : Pt (W.mat C)) :
    (g.txn D).pt ((W.stack e f h k hd).pt x y) =
    (W'.stack e f h k hd).pt ((g.txn B).pt x) ((g.txn C).pt y) := by
  let P := W.combine e f h k hd
  let Q := W'.combine e f h k hd
  refine (W.beacon B).test (W'.beacon D)
    ((P.flow_right y).trans (g.flow D))
    ((g.flow B).trans (Q.flow_right _)) x ?_
  intro x _ p
  refine (W.beacon C).test (W'.beacon D)
    ((P.flow_left x).trans (g.flow D))
    ((g.flow C).trans (Q.flow_left _)) y ?_
  intro y _ q
  refine ((g.read (p.stack q e f h k hd)).eq_iff
    ((g.read p).stack (g.read q) e f h k hd)).mpr ?_
  exact g.atom_mul _ _
end Point


variable [ControlsAtlas P] {ι : Type} (b : Budget ι) [SeamSite (Ctrl b.u S)]
variable (B : ι → AxBlock A I)

theorem funit :
    (g.ftxn b B).pt (W.funitPt b B) = W'.funitPt b B :=
  ((g.fread (W.read_funitPt b B)).eq_iff (W'.read_funitPt b B)).mpr (funext fun _ => g.atom_unit)

theorem fself (q : Rebase W W) (e : q.F.f = RingHom.id R)
    (x : Pt (W.fmat b B)) :
    (q.ftxn b B).pt x = x := by
  refine (W.fbeacon b B).test (W.fbeacon b B) (q.fflow b B) (.id _) x ?_
  intro x a p
  refine ((q.fread p).eq_iff p).mpr ?_
  funext i
  have h := q.atom_sent (a i)
  rw [e] at h
  exact h.unique (.refl _)

theorem ftrans (g' : Rebase W' W'') (g'' : Rebase W W'')
    (e : g'.F.f.comp g.F.f = g''.F.f) (x : Pt (W.fmat b B)) :
    (g'.ftxn b B).pt ((g.ftxn b B).pt x) = (g''.ftxn b B).pt x := by
  refine (W.fbeacon b B).test (W''.fbeacon b B)
    ((g.fflow b B).trans (g'.fflow b B)) (g''.fflow b B) x ?_
  intro x a p
  refine ((g'.fread (g.fread p)).eq_iff (g''.fread p)).mpr ?_
  funext i
  have h := (g.atom_sent (a i)).trans (g'.atom_sent _)
  rw [e] at h
  exact h.unique (g''.atom_sent _)

variable {B} {C : ι → AxBlock A J} {D : ι → AxBlock A K}

theorem fgrow {e} (h : ∀ i, (B i).Sub e (C i))
    (x : Pt (W.fmat b B)) :
    (g.ftxn b C).pt ((W.fgrow b e h).pt x) =
    (W'.fgrow b e h).pt ((g.ftxn b B).pt x) :=
  (W.fbeacon b B).test (W'.fbeacon b C)
    ((W.flow_fgrow b e h).trans (g.fflow b C))
    ((g.fflow b B).trans (W'.flow_fgrow b e h)) x
    fun _ _ p => (g.fread (p.grow e h)).unique ((g.fread p).grow e h)

theorem fstack {e f}
    (h : ∀ i, (B i).Sub e (D i))
    (k : ∀ i, (C i).Sub f (D i))
    (hd : ∀ i, Disjoint (B i).s (C i).s)
    (x : Pt (W.fmat b B)) (y : Pt (W.fmat b C)) :
    (g.ftxn b D).pt ((W.fstack b e f h k hd).pt x y) =
    (W'.fstack b e f h k hd).pt ((g.ftxn b B).pt x) ((g.ftxn b C).pt y) := by
  let P := W.fcombine b e f h k hd
  let Q := W'.fcombine b e f h k hd
  refine (W.fbeacon b B).test (W'.fbeacon b D)
    ((P.flow_right y).trans (g.fflow b D))
    ((g.fflow b B).trans (Q.flow_right _)) x ?_
  intro x _ p
  refine (W.fbeacon b C).test (W'.fbeacon b D)
    ((P.flow_left x).trans (g.fflow b D))
    ((g.fflow b C).trans (Q.flow_left _)) y ?_
  intro y _ q
  refine ((g.fread (p.stack q e f h k hd)).eq_iff
    ((g.fread p).stack (g.fread q) e f h k hd)).mpr ?_
  funext i
  exact g.atom_mul _ _

variable (B)

theorem eval [SeamSite S] (i : ι) (x : Pt (W.fmat b B)) :
    (g.txn (B i)).pt ((W.eval b B i).pt x) =
    (W'.eval b B i).pt ((g.ftxn b B).pt x) :=
  (W.fbeacon b B).test (W'.beacon (B i))
    ((W.flow_eval b B i).trans (g.flow (B i)))
    ((g.fflow b B).trans (W'.flow_eval b B i)) x
    fun _ _ p => (g.read (p.eval i)).unique ((g.fread p).eval i)

theorem reidx {κ : Type} {b' : Budget κ} [SeamSite (Ctrl b'.u S)]
    (f : κ → ι) (le : (b.comp f).Le b') (lin : Bound.Lin b'.u (b.u ∘ f))
    (x : Pt (W.fmat b B)) :
    (g.ftxn b' (fun j => B (f j))).pt ((W.reidx B f le lin).pt x) =
    (W'.reidx B f le lin).pt ((g.ftxn b B).pt x) :=
  (W.fbeacon b B).test (W'.fbeacon b' _)
    ((W.flow_reidx B f le lin).trans (g.fflow b' (fun j => B (f j))))
    ((g.fflow b B).trans (W'.flow_reidx B f le lin)) x
    fun _ _ p => (g.fread (p.reidx f le lin)).unique ((g.fread p).reidx f le lin)

end Rebase
end BSD.P2.Scalar

/-! ### A composition helper to express transactions for a specified composite base change -/

namespace BSD
open CategoryTheory P2 Log SharedCat

namespace P2.Txn

private theorem push_ext {A B : Type*} [Category* A] [Category* B]
    [HasVectors A] [HasVectors B] {F : A ⥤ B} (p q : Vec.Push F)
    (h : ∀ {X} (v : Vec X), p.op v = q.op v) : p = q := by
  have e : p.iso = q.iso := by
    apply Iso.ext
    have a := p.law Vec.one
    have b := q.law Vec.one
    rw [h, b] at a
    change _ ≫ F.map (𝟙 _) = _ ≫ F.map (𝟙 _) at a
    rw [F.map_id, Category.comp_id, Category.comp_id] at a
    exact a.symm
  have f : @p.op = @q.op := funext fun _ => funext h
  cases p; cases q
  congr

universe h
variable {I J K : Type*} [Finite I] [LinearOrder I] [Finite J] [LinearOrder J]
  [Finite K] [LinearOrder K]
variable {T : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
variable {U : Type*} [AddCommGroup U] [Preorder U] [IsOrderedAddMonoid U]
variable {V : Type*} [AddCommGroup V] [Preorder V] [IsOrderedAddMonoid V]
variable {A B C : Type*} [Category.{h} A] [Category.{h} B] [Category.{h} C]
  [Preadditive A] [Preadditive B] [Preadditive C]
  [HasVectors A] [HasVectors B] [HasVectors C]
variable {F : A ⥤ B} [F.Additive] [Vec.Push F] {G : B ⥤ C} [G.Additive] [Vec.Push G]
variable {X : Sh I T (Obj A)} {Y : Sh J U (Obj B)} {Z : Sh K V (Obj C)}
variable {τ : TMap T U} {σ : TMap U V}

def chainChange (f : Txn (Obj.change F) τ X Y) (g : Txn (Obj.change G) σ Y Z)
    (H : A ⥤ C) [H.Additive] (e : F ⋙ G = H) (υ : TMap T V) (h : τ.trans σ = υ) :
    Txn (Obj.change H) υ X Z := by
  subst H υ
  exact f.trans g

theorem pt_chainChange (f : Txn (Obj.change F) τ X Y) (g : Txn (Obj.change G) σ Y Z)
    (H : A ⥤ C) [H.Additive] [p : Vec.Push H]
    (e : F ⋙ G = H) (υ : TMap T V) (h : τ.trans σ = υ)
    (hp : ∀ {D} (v : Vec D), v.push H ≍ (v.push F).push G)
    (x : Pt X) :
    (f.chainChange g H e υ h).pt x = g.pt (f.pt x) := by
  subst H υ
  have : p = Vec.pushComp F G := push_ext _ _ (fun v => eq_of_heq (hp v))
  subst p
  let := Vec.pushComp F G
  have k : (inferInstance : Vec.Push (Obj.change (F ⋙ G))) =
      Vec.pushComp (Obj.change F) (Obj.change G) :=
    push_ext _ _ (Obj.vec_change_comp F G)
  unfold inferInstance at k
  rw [k]
  exact f.pt_trans g x

end P2.Txn
end BSD

end OAI.NumberTheory.BirchSwinnertonDyer

module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.GlassAQ
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Motion.Spectator
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Motion.Press
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Frame
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Flow
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Raw
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Virtual
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PMatRepr
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FrameG
import OAI.NumberTheory.BirchSwinnertonDyer.FiberKernel


/-!
## Working at one panel of slots

Singleton window with a chosen axes shape and support. Rational glass.
Comparison of leg-model inertia to displayed taxes.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

@[expose] public noncomputable section

open _root_.CategoryTheory CategoryTheory Limits BSD.P2 BSD.SharedCat BSD.Log

namespace BSD.P4.Motion

structure Panel (C : Context) (d : Type) where
  B : AxBlock ℝ d
  allowed : C.model.Allows B

variable {C : Context} {d : Type} [Fintype d] [LinearOrder d]

namespace Panel

variable (p : Panel C d)

@[instance_reducible] def W : WX C where
  α := Unit
  I := d
  b := budget
  B _ := p.B
  allows _ := p.allowed

lemma valid (w : Wrd d) : p.W.Valid (fun _ => w) :=
  C.model.valid_point budget p.allowed w

abbrev aq := Glass.rat C.R
abbrev vp := p.W.vpG (aq (C := C))
abbrev R := (Glass.rat C.R).live p.B.s
abbrev M := MatP p.R

abbrev rX (w : Wrd d) : Sh d (Local d) (Obj p.vp) :=
  p.W.XG (Glass.rat C.R) (fun _ => w)

lemma pm (w : Wrd d) : IsPMat (localRays d) (p.rX w) :=
  p.W.isPMatG (Glass.rat C.R) (p.valid w)

abbrev dest : p.vp ⥤ p.M :=
  VP.evalOver () ⋙ RawOver.restrict p.R ⋙ Raw.toMatP _

@[instance_reducible] def desk (C : Context) (A : Set d) : Desk d where
  A := A
  b := C.R.b
  k := C.model.cost
  tate := max (C.model.cost (.minus Primary.tate)) (C.model.cost (.plus Primary.tate))

lemma bound (w : Wrd d) (D : TT d) :
    p.W.margins (p.valid w) (seat d D).leg ≤
      fun i => Ctrl.const _ ((desk C Set.univ).tax w D i) := fun _ _ =>
  add_le_add_right (Leg.margin_le _ _) _

lemma wide {w : Wrd d} {D : TT d}
    (h : D.twist.WideWith ((desk C Set.univ).tax w D)) :
    Concentrated (p.rX w) (seat d D) :=
  (p.W.frameG (Glass.rat C.R) (p.valid w) (seat d D).leg).toInertia.inZero
    ((h.const _).mono (p.bound w D))

lemma slotPm {w ps} (h : QSlot.Regular (p.rX w) ps) :
    IsPMat (localRays d) (QSlot (p.rX w) ps) := (p.pm w).qslot h

lemma repped {w} {qs : List (Cut (Local d))} {D}
    (h : QSlot.Regular (p.rX w) qs) (hc : Concentrated (QSlot (p.rX w) qs) D) :
    (reps p.vp).essImage ((Γ (QSlot (p.rX w) qs)).obj D) :=
  (p.slotPm h).repr hc

@[instance_reducible]
def line {A : Set d} {J : Type} (σ : J → (desk C A).Scale) :
    Line d J p.vp p.M where
  toDesk := desk C A
  scale := σ
  X := p.rX
  read := p.dest
  pm := p.slotPm
  repped := p.repped
  wide := p.wide

-- Sections geometry lemmas at singleton panels

open QSlot

section
variable {I T : Type*} [Finite I] [LinearOrder I]
  [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
variable {C : Type*} [Category* C] [Abelian C]

def Fresh (X : Sh I T C) (p q : Cut T) : Prop :=
  ∀ D, IsIso (inc (Γ (QSlot X [p])) q D)

variable {X : Sh I T C} {p q : Cut T} (hp : Reg X p) (h : Fresh X p q)
  {a b c d : T}

include hp h

/-- Detect on a pin after a disjoint expansion. -/
lemma detector (f : c ⟶ d) (e : d - q.val = c)
    (hz : IsZero ((Γ X).obj (c - p.val))) :
    Mono ((Γ X).map f ≫ (Γmap (π X [p])).app d) := by
  subst c
  rw [NatTrans.naturality]
  have := hp.mono_sections hz
  have : IsIso ((Γ (QSlot X [p])).map f) := h d
  infer_instance

/-- Binary split on sections when the double lowering vanishes. -/
lemma binarySplit (e : d - p.val = b) (e' : d - q.val = c)
    (z : c - p.val = a) (ha : Concentrated X a) (hz : IsZero ((Γ X).obj a))
    (hb : Concentrated X b) (f : b ⟶ d) (g : c ⟶ d) :
    IsIso (biprod.desc ((Γ X).map f) ((Γ X).map g)) := by
  subst a c b
  let u := (Γ X).map g ≫ (Γmap (π X [p])).app d
  have : IsIso u := by
    unfold u
    rw [NatTrans.naturality]
    have := (hp.ses_sections ha).isIso_g_iff.mpr hz
    have : IsIso ((Γ (QSlot X [p])).map g) := h d
    infer_instance
  have ses : IsSES ((Γ X).map f) ((Γmap (π X [p])).app d) := hp.ses_sections hb
  refine (IsSES.biprod_inl _ _).isIso_middle ses (𝟙 _) _ u (by simp) ?_
  ext <;> simp [ses.zero, u]

end

open LegTwist

lemma slices (w : Wrd d) :
    SliceFrame (RΓ (p.rX w)) (p.W.margins (p.valid w)) (p.W.margins (p.valid w)) FrameRule := by
  exact p.W.frameG (Glass.rat C.R) (p.valid w)

abbrev tax (C : Context) := (desk C (d := d) Set.univ).tax

lemma dark (w : Wrd d) (D : TT d) (i : d)
    (h : tax C w D i ≤ -D.twist.width i) :
    IsZero ((Γ (p.rX w)).obj (seat d D)) := by
  let x := seat d D
  have hw : (-D.twist).BigOn {i} (tax C w D) := by simpa
  have hh : (-x.twist).BigOn {i} (p.W.margins (p.valid w) x.leg) := by
    exact (hw.const _).mono (fun j _ => p.bound w D j)
  exact Γ_zero_of_ge ((p.slices w x.leg).toInertia.lower hh) (by simp)

lemma fresh (w : Wrd d) (i : d) (a b : Cut p.W.P)
    (h : apart a.val b.val) : Fresh (p.rX w) (pinCut i a) (pinCut i b) := by
  intro D
  have hX := (p.pm w).toIsSheaf
  have reg := regular_singleton.mpr ((p.slices w).reg_pin hX i a)
  have m : IsIso (inc (QSlot (p.rX w) [pinCut i a]) (pinCut i b) D) :=
    reg.iso_of_mem hX List.mem_cons_self ((p.slices w).sliced.cr i h) D
  exact (sections _ _).map_isIso _

/-- One axis cut of ordinary duration promoted to local budget. -/
@[instance_reducible] def beam (i : d) (x : Cut Pole) : Cut (Local d) :=
  pinCut i ⟨Ctrl.const _ x.val, fun _ => x.2⟩

omit [Fintype d] [LinearOrder d] in
lemma seat_sub (D : TT d) (i : d) (x : Cut Pole) :
    seat d D - (beam i x).val = seat d (D - unary i x.val) := by
  rw [(seat d).sub]
  congr 1
  exact LegTwist.ext (Twist.const_unary ..).symm rfl

/-- Splitting at an isolated untaxed axis. A convenient form: it is
enough that one single and the bottom are wide. -/
lemma binary (w : Wrd d) (i : d)
    (x y : Cut Pole) (apart : apart x.val y.val)
    {B E D : TT d} (hb : D - unary i x.val = B) (he : D - unary i y.val = E)
    (hbw : B.twist.WideWith (tax C w B))
    (bot : let A := E - unary i x.val
           A.twist.WideWith (tax C w A) ∧
             tax C w A i ≤ -A.twist.width i)
    (f : seat d B ⟶ seat d D) (g : seat d E ⟶ seat d D) :
    IsIso (biprod.desc ((Γ (p.rX w)).map f) ((Γ (p.rX w)).map g)) := by
  have hp : Reg (p.rX w) (beam i x) :=
    (p.slices w).reg_pin (p.pm w).toIsSheaf _ _
  have fresh : Fresh (p.rX w) (beam i x) (beam i y) :=
    p.fresh _ _ _ _ fun _ => apart
  subst B E

  exact binarySplit hp fresh (seat_sub ..) (seat_sub ..) (seat_sub ..)
    (p.wide bot.1) (p.dark _ _ i bot.2) (p.wide hbw) f g

def Safe (C : Context) (w : Wrd d) (D : TT d) :=
  D.twist.WideWith (tax C w D)

omit [LinearOrder d] in
lemma safe_cut {w : Wrd d} {D : TT d} (h : Safe C w D)
    {i : d} (hs : ∀ j, D.twist.seam i j = 0)
    {x : Pole} (hx : tax C w D i ≤ D.twist.width i - x.width) :
    Safe C w (D - unary i x) := by
  have : tax C w (D - unary i x) = tax C w D := by
    funext; simp [tax, Desk.tax]
  unfold Safe
  rw [this]
  simp only [twist_sub, twist_unary, Twist.WideWith, Twist.BigOn,
    Twist.width_sub, Twist.seam_sub, Twist.seam_unary, sub_zero]
  apply SeamTuple.Fits.enlarge_of_zero _ (Set.subset_univ {j | j ≠ i})
  · intro j _ k hk
    have hk : k = i := not_not.mp hk.2
    rw [hk, ← SeamTuple.symm, hs, _root_.map_zero]
  · intro j hj
    have hj : j = i := not_not.mp hj.2
    subst j
    simpa
  · refine (Twist.WideWith.bigOn h _).fits.mono ?_
    intro j hj
    simp [Twist.width_unary_ne hj]

abbrev showSec (w : Wrd d) :=
  (seat d).functor ⋙ Γ (p.rX w) ⋙ Obj.change p.dest

lemma show_rep {w D} (h : Safe C w D) :
    (reps _).essImage ((p.showSec w).obj D) :=
  Obj.repr_change _ (p.repped (qs := []) (regular_nil _) (p.wide h))

lemma map_split {P Q : Type*} [Category* P] [Preadditive P] [Category* Q] [Preadditive Q]
    [HasFiniteBiproducts P]
    [HasBinaryBiproducts P] [HasBinaryBiproducts Q]
    (F : P ⥤ Q) [F.Additive] {X Y Z : P} {f : X ⟶ Z} {g : Y ⟶ Z}
    (h : IsIso (biprod.desc f g)) :
    IsIso (biprod.desc (F.map f) (F.map g)) := by
  have := preservesBinaryBiproducts_of_preservesBinaryProducts F
  rw [← biprod.mapBiprod_inv_map_desc]
  infer_instance

attribute [local instance] Abelian.hasFiniteBiproducts

lemma split_iso {w : Wrd d} {i : d} {D B E : TT d}
    (x y : Cut Pole) (ha : apart x.val y.val)
    (hb : D - unary i x.val = B) (he : D - unary i y.val = E)
    (hs : ∀ j, D.twist.seam i j = 0)
    (h : Safe C w D) (ht : tax C w D i = 0)
    (hw : D.twist.width i = x.val.width + y.val.width)
    (f : B ⟶ D) (g : E ⟶ D) :
    IsIso (biprod.desc ((p.showSec w).map f) ((p.showSec w).map g)) := by
  let A := E - unary i x.val
  have wx : 0 ≤ x.val.width := map_nonneg mass x.2
  have wy : 0 ≤ y.val.width := map_nonneg mass y.2
  have hew : Safe C w E := by rw [← he]; exact safe_cut h hs (by linarith)
  have hbw : Safe C w B := by rw [← hb]; exact safe_cut h hs (by linarith)
  have hxs : ∀ j, E.twist.seam i j = 0 := by simp [← he, hs]
  have e0 : E.twist.width i = x.val.width := by simp [← he, hw]
  have e1 : A.twist.width i = 0 := by simp [A, e0]

  have e2 : tax C w E i = 0 := by simpa [tax, Desk.tax, ← he] using ht
  have e3 : tax C w A i = 0 := by simpa [tax, Desk.tax, A] using e2
  have := p.binary _ _ x y ha hb he hbw
    ⟨safe_cut hew hxs (by rw [e2, e0]; simp), show tax C w A i ≤ _ by rw [e3, e1]; simp⟩
    ((seat d).functor.map f) ((seat d).functor.map g)
  exact map_split (Obj.change p.dest) this

lemma regular (w : Wrd d) (q : Cut (Local d)) (h : q.val.leg = 0) :
    Reg (p.rX w) q := by
  let x : Cut (Twist d p.W.P p.W.S) := ⟨q.val.twist, q.2.1⟩
  have : q = plainCut x := Subtype.ext (LegTwist.ext rfl h)
  rw [this]
  exact (p.slices w).reg_plain (p.pm w).toIsSheaf _

omit [LinearOrder d] [Fintype d] in
lemma seat_plain (D : TT d) (h : D.leg = 0) : (seat d D).leg = 0 := by
  exact funext fun i => ClosedLeg.ext (funext fun _ => congrFun h i)

lemma show_mono (w : Wrd d) {D E : TT d} (f : D ⟶ E) (h : D.leg = E.leg) :
    Mono ((p.showSec w).map f) := by
  let g := (seat d).functor.map f
  have eq : (seat d D).leg = (seat d E).leg := by
    exact funext fun i => ClosedLeg.ext (funext fun _ => congrFun h i)
  have hp := p.regular w (Cut.ofLE g.le)
    (show (seat d E).leg - (seat d D).leg = 0 by rw [eq, sub_self])
  have := hp.sections.mono_map g (by simp [Cut.ofLE])
  exact (Obj.change p.dest).map_mono _

end Panel
end BSD.P4.Motion

end

/-! ## Primitive operations

Our criterion for end operations on ambient or single-slot blocks. It is
a predicate on **pairs** of AQ slot arrows. After clearing one integer,
they belong to the cases of the horizontal compatibility of integral motion,
with proportional keys and common matrices at **one** prime.
-/

@[expose] public noncomputable section

namespace BSD.P4.Motion

open _root_.CategoryTheory CategoryTheory Limits P2 SharedCat

namespace Panel

variable {C : Context} {d : Type} [Fintype d] [LinearOrder d] (p : Panel C d)

abbrev zX (x : Wrd d) := p.W.station.X (fun _ => x)

abbrev QL (x : Wrd d) (ps : List (Cut (Local d))) := QSlot (p.rX x) ps

abbrev ZL (x : Wrd d) (ps : List (Cut (Local d))) := QSlot (p.zX x) ps

abbrev QOp (x y : Wrd d) (ps : List (Cut (Local d))) (a : Local d) :=
  Sat (p.QL x ps) (p.QL y ps) a

abbrev ZOp (x y : Wrd d) (ps : List (Cut (Local d))) (a : Local d) :=
  Sat (p.ZL x ps) (p.ZL y ps) a

abbrev Solid (x : Wrd d) (ps : List (Cut (Local d))) :=
  p.W.station.Slot ps (fun _ => x)

abbrev tray (x : Wrd d) (ps : List (Cut (Local d))) : p.W.Tray :=
  ⟨fun _ => x, ps⟩

abbrev up (x : Wrd d) (ps : List (Cut (Local d))) :=
  (p.tray x ps).pushSlot (Glass.rat _)

variable {x y x' y' : Wrd d} {ps qs : List (Cut (Local d))} {a b : Local d}

abbrev Prints (F : p.ZOp x y ps a) (f : p.QOp x y ps a) :=
  (p.up x ps).Rel (p.up y ps) F f

abbrev Horiz (r : Nat.Primes) (k : WKey d) (F : p.ZOp x y ps a) (m : WOp x y) :=
  Active.Horizontal p.W () r k F m

structure Stamp (r : Nat.Primes) (f : p.QOp x y ps a) where
  key : WKey d
  F : p.ZOp x y ps a
  m : WOp x y
  prints : p.Prints F f
  horiz : p.Horiz r key F m

/-- Pair certificate for AQ operations on slots of type global or a single
(non-leg) cut, across two display scales. -/
def Badge (f : p.QOp x y ps a) (g : p.QOp x' y' qs b) : Prop :=
  ∃ (n : ℕ), 0 < n ∧ ∃ (r : Nat.Primes) (s : p.Stamp r (n • f)) (t : p.Stamp r (n • g)),
    s.key.Parallel t.key ∧ ∀ z, HEq (s.m.mat r z) (t.m.mat r z)

variable {p} {f : p.QOp x y ps a} {g : p.QOp x' y' qs b} {r : Nat.Primes}

theorem Badge.make (s : p.Stamp r f) (t : p.Stamp r g)
    (hk : s.key.Parallel t.key) (hm : ∀ z, HEq (s.m.mat r z) (t.m.mat r z)) :
    p.Badge f g := by
  refine ⟨1, Nat.one_pos, ?_⟩
  rw [one_smul, one_smul]
  exact ⟨_, s, t, hk, hm⟩

variable (p)

/-- A fee-zero operation of global key acting as a change of cutoff
(identity matrix). -/
structure Gain (u : p.QOp x y [] 0) where
  size : x.ι = y.ι
  stamp (r : Nat.Primes) : p.Stamp r u
  one (r z) : HEq ((stamp r).m.mat r z) (1 : Matrix x.ι x.ι ℤ_[r])

variable {p}

lemma Stamp.glob {u : p.QOp x y [] a} (s : p.Stamp r u) :
    s.key = .glob := by
  have h : [] = s.key.cuts := s.horiz.cuts
  generalize s.key = k at *
  cases k <;> simp_all [WKey.cuts]

lemma Gain.badge {u : p.QOp x y [] 0} (hu : p.Gain u)
    {v : p.QOp x' y' [] 0} (hv : p.Gain v) (e : x.ι = x'.ι) :
    p.Badge u v := by
  refine Badge.make (hu.stamp default) (hv.stamp default) ?_ ?_
  · rw [Stamp.glob, Stamp.glob]; exact .glob
  · intro z
    refine (hu.one ..).trans (HEq.trans ?_ (hv.one ..).symm)
    rw [e]

end Panel

end BSD.P4.Motion

end

/-! ## Primitive pen interface

A common input for placement via motions (all axes active) and via
spectators (constant active homothety). Higher abstraction after
the primitive criterion: slots lift by bus routes.
-/

@[expose] public noncomputable section

namespace BSD.P4.Motion

open _root_.CategoryTheory CategoryTheory Limits P2 SharedCat

structure Plot (C : Context) (d J : Type) extends Panel C d where
  A : Set d
  r : J → (Panel.desk C A).Scale

variable {C : Context} {d J : Type} [Fintype d] [LinearOrder d]
  {w v : Wrd d} {ps qs : List (Cut (TT d))}

namespace Plot

variable (z : Plot C d J)

abbrev l := z.line z.r

def Simple (ps : List (Cut (TT d))) :=
  ps = [] ∨ ∃ P, z.l.Tooth P ∧ ps = [P]

def Calibrated (f : z.l.Bus ⟨w, ps⟩ ⟨v, ps⟩) :=
  ∀ i j, z.Badge (f.sat i) (f.sat j)

abbrev ground := J → z.toPanel.M

variable {z}

lemma nil : z.Simple [] := .inl rfl
lemma single {P} (h : z.l.Tooth P) : z.Simple [P] := .inr ⟨_, h, rfl⟩

lemma plain {P} (h : z.l.Tooth P) (i) : ((z.l.posn i).cut P).val.leg = 0 :=
  Panel.seat_plain ((z.r i).dilation P.val)
    (funext (fun k => show Leg.shift _ (P.val.leg k) = 0 from by simp [h.plain]))

lemma Simple.nice (h : z.Simple ps) (k : z.l.Voice w) : z.l.Nice ⟨w, ps⟩ := by
  rcases h with rfl | ⟨_, h, rfl⟩
  · exact ⟨k, fun _ h => (List.not_mem_nil h).elim, fun _ => QSlot.regular_nil _⟩
  · exact ⟨k, fun _ h' => (List.mem_singleton.mp h').symm ▸ h.notch,
      fun i => QSlot.regular_singleton.mpr (z.regular _ _ (plain h i))⟩

end Plot

variable (z : Plot C d J)

open scoped Entries

structure Pen where
  Cat : Type 1
  [cat : Category.{0} Cat]
  [add : Preadditive Cat]
  [sums : HasFiniteBiproducts Cat]
  F : Cat ⥤ z.ground
  press : z.l.Press (F ⋙ reflect _ _)
  primitive {w v : Wrd d} {ps : List (Cut (TT d))} (h : z.Simple ps)
      {f : z.l.Bus ⟨w, ps⟩ ⟨v, ps⟩} (hf : z.Calibrated f)
      {D E} (hp : f.Paid D E) :
    press.Safe hp
attribute [instance] Pen.cat Pen.add Pen.sums

namespace Pen

variable {z} (p : Pen z)
abbrev G := p.F ⋙ reflect _ _
lemma mirror : Mirror p.G := p.press.mirror
abbrev wrap {t D} (h : z.l.Good t D) := p.press.seal h

instance : p.F.Additive :=
  have := p.mirror.add
  p.F.additive_of_comp_faithful (reflect _ _)

variable {t t' t'' : Tray d} {D E U : TT d}

lemma ok_up (h : z.l.Good t D) (k : z.l.Good t E) (e : D ≤ E) :
    (p.wrap h).OK (p.wrap k) (z.l.up t e) :=
  p.press.up_seal ..

lemma route {f : z.l.Bus t t'}
    {xs} (h : z.Simple xs)
    {g : z.l.Bus ⟨t.w, xs⟩ ⟨t'.w, xs⟩}
    (τ : z.l.Transfer t'.w xs t'.ps)
    (hz : z.Calibrated g)
    (route : f.Routes g τ)
    (hf : f.Paid D E) (hg : g.Paid D E)
    (hx : z.l.Voice t.w) (hy : z.l.Voice t'.w)
    (d : z.l.Top D) (e : z.l.Top E) :
    p.press.Safe hf :=
  route.safe (h.nice hx) (h.nice hy) d e (p.primitive h hz hg) hf

lemma ok_transfer (τ : z.l.Transfer w ps qs)
    (h : z.l.Good ⟨w, ps⟩ D) (k : z.l.Good ⟨w, qs⟩ D) :
    (p.wrap h).OK (p.wrap k) (τ.read D) := by
  refine p.press.glide h k (Filter.Eventually.of_forall (fun s hs c a b =>
    ⟨_, τ.ok p.press a b, ?_⟩))
  funext i
  change z.l.rdr.map _ ≫ z.l.rdr.map _ = z.l.rdr.map _ ≫ z.l.rdr.map _
  rw [← z.l.rdr.map_comp, ← z.l.rdr.map_comp, NatTrans.naturality]

end Pen
end BSD.P4.Motion

end

/-!
## Spectator portability

A panel with an extra set of axes (the spectator axes), on which we vary
a positive rectangular factor only. We obtain portability through the
binary scene of positive spectators. This will help verify peeling:
even the intricate focused ink agrees with an external product.
-/

@[expose] public noncomputable section

open _root_.CategoryTheory CategoryTheory Limits BSD.P2 BSD.SharedCat

namespace BSD.P4.Motion

structure Stage (C : Context) (d I : Type) extends Panel C d where
  pass : I ↪ d

namespace Stage

variable {C : Context} {d I : Type} (s : Stage C d I)

abbrev A := (Set.range s.pass)ᶜ

abbrev Pages (I : Type) := Page I Pole

def base (q : Pages I) : d → Pole :=
  Function.extend s.pass (fun i => (q i).val) fun _ => C.R.ref

lemma active (q : Pages I) {i} (hi : i ∈ s.A) : s.base q i = C.R.ref :=
  Function.extend_apply' _ _ _ hi

@[simp] lemma passive (q : Pages I) (i) : s.base q (s.pass i) = (q i).val :=
  Function.Injective.extend_apply s.pass.injective ..

lemma base_mono : Monotone s.base := by
  intro x y h i
  by_cases hi : i ∈ s.A
  · simp [active, hi]
  obtain ⟨j, rfl⟩ := not_not.mp hi
  simp only [passive]; exact h j

abbrev desk := Panel.desk C s.A

@[instance_reducible]
def scale (q : Pages I) : s.desk.Scale where
  s := 1
  pos := zero_lt_one
  base := s.base q
  active i hi := by rw [active s _ hi]; simp [Realization.ref]; rfl
  spectator i hi := by
    obtain ⟨j, rfl⟩ := not_not.mp hi
    rw [passive]; exact (q j).2.le

open LegTwist

variable {x y z : Pages I}

lemma adjust {i} {x z : Pages I} (h : ∀ j ≠ i, x j = z j) :
    rectangle (S := Seam) (L := Leg) (s.base z)
      - unary (s.pass i) ((z i).val - (x i).val) = rectangle (s.base x) := by
  refine LegTwist.ext (Twist.ext (funext fun k => ?_) (by simp)) (by simp)
  by_cases hk : k ∈ s.A
  · have : k ≠ s.pass i := fun e => hk ⟨i, e.symm⟩
    simp [this, active _ _ hk]
  obtain ⟨j, rfl⟩ := not_not.mp hk
  by_cases hj : j = i
  · simp [hj]
  · simp [hj, h _ hj]

lemma adjust_posn {i} (h : ∀ j ≠ i, x j = z j) (D : TT d) :
    (s.scale z).posn D - unary (s.pass i) ((z i).val - (x i).val) =
      (s.scale x).posn D := by
  simp only [Desk.Scale.posn_def]
  rw [add_sub_right_comm]
  exact congrArg (· + _) (s.adjust h)

lemma posn_mono (h : x ≤ y) (D : TT d) :
    (s.scale x).posn D ≤ (s.scale y).posn D := by
  simp only [Desk.Scale.posn_def]
  exact add_le_add (rectangle.monotone' (s.base_mono h)) le_rfl

end Stage

namespace Pos

variable {x y z : Pos Pole}

abbrev diff (h : x ≤ y) : Cut Pole := ⟨y.val - x.val, sub_nonneg.mpr h⟩

lemma Split.apart (h : Split z x y) :
    apart (diff h.left).val (diff h.right).val := by
  rw [Pole.apart_iff (diff h.left).property (diff h.right).property]
  simp [← sub_sup, h.1]

lemma Split.width (h : Split z x y) :
    z.val.width = (diff h.left).val.width + (diff h.right).val.width := by
  have e := congrArg (fun p => (mass p : ℝ)) (inf_add_sup x.val y.val)
  rw [map_add, map_add, h.1, h.2] at e
  change mass z.val = mass (z.val - x.val) + mass (z.val - y.val)
  rw [map_sub, map_sub]; linarith

end Pos

namespace Stage

variable {C : Context} {d I : Type} [Fintype d] [LinearOrder d]
variable (s : Stage C d I)

abbrev lineup := s.line s.scale

open scoped Entries

abbrev house := Audience.seat (J := Pages I) s.M Page.Split

lemma lift_le {x y} (h : x ≤ y) (D : TT d) :
    s.lineup.posn x D ≤ s.lineup.posn y D :=
  (seat d).monotone (s.posn_mono h D)

abbrev shift (w D) : Audience.Acts (s.lineup.sheet w D) :=
  fun {x _} h => (s.showSec ((s.scale x).word w)).map (homOfLE (s.posn_mono h D))

abbrev turn (t D) : Audience.Acts (s.lineup.sec t D) :=
  fun {x _} h => s.lineup.rdr.map ((Γ (s.lineup.slot x t)).map (homOfLE (s.lift_le h D)))

variable {w : Wrd d} {D E : TT d}

lemma opens (hw : s.desk.Voice w) (hd : s.desk.Focus D) (hc : s.desk.Clear w D) :
    ∃ t : Seal s.house (s.lineup.sheet w D), Audience.Shows t (s.shift w D) := by
  apply Audience.give
  · exact fun x => s.show_rep ((s.scale x).wide hd hw.active hc)
  rintro z x y ⟨i, hi, h⟩ hx hy
  have hp : s.pass i ∉ s.A := fun n => n ⟨_, rfl⟩
  refine s.split_iso _ _ hi.apart (s.adjust_posn (fun _ g => (h _ g).1) D)
    (s.adjust_posn (fun _ g => (h _ g).2) D) ((s.scale z).passive_seam hd hp)
    ((s.scale z).wide hd hw.active hc) ((s.scale z).passive_tax hd hw.active hp)
    (((s.scale z).passive_width hd hp).trans ?_) _ _

  simpa [scale] using hi.width

def opensSeal (hw : s.desk.Voice w) (hd : s.desk.Focus D) (hc : s.desk.Clear w D) :
    Seal s.house (s.lineup.sheet w D) := (s.opens hw hd hc).choose

lemma ok_lift (hw : s.desk.Voice w) (hd : s.desk.Focus D) (hc : s.desk.Clear w D)
    (he : s.desk.Focus E) (hc' : s.desk.Clear w E) (h : D ≤ E) :
    (s.opensSeal hw hd hc).OK (s.opensSeal hw he hc') (s.lineup.lift w h) := by
  refine Audience.ok _ _ (s.opens hw hd hc).choose_spec (s.opens hw he hc').choose_spec ?_
  intro a b e
  change (s.showSec ((s.scale a).word w)).map _ ≫
      (s.showSec ((s.scale a).word w)).map ((s.scale b).posn.functor.map (homOfLE h)) =
    (s.showSec ((s.scale a).word w)).map ((s.scale a).posn.functor.map (homOfLE h)) ≫
      (s.showSec ((s.scale a).word w)).map _
  rw [← Functor.map_comp, ← Functor.map_comp]
  rfl

def press : s.lineup.Press s.house where
  mirror := (Audience.scene ..).reflect
  field hw hd hc := s.opensSeal hw hd.focus hc
  lift hw hd hc he := s.ok_lift hw hd.focus hc he.focus
  notch hw hd hc _ hp hk := ⟨_, s.ok_lift hw (hd.focus.sub hp.focus) hk hd.focus hc _⟩

section
variable {J : Type} [Preorder J] {P : Type*} [Category* P] [Preadditive P] [HasFiniteBiproducts P]
  {split : J → J → J → Prop} {X Y : Samples J P} {f : X ⟶ Y}
  {x : Seal (Audience.seat P split) X} {y : Seal (Audience.seat P split) Y}

lemma epi_square {P : Type*} [Category* P] {A B C D : P}
    {m : A ⟶ C} {m' : B ⟶ D} {x : A ⟶ B} {y : C ⟶ D}
    (hx : IsIso x) (hy : IsIso y) (e : m ≫ y = x ≫ m') (hm : Epi m') : Epi m := by
  have : m = (x ≫ m') ≫ inv y := by simp [← e]
  rw [this]; infer_instance

lemma shows_epi (h : x.OK y f) (epi : ∀ i, Epi (f i)) {ax : Audience.Acts X} {ay : Audience.Acts Y}
    (hx : Audience.Shows x ax)
    (e : ∀ {i j} (g : i ≤ j), ax g ≫ f j = f i ≫ ay g) : Audience.Shows y ay := by
  obtain ⟨⟨⟨k, hk⟩⟩, h⟩ := h
  have e' (i) : (reps P).map (k i) ≫ y.iso.hom i = x.iso.hom i ≫ f i := congr_fun h i
  intro i j g
  let tx := x.over.obj.act _ _ (homOfLE g)
  let ty := y.over.obj.act _ _ (homOfLE g)
  have e'' : tx ≫ k j = k i ≫ ty := congr_fun (congr_fun (congr_fun hk i) j) (homOfLE g)
  have : IsIso (x.iso.hom i) := inferInstanceAs (IsIso ((Pi.eval _ i).map x.iso.hom))
  have : IsIso (y.iso.hom i) := inferInstanceAs (IsIso ((Pi.eval _ i).map y.iso.hom))
  have : Epi ((reps P).map (k i)) := epi_square (by assumption) (by assumption) (e' i) (epi i)
  refine (cancel_epi ((reps P).map (k i))).mp ?_
  erw [← Category.assoc, ← Functor.map_comp, ← e'', Functor.map_comp, Category.assoc, e',
    ← Category.assoc, hx g, Category.assoc, e, ← Category.assoc, ← e', Category.assoc]
end

private lemma square {P Q : Type*} [Category* P] [Category* Q] (F : P ⥤ Q)
    {A B C D : P} {f : A ⟶ B} {g : B ⟶ D} {h : A ⟶ C} {k : C ⟶ D}
    (e : f ≫ g = h ≫ k) : F.map f ≫ F.map g = F.map h ≫ F.map k := by
  rw [← Functor.map_comp, ← Functor.map_comp, e]

lemma plays {t} (h : s.lineup.High t D) :
    Audience.Shows (s.press.high h) (s.turn t D) := by
  refine shows_epi (s.press.release h) h.epi
    ((s.opens h.voice h.top.focus h.clear.self).choose_spec) ?_
  intro i j g
  have e := (Γmap (QSlot.π (s.lineup.ambient i t.w) (s.lineup.cuts i t.ps))).naturality
    (homOfLE (s.lift_le g D))
  exact square s.lineup.rdr e

variable {t u : Tray d}

/-- The saturated bus uses the same operation across spectator panels
(only where both are paid). -/
def Level (f : s.lineup.Bus t u) : Prop :=
  ∀ i j D E hi hj, (f.sat i).app D E hi = (f.sat j).app D E hj

lemma live {f : s.lineup.Bus t u} (hf : s.Level f)
    (h : s.lineup.High t D) (k : s.lineup.High u E)
    (hp : f.Paid D E) :
    (s.press.high h).OK (s.press.high k) (f.read hp) := by
  refine Audience.ok _ _ (s.plays h) (s.plays k) ?_
  intro i j e
  have eq :
      (s.lineup.slot j t).map (homOfLE (s.lift_le e D)) ≫ (f.sat j).app _ _ (hp j) =
        (f.sat i).app _ _ (hp i) ≫ (s.lineup.slot i u).map (homOfLE (s.lift_le e E)) := by
    erw [Sat.pre, Sat.post]
    exact hf ..
  exact square (sections d _ ⋙ s.lineup.rdr) eq

lemma safe {f : s.lineup.Bus t u} (hf : s.Level f) (hp : f.Paid D E) :
    s.press.Safe hp :=
  Filter.Eventually.of_forall fun _ _ h k => s.live hf h k _

end Stage
end BSD.P4.Motion

end
end OAI.NumberTheory.BirchSwinnertonDyer

module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Limb
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Section
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WW.Weave

/-!
# External product geometry up to reordering

A Weft presents the target word family as the exterior product of
two given families in disjoint subwindows of one window, up to
specified reordering at each index. All three words must be valid.
This gives a Stack (see `Weft` file), also after descending through
regular slots.

The special case with second word trivial and target word the
reaxised first word is called `Two` (validity not built in).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Limb

open P2 SharedCat
variable {C : Context} {W : WX C} (L M : W.Limb)

/-- L obtained as a limb of M. -/
structure Under where
  e : L.I ↪ M.I
  sub : ∀ i, (L.B i).Sub e (M.B i)
  square : e.trans M.e = L.e

variable {L M} in
abbrev Under.limb (u : Under L M) : M.wx.Limb :=
  ⟨L.I,L.B,L.allows,u.e,u.sub⟩

variable {L M} in
theorem Under.step (u : Under L M) : u.limb.step.trans M.step = L.step :=
  Step.ext rfl u.square

abbrev nestUnder (N : L.wx.Limb) : Under (L.nest N) L :=
  ⟨N.e,N.sub,rfl⟩

/-- Exterior product specification. -/
@[ext] structure Weft (x : W.α → Wrd L.I) (y : W.α → Wrd M.I) (z : W.α → Wrd W.I) where
  apart : L.Apart M
  left : L.wx.Valid x
  right : M.wx.Valid y
  final : W.Valid z
  w (i : W.α) : WW.Weave (L.joinWord M x y i) (z i)

/-- Regular quotient slots of all three, with corresponding sets
of cuts. -/
@[ext] structure QWeft (g : Glass C.R) (x : L.wx.Tray) (y : M.wx.Tray) (z : W.Tray)
    extends Weft L M x.w y.w z.w where
  left_blank : x.BlankG g
  right_blank : y.BlankG g
  final_blank : z.BlankG g
  cuts : ∀ p, p ∈ z.ps ↔ p ∈ x.ps.map L.step.tm.cut ∨ p ∈ y.ps.map M.step.tm.cut

/-- Geometry for scalar spectator on ambient words (no validity assumption). -/
structure Two (x : W.α → Wrd L.I) (y : W.α → Wrd M.I) (z : W.α → Wrd W.I) : Prop where
  apart : L.Apart M
  scalar : y = fun _ => 1
  word : L.step.word x = z

/-- Geometry for scalar spectator on quotient slots (up to permutation). -/
structure PeelTray (x : L.wx.Tray) (y : M.wx.Tray) (z : W.Tray) : Prop
    extends Two L M x.w y.w z.w where
  ps : (x.ps.map L.step.tm.cut ++ y.ps.map M.step.tm.cut).Perm z.ps

/-- Geometry at compatible twists. -/
structure PeelBox (x : L.wx.Box) (y : M.wx.Box) (z : W.Box) : Prop
    extends PeelTray L M x.toTray y.toTray z.toTray where
  d : L.joinMap M x.d y.d = z.d

variable {L M} {g : Glass C.R}

namespace Weft

variable {x : W.α → Wrd L.I} {y : W.α → Wrd M.I} {z : W.α → Wrd W.I}

/-- Coordinate pairing. -/
abbrev pair (w : Weft L M x y z) (i : W.α) : ((x i).ι × (y i).ι) ≃ (z i).ι :=
  (w.w i).e

abbrev pure (h : L.Apart M) (hx : L.wx.Valid x) (hy : M.wx.Valid y) :
    Weft L M x y (L.joinWord M x y) :=
  ⟨h,hx,hy,L.valid M hx hy,fun _ => .refl _⟩

abbrev swap (w : Weft L M x y z) : Weft M L y x z :=
  ⟨w.apart.symm, w.right, w.left, w.final, fun i => (WW.Weave.swap _ _).trans (w.w i)⟩

theorem swap_swap (w : Weft L M x y z) : w.swap.swap = w := rfl

abbrev nil (w : Weft L M x y z) (g : Glass C.R) :
    QWeft L M g ⟨x,[]⟩ ⟨y,[]⟩ ⟨z,[]⟩ :=
  ⟨w, .nil w.left _, .nil w.right _, .nil w.final _, by simp⟩

end Weft

namespace QWeft
variable {x : L.wx.Tray} {y : M.wx.Tray} {z : W.Tray} (w : QWeft L M g x y z)

abbrev swap : QWeft M L g y x z :=
  ⟨w.toWeft.swap,w.right_blank,w.left_blank,w.final_blank,
    fun _ => (w.cuts _).trans or_comm⟩

abbrev more (k : g.Over) : QWeft L M (g.trans k) x y z :=
  ⟨w.toWeft,w.left_blank.more _,w.right_blank.more _,w.final_blank.more _,w.cuts⟩

end QWeft

namespace Two

variable {x : W.α → Wrd L.I} {y : W.α → Wrd M.I} {z : W.α → Wrd W.I}
variable (t : Two L M x y z)

abbrev simple (h : L.Apart M) (x) : Two L M x (fun _ => 1) (L.step.word x) :=
  ⟨h,rfl,rfl⟩

def weave (i) : WW.Weave (L.joinWord M x y i) (z i) :=
  ((WW.Weave.ofEq
    (congrArg (fun y => L.joinWord M x y i) t.scalar)).trans
    (.rUnit _)).trans (.ofEq (congrFun t.word i))

theorem weave_simple (h : L.Apart M) (i) :
    (simple h x).weave i = .rUnit _ := rfl

include t in
lemma valid (hx : L.wx.Valid x) : W.Valid z :=
  t.word ▸ L.step.valid hx

include t in
lemma valid_scalar : M.wx.Valid y := by
  rw [t.scalar]
  exact .one _ M.wx.allows

abbrev weft (hx : L.wx.Valid x) : Weft L M x y z :=
  ⟨t.apart,hx,t.valid_scalar,t.valid hx,t.weave⟩

lemma pair_heq (hx : L.wx.Valid x) (i) (a : (x i).ι) (b : (y i).ι) :
    HEq ((t.weft hx).pair i (a,b)) a := by
  obtain ⟨_,rfl,rfl⟩ := t
  rfl

end Two

namespace PeelTray

variable {x : L.wx.Tray} {y : M.wx.Tray} {z : W.Tray} (t : PeelTray L M x y z)

abbrev qWeft (hx : x.BlankG g) (hy : y.BlankG g) (hz : z.BlankG g) :
    QWeft L M g x y z :=
  ⟨t.toTwo.weft hx.valid,hx,hy,hz,fun _ => t.ps.mem_iff.symm.trans List.mem_append⟩

include t

theorem box {d e f} (h : L.joinMap M d e = f) :
    PeelBox L M (x.box d) (y.box e) (z.box f) := ⟨t,h⟩

end PeelTray

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Limb

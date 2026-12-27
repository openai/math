module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.CellGlass
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Match
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Maps
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.VPTensor

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX

open P2 Log SharedCat

/-! ## Subwindows and products

`Limb W` is a subwindow with the same plot space and budget as `W`.
It has a canonical step into W. Every stepped window inclusion factors
by pulling the plot and then including a limb.

Two limbs of W which are apart permit external product in W. The twist map
is the box-plus of the reindexed tweaks. The word prescription is likewise
external. For VP this uses `VP.tensor`.
-/

variable {C : Context} (W : WX C)

structure Limb where
  I : Type
  [fin : Fintype I]
  [ord : LinearOrder I]
  B : W.α → AxBlock ℝ I
  allows : ∀ i, C.model.Allows (B i)
  e : I ↪ W.I
  sub : ∀ i, (B i).Sub e (W.B i)

namespace Limb
attribute [instance] fin ord

abbrev top : W.Limb :=
  ⟨W.I,W.B,W.allows,.refl _,fun _ => .refl _⟩

variable {W : WX C} (L M : W.Limb)

abbrev wx : WX C :=
  ⟨W.α,L.I,W.b,L.B,L.allows⟩

@[simp] theorem wx_top : (top W).wx = W := rfl

abbrev step : L.wx.Step W :=
  ⟨id,L.e,L.sub,.rfl⟩

@[simp] theorem step_top : (top W).step = Step.refl W := rfl


abbrev nest (N : L.wx.Limb) : W.Limb :=
  ⟨N.I,N.B,N.allows,N.e.trans L.e,fun i => (N.sub i).trans (L.sub i)⟩

theorem top_nest (L : W.Limb) : (top W).nest L = L := rfl

theorem nest_top : L.nest (top _) = L := rfl


theorem nest_nest (N : L.wx.Limb) (P : N.wx.Limb) :
    (L.nest N).nest P = L.nest (N.nest P) := rfl

theorem step_nest (N : L.wx.Limb) :
    (L.nest N).step = N.step.trans L.step := rfl

def Apart : Prop :=
  ∀ i, Disjoint (L.wx.support i) (M.wx.support i)

theorem Apart.symm {L M : W.Limb} (h : L.Apart M) : M.Apart L :=
  fun i => (h i).symm

theorem Apart.nest {L M : W.Limb} (h : L.Apart M) (N : L.wx.Limb) (P : M.wx.Limb) :
    (L.nest N).Apart (M.nest P) :=
  fun i => (h i).mono (N.sub i).subset (P.sub i).subset

theorem apart_nest_same (N P : L.wx.Limb) :
    (L.nest N).Apart (L.nest P) ↔ N.Apart P :=
  Iff.rfl

theorem Apart.cross {L M : W.Limb} (h : L.Apart M) (g : Glass C.R) (i : W.α) :
    Cross (g.live (L.wx.support i)) (g.live (M.wx.support i)) (g.live (W.support i)) :=
  ⟨g.live.mono (L.sub i).subset,g.live.mono (M.sub i).subset,g.live.commute (h i)⟩

abbrev Apart.tensorG {L M : W.Limb} (h : L.Apart M) (g : Glass C.R) :
    BiAdd (L.wx.vpG g) (M.wx.vpG g) (W.vpG g) :=
  VP.tensor (h.cross g)

abbrev Apart.tensor {L M : W.Limb} (h : L.Apart M) :
    BiAdd L.wx.vp M.wx.vp W.vp :=
  h.tensorG (.clear _)


abbrev joinWord (x : W.α → Wrd L.I) (y : W.α → Wrd M.I) : W.α → Wrd W.I :=
  fun i => (x i).reaxis L.e * (y i).reaxis M.e

theorem valid {x : W.α → Wrd L.I} {y : W.α → Wrd M.I}
    (hx : L.wx.Valid x) (hy : M.wx.Valid y) :
    W.Valid (L.joinWord M x y) :=
  (L.step.valid hx).mul (M.step.valid hy)

theorem tm_eq : L.step.tm = LegTwist.inflateTMap W.ref L.e := rfl

abbrev joinMap : TMap₂ L.wx.T M.wx.T W.T :=
  LegTwist.joinMap W.ref L.e M.e

theorem joinMap_apply (d : L.wx.T) (e : M.wx.T) :
    L.joinMap M d e = (L.step.tm d).boxplus W.ref (M.step.tm e) := rfl

theorem joinMap_left_base :
    (L.joinMap M).left (.base W.ref) = M.step.tm :=
  LegTwist.joinMap_left_base ..

theorem joinMap_right_base :
    (L.joinMap M).right (.base W.ref) = L.step.tm :=
  LegTwist.joinMap_right_base ..

theorem joinMap_flip : (L.joinMap M).flip = M.joinMap L :=
  LegTwist.joinMap_flip ..

end Limb

namespace Step

variable {V W : WX C} (s : V.Step W)

/-- Factor any step through the pulled limb. -/
abbrev limb : W.Limb :=
  ⟨V.I,fun i => V.B (s.r i),fun _ => V.allows _,s.e,s.sub⟩

theorem wx_limb : s.limb.wx = V.pull s.r W.b := rfl

theorem trans_limb_step :
    (V.pullStep s.r W.b s.linLe).trans s.limb.step = s := rfl


theorem tm_boxplus (x y : V.T) :
    s.tm (x.boxplus V.ref y) = (s.tm x).boxplus W.ref (s.tm y) := by
  refine LegTwist.ext_eval fun j => ?_
  rw [LegTwist.eval_boxplus, tm_eval, tm_eval, tm_eval, LegTwist.eval_boxplus]
  exact LegTwist.inflate_boxplus ..


/-- Alignment of a pair of limbs on a window step. -/
structure Link (L : V.Limb) (L' : W.Limb) where
  e : L.I ↪ L'.I
  sub : ∀ i, (L.B (s.r i)).Sub e (L'.B i)
  square : L.e.trans s.e = e.trans L'.e

namespace Link

variable {s} {L M : V.Limb} {L' M' : W.Limb} (f : s.Link L L') (g : s.Link M M')

abbrev step : L.wx.Step L'.wx :=
  ⟨s.r,f.e,f.sub,s.linLe⟩

theorem step_square : L.step.trans s = f.step.trans L'.step :=
  Step.ext rfl f.square

theorem word_square (x : V.α → Wrd L.I) :
    s.word (L.step.word x) = L'.step.word (f.step.word x) := by
  rw [← trans_word, f.step_square, trans_word]

theorem tm_square (d : L.wx.T) :
    s.tm (L.step.tm d) = L'.step.tm (f.step.tm d) := by
  change (L.step.tm.trans s.tm) d = _
  rw [← trans_tm, f.step_square, trans_tm]; rfl


theorem joinMap (d : L.wx.T) (e : M.wx.T) :
    s.tm (L.joinMap M d e) = L'.joinMap M' (f.step.tm d) (g.step.tm e) := by
  rw [Limb.joinMap_apply, tm_boxplus, f.tm_square, g.tm_square]
  rfl


theorem joinWord (x : V.α → Wrd L.I) (y : V.α → Wrd M.I) :
    s.word (L.joinWord M x y) = L'.joinWord M' (f.step.word x) (g.step.word y) := by
  funext j
  exact (WW.reaxis_mul ..).trans (congrArg₂ (· * ·)
    (congrFun (f.word_square x) j) (congrFun (g.word_square y) j))

end Link


/-- The canonical limb over W. -/
abbrev lift (L : V.Limb) : W.Limb :=
  (L.step.trans s).limb

abbrev link (L : V.Limb) : s.Link L (s.lift L) where
  e := .refl _
  sub _ := .refl _
  square := rfl

theorem apart_lift {L M : V.Limb} (h : L.Apart M) :
    (s.lift L).Apart (s.lift M) :=
  fun _ => h _

end Step

theorem Limb.Apart.disjoint {W : WX C} {L M : W.Limb} (h : L.Apart M) [Nonempty W.α] :
    Disjoint (Set.range L.e) (Set.range M.e) := by
  rw [Set.disjoint_left]
  rintro _ ⟨x,rfl⟩ ⟨y,e⟩
  obtain ⟨i⟩ := ‹Nonempty W.α›
  apply Set.disjoint_left.mp (h i) ((L.B i).mem x)
  rw [← (L.sub i).eq, ← e, (M.sub i).eq]
  exact (M.B i).mem y

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX

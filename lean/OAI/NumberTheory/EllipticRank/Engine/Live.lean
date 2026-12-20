module
public import OAI.NumberTheory.EllipticRank.Engine.Home
public import OAI.NumberTheory.EllipticRank.Engine.Persist
public import OAI.NumberTheory.EllipticRank.Engine.Action

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Engine
open OAI.NumberTheory.RankCircuits NSA Growth
set_option synthInstance.maxSize 4096

open HX
variable {s : AlphabetH} {G : Scale} {B : Budget G s}
  {a : Target s} {M : Market B} {g h k : Guard s}
variable {o : Obs G}
variable {i j : Owner s} {D E : Board s}
variable {x y : Expr a} {r : Sensor a} {d : ℝˢ}

namespace Market

/-- May use as point representative (on wires). -/
structure Live (M : Market B) (o : Obs G) (x : Expr a) : Prop where
  good : B.Good x
  cover : ∃ D, M.Valid o D ∧ x.On D.area

namespace Live

theorem home (p : M.Live o x) : M.Valid o x.home ∧ x.On x.home.area := by
  obtain ⟨D,k,h⟩ := p.cover
  obtain ⟨v,l⟩ := Region.spec k (Expr.footprint_sub.mpr h)
  exact ⟨v,Expr.footprint_sub.mp l⟩

theorem zero : M.Live o (0 : Expr a) := ⟨B.good_zero,⊥,.bot,Expr.on_zero⟩

theorem add (p : M.Live o x) (q : M.Live o y) : M.Live o (x+y) := by
  obtain ⟨_,v,h⟩ := p.cover
  obtain ⟨_,w,k⟩ := q.cover
  exact ⟨p.good.add q.good,_,v.sup w,
    (h.mono (Board.area_mono le_sup_left)).add (k.mono (Board.area_mono le_sup_right))⟩

theorem neg (p : M.Live o x) : M.Live o (-x) :=
  ⟨p.good.neg,_,p.home.1,p.home.2.neg⟩

theorem sub (p : M.Live o x) (q : M.Live o y) : M.Live o (x-y) := by
  rw [sub_eq_add_neg]; exact p.add q.neg

end Live

/-- Available socket, i.e. its full range is covered. -/
def Ready (M : Market B) (o : Obs G) (f : Socket s) :=
  ∃ D, M.Valid o D ∧ f.range ⊆ D.area

/-- Live action. -/
def Plays (M : Market B) (o : Obs G) (u : Op s) :=
  ∃ D, M.Valid o D ∧ M.Action D.area u

variable {f : Socket s} {u v : Op s}

namespace Ready

theorem home (p : M.Ready o f) : M.Valid o f.range.home ∧ f.range ⊆ f.range.home.area :=
  let ⟨_,v,h⟩ := p; Region.spec v h

theorem comp (p : M.Ready o f) (i) : M.Ready o (f.comp i) := by
  obtain ⟨_,v,h⟩ := p
  refine ⟨_,v,?_⟩
  intro _ m
  obtain ⟨_,rfl⟩ := Socket.mem_range _ |>.mp m
  rw [Socket.comp_apply]; exact h (f.mem _)

theorem post (p : M.Ready o f) (md : G.Mod d) (l : 0 ≤ d) :
    M.Plays o (post f d) :=
  let ⟨_,v,h⟩ := p
  ⟨_,v,(Action.posted f md l).mono h⟩

theorem plays (p : M.Ready o f) : M.Plays o (plug f) := p.post (by trop) le_rfl

end Ready

namespace Plays

theorem zero : M.Plays o 0 := ⟨⊥,.bot,.zero⟩

theorem sub (p : M.Plays o u) (q : M.Plays o v) : M.Plays o (u-v) :=
  let ⟨_,d,h⟩ := p; let ⟨_,e,k⟩ := q
  ⟨_,d.sup e,(h.mono (Board.area_mono le_sup_left)).sub (k.mono (Board.area_mono le_sup_right))⟩

theorem stable (p : M.Plays o u) : Stable B u :=
  let ⟨_,_,a⟩ := p; a.stable

theorem live (p : M.Plays o u) (hx : B.Good x) : M.Live o (u ⋆ₑ x) :=
  let ⟨_,d,a⟩ := p; ⟨a.stable hx,_,d,a.inside x⟩

end Plays

theorem Knows.play (p : M.Knows o g h) (q : M.Plays o u) :
    M.Knows o (u ▷ g) (u ▷ h) :=
  let ⟨D,_,a⟩ := q; let ⟨_,l⟩ := D.fresh; p.act (a.mono l)

/-- Silence tested over some valid board. Usually applied to
guards whose footprint is live, but no such requirement here. -/
def Silent (M : Market B) (o : Obs G) (g : Guard s) :=
  ∃ D, M.Valid o D ∧ M.Knows o D.jobs g

namespace Silent

theorem ok (p : M.Silent o g) : B.Ok g :=
  let ⟨_,_,k⟩ := p; k.right

/-- Silence determined on any valid board covering the guard. -/
theorem knows (p : M.Silent o g) (v : M.Valid o D) (l : g.On D.area) : M.Knows o D.jobs g :=
  let ⟨_,w,k⟩ := p
  v.descend (v.sup w) le_sup_left l (k.up (v.sup w).ok (Board.jobs_mono le_sup_right))

theorem bot : M.Silent o ⊥ := ⟨⊥,.bot,.of_le (Valid.bot (M := M) (o := o)).ok bot_le⟩

theorem trans (p : M.Silent o g) (k : M.Knows o g h) : M.Silent o h :=
  let ⟨_,d,l⟩ := p; ⟨_,d,l.trans k⟩

theorem down (p : M.Silent o g) (l : h ≤ g) : M.Silent o h := p.trans (.of_le p.ok l)

theorem fst (p : M.Silent o (g ⊔ h)) : M.Silent o g := p.down le_sup_left
theorem snd (p : M.Silent o (g ⊔ h)) : M.Silent o h := p.down le_sup_right

theorem both (p : M.Silent o g) (q : M.Silent o h) : M.Silent o (g ⊔ h) :=
  let ⟨_,d,l⟩ := p; let ⟨_,e,m⟩ := q
  ⟨_,d.sup e,(l.up (d.sup e).ok (Board.jobs_mono le_sup_left)).both
    (m.up (d.sup e).ok (Board.jobs_mono le_sup_right))⟩

@[simp] theorem both_iff : M.Silent o (g ⊔ h) ↔ M.Silent o g ∧ M.Silent o h :=
  ⟨fun p => ⟨p.fst,p.snd⟩,fun p => p.1.both p.2⟩

theorem null (hr : B.sense r) (md : G.Mod d) : M.Silent o {see r d 0} :=
  bot.trans (.null B.ok_bot hr md)

theorem neg (p : M.Silent o {see r d x}) : M.Silent o {see r d (-x)} :=
  p.trans ((Knows.refl p.ok).neg)

theorem sub (p : M.Silent o {see r d x}) (q : M.Silent o {see r d y}) :
    M.Silent o {see r d (x-y)} :=
  let ⟨_,v,h⟩ := p.both q; ⟨_,v,h.fst.sub h.snd⟩

theorem add (p : M.Silent o {see r d x}) (q : M.Silent o {see r d y}) :
    M.Silent o {see r d (x+y)} := by simpa using p.sub q.neg

theorem earlier (p : M.Silent o {see r d x}) {e} (me : G.Mod e) (l : e ≤ d) :
    M.Silent o {see r e x} :=
  p.trans ((Knows.refl p.ok).earlier me l)

theorem load_zero (hg : B.Ok g) : M.Silent o ((0 : Op s) ▷ g) :=
  bot.trans (.load_zero B.ok_bot hg)

theorem load_sub (p : M.Silent o (u ▷ g)) (q : M.Silent o (v ▷ g))
    (hg : B.Ok g) (su : Stable B u) (sv : Stable B v) :
    M.Silent o ((u-v) ▷ g) :=
  let ⟨_,d,h⟩ := p.both q; ⟨_,d,h.fst.load_sub h.snd hg su sv⟩

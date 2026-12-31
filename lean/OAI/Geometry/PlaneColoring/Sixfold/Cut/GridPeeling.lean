module

public import OAI.Geometry.PlaneColoring.Sixfold.Cut.Guide

/-!
# Grid peeling

Work under a fixed guide. For a frame we constrain the left and right
clusters to lie within given row/column sets. The right cluster should
also hit a target set. In applications these conditions typically come
from an exit; here they are fixed assumptions.

The grid consists of pairs (row word, column word). We accumulate
`No` facts, saying no sample pair from the two clusters can be in a
certain rectangle. Each column thus gets a conditional bound `Left`
on the left cluster, and each row a bound `Right` on the right cluster.
If we can deny a pair even assuming these bounds (e.g., using the tile
atlas), we peel it off. This can tighten the bounds for the remaining
pairs, and even retire whole rows because a target hit is required.

For unconditional pair prohibitions under a context (not subject to
the frame's other constraints) we also have `Avoid`.
-/

@[expose] public section
noncomputable section
namespace OAI.Geometry.PlaneColoring.Sixfold.Cut.Db
open Words

variable (d : Db)

abbrev axis (f : F) := d.frameGuide.row f.toNat
abbrev box (f : F) := d.frameSets.row f.toNat
abbrev rows (f : F) := (d.box f).1
abbrev cols (f : F) := (d.box f).2.1
abbrev target (f : F) := (d.box f).2.2

structure Event (f : F) (W : World) (θ : ℝ) : Prop where
  guide : d.Follows (d.axis f) W θ
  rows : W.plot.cl θ false ⊆ d.words (d.rows f)
  cols : W.plot.cl θ true ⊆ d.words (d.cols f)
  target : d.hit (W.plot.cl θ true) (d.target f)

def No (f : F) (u v : S) : Prop :=
  ∀ W θ, d.Event f W θ →
    d.hit (W.plot.cl θ false) u → d.hit (W.plot.cl θ true) v → False

def Avoid (k : K) (u v : S) : Prop :=
  ∀ W θ, d.fits k W →
    d.hit (W.plot.cl θ false) u → d.hit (W.plot.cl θ true) v → False

def Left (f : F) (v a : S) : Prop :=
  ∀ W θ, d.Event f W θ → d.hit (W.plot.cl θ true) v →
    W.plot.cl θ false ⊆ d.words a

def Right (f : F) (u b : S) : Prop :=
  ∀ W θ, d.Event f W θ → d.hit (W.plot.cl θ false) u →
    W.plot.cl θ true ⊆ d.words b

/-! ### Rectangle calculus -/

lemma hit.cases_split {d : Db} {X x y z} (h : d.hit X x)
    (s : d.Split x y z) : d.hit X y ∨ d.hit X z := by
  obtain ⟨w,hw,wx⟩ := h
  rw [s.1] at wx
  rcases wx with wy|wz
  · exact .inl ⟨w,hw,wy⟩
  · exact .inr ⟨w,hw,wz⟩

theorem noRows (f u v x y) (s : d.Split u x y)
    (a : d.No f x v) (b : d.No f y v) : d.No f u v :=
  fun W θ e l r => (l.cases_split s).elim (fun h => a W θ e h r) (fun h => b W θ e h r)

theorem noCols (f u v x y) (s : d.Split v x y)
    (a : d.No f u x) (b : d.No f u y) : d.No f u v :=
  fun W θ e l r => (r.cases_split s).elim (a W θ e l) (b W θ e l)

theorem avoidRows (k u v x y) (s : d.Split u x y)
    (a : d.Avoid k x v) (b : d.Avoid k y v) : d.Avoid k u v :=
  fun W θ e l r => (l.cases_split s).elim (fun h => a W θ e h r) (fun h => b W θ e h r)

theorem avoidCols (k u v x y) (s : d.Split v x y)
    (a : d.Avoid k u x) (b : d.Avoid k u y) : d.Avoid k u v :=
  fun W θ e l r => (r.cases_split s).elim (a W θ e l) (b W θ e l)

theorem avoidShrink (k u v x y)
    (a : d.Avoid k x y) (l : d.Included u x) (r : d.Included v y) :
    d.Avoid k u v :=
  fun W θ e p q => a W θ e (p.mono l) (q.mono r)

/-! ### Peeling -/

theorem leftInit (f v) : d.Left f v (d.rows f) :=
  fun _ _ e _ => e.rows

theorem rightInit (f u) : d.Right f u (d.cols f) :=
  fun _ _ e _ => e.cols

theorem leftTrim (f v a x y)
    (l : d.Left f v a) (s : d.Split a x y) (n : d.No f y v) :
    d.Left f v x := by
  intro W θ e r w hw
  have wa := l W θ e r hw
  rw [s.1] at wa
  exact wa.resolve_right (fun wy => n W θ e ⟨w,hw,wy⟩ r)

theorem rightTrim (f u b x y)
    (r : d.Right f u b) (s : d.Split b x y) (n : d.No f u y) :
    d.Right f u x := by
  intro W θ e l w hw
  have wb := r W θ e l hw
  rw [s.1] at wb
  exact wb.resolve_right (fun wy => n W θ e l ⟨w,hw,wy⟩)

theorem peel (f u v a b)
    (l : d.Left f v a) (r : d.Right f u b)
    (n : d.Never (d.axis f) ((u,a),(v,b))) : d.No f u v :=
  fun W θ e p q => n W θ e.guide
    ⟨⟨p,l W θ e q⟩,⟨q,r W θ e p⟩⟩

theorem retire (f u v) (n : d.No f u (d.target f)) : d.No f u v :=
  fun W θ e p _ => n W θ e p e.target

/-! ### Reuse across frames -/

theorem fromAvoid (f u v) (a : d.Avoid (d.ctx (d.axis f)) u v) :
    d.No f u v :=
  fun W θ e => a W θ e.guide.fits

theorem toAvoid (k f u v)
    (s : d.Single (d.axis f) k false false)
    (t : d.target f = d.cols f)
    (i : d.Iso k true (d.rows f)) (j : d.Iso k true (d.cols f))
    (l : d.Included u (d.rows f)) (r : d.Included v (d.cols f))
    (n : d.No f u v) : d.Avoid k u v := by
  intro W θ h p q
  exact n W θ
    ⟨d.followsBasic s h, i W θ false h (p.mono l),
      j W θ true h (q.mono r), t.symm ▸ q.mono r⟩ p q

/--
Zoom into a subproblem using blocks. `f` is the outer frame; `f'`
restricts the rows to a block and sets the columns to a block, with
its own target. A solved subproblem rules out its rectangle (rows ×
target) in the outer problem as well.
-/
theorem zoom (f f' x)
    (g : d.axis f' = d.axis f)
    (i : d.Iso (d.ctx (d.axis f)) true x)
    (j : d.Iso (d.ctx (d.axis f)) true (d.cols f'))
    (m : d.Meet (d.rows f) x (d.rows f'))
    (s : d.Included (d.target f') (d.cols f'))
    (n : d.No f' (d.rows f') (d.target f')) :
    d.No f (d.rows f') (d.target f') := by
  intro W θ e p q
  refine n W θ ⟨g.symm ▸ e.guide, ?_, j W θ true e.guide.fits (q.mono s), q⟩ p q
  have sub : d.Included (d.rows f') x := by
    rw [Included,m]
    exact Set.inter_subset_right
  rw [m]
  exact Set.subset_inter e.rows (i W θ false e.guide.fits (p.mono sub))

private lemma hitMove {z u x} (m : d.Moves z u x) {W : World} {θ t}
    (p : d.hit (W.plot.cl θ t) u) :
    d.hit ((z.world W).plot.cl (z.angle θ) (z.side t)) x := by
  obtain ⟨w,hw,wu⟩ := p
  exact ⟨_, (z.cl W θ t w).mpr hw, (m w).mp wu⟩

theorem avoidMove (k u v z x y)
    (m : d.Maps z k k)
    (l : d.Moves z u (if z.rev then y else x))
    (r : d.Moves z v (if z.rev then x else y))
    (a : d.Avoid k x y) : d.Avoid k u v := by
  intro W θ h p q
  have left := d.hitMove l p
  have right := d.hitMove r q
  have b := a _ (z.angle θ) (m W h)
  unfold Sy.side at left right
  cases hz : z.rev <;> rw [hz] at left right
  · exact b left right
  · exact b right left

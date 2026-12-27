module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Ban.SpaceDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Mask.Lens.Tint.Strict
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Presentation
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.OverBan

/-!
# Paths on scalar rectangles

`Trek`: shape of a path, including all boxes and interval data.
`Runs`: real operation given by this shape, on some slice, allowing
ternary multipliers. `TrekStable`: loops with axes in a set preserve.

`BitPath`: mask count tracked, multipliers bits, masking directions
at base places. `PathStable`: loops with count ≤ 1 preserve. Used for rigidity.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Mask
open _root_.CategoryTheory CategoryTheory P2 Probe Vol

variable (R : Realization)

inductive Trek : R.Rect → R.Rect → Type
  | inc {D E} (h : D ≤ E) : Trek D E
  | proj {i : ℝ} {D E F} (h : Box.Split i D E F) : Trek D E
  | mask {D} (l : Lens R D) : Trek D D
  | thenDo {D E F} (p : Trek D E) (q : Trek E F) : Trek D F

variable {R} {D E : R.Rect} {U V : R.sat.C}

namespace Trek

def axes : {D E : R.Rect} → Trek R D E → Set ℝ
  | D, E, inc _ => D.live ∪ E.live
  | D, _, @proj _ i _ _ _ _ => insert i D.live
  | D, _, mask l => insert l.d.i D.live
  | _, _, thenDo p q => p.axes ∪ q.axes

theorem finite (p : Trek R D E) : p.axes.Finite := by
  induction p with
  | inc => rw [axes]; exact Box.finite_live _ |>.union (Box.finite_live _)
  | proj => rw [axes]; exact Box.finite_live _ |>.insert _
  | mask => rw [axes]; exact Box.finite_live _ |>.insert _
  | thenDo _ _ ih jh => rw [axes]; exact ih.union jh

def floor : {D E : R.Rect} → Trek R D E → ℝ
  | _, _, inc _ => 1
  | _, _, proj _ => 1
  | _, _, mask l => 1 - l.v/l.u
  | _, _, thenDo p q => p.floor * q.floor

theorem floor_pos (p : Trek R D E) : 0 < p.floor := by
  induction p with
  | inc => rw [floor]; exact zero_lt_one
  | proj => rw [floor]; exact zero_lt_one
  | mask l => rw [floor]; exact sub_pos.mpr ((div_lt_one (l.pos.trans l.lt)).mpr l.lt)
  | thenDo _ _ ih jh => rw [floor]; exact mul_pos ih jh

def Runs : {D E : R.Rect} → Trek R D E → RealMove R U D E → Prop
  | _, _, inc h, f => f = (Box.inc R.VDiagram h).arch.over U
  | _, _, proj h, f => f = (h.proj R.VDiagram).arch.over U
  | _, _, mask l, f => ∃ m : l.Tint U, f = m.real
  | _, _, thenDo p q, f => ∃ g h, p.Runs g ∧ q.Runs h ∧ f = g ≫ h

theorem Runs.res {p : Trek R D E} {f : RealMove R U D E}
    (h : p.Runs f) (a : V ⟶ U) : p.Runs (f.res a) := by
  induction p with
  | inc | proj =>
    rw [Runs] at *
    subst f
    rfl
  | mask =>
    rw [Runs] at *
    obtain ⟨m,rfl⟩ := h
    exact ⟨m.res a,(m.real_res a).symm⟩
  | thenDo _ _ ih jh =>
    rw [Runs] at h ⊢
    obtain ⟨_,_,u,v,rfl⟩ := h
    exact ⟨_,_,ih u,jh v,rfl⟩

end Trek

inductive BitPath {R : Realization} {U : R.sat.C} :
    ℕ → {D E : R.Rect} → RealMove R U D E → Prop
  | inc {D E : R.Rect} (h : D ≤ E) :
      BitPath 0 ((Box.inc R.VDiagram h).arch.over U)
  | proj {i : ℝ} {D E F : R.Rect} (h : Box.Split i D E F) :
      BitPath 0 ((h.proj R.VDiagram).arch.over U)
  | mask {D : R.Rect} {l : Lens R D} (h : l.d.c.Basic) {m : l.Tint U} (b : m.Bit) :
      BitPath 1 m.real
  | comp {D E F : R.Rect} {k j} {f : RealMove R U D E} {g : RealMove R U E F}
      (h : BitPath k f) (h' : BitPath j g) : BitPath (k+j) (f ≫ g)

namespace BitPath

variable {k : ℕ} {f : RealMove R U D E}

theorem trek (h : BitPath k f) : ∃ p : Trek R D E, p.Runs f := by
  induction h with
  | inc h => exact ⟨.inc h, by rw [Trek.Runs]⟩
  | proj h => exact ⟨.proj h, by rw [Trek.Runs]⟩
  | @mask _ l => exact ⟨.mask l, by rw [Trek.Runs]; exact ⟨_,rfl⟩⟩
  | comp _ _ ih jh =>
    obtain ⟨p,hp⟩ := ih
    obtain ⟨q,hq⟩ := jh
    exact ⟨.thenDo p q, by rw [Trek.Runs]; exact ⟨_,_,hp,hq,rfl⟩⟩

theorem res (h : BitPath k f) (a : V ⟶ U) : BitPath k (f.res a) := by
  induction h with
  | inc h => exact BitPath.inc h
  | proj h => exact BitPath.proj h
  | mask h b =>
    rw [← Lens.Tint.real_res]
    exact mask h (b.res a)
  | comp _ _ ih jh => exact comp ih jh

end BitPath

def Keeps (Z : R.W.arch.Space) (f : RealOp R U) : Prop :=
  ∀ ⦃V⦄ (a : V ⟶ U) ⦃z⦄, Z.part z → Z.part (f.hom a z)

/-- Preservation under paths on given axes. -/
def TrekStable (s : Set ℝ) (Z : R.W.arch.Space) : Prop :=
  ∀ p : Trek R .base .base, p.axes ⊆ s →
    ∀ ⦃U⦄ ⦃f : RealOp R U⦄, p.Runs f → Keeps Z f

/-- Test only paths with at most one mask,
using a bit multiplier and masking directions at base places. -/
def PathStable (Z : R.W.arch.Space) : Prop :=
  ∀ ⦃U⦄ ⦃f : RealOp R U⦄ ⦃k : ℕ⦄, BitPath k f → k ≤ 1 → Keeps Z f

theorem TrekStable.path {Z : R.W.arch.Space}
    (h : TrekStable Set.univ Z) : PathStable Z := by
  intro U f k b _
  obtain ⟨p,hp⟩ := b.trek
  exact h p (Set.subset_univ _) hp

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Mask

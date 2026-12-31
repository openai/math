module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Regular.Bound
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CutWk

/-!
# Passive extension of generated predicates

A passive cylinder commutes with the pp-operations in arrays on
separated supports. Consequently one can extend generation
passively: once all seeds pass to generated predicates, the same
is true of all generated predicates.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Regular

open Cut Pt

open _root_.Filter Topology

variable {S : Space} {P : Palette S} {a b c : Shape} {I J : Ivl S} {X Y R : Cut S}

def paint (P : Palette S) (K : Ivl S) (a : Shape) := (P.arr a).cyl K

structure Passive (P : Palette S) (K : Ivl S) : Prop where
  bare : K.Bare
  arr (a : Shape) : Apart K (P.arr a)
  gen {a : Shape} {X : Cut S} : Gen P a X → Apart K X

variable {K : Ivl S}

theorem Bound.passive {s t} (p : Bound P s) (b : K.Bare) (l : Local t)
    (d : Disjoint t s) (k : Supports t K) : Passive P K where
  bare := b
  arr a := ⟨_,_,l,p.loc,k,p.arr a,d⟩
  gen x := ⟨_,_,l,p.loc,k,p.gen x,d⟩

theorem paint_lo : paint P K a (P.arr a).lo = (P.arr a ⊗ᵥ K).lo := Ivl.cyl_lo ..

theorem paint_hi : paint P K a (P.arr a).hi = (P.arr a ⊗ᵥ K).hi := Ivl.cyl_hi ..

namespace Passive

variable (h : Passive P K)
include h

theorem sup (x : Gen P a X) (y : Gen P a Y) :
    paint P K a (X ⊔ Y) = paint P K a X ⊔ paint P K a Y :=
  Ivl.cyl_sup _ h.bare (h.gen x) (h.gen y)

theorem inf (x : Gen P a X) (y : Gen P a Y) :
    paint P K a (X ⊓ Y) = paint P K a X ⊓ paint P K a Y :=
  Ivl.cyl_inf x.has y.has h.bare (h.arr _) (h.gen x) (h.gen y)

theorem wk : paint P K (a ⋈ b) R = (P.arr a).wk (P.arr b) R K :=
  (Ivl.wk_eq_cyl _ _ h.bare _).symm

theorem prod :
    paint P K (a ⋈ b) (X.prod Y) = (paint P K a X).prod (paint P K b Y) := by
  rw [h.wk]
  exact Ivl.wk_prod _ _ h.bare ..

theorem rev : paint P K (b ⋈ a) R.rev = (paint P K (a ⋈ b) R).rev := by
  rw [h.wk,h.wk,Ivl.wk_rev _ _ h.bare]

theorem dom (r : Gen P (a ⋈ b) R) : paint P K a R.dom = (paint P K (a ⋈ b) R).dom := by
  rw [h.wk]
  exact (Ivl.dom_wk _ _ h.bare (h.gen r)).symm

theorem ident : paint P K (a ⋈ a) (P.arr a).ident = (P.arr a ⊗ᵥ K).ident := by
  rw [h.wk,Ivl.wk_ident _ h.bare]

theorem rotate (r : Gen P (a ⋈ b ⋈ c) R) :
    paint P K (b ⋈ c ⋈ a) (rot R) = rot (paint P K (a ⋈ b ⋈ c) R) := by
  have e (X Y : Cut S) : rot (X ⊔ Y) = rot X ⊔ rot Y := rekey_sup ..
  have t : K.lo.Bare := Cut.In.of_le h.bare K.le
  rw [paint,paint,Ivl.cyl_eq r.rotate.has, Ivl.cyl_eq r.has,
    e, rot_tensor _ h.bare, rot_tensor _ t]
  simp only [arr_join, Ivl.prod_hi, rot_prod]

theorem gap (x : Gen P a X) (y : Gen P a Y) :
    (paint P K a X).gap (paint P K a Y) = X.gap Y * K.rk :=
  Ivl.gap_cyl x.has y.has h.bare (h.arr _) (h.gen x) (h.gen y)

theorem dist_paint (x : Gen P a X) (y : Gen P a Y) :
    dist (paint P K a X) (paint P K a Y) = dist X Y * K.rk := by
  rw [dist_eq_gap, dist_eq_gap, h.gap x y, h.gap y x, add_mul]

theorem extend {Q : Palette S} (base : Q.base = P.base ⊗ᵥ K)
    (seed : ∀ x, P.seed x → Gen Q .one (paint P K .one x))
    (x : Gen P a X) : Gen Q a (paint P K a X) := by
  have eq (a) : Q.arr a = P.arr a ⊗ᵥ K := by
    induction a with
    | one => exact base
    | join _ _ p q => rw [arr_join,arr_join,p,q,Ivl.prod_tensor _ _ h.bare]
  induction x with
  | seed x => exact seed _ x
  | lo => rw [paint_lo, ← eq]; exact Gen.lo _
  | hi => rw [paint_hi, ← eq]; exact Gen.hi _
  | sup x y p q => rw [h.sup x y]; exact p.sup q
  | inf x y p q => rw [h.inf x y]; exact p.inf q
  | prod _ _ p q => rw [h.prod]; exact p.prod q
  | ident => rw [h.ident, ← eq]; exact Gen.ident _
  | rev _ p => rw [h.rev]; exact p.rev
  | dom r p => rw [h.dom r]; exact p.dom
  | rotate r p => rw [h.rotate r]; exact p.rotate
  | limit x hl p =>
    apply Gen.limit p
    have y := Gen.limit x hl
    rw [tendsto_iff_dist_tendsto_zero] at hl ⊢
    simpa only [h.dist_paint (x _) y,zero_mul] using hl.mul_const K.rk

end Passive
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Regular

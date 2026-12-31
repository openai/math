module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Regular.Check
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Regular.Spry
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Forge.ForgeTube

/-!
# Interpolation

Using the flag lower bound `Forge.tube` we first give a
quantitative, finite-scale version including the manuscript's
optional perturbation. Then on a Run we use it without perturbation,
deriving the small-tests property in one box.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Regular

open Cut Pt

open _root_.Filter Topology
open scoped Pointwise

variable {S : Space} {P : Palette S} {g : Sym} {s : Set Wire}
variable {α : Type} {l : Filter α} {M : α → Mirror P g s}

/-- Interpolation estimate in threshold form. Imagine x,y are
matched test boxes; V is a perturbation of U. The y's span. If each
x meets V in rank at least r, then the following inequality holds.
Thus if violated, some x meets V in rank < r. The error (toll) is
independent both of the list and of V. -/
theorem Mirror.interpolate (N : Mirror P g s)
    {t} (lt : Local t) (sub : s ⊆ t) (d : Disjoint t (g • s))
    {U V : Cut S} (u : P.base.Has U) (v : P.base.Has V)
    (su : Supports s U) (sv : Supports t V)
    {E : Type} (x y : E → Cut S) (f : Finset E) {r : ℝ}
    (span : (g • P.base).hi ≤ (g • P.base).lo ⊔ f.sup y)
    (tests : ∀ e ∈ f,
      P.base.Has (x e) ∧ Supports t (x e) ∧ x e ⊓ N.B.lo = P.base.lo ∧
      (g • P.base).Has (y e) ∧ Supports (g • s) (y e) ∧
      P.base.rect (g • P.base) (x e) (y e) ≤ N.D ∧
      r ≤ P.base.size (V ⊓ x e)) :
    r * P.base.hi.gap U ≤ V.gap U * N.mass + N.toll .one U := by

  have sep {Z : Type} [SMul Sym Z] {z : Z} (h : Supports t z) :
      Apart (g • N.B) z :=
    ⟨_,_, N.bound.loc.smul g,lt,N.supp.smul g,h,d.symm⟩
  have up : (N.D ⊓ N.lift .one V).gap (N.D ⊓ N.lift .one U) ≤ V.gap U * N.mass := by
    apply (Cut.gap_inf ..).trans
    rw [Cut.gap_self,zero_add]
    have e : (N.lift .one V).gap (N.lift .one U) = V.gap U * (g • N.B).rk :=
      Ivl.gap_cyl v u N.pass.bare
        (sep (N.bound.base.mono sub)) (sep sv) (sep (su.mono sub))
    rw [e,Ivl.rk_smul,mass]
  have low : r * P.base.hi.gap U ≤
      (N.D ⊓ N.lift .one V).gap (g • N.lift .one U) := by
    rw [N.twin_lift u, ← gap_smul g P.base.hi, ← Ivl.smul_hi]
    have u' := u.smul g
    refine Forge.tube lt (N.bound.loc.smul g) d
      (N.bound.base.mono sub) (N.bound.base.smul g) (N.bound.bare.smul g)
      N.quotient.within.has_lo (N.supp.loK.mono sub) u' (su.smul g)
      (span.trans (sup_le_sup u'.1 le_rfl)) ?_
    intro e he
    obtain ⟨hx,sx,inj,hy,sy,box,h⟩ := tests e he
    refine ⟨hy,sy,_,v.inf hx,sv.infK sx, ?_, le_inf ?_ ?_⟩
    · rwa [P.base.gap_eq_size_sub_size, inf_assoc, inj, inf_of_le_right v.1,
        Ivl.size_lo, sub_zero]
    · exact (Ivl.rect_mono _ _ inf_le_right le_rfl).trans box
    · rw [N.lift_one v, ← Ivl.smul_lo,
        Ivl.corect_eq v N.quotient'.within.has_lo, ← Ivl.rect_hi_right]
      exact (Ivl.rect_mono _ _ inf_le_left hy.2).trans le_sup_left
  exact low.trans ((Cut.gap_triangle _ _ _).trans (add_le_add up le_rfl))

theorem Check.interpolate {N : Mirror P g s} {c σ : ℝ} (C : Check N c)
    {U : Cut S} (u : Gen P .one U) (hs : 0 ≤ σ)
    (h : N.toll .one U < σ * (c * N.mass) * P.base.hi.gap U) :
    ∀ᶠ e in C.filt, P.base.size (U ⊓ C.x e) < σ * P.base.size (C.x e) := by
  by_contra! bad
  obtain ⟨f,tests,sp⟩ := C.span _ (bad.and_eventually C.test)
  have su := N.bound.gen u
  apply h.not_ge
  rw [← zero_add (N.toll .one U), ← zero_mul N.mass, ← Cut.gap_self U]
  refine N.interpolate N.bound.loc (Set.Subset.refl _) N.twin.away
    u.has u.has su su C.x C.y f sp ?_
  intro e he
  obtain ⟨fail,hx,lower,-,inj,hy,sy,box⟩ := tests e he
  exact ⟨hx.has,N.bound.gen hx,inj,hy,sy,box,
    (mul_le_mul_of_nonneg_left lower hs).trans fail⟩

theorem Run.spry_one [l.NeBot] (h : Run l M) : Spry P .one := by
  intro ι _ _ X hx σ δ hs hd
  obtain ⟨c,hc,checks⟩ := h.check
  have ev : ∀ᶠ t in l, ∀ i,
      (M t).toll .one (X i) < σ * (c * (M t).mass) * P.base.hi.gap (X i) := by
    rw [eventually_all]
    intro i
    have pos : 0 < P.base.hi.gap (X i) :=
      lt_of_not_ge fun h' => (hx i).2 (le_antisymm (hx i).1.has.2 (Cut.gap_nonpos.mp h'))
    have p := mul_pos (mul_pos hs hc) pos
    filter_upwards [h.toCompatible.gen (hx i).1 _ (half_pos p),h.pos] with t low m
    exact low.trans_lt ((mul_lt_mul_of_pos_right (half_lt_self p) m).trans_eq (by ring))
  obtain ⟨t,ht,⟨C⟩,small⟩ :=
    (ev.and (checks.and (h.shrink.eventually (ge_mem_nhds hd)))).exists
  obtain ⟨e,⟨gen,-,upper,-⟩,meet⟩ :=
    (C.test.and (eventually_all.mpr fun i => C.interpolate (hx i).1 hs.le (ht i))).exists
  exact ⟨_,gen,upper.trans small,meet⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Regular

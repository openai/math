module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Easel.Bolt
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Easel.Rail
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.World.Crop
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Engine

/-!
Decoding sequences of certificates.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

namespace Easel

open Assembly Oscillator Filter Literal Mask Capture

variable {p : ℕ} [Fact p.Prime] {I J W N L Ω : Type} {Ls : Ω → Type} {κ : Casting Ls L} {M : Type}

open World Model

namespace Design

variable {cut : I → Cell Plane} {g : Design cut}
variable [Finite L] [∀ n, Finite (Ls n)] [Nontrivial N] [Engine]
variable {D : Stage p N κ} {w : World D}
variable {x : Raw p Ls} {a : Apt N} {t : ℝ}

private lemma smooth_sum {r : Finset J} {f : J → Raw p Ls}
    (h : ∀ j, Smooth w t (f j)) :
    Smooth w t (∑ j ∈ r, f j) :=
  Finset.sum_induction _ _ (fun _ _ hx hy => ⟨hx.1.add hy.1,hx.2.add hy.2⟩)
    ⟨Data.val_zero,Data.compact_zero⟩ (fun j _ => h j)

private lemma body {u v : Raw p Ls}
    (lo : w.Cut t x (-1) (-g.far) u) (hi : w.Cut t x (-1) g.far v) :
    Smooth w t (v - u) := by
  have he := (neg_lt_self g.positive).le
  have hr := hi.right.sub (lo.right.mono le_rfl he)
  have hl := lo.left.sub (hi.left.mono le_rfl he)
  rw [sub_sub_sub_cancel_left] at hl
  exact ⟨hr.val,_,_,_,_,hl,hr⟩
variable {k m n : Ω → ℕ}
variable (hk : Tendsto k D.U atTop) (hm : Tendsto m D.U atTop) (hn : Tendsto n D.U atTop)
include hk hm

private lemma located (hx : Smooth w t x) {Q} (fac : Facets Q)
    (hit : ∀ᶠ r in D.U, ∀ f ∈ fac.s,
      Shot (D.c r) (w.k r) a t (k r) (m r) f (x r)) :
    (D.model.cuts w t a).On Q (D.model.val w t x) :=
  (Good.on_val hx.2 t a Q fac.s fac.ne fac.eq fac.gap).mpr fun f hf =>
    ray_of_shot hk hm hx.1 (hit.mono fun _ h => h f hf)

include hn
lemma decode {i : I} {l : Ω → g.Line}
    (hh : ∀ᶠ r in D.U, (l r).Hung (D.c r) (w.k r) a t (k r) (m r) (n r) i (x r))
    (hc : ∀ᶠ r in D.U, Supply (D.c r) (D.bg r) (w.k r) (0,t) (x r) (-1))
    {y} (hx : w.Means t x y) :
    w.Means t (fun r => (l r).patch g.sign g.main) ((D.model.cuts w t a).proj (cut i) y) := by
  have hs : Tendsto (fun r => (n r : ℝ)) D.U atTop := tendsto_natCast_atTop_atTop.comp hn
  let right (u) : Raw p Ls := fun r => (g.sweep t (n r) u).right ((l r).edge u) (x r)
  let patch (u j) : Raw p Ls := fun r => (l r).patch u j
  let back : Raw p Ls := fun r => (l r).back (x r)

  have e : back = right true - right false - ∑ u, ∑ j, patch u j := by
    funext r
    simp only [back,Line.back,(l r).split t (n r),right,patch,Pi.sub_apply,Finset.sum_apply]
  have hr (u : Bool) : w.Cut t x (-1) (if u then g.far else -g.far) (right u) :=
    cut_of_installed (fun r => g.sweep t (n r) u) _
      (.of_forall fun _ => rfl) hs tendsto_const_nhds tendsto_const_nhds
      (hh.mono fun _ h => h.cuts u) hc
  have mid := body (hr false) (hr true)
  have proj : w.Means t (right true - right false)
      ((D.model.cuts w t a).proj g.window y) :=
    hx.stripe_proj (hr false).right (hr false).left (hr true).right (hr true).left
      _ _ _ (neg_lt_self g.positive).le
  have hp (u j) : Smooth w t (patch u j) :=
    smooth_of_peg hs (hh.mono fun _ h => h.wing u j)
  have hb : Smooth w t back := by
    rw [e]
    have h : Smooth w t (∑ u, ∑ j, patch u j) :=
      smooth_sum (fun u => smooth_sum (hp u))
    exact ⟨mid.1.sub h.1,mid.2.sub h.2⟩
  have mv := (Val.mean hb.1).1
  have my (u j) := (Val.mean (hp u j).1).1
  have mxy := mv.add (Means.sum Finset.univ fun u _ => Means.sum Finset.univ fun j _ => my u j)

  rw [← eq_sub_iff_add_eq.mp e] at proj
  have hs := proj.eq.symm.trans mxy.eq
  have lu (u j) := located hk hm (hp u j) (g.facets i u j) (hh.mono fun _ h => h.side u j)
  have lv := located hk hm hb g.whiskFacets
    (a := a) (hh.mono fun _ h => by
      intro f hf; obtain rfl := Finset.mem_singleton.mp hf; exact h.whisk)
  rw [← g.select i (fun u j => D.model.val w t (patch u j)) lv lu hs]
  exact my _ _

end Design

end Easel

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

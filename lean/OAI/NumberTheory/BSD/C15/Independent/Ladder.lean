module
public import OAI.NumberTheory.BSD.C15.Independent.Factor
public import OAI.NumberTheory.BSD.C15.Independent.Climb
public import OAI.NumberTheory.BSD.C15.Mixed.ShapeMore
public import OAI.NumberTheory.BSD.Central.Point.Regular
import OAI.NumberTheory.BSD.Central.Point.RegularOps
import OAI.NumberTheory.BSD.C15.Mixed.ShapeAPI
import OAI.NumberTheory.BSD.AG.Widths.Scale

/-!
# Detection and lifting via a factored marker pencil

Put the categorical results of `Climb` to work. The applications are
to a mixed bank; here we spell out the bank structure needed (`Kit`).
This file only requires:

* literal multipliers between shape bundles at pure marker increments
  (step), with OK rules; and
* short exact marker pencil if starting with a good shape.

Thus all the power-kernel bookkeeping, centering, etc., is separate
from this part of the argument.

Diagram (d literal width, e = 5d/2):

                      d
                 w ───────▶ x
               ↗          ↗
         e-d  ╱          ╱ e-d
             z ───────▶ m
                  d

plus two marker sequences:

               e      e
            g ───▶ z ───▶ x
            l ───▶ m ───▶ y

The first sequence suffices to prove joint detection at x on the
dual side (via the step to w). The second lets a dual cut at x
killed by the literal u lift to a cut at y.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C15.Independent
open Filter Mixed Horiz Lit RankCircuits.EC ShaFiniteness Stage Obj HeckeWeil.AR
open scoped ComplexOrder HeckeWeil.AR.DualLen

structure Kit (E : Geo) {A : AC} [A.Tensor] (c : A.Coord ⊤) where
  obj : Shape → A.Bundle
  act (s t : Shape) : MarkVal → (obj s ⟶ᵦ obj t)
  mul (s t : Shape) : LSeq → ((obj s).fiber ⟶ₒ (obj t).fiber)
  short {s t r d a b} (h : Shape.Step s t d) (h' : t.Step r d) (hs : s.Good)
    (ha : a ∈ marks E d) (hb : b ∈ marks E d) (hn : NoBase a b) :
    ((act s t a).obj.prod (act s t b).obj).Short ((-(act t r b).obj).desc (act t r a).obj)
  plucked {s t d a} (h : Shape.Step s t d) (ha : a ∈ marks E d) :
    mul s t (pluck a) = (act s t a).fiber
  integral {s t d f b} (h : Shape.Step s t d) (hf : OK E d f b) :
    (obj s).Integral (c.tw b (obj t)) (mul s t f)
  comp {s t r d e f g} (h : Shape.Step s t d) (h' : t.Step r e)
    (hf : OKAt E none d f) (hg : OKAt E none e g) :
    mul t r g ∘ₒ mul s t f = mul s r (f*g)
  add {s t d f g} (h : Shape.Step s t d)
    (hf : OKAt E none d f) (hg : OKAt E none d g) :
    mul s t (f+g) = mul s t f + mul s t g
  congr {s t d f g} (h : Shape.Step s t d)
    (hf : OKAt E none d f) (he : f =ᶠ[dlarge] g) :
    mul s t f = mul s t g

namespace Kit
variable {E : Geo} {A : AC} [A.Tensor] {c : A.Coord ⊤}
variable (F : Kit E c)

def Regular (P : A.Point) (q : Option Nat.Primes) : Prop :=
  ∀ ⦃s t d f⦄, Shape.Step s t d → OKAt E q d f →
    P.Regular (F.obj s) (F.obj t) (F.mul s t f)

variable {d : Width}
variable {w x y z g m l : Shape}

private theorem first_sequence (h : w.Step x d)
    (hs : (x.dec ((5:ℚ) • d)).Good) :
    ∃ g z : Shape, g.Step z (wide d) ∧ z.Step x (wide d) ∧ g.Good := by
  have hd : GoodWidthIn x.z (wide d) := h.mark'.qsmul h.right.unif_z.2 _
  refine ⟨_,_,.dec (h.right.dec_z hd) hd,.dec h.right hd, ?_⟩
  rwa [Shape.dec_dec, show wide d + wide d = (5:ℚ) • d by unfold wide; module]

private theorem second_sequence (hgz : g.Step z (wide d)) (hzx : z.Step x (wide d))
    (hxy : x.Step y d) (hd : 0 ≤ d) (hg : g.Good) :
    ∃ l m : Shape, l.Step m (wide d) ∧ m.Step y (wide d) ∧ l.Good ∧ z.Step m d := by
  have hz : GoodWidthIn z.z d := hzx.same.1.symm ▸ hxy.mark
  have he : GoodWidthIn g.z d := hgz.same.1.symm ▸ hz
  refine ⟨_,_,hgz.shift (he.mono g.sub_z), ?_, hg.inc_z he hd,.inc hzx.left hz⟩
  rw [← hxy.inc_eq]
  exact hzx.shift (hz.mono z.sub_z)

private theorem residual_step (h : w.Step x d) (hzx : z.Step x (wide d)) :
    z.Step w (wide d - d) :=
  sub_eq_add_neg (wide d) d ▸ hzx.trans h.symm

variable [OKAPI]
variable {u v R T : LSeq} {b : Budget ⊤} {a : MarkVal}

private theorem add_mul_eval (hzx : z.Step x (wide d))
    (ha : Realizes E d u v b a R T)
    (hu : OKAt E none d u) (hv : OKAt E none d v) :
    (F.act z x a).fiber = F.mul z x (R*u) + F.mul z x (T*v) := by
  have hr := ha.okR.okAt_none.mul hu
  have ht := ha.okT.okAt_none.mul hv
  rw [sub_add_cancel] at hr ht
  rw [← F.add hzx hr ht, ← F.plucked hzx ha.mark]
  refine (F.congr hzx (hr.add ht) ?_).symm
  rw [mul_comm R, mul_comm T]
  exact ha.eq.symm

private theorem as_row (h : w.Step x d) (hzx : z.Step x (wide d)) (hzm : z.Step m d)
    (hmx : m.Step x (wide d - d)) (ha : Realizes E d u v b a R T)
    (hu : OKAt E none d u) (hv : OKAt E none d v) :
    (F.act z x a).fiber =
      F.mul w x u ∘ₒ F.mul z w R + F.mul m x T ∘ₒ F.mul z m v := by
  rw [F.comp (residual_step h hzx) h ha.okR.okAt_none hu,
    F.comp hzm hmx hv ha.okT.okAt_none, mul_comm v T]
  exact F.add_mul_eval hzx ha hu hv

section AtPoint
variable {P : A.Point} {q : Option Nat.Primes}

abbrev mulAt (P : A.Point) (s t : Shape) (f : LSeq) :=
  P.rhom (F.obj s) (F.obj t) (F.mul s t f)

private theorem factor_point (hp : F.Regular P q) (h : w.Step x d) (hzx : z.Step x (wide d))
    (ha : Realizes E d u v b a R T)
    (hu : OKAt E q d u) (hv : OKAt E q d v)
    (hb : q ≠ none → ∀ r : World, r.base = q → b r = 0) :
    P.map (F.act z x a) =
      F.mulAt P w x u ∘ₒ F.mulAt P z w R + F.mulAt P w x v ∘ₒ F.mulAt P z w T := by
  have hzw := residual_step h hzx
  have ur := hp h hu
  have vr := hp h hv
  have rr := hp hzw (ha.okR.okAt hb)
  have tr := hp hzw (ha.okT.okAt hb)
  unfold mulAt
  rw [← ur.rhom_comp rr, ← vr.rhom_comp tr, ← (ur.comp rr).rhom_add (vr.comp tr),
    F.comp hzw h ha.okR.okAt_none hu.gen, F.comp hzw h ha.okT.okAt_none hv.gen,
    ← F.add_mul_eval hzx ha hu.gen hv.gen, P.rhom_fiber]

/-- Joint detection. -/
theorem detect (hp : F.Regular P q) (h : w.Step x d)
    (hs : (x.dec ((5:ℚ) • d)).Good)
    (hu : OKAt E q d u) (hv : OKAt E q d v)
    (hb : q ≠ none → ∀ r : World, r.base = q → b r = 0)
    (hf : Factor E d u v b) :
    (F.mulAt P w x u).dker ⊓ (F.mulAt P w x v).dker ≤ ⊥ := by
  obtain ⟨_,_,hgz,hzx,hg⟩ := first_sequence h hs
  obtain ⟨_,_,_,_,_,_,hn,h₀,h₁⟩ := hf
  have short := F.short hgz hzx hg h₀.mark h₁.mark hn
  exact detect_factored (surj_row_point P _ _ short.surjective)
    (F.factor_point hp h hzx h₀ hu hv hb)
    (F.factor_point hp h hzx h₁ hu hv hb)

end AtPoint

variable {R' T' : LSeq} {a' : MarkVal}

private theorem alternation (h : w.Step x d)
    (hlm : l.Step m (wide d)) (hmx : m.Step x (wide d - d))
    (ha : Realizes E d u v b a R T) (ha' : Realizes E d u v b a' R' T')
    (hu : OKAt E none d u) :
    F.mul m x T ∘ₒ (F.act l m a').fiber - F.mul m x T' ∘ₒ (F.act l m a).fiber =
      F.mul w x u ∘ₒ F.mul l w (R'*T - R*T') := by
  have hlx := hlm.trans hmx
  have eq : (wide d - d + (wide d - d)) + d = wide d + (wide d - d) := by abel
  have hlw := hlx.trans h.symm
  rw [← eq, add_neg_cancel_right] at hlw
  have ht := ha.okT.okAt_none
  have ht' := ha'.okT.okAt_none
  have hw := hlm.width.1.toRawWidth
  have hp := (ok_pluck hw ha.mark).okAt_none
  have hp' := (ok_pluck hw ha'.mark).okAt_none
  have hr := (ha'.okR.okAt_none.mul ht).sub (ha.okR.okAt_none.mul ht')
  rw [← F.plucked hlm ha.mark, ← F.plucked hlm ha'.mark, F.comp hlm hmx hp ht',
    F.comp hlm hmx hp' ht, F.comp hlw h hr hu, sub_eq_iff_eq_add]
  have hk := hr.mul hu
  rw [eq] at hk
  rw [← F.add hlx hk (hp.mul ht')]
  apply F.congr hlx (hp'.mul ht)
  filter_upwards [ha.eq, ha'.eq] with D e e'
  have idn {R : Type} [CommRing R] (u v r r' t t' : R) :
      (u*r'+v*t')*t = (r'*t-r*t')*u + (u*r+v*t)*t' := by ring
  simp only [Pi.mul_apply, Pi.add_apply, Pi.sub_apply] at e e' ⊢
  rw [e,e',idn]

/-- Upward relation step on a dual cut killed by u. -/
theorem lift (h : w.Step x d) (hxy : x.Step y d)
    (hs : (x.dec ((5:ℚ) • d)).Good) (hd : 0 ≤ d)
    (hu : OKAt E none d u) (hv : OKAt E none d v)
    (hf : Factor E d u v b)
    {B} (hB : (F.obj x).DGood B) (hker : B ≤ (F.mul w x u).dker) :
    ∃ D, (F.obj y).DGood D ∧ len D = len B ∧
      (F.obj y).fee D ≤ b.degree * len B + (F.obj x).fee B := by
  obtain ⟨_,_,hgz,hzx,hg⟩ := first_sequence h hs
  obtain ⟨_,_,hlm,hmy,hl,hzm⟩ := second_sequence hgz hzx hxy hd hg
  have hmx := residual_step hxy hmy
  obtain ⟨_,_,_,_,_,_,hn,h₀,h₁⟩ := hf
  have s := F.short hgz hzx hg h₀.mark h₁.mark hn
  have t := F.short hlm hmy hl h₀.mark h₁.mark hn
  have dis := detect_row (surj_row_fiber _ _ s.surjective)
    (F.as_row h hzx hzm hmx h₀ hu hv) (F.as_row h hzx hzm hmx h₁ hu hv)
  exact climb _ _ _ _ t (F.integral hmx h₀.okT) (F.integral hmx h₁.okT)
    (F.alternation h hlm hmx h₀ h₁ hu) dis hB hker

end Kit
end OAI.NumberTheory.BSD.C15.Independent

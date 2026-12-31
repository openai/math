module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing.Offer

/-!
# Price players

Composable pieces of test menus.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing

open Filter Real
open scoped Ac Topology

variable {I : Type} {C : Ac.{0}} [Tensor C] [QLinear C] {H : Type} [Zero H] {L K : Label I}

/-- A (part of a) test menu. L: tickets, S: shared slack labels. -/
structure Player (w : World I C H) (L : Label I) where
  permits {S} : Offer C H (S ×ₗ L) → Prop
  legal {S} {x : Offer C H (S ×ₗ L)} : permits x → x.Legal w.t w.k
  adapt {S T : Label I} {x : Offer C H (S ×ₗ L)} : permits x → ∀ f : T.Arr S,
    permits (S := T) (x.pull fun i l => (f i l.1,l.2))

namespace Player

variable {w : World I C H} {p q r : Player w L}

/-! ## Operations -/

def one : Player w L where
  permits x := x = .one
  legal := by rintro S x rfl; exact Offer.legal_one
  adapt := by rintro S T x rfl f; rfl

def pair (p q : Player w L) : Player w L where
  permits z := ∃ x y, p.permits x ∧ q.permits y ∧ z = x.pair y
  legal := by
    rintro _ _ ⟨_,_,hx,hy,rfl⟩
    exact (p.legal hx).pair (q.legal hy)
  adapt := by
    rintro _ _ _ ⟨_,_,hx,hy,rfl⟩ f
    exact ⟨_,_,p.adapt hx f,q.adapt hy f,rfl⟩

instance : One (Player w L) := ⟨one⟩
instance : Mul (Player w L) := ⟨pair⟩

theorem permits.mul {S} {x y : Offer C H (S ×ₗ L)}
    (hx : p.permits x) (hy : q.permits y) : (p*q).permits (x.pair y) :=
  ⟨x,y,hx,hy,rfl⟩

def pull (p : Player w L) (f : K.Arr L) : Player w K where
  permits {S} x := ∃ y, p.permits (S := S) y ∧ x = y.pull (K := S ×ₗ K) fun i k => (k.1,f i k.2)
  legal := by
    rintro _ _ ⟨_,hy,rfl⟩
    exact (p.legal hy).pull _
  adapt := by
    rintro _ _ _ ⟨_,hy,rfl⟩ r
    exact ⟨_,p.adapt hy r,rfl⟩

theorem permits.pull {S} {x : Offer C H (S ×ₗ L)}
    (hx : p.permits x) (f : K.Arr L) :
    (p.pull f).permits (S := S) (x.pull fun i k => (k.1,f i k.2)) :=
  ⟨_,hx,rfl⟩

/-- Parallel product, with independent tickets but still shared slack. -/
abbrev par (p : Player w L) (q : Player w K) : Player w (L ×ₗ K) :=
  p.pull (fun _ => Prod.fst) * q.pull (fun _ => Prod.snd)

/-! ## Clicking -/

/-- There is a test witness (strictly less slack, positive call).
In pricing, we'll include an extra player for stability. -/
def Click (p : Player w L) (ε z : ℝ) : Prop :=
  ∃ S, Slack w.t S ε ∧ ∃ x : Offer C H (S ×ₗ L), p.permits x ∧ x.Win w z

variable {ε δ z u : ℝ}

theorem Click.mono (h : p.Click ε z) (s : ε ≤ δ) (b : u ≤ z) : p.Click δ u :=
  let ⟨_,hs,_,hx,g⟩ := h
  ⟨_,hs.mono s,_,hx,g.mono (p.legal hx) b⟩

theorem Click.higher (h : p.Click ε z) : ∃ u > z, p.Click ε u :=
  let ⟨_,hs,_,hx,g⟩ := h
  let ⟨u,hu,gu⟩ := g.higher (p.legal hx)
  ⟨u,hu,_,hs,_,hx,gu⟩

theorem Click.pos (h : p.Click ε z) : 0 < ε :=
  let ⟨_,hs,_⟩ := h
  hs.pos

/-! ## Simulations -/

def Sim (p q : Player w L) : Prop :=
  ∀ ⦃S⦄ ⦃x : Offer C H (S ×ₗ L)⦄, p.permits x → ∃ y, q.permits y ∧ x.Twin w y

namespace Sim

theorem incl (h : ∀ ⦃S⦄ ⦃x : Offer C H (S ×ₗ L)⦄, p.permits x → q.permits x) :
    p.Sim q :=
  fun _ _ hx => ⟨_,h hx,(p.legal hx).twin⟩

theorem refl (p : Player w L) : p.Sim p :=
  incl fun _ _ => id

theorem trans (h : p.Sim q) (g : q.Sim r) : p.Sim r := by
  intro _ _ hx
  obtain ⟨_,hy,a⟩ := h hx
  obtain ⟨_,hz,b⟩ := g hy
  exact ⟨_,hz,a.trans b⟩

theorem click (h : p.Sim q) (a : p.Click ε z) : q.Click ε z := by
  obtain ⟨_,hs,_,hx,g⟩ := a
  obtain ⟨_,hy,b⟩ := h hx
  exact ⟨_,hs,_,hy,b.win (p.legal hx) (q.legal hy) g⟩

theorem mul {s : Player w L} (h : p.Sim q) (g : r.Sim s) :
    (p*r).Sim (q*s) := by
  rintro _ _ ⟨_,_,hx,hy,rfl⟩
  obtain ⟨_,hq,a⟩ := h hx
  obtain ⟨_,hs,b⟩ := g hy
  exact ⟨_,hq.mul hs,a.pair b⟩

theorem right (h : p.Sim q) (r : Player w L) : (p*r).Sim (q*r) :=
  h.mul (.refl _)

theorem left (h : p.Sim q) (r : Player w L) : (r*p).Sim (r*q) :=
  (.mul (.refl _) h)

theorem pull (h : p.Sim q) (f : K.Arr L) : (p.pull f).Sim (q.pull f) := by
  rintro _ _ ⟨_,hx,rfl⟩
  obtain ⟨_,hy,a⟩ := h hx
  exact ⟨_,hy.pull f,a.pull _⟩

theorem par {r s : Player w K} (h : p.Sim q) (g : r.Sim s) : (p.par r).Sim (q.par s) :=
  (h.pull _).mul (g.pull _)

variable (p q r)

theorem unit : (p*1).Sim p := by
  rintro _ _ ⟨_,_,hx,hy,rfl⟩
  cases hy
  exact ⟨_,hx,Offer.twin_one (p.legal hx)⟩

theorem pad : p.Sim (p*1) := by
  intro _ _ hx
  exact ⟨_,⟨_,_,hx,rfl,rfl⟩,(Offer.twin_one (p.legal hx)).symm⟩

theorem comm : (p*q).Sim (q*p) := by
  rintro _ _ ⟨_,_,hx,hy,rfl⟩
  exact ⟨_,hy.mul hx,Offer.twin_comm (p.legal hx) (q.legal hy)⟩

theorem assoc : (p*q*r).Sim (p*(q*r)) := by
  rintro _ _ ⟨_,_,⟨_,_,hx,hy,rfl⟩,hz,rfl⟩
  exact ⟨_,hx.mul (hy.mul hz),Offer.twin_assoc (p.legal hx) (q.legal hy) (r.legal hz)⟩

theorem rassoc : (p*(q*r)).Sim (p*q*r) := by
  rintro _ _ ⟨_,_,hx,⟨_,_,hy,hz,rfl⟩,rfl⟩
  exact ⟨_,(hx.mul hy).mul hz,(Offer.twin_assoc (p.legal hx) (q.legal hy) (r.legal hz)).symm⟩

theorem right_comm : (p*q*r).Sim (p*r*q) :=
  (assoc ..).trans (((comm ..).left _).trans (rassoc ..))

theorem left_comm : (p*(q*r)).Sim (q*(p*r)) :=
  (rassoc ..).trans (((comm ..).right _).trans (assoc ..))

theorem shuffle (s : Player w L) : (p*q*(r*s)).Sim (p*r*(q*s)) :=
  (assoc ..).trans (((left_comm ..).left _).trans (rassoc ..))

end Sim

/-! ## Player equalities -/

theorem ext (h : ∀ S (x : Offer C H (S ×ₗ L)), p.permits x ↔ q.permits x) :
    p = q := by
  have e : @p.permits = @q.permits := funext fun _ => funext fun _ => propext (h ..)
  cases p; cases q; cases e
  rfl

theorem pull_mul (p q : Player w L) (f : K.Arr L) :
    (p*q).pull f = p.pull f * q.pull f := by
  refine ext fun _ _ => ⟨?_,?_⟩
  · rintro ⟨_,⟨_,_,hx,hy,rfl⟩,rfl⟩
    exact (hx.pull f).mul (hy.pull f)
  · rintro ⟨_,_,⟨_,hx,rfl⟩,⟨_,hy,rfl⟩,rfl⟩
    exact (hx.mul hy).pull f

theorem pull_one (f : K.Arr L) :
    (1 : Player w L).pull f = 1 := by
  refine ext fun _ _ => ⟨?_,?_⟩
  · rintro ⟨_,hx,rfl⟩
    cases hx; rfl
  · intro h
    cases h; exact ⟨_,rfl,rfl⟩

theorem pull_id (p : Player w L) :
    p.pull (K := L) (fun _ => id) = p := by
  refine ext fun _ _ => ⟨?_, fun h => ⟨_,h,rfl⟩⟩
  rintro ⟨_,h,rfl⟩; exact h

theorem pull_pull {M : Label I} (p : Player w L) (f : K.Arr L) (g : M.Arr K) :
    (p.pull f).pull g = p.pull (fun i l => f i (g i l)) := by
  refine ext fun _ _ => ⟨?_,?_⟩
  · rintro ⟨_,⟨_,h,rfl⟩,rfl⟩
    exact ⟨_,h,rfl⟩
  · rintro ⟨_,h,rfl⟩
    exact ⟨_,h.pull f,rfl⟩

end Player

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing

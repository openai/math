module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Seam.Shore
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Seam.Finish.Finish

/-!
# Seam gas transform: interface

PRS I.D, trial fields in the paired cap argument. Given a trial
potential, with horizon fitted, send gas from the seam by signed hits.
The contract `Fleet.API`:

* Input trials freeze in every standard window (about any hyper-time).
  There are tests on their secants (`Fan` formalism).
* Output gas at positive momentum has limits, secant estimates, and
  properties such as causality. There are also secant estimates for
  two moments, one regularized using a radial distance factor.
* The output secant estimates have a smoothing effect. The metric input
  is tested at exactly synchronized times; the output can be tested at
  slightly differing times (across lanes).

Use raw y for transport; compare at fitted coordinate x for secants.
Also fit time by a shear beyond the seam, for causality only.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Seam

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open Set Filter Topology MeasureTheory
open scoped ContDiff FastInstances

open Ultra

open Sphere Sphere.Adia Finish

/-- One drift, extended potential, with seam brightness-root
profile (`feed` used on z > 0). -/
structure Drift where
  h : ℝ → ℝ
  hd : ℝ → ℝ
  pot : Pot
  feed : ℝ × ℝ → ℝ

namespace Drift

variable (b : Drift)

def y (s x : ℝ) : ℝ := b.h s * (x-1)
def x (s y : ℝ) : ℝ := 1 + y / b.h s

def q (s x : ℝ) : ℝ := b.pot.q (s,b.y s x)
def k (s x : ℝ) : ℝ := b.pot.k (s,b.y s x)
def speed (s x : ℝ) : ℝ := (b.q s x - b.hd s * (x-1)) / b.h s

structure Nice : Prop where
  pos : ∀ s, 0 < b.h s
  dh : ∀ s, HasDerivAt b.h (b.hd s) s
  c_hd : Continuous b.hd
  fit : ∀ s, b.q s 0 = -b.hd s
  good : ∃ K, b.pot.Good K
  seam : ∀ s, 0 < b.pot.q (s,0)
  feed : ContDiff ℝ 1 b.feed
  nonneg : ∀ s z, 0 < z → 0 ≤ b.feed (s,z)

open Classical in
/-- z > 0; set to zero otherwise. Transport by the (signed) hit time. -/
def f (s y z : ℝ) : ℝ :=
  if 0 < z then
    let p := ((s,y),z^2)
    if h : ∃ t, b.pot.Y p t = 0 then
      let t := h.choose
      Real.exp (s-t) * b.feed (t,√(b.pot.U p t))
    else 0
  else 0

def root (p : Phase) : ℝ := b.f p.1.1 p.1.2 p.2

def gas (p : Phase) : ℝ := b.f p.1.1 p.1.2 (√p.2) / (√p.2)^2

def fit (s x z : ℝ) : ℝ := b.f s (b.y s x) z

end Drift

/-- Moment pair at x: unscaled radial C and D, the latter multiplied
by the Jacobian of X ↦ x = X⁵. -/
def loadAt (x : ℝ) (f : ℝ → ℝ) : ℝ × ℝ :=
  (Radial.moment 0 f, jac x * Radial.moment (-2) f)

def Drift.load (b : Drift) (s x : ℝ) : ℝ × ℝ :=
  loadAt x (b.fit s x)

/-- Shear to restore causality. -/
def shear (D s x : ℝ) : ℝ := s - D * max (x-1) 0

/-- Properties of a drift within a deck. -/
structure Arrival (d : Deck) (b : Drift) : Prop where
  feed : ∀ s z, 0 < z → b.f s 0 z = b.feed (s,z)
  nonneg : ∀ s y z, 0 ≤ b.f s y z
  flow : ∀ p t, b.gas p = b.pot.factor 1 p t * b.gas (b.pot.fly p t)
  smooth : ∀ s y z, b.x s y ∈ d.J → 0 < z → ContDiffAt ℝ 1 b.root ((s,y),z)
  transport : ∀ s y z, b.x s y ∈ d.J → 0 < z →
    fderiv ℝ b.root ((s,y),z) ((1,z^2/2+b.pot.q (s,y)), -b.pot.k (s,y)*z) = b.f s y z
  hit : ∀ ε, 0 < ε → ∃ T,
    ∀ s y u, b.x s y ∈ d.J → ε ≤ u →
      let p := ((s,y),u)
      b.gas p ≠ 0 → ∃ t, |t-s| ≤ T ∧ b.pot.Y p t = 0 ∧
        ∀ r ∈ uIcc s t, b.x r (b.pot.Y p r) ∈ d.J ∧ b.pot.Y p r ≤ max y 0
  load : ∀ s x, x ∈ d.J → ContinuousAt (Function.uncurry b.load) (s,x)

/-- Speed needed for the shear. -/
def Steep (d : Deck) (D : ℝ) (b : Drift) : Prop :=
  ∀ s x, x ∈ d.J → 1 ≤ x → 1 < D * b.speed s x

structure Agree (d : Deck) (D r : ℝ) (b c : Drift) : Prop where
  h : ∀ s, r ≤ s → b.h s = c.h s
  feed : ∀ s, r ≤ s → ∀ z, b.feed (s,z) = c.feed (s,z)
  pot : ∀ s x, x ∈ d.J → r ≤ shear D s x → b.q s x = c.q s x ∧ b.k s x = c.k s x

/-- Scene of drifts and model stations. -/
structure Fleet (A : Type) where
  deck : Deck
  shore : ℝ → Shore
  ext : ℝ → Pot
  drift : A → Drift

namespace Fleet

/-- Limit test for the energy marking; stated through z=0. -/
def Marked (q z : ℝ) : Prop := |z^2/2 - q| ≤ 2*z

structure Reference (d : Deck) (s : Shore) (v : Pot) : Prop where
  safe : d.Safe s
  good : ∃ K, v.Good K
  stationary : ∀ t y, coords v (t,y) = coords v (0,y)
  pot : ∀ t x, x ∈ d.J →
    v.q (t,s.y x) = s.r.q (s.y x) ∧ v.k (t,s.y x) = s.r.k (s.y x)

/-- Limit hypotheses on the potential, height and feed, in a window. -/
structure Freezes (b : Hy Drift) (s : Hy ℝ) (S : Shore) (v : Pot) : Prop where
  h : ∀ u : Hy ℝ, u ≲ 1 → b.h (s+u) ⇢ S.h ∧ b.hd (s+u) ⇢ 0
  pot : ∀ (x : ℝ × ℝ) (y : Hy (ℝ × ℝ)), y ⇢ x →
    coords b.pot (s+y.1,y.2) ⇢ coords v x
  feed : ∀ t z, 0 < z →
    At 1 (fun p => b.feed (s+p.1,p.2)) (fun p => S.r.f 0 p.2) (t,z)
  marked : ∀ u z : Hy ℝ, u ≲ 1 → Ev (0 < z) → Ev (b.feed (s+u,z) ≠ 0) →
    ∃ w, z ⇢ w ∧ 0 < w ∧ Marked (S.r.q 0) w

variable {A : Type} {S : Scene A}

/-- x offsets per panel lane, with a common limit. -/
structure Ambient (d : Deck) (x : Hy (Tri → ℝ)) (w : ℝ) : Prop where
  lim : ∀ i : Tri, x i ⇢ w
  inDeck : ∀ i : Tri, Ev (x i ∈ d.J)

structure Sound (F : Fleet A) (L : Lens S) : Prop where
  cost : S.c ≤ 0.01
  ref : ∀ a ∈ Icc (-1) 1, Reference F.deck (F.shore a) (F.ext a)
  nice : ∀ b : Hy A, S.good b → Ev (F.drift b).Nice
  freeze : ∀ ⦃b : Hy A⦄ ⦃s : Hy ℝ⦄ ⦃a⦄, S.Mark b s a →
    Freezes (F.drift b) s (F.shore a) (F.ext a)
  h : L.Plays (fun b t => (F.drift b).h t) (fun a => (F.shore a).h)
  hd : L.Plays (fun b t => (F.drift b).hd t) (fun _ => 0)
  pot : ∀ ⦃P : Panel S⦄, L.Fits P →
    ∀ (t : Hy ℝ), t ≲ 1 → ∀ ⦃x w⦄, Ambient F.deck x w →
      let T := F.shore P.a
      P.Lit (T.r.q (T.y w))
        (fun i j => (F.drift (P.u i j)).q (P.s i + t) (x i)) ∧
      P.Lit (T.r.k (T.y w))
        (fun i j => (F.drift (P.u i j)).k (P.s i + t) (x i))
  feed : ∀ ⦃P : Panel S⦄, L.Fits P →
    ∀ (u z : Hy (Tri → ℝ)) (t w : ℝ),
      (∀ i : Tri, u i ⇢ t) → (∀ i : Tri, z i ⇢ w) → 0 < w →
        P.Lit ((F.shore P.a).r.f 0 w)
          (fun i j => (F.drift (P.u i j)).feed (P.s i + u i,z i))

/-- Output window properties of the root; see also `Lit` properties below. -/
structure Shadow (d : Deck) (b : Hy Drift) (s : Hy ℝ) (T : Shore) : Prop where
  root : ∀ t x z, x ∈ Ioo d.left d.right → 0 < z →
    At 1 (fun p : Phase => b.f (s+p.1.1) p.1.2 p.2)
      (fun p => T.r.f p.1.2 p.2) ((t,T.y x),z)
  support : ∀ x z : Hy ℝ, Ev (x ∈ d.J) → Ev (b.fit s x z ≠ 0) →
    x ≲ z ∧ ∃ w v, x ⇢ w ∧ z ⇢ v ∧ Marked (T.r.q (T.y w)) v
  grad : ∀ x z : Hy ℝ, Ev (x ∈ d.J) → Ev (0 < z) →
    z * ‖fderiv ℝ b.root ((s,b.y s x),z)‖ ≲ 1

structure Sails (F : Fleet A) (L : Lens S) : Prop where
  arrival : ∀ ⦃b : Hy A⦄, S.good b → Ev (Arrival F.deck (F.drift b))
  window : ∀ ⦃b : Hy A⦄ ⦃s : Hy ℝ⦄ ⦃a⦄, S.Mark b s a →
    Shadow F.deck (F.drift b) s (F.shore a)
  bound : ∀ ⦃P : Panel S⦄, L.Fits P → ∀ (i : Tri),
    ∀ t x z : Hy ℝ, t ≲ 1 → Ev (x ∈ F.deck.J) →
      (F.drift (P.u i true)).fit (P.s i+t) x z -
        (F.drift (P.u i false)).fit (P.s i+t) x z ≲ P.d i
  gas : ∀ ⦃P : Panel S⦄, L.Fits P →
    ∀ (u : Hy (Tri → ℝ)) (t : ℝ), (∀ i : Tri, u i ⇢ t) →
    ∀ ⦃x w⦄, Ambient F.deck x w →
    ∀ (z : Hy (Tri → ℝ)) (v : ℝ), (∀ i : Tri, z i ⇢ v) → 0 < v →
      let T := F.shore P.a
      P.Lit (T.r.f (T.y w) v)
        (fun i j => (F.drift (P.u i j)).fit (P.s i + u i) (x i) (z i))
  load : ∀ ⦃P : Panel S⦄, L.Fits P →
    ∀ (u : Hy (Tri → ℝ)) (t : ℝ), (∀ i : Tri, u i ⇢ t) →
    ∀ ⦃x w⦄, Ambient F.deck x w →
      let T := F.shore P.a
      P.Lit (loadAt w (T.r.f (T.y w)))
        (fun i j => (F.drift (P.u i j)).load (P.s i + u i) (x i))

class API : Prop where
  sail {A : Type} {S : Scene A} {L : Lens S} {F : Fleet A} :
    F.Sound L → F.Sails L
  agree {d : Deck} {D r : ℝ} {b c : Drift} :
    0 < D → b.Nice → c.Nice → Arrival d b → Arrival d c →
    Steep d D b → Steep d D c → Agree d D r b c →
    ∀ s x, x ∈ d.J → r ≤ shear D s x → b.fit s x = c.fit s x

end Fleet

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Seam

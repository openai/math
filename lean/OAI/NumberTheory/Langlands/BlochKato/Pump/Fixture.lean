module

public import OAI.NumberTheory.Langlands.BlochKato.Pump.Spool
public import OAI.NumberTheory.Langlands.BlochKato.Pump.Spring
public import OAI.NumberTheory.Langlands.BlochKato.Pump.Adds
public import OAI.NumberTheory.Langlands.FinLaw.Map

/-!
# Lifting the pressure problem

`Fixture` places all label scopes into one raw station (`X`), furnishing
a concave pressure objective there. We characterize stationarity by
low slack (`Root`) in that very objective, particularly useful when
we attach passive spectators. This file sets up the optimizer problem
and its main inputs: consistency of the raw station (`Basis`),
concavity (`Creates`), and recovery of its optimum (`Recovers`).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Pump

open EN Lab FinLaw

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G] {B : Surface G}
  {A A' : Lab finiteKit} {P : Spool B}

/-- Legal pressure discount and kicks. -/
structure Patrol.Ready (k : Patrol B A) (s : Scale) (δ : ℝ) : Prop where
  lo : s (-1) ≤ δ
  hi : δ ≤ 1
  hot i : (k.band i).Hot s false

def pick {Y : Type*} (z x : Y) : Option Bool → Y
  | none => z
  | some _ => x

def trine (δ : ℝ) : FinLaw (Option Bool) :=
  if h : δ ∈ Set.Icc (0 : ℝ) 1 then
    ofFintype (pick δ ((1 - δ) / 2))
      (by rintro (_|σ); exact h.1; exact div_nonneg (sub_nonneg.mpr h.2) zero_le_two)
      (by simp [Fintype.sum_option,pick]; ring)
  else single none

namespace Patrol

def fire (k : Patrol B A) (i) : Option Bool → (k.band i).Cell → Gate A A
  | none => fun _ => .refl A
  | some σ => fun c => signGate (k.gate i c) σ

def law (k : Patrol B A) (δ : ℝ) : FinLaw (k.I × Option Bool) :=
  k.p.prod (trine δ)

variable {k : Patrol B A} {δ : ℝ} {s : Scale}

lemma Ready.pos (k0 : k.Ready s δ) : 0 < δ :=
  (s.pos _).trans_le k0.lo

lemma Ready.expect (k0 : k.Ready s δ) (f) :
    (k.law δ).expect f =
      δ * k.p.expect (fun i => f (i, none)) +
      (1-δ)/2 *
        (k.p.expect (fun i => f (i, some false)) + k.p.expect (fun i => f (i, some true))) := by
  unfold law trine
  rw [dite_eq_left (Set.mem_Icc.mpr ⟨k0.pos.le,k0.hi⟩),expect_prod',expect_univ,Fintype.sum_option]
  simp [pick]
  ring

end Patrol

universe u

structure Fixture (P : Spool B) (X : Type*) [PseudoMetricSpace X] where
  free : DegreePair X
  pair : Bool → B.D → X → X → ℝ
  Frame : Lab finiteKit → Type u
  pin : ∀ A, Frame A
  draw {A : _} : Frame A → State P.Y A → X

namespace Fixture

variable {X : Type*} [PseudoMetricSpace X] (R : Fixture P X)

def focus (p : R.Frame A) (b : Band B) (x : State P.Y A)
    (g : b.Cell → Gate A A) (y : X) : ℝ :=
  b.p.expect fun c => R.pair b.i (b.d c) y (R.draw p (push (g c) x))

def aim (p : R.Frame A) (k : Patrol B A) (δ : ℝ) (z x : State P.Y A) (y : X) : ℝ :=
  (k.law δ).expect fun a => R.focus p (k.band a.1) (pick z x a.2) (k.fire a.1 a.2) y

/-- f is the unpenalized station potential. -/
def Pot (p : R.Frame A) (s : Scale) (k : Patrol B A) (δ : ℝ)
    (z x : State P.Y A) (f : Concave X) : Prop :=
  Spring R.free (R.aim p k δ z x) (s (-10)) f

/-- The potential comes out concave. -/
def Creates : Prop :=
  ∀ {s A} {k : Patrol B A} {δ}, k.Ready s δ →
    ∀ {z x}, P.Fine z (2*s 1) → P.Fine x (2*s 1) →
    ∀ p, ∃ f, R.Pot p s k δ z x f

variable [Zero X]

structure Basis : Prop extends P.Basics where
  origin {A : _} (p : R.Frame A) : R.draw p 0 = 0
  iso {A : _} (p : R.Frame A) (x y) : dist (R.draw p x) (R.draw p y) = dist x y
  dom {A : _} (p : R.Frame A) {x u} : P.Fine x u → R.draw p x ∈ R.free.dom
  cheap {A : _} (p : R.Frame A) {x u} (hx : P.Fine x u) :
    R.free.h (R.draw p x) + R.free.v (R.draw p x) = -P.fee x
  read {A : _} (p : R.Frame A) (i d x y) :
    R.pair i d (R.draw p x) (R.draw p y) =
      (dist 0 x ^ 2 + dist 0 y ^ 2 - (P.fog i d).gap x y ^ 2) / 2
  clear {A : _} (x : State P.Y A) (i d) : (P.fog i d).gap 0 x = dist 0 x
  four {A : _} (p : R.Frame A) (i d x y z w) :
    R.pair i d x (R.draw p z) + R.pair i d y (R.draw p w) -
      (R.pair i d x (R.draw p w) + R.pair i d y (R.draw p z)) ≤
        dist x y * (P.fog i d).gap z w
  prism {A A' : Lab finiteKit} (p : R.Frame (A.prod A')) (i d x y z) :
    R.pair i d (R.draw p (x ⊗ₑ 0)) (R.draw p (y ⊗ₑ z)) =
      R.pair i d (R.draw p (x ⊗ₑ 0)) (R.draw p (y ⊗ₑ 0))
  left {A A' : Lab finiteKit} (p : R.Frame (A.prod A')) :
    ∃ q, ∀ x, R.draw q x = R.draw p (x ⊗ₑ 0)

/-- Finite-width recovery all the way to peak, with peak symmetries. -/
def Recovers : Prop :=
  ∀ {s A} {k : Patrol B A} {δ}, k.Ready s δ →
  ∀ {z x u p f}, 0 < u → u ≤ s 1 → P.Fine z u → P.Fine x u →
    R.Pot p s k δ z x f →
    ∃ y, R.draw p y = f.prox 1 0 ∧
      ∀ ε : ℝ, 0 < ε → ∃ a, P.Fine a u ∧ Root f (R.draw p a) ε ∧
        ∀ g : Gate A A, push g y = y → push g a = a

structure Hit (s : Scale) (k : Patrol B A) (δ : ℝ) (z x : State P.Y A) (ε : ℝ) : Prop where
  ready : k.Ready s δ
  center : P.Fine z (2 * s 1)
  fee : P.fee z ≤ s (-1000)
  fine : P.Fine x (2 * s 1)
  root p : ∃ f, R.Pot p s k δ z x f ∧ Root f (R.draw p x) ε

/-- Activate the pressure part of the spool. -/
def start : Spool B :=
  { P with Shot := fun s _ k δ z x => R.Hit s k δ z x (s (-1000)) }

lemma expect_div {T : Type*} (p : FinLaw T) (f : T → ℝ) (c : ℝ) :
    p.expect (fun t => f t / c) = p.expect f / c := by
  simp [div_eq_mul_inv, expect_mul_const]

lemma norm_push (Y : Geo finiteKit) (g : Gate A A') (x : State Y A) :
    dist 0 (push g x) = dist 0 x := by
  rw [dist_comm,dist_push_zero,dist_comm]

lemma inv_gap {Y : Geo finiteKit} (d : Cal.Fog Y) (g : Gate A A') (x y) :
    d.gap x (push g.symm y) = d.gap y (push g x) := by
  rw [← d.iso g,push_push_symm,d.symm]

variable {R} {s : Scale} {k : Patrol B A} {δ : ℝ}
  {p : R.Frame A} {z x : State P.Y A} {f : Concave X}

lemma Basis.focus_draw (h : R.Basis) (p : R.Frame A) (b x g y) :
    R.focus p b x g (R.draw p y) =
      (dist 0 y ^ 2 + dist 0 x ^ 2 -
        b.p.expect (fun c => (P.window b c).gap y (push (g c) x) ^ 2)) / 2 := by
  simp only [focus,h.read,norm_push,expect_div,expect_sub,expect_const,Spool.window]

lemma Basis.norm_draw (h : R.Basis) (p : R.Frame A) (x) :
    dist 0 (R.draw p x) = dist 0 x := by rw [← h.origin p,h.iso]

lemma Pot.mem (w : R.Pot p s k δ z x f) (h : R.Basis) {y u} (hy : P.Fine y u) :
    R.draw p y ∈ f.dom := w.dom.symm ▸ h.dom _ hy

lemma Pot.read (w : R.Pot p s k δ z x f) (h : R.Basis) {y u} (hy : P.Fine y u) :
    f (R.draw p y) = -(s 10 * P.fee y) + R.aim p k δ z x (R.draw p y) := by
  rw [w.val _ (w.mem h hy),h.cheap _ hy,div_eq_mul_inv,s.inv,neg_neg]
  ring

lemma Pot.zero (w : R.Pot p s k δ z x f) (h : R.Basis) : f 0 = 0 := by
  rw [← h.origin p,w.read h (h.zero _)]
  simp [h.fee_zero,aim,h.focus_draw,Spool.window,h.clear,norm_push]

/-- Evaluate the penalized objective at a state. -/
lemma Pot.eval (w : R.Pot p s k δ z x f) (h : R.Basis) (k0 : k.Ready s δ)
    {y u} (hy : P.Fine y u) :
    f (R.draw p y) - dist 0 (R.draw p y) ^ 2 / 2 =
      (δ * dist 0 z ^ 2 + (1-δ) * dist 0 x ^ 2) / 2 -
        (s 10 * P.fee y + δ/2 * P.link k y z +
          (1-δ)/4 * (P.toll k y x + P.toll k x y)) := by
  rw [w.read h hy, h.norm_draw, aim,k0.expect]
  simp only [h.focus_draw,pick,Patrol.fire,push_refl,signGate,inv_gap,
    expect_div,expect_sub,expect_const,Spool.link,Spool.toll]
  ring

end Fixture
end OAI.NumberTheory.Langlands.BlochKato.Pump

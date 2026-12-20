module

public import OAI.NumberTheory.BSD.RADCOM.C10.Stage.Defs
public import OAI.NumberTheory.BSD.RADCOM.C10.PP.Ranks
public import OAI.NumberTheory.BSD.RADCOM.C10.Qry.Star

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C10
open Sheet

namespace Wing

/-- Geometry with arbitrary pins, before noise;
probe list `D` targets the identity-direction secant. -/
structure Frame (D : Type) where
  I : Type
  [fin : Fintype I]
  P : Pins I
  B : QMat I D
  X : HMat I
  legal : P.Legal X

attribute [instance] Frame.fin

variable {s : Kit} {D : Type} {Y : s.N.Ob}

/-- Noise sample `N`, shift `z`. -/
def Frame.atZ (f : Frame D) (N : HMat f.I) (z : ℝ) : HMat f.I :=
  f.X + z • f.B.cov + N

/-- Sum of finite pressure costs over the probes. -/
def Frame.cost [Fintype D] (f : Frame D) (X : HMat f.I) (t : ℝ) (U : Term s f.P Y) : ℝ :=
  ∑ i : D, U.F X (f.B * QMat.unitCol i) t t

/-- Geometric extension at shift z. -/
structure Ext (f g : Frame D) (z : ℝ) where
  pe : PinEmb f.P g.P
  free : pe.Free
  X_eq : g.X.select pe.anc = f.X + z • f.B.cov
  B_eq : QMat.select pe.anc * g.B = f.B

/-- Noise padded by zero, as always. -/
def Ext.pad {f g : Frame D} {z} (e : Ext f g z) (N : HMat f.I) : HMat g.I :=
  N.pull (QMat.select e.pe.anc)

/-- Splitting data (if wanted). -/
structure Frame.Split (f : Frame D) {C : Type} (a : D → C) where
  pos : f.P.J ↪ f.I
  c : f.I → C
  pins : f.P.mat = (1/2 : ℝ) • (QMat.select pos).adj
  X_color : f.X.mat.Colored c c
  B_color : f.B.Colored c a

/-- Geometry extension, amplifier, term transformation. -/
structure Rotor (s : Kit) (f : Frame D) (z : ℝ) where
  plane : Frame D
  ext : Ext f plane z
  split {C : Type} {a : D → C} (d : f.Split a) :
    ∃ d' : plane.Split a, d'.c ∘ ext.pe.anc = d.c
  W : s.N.Ob
  pos : 0 < W.rk
  turn {Y : s.N.Ob} : Term s f.P Y → Term s plane.P (Y * W)

namespace Rotor

variable {f : Frame D} {z : ℝ} (r : Rotor s f z)

def cov (N : HMat f.I) : ℝ → HMat r.plane.I :=
  r.plane.atZ (r.ext.pad N)

/-- Ordinary lift (not the transformation). -/
def lift (U : Term s f.P Y) : Term s r.plane.P (Y * r.W) :=
  (U.lift r.ext.pe).amp r.W

end Rotor

variable [Fintype D]

/-- Rotor parameters.

* `δ` targeted shift
* `t` lower test penalty
* `c` small slack for multiplicative comparisons
* `R` large ratio, making the starting shift `δ/R` small
* `ε` additional error (arbitrarily small)
-/
structure Params (D : Type) [Fintype D] where
  δ : ℝ
  t : ℝ
  c : ℝ
  R : ℝ
  ε : ℝ
  δ_pos : 0 < δ
  t_nonneg : 0 ≤ t
  c_pos : 0 < c
  c_le : c ≤ 1
  le_R : 3 ≤ R
  ε_pos : 0 < ε
  small : δ * t * (Fintype.card D + 1 : ℝ) ≤ c / 4

def Params.z (p : Params D) : ℝ := p.δ / p.R
def Params.bound (p : Params D) (s : Kit) : ℝ :=
  p.R ^ (s.a * Fintype.card D)

/-- Transfer a test term to extension geometry, with given amplification. -/
def Ext.lift {f g : Frame D} {z} (e : Ext f g z)
    {Y'} (u : Fat Y Y') (V : Term s f.P Y) : Term s g.P Y' :=
  (V.lift e.pe).fat u


/-- Output bounds:
* Directly on original term, rank loss under shift is bounded below by
  the total cost in the lower test (first variation).
* Transformation output near the input at its starting location.
* Endpoint rank of output bounded below using the higher test, paying
  also a controlled multiple of the test gap.

All pointwise in noise; normalize output by the amplifier rank.
The last estimate lets the tests take place on a better approximation
on any extension (`e`, geometric extension specified just before Rotor
is chosen). `u` further amplification at that extension.
-/
structure Good {f g : Frame D} (p : Params D) (T : ℝ) (e : Ext f g 0)
    (r : Rotor s f p.z) {N : HMat f.I} (_h : 0 ≤ N) (U : Term s f.P Y) : Prop where
  test :
    p.δ * (1 - p.c) * f.cost (f.X + N) p.t U ≤
      U.rk (f.X + N) - U.rk (f.atZ N p.δ) + p.ε * Y.rk
  close (V : Term s f.P Y) :
    Term.rdist (r.cov N 0) (r.turn U) (r.lift V) / r.W.rk ≤
      Term.rdist (f.X + N) U V + (V.rk (f.X + N) - V.rk (f.atZ N p.z)) + p.ε * Y.rk
  loss {Y'} (u : Fat Y Y') (V : Term s g.P Y') :
    let L := p.bound s
    let X' := g.X + e.pad N
    u.W.rk * (U.rk (f.X + N) - (r.turn U).rk (r.cov N (p.δ - p.z)) / r.W.rk
      - p.ε * Y.rk) ≤
      p.δ * (1 + p.c) * (L * g.cost X' T V - (L - 1) * g.cost X' p.t V)
        + (1 + L) * Term.rdist X' (e.lift u U) V

end Wing

open Wing

class Kit.RotorLaw (s : Kit) : Prop where
  exists_rotor {D : Type} [Fintype D] (f : Frame D) (p : Params D) :
    ∃ T > p.t, ∀ {g : Frame D} (e : Ext f g 0), ∃ r : Rotor s f p.z,
      ∀ {N : HMat f.I} (h : 0 ≤ N) {Y} (U : Term s f.P Y),
        Good p T e r h U

end OAI.NumberTheory.BSD.RADCOM.C10

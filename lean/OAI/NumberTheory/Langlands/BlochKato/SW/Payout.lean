module

public import OAI.Probability.Langlands.Herm.HermitianSpace
public import OAI.NumberTheory.Langlands.BlochKato.SW.Fork

/-!
# Ticket amounts

The standard, relay, and probe amounts. All statistics exact real, no
limits. All matrix traces real, unnormalized; norm Frobenius.

Each player has
* a projection `proj` within its signal wire;
* leakage d;
* depth hτ at its hammer hit in fork orientation;
* squared effective weight u (positive).

The `Chart` here would just be the table of these statistics; to
distinguish from other charts we call it a `Slate`. To this we attach
an amount formula which tests any matrices of heard responses for players
plus one for the relay.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SW

open _root_.Matrix
open scoped Norms.Frobenius _root_.OAI.NumberTheory.Langlands.Matrix.Norms.Frobenius

variable {ι : Type*} [Fintype ι]

def tr (A : Matrix ι ι ℂ) : ℝ := A.trace.re

/-- Combined squared weight. -/
def fuse (u v : ℝ) := (u⁻¹ + v⁻¹)⁻¹

lemma fuse_pos {u v} (hu : 0 < u) (hv : 0 < v) : 0 < fuse u v := by
  unfold fuse; positivity

structure IsProj (A : Matrix ι ι ℂ) : Prop where
  adj : Aᴴ = A
  idem : A * A = A

structure Stat (ι : Type*) where
  h : ℝ
  τ : ℝ
  u : ℝ
  proj : Matrix ι ι ℂ
  d : Matrix ι ι ℂ

structure Probe (ι : Type*) (P : Type) where
  i : P
  j : P
  Q : Matrix ι ι ℂ
  R : Matrix ι ι ℂ

structure Slate (ι : Type*) (P : Type) extends Hammer P where
  stat : P → Stat ι
  probe : Probe ι P

/-- Twice cost for a probe, times vertex z. -/
def probeFee (Q R : Matrix ι ι ℂ) (u v : ℝ) :=
  2 * ‖Q‖^2 / (u*v) + ‖R‖^2 / v^2

variable {m : Type} [Fintype m] {P : Type}

def Stat.bump (D : ℝ) (r : Stat ι) := D - r.h * r.τ

def Stat.amount (r : Stat ι) (z D : ℝ) (σ : Matrix ι m ℂ) :=
  r.bump D * r.u / z * (r.h * tr (r.proj * r.d) - ‖σ‖^2)

def Fork.relay (f : Fork) (u v : ℝ) (σ δ : Matrix ι m ℂ) :=
  f.δ * fuse u v * (‖σ‖^2 / f.y - ‖δ‖^2 / f.s)

open scoped RealInnerProductSpace in
def probeAmount (z : ℝ) (Q R : Matrix ι ι ℂ) (r s : Stat ι)
    (σ τ : Matrix ι m ℂ) :=
  (s.h * tr (R * s.d) - ⟪τ, R * τ⟫ + 2 * ⟪σ, Q * τ⟫ - probeFee Q R r.u s.u / 2) / z

namespace Slate

variable (s : Slate ι P)

def z (p : P) := s.f.z (s.hit p)
def D (p : P) := s.f.D (s.hit p)
def bump (p : P) := (s.stat p).bump (s.D p)

structure Valid [DecidableEq ι] : Prop where
  u_pos (p) : 0 < (s.stat p).u
  isProj (p) : IsProj (s.stat p).proj
  distinct : s.probe.i ≠ s.probe.j
  pair : s.hit s.probe.i = s.hit s.probe.j
  whole : (s.stat s.probe.j).proj = 1
  herm : s.probe.R.IsHermitian
  separates : s.probe.R = 0 ∨ s.bump s.probe.j = 0

variable (σ : P → Matrix ι m ℂ) (δ : Matrix ι m ℂ)

def main (p : P) := (s.stat p).amount (s.z p) (s.D p) (σ p)
def relay := s.f.relay (s.stat s.a).u (s.stat s.c).u (σ s.a - σ s.c) δ
def probed := probeAmount (s.z s.probe.j) s.probe.Q s.probe.R
  (s.stat s.probe.i) (s.stat s.probe.j) (σ s.probe.i) (σ s.probe.j)

def amount [Fintype P] :=
  (∑ p, s.main σ p) + s.relay σ δ + s.probed σ

end Slate

end OAI.NumberTheory.Langlands.BlochKato.SW

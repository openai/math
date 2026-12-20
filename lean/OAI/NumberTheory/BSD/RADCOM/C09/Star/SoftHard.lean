module

public import OAI.NumberTheory.BSD.RADCOM.Pressure.Defs
public import OAI.NumberTheory.BSD.RADCOM.Pressure.CapDefs
public import OAI.NumberTheory.BSD.RADCOM.C03.Core
public import OAI.NumberTheory.BSD.RADCOM.C03.Cyl.Defs
public import OAI.NumberTheory.BSD.RADCOM.Cat.Meets
public import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Ten

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C09.SoftHard
open OAI.NumberTheory.HeckeWeil.AR Sheet
open scoped Classical

universe u
variable {W : Coh}

/-- Single penalty gadget at normalized weight `w`. -/
structure Cell (q w : ℝ) (A : W.C.Ob) (J : W.G.Cut) : Prop where
  neutral : W.Neutral A
  rank : W.r A = 1
  reg : W.Reg A J
  loss : 1 - len J ≤ w ^ 2
  cap : W.cap A J (q*w) = 0
  deg : -W.deg A J ≤ q * (w + w ^ 2)

variable {ι : Type u} [Fintype ι]

/-- Complement product. -/
def rest (T : ι → W.C.Ob) (i : ι) : W.C.Ob :=
  (Finset.univ.filter (· ≠ i)).ten T

/-- Domain after replacing the penalties by hard constraints. -/
def hard (B : W.C.Ob) (C : ι → W.G.Cut) (T : ι → W.C.Ob) (J : ι → W.G.Cut)
    (Y : W.G.Cut) : W.G.Cut :=
  meets (Y * (W.η.ob (Finset.univ.ten T)).full) fun i =>
    W.cyl B (Finset.univ.ten T) (C i) (J i * (W.η.ob (rest T i)).full)

/-- Mesh problem with bounds. -/
structure Setup (B : W.C.Ob) (p : Pens ι W.G.Cut)
    (T : ι → W.C.Ob) (J : ι → W.G.Cut) (q h R K : ℝ) : Prop where
  q_pos : 0 < q
  h_nonneg : 0 ≤ h
  nonneg : p.Nonneg
  mesh (i) : p.w i ≤ h
  bundle : W.Bundle B
  reg (i) : W.Reg B (p.tgt i)
  rank : W.r B ≤ R
  cap : (W.D B).H 0 ≤ q*K
  deg (i) : (W.D B).H 0 - W.deg B (p.tgt i) ≤ q*K
  apart : Pairwise (fun i j => (T i).Apart (T j))
  cell (i) : Cell q (p.w i) (T i) (J i)

/-- Explicit pressure approximation error after dividing by q. -/
def error (m : ℕ) (t h R K L : ℝ) : ℝ :=
  (K + (1 + max t 0)*R)*h*L + R*L/m + R*m*h

structure Bounds (B : W.C.Ob) (p : Pens ι W.G.Cut)
    (T : ι → W.C.Ob) (J : ι → W.G.Cut) (q h R K : ℝ) : Prop where
  /-- Pressure approximation for all domains. -/
  approx {Y : W.G.Cut} (hy : Y ≤ (W.η.ob B).full) (t : ℝ) {m : ℕ} (hm : 0 < m) :
    |W.cap (B * Finset.univ.ten T) (hard B p.tgt T J Y) (q*t) -
      ((W.D B).restrict (· ≤ Y)).P (p.scale q) (q*t)| ≤ q * error m t h R K p.mass
  /-- Lift regular competitors (with rank and objective bounds). -/
  shadow {X : W.G.Cut} (hx : W.Reg B X) (t : ℝ) :
    let X' := hard B p.tgt T J X
    W.Reg (B * Finset.univ.ten T) X' ∧
    len X - len X' ≤ R*h*p.mass ∧
    (W.D B).pObj (p.scale q) (q*t) X ≤
      W.deg (B * Finset.univ.ten T) X' + q*t*len X' +
        q * ((K + (1 + max t 0)*R)*h*p.mass)

class Service : Prop where
  bounds {W : Coh} [W.Core] {ι : Type u} [Fintype ι]
    {B : W.C.Ob} {p : Pens ι W.G.Cut} {T : ι → W.C.Ob} {J : ι → W.G.Cut} {q h R K : ℝ} :
    Setup B p T J q h R K → Bounds B p T J q h R K

lemma Setup.bounds [W.Core] [Service.{u}]
    {B : W.C.Ob} {p : Pens ι W.G.Cut} {T : ι → W.C.Ob} {J : ι → W.G.Cut} {q h R K : ℝ}
    (s : Setup B p T J q h R K) : Bounds B p T J q h R K :=
  Service.bounds s

end OAI.NumberTheory.BSD.RADCOM.C09.SoftHard

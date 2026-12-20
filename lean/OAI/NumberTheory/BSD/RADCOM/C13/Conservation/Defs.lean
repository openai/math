module
public import OAI.NumberTheory.BSD.RADCOM.C13.MixedPenDefs
public import OAI.NumberTheory.BSD.RADCOM.Pencil.ProdDefs
public import OAI.NumberTheory.BSD.RADCOM.C13.AmpDefs
public import OAI.NumberTheory.BSD.RADCOM.C03.Coh.LinearDefs
public import OAI.NumberTheory.BSD.RADCOM.HMat.Analysis
public import OAI.NumberTheory.BSD.RADCOM.ST.QScalar

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C13.Conservation

open Sheet OAI.NumberTheory.HeckeWeil.AR
open scoped Quaternion RealInnerProductSpace

variable {T : Tower} {W : Coh} {d : ℕ}

structure Mixed [W.Linear KB] (F : Pen T W.C)
    (m u : Finset ℕ) (tail : HMat ℕ) : Prop extends F.IsMixed m u tail where
  bun : F.Bun

/-- A regular lex cut. -/
structure Lex (F : Pen T W.C) (X : HMat ℕ → W.G.Cut) : Prop where
  reg : F.RegCut X
  lex : F.gen.LexCut X

/-- A regular flat cut. -/
structure Flat (F : Pen T W.C) (X : HMat ℕ → W.G.Cut) : Prop where
  reg : F.RegCut X
  flat : F.gen.FlatCut X

/-- A flat cut and its lift (by external tensoring with H). -/
structure Lift (A H B : Pen T W.C) (X X' : HMat ℕ → W.G.Cut) : Prop where
  left : Flat A X
  both : Flat B X'
  split {x y} : x ∈ A.dom → y ∈ H.dom → X' (x+y) = X x * H.gen.full y

/-- Reference modules, with degree law. -/
structure Reference [W.Linear KB] (H : Pen T W.C) (u : Finset ℕ)
    (Q : HMat ℕ) : Prop extends Mixed H ∅ u 0 where
  rank {x} : x ∈ H.dom → W.r (H.obj x) = 1
  semi {x} : x ∈ H.dom → W.Semi (H.obj x) ⟪x, Q⟫

variable (M : Marks d) (A H B : Pen T W.C) (ta tw : ℚ)

/-- Ambient hypotheses. -/
structure Ambient [W.Linear KB] : Prop where
  pos : 0 < d
  marks : M.Valid
  ta_nonneg : 0 ≤ ta
  tw_nonneg : 0 ≤ tw
  both : Mixed B M.markers M.free (M.tail ta tw)
  put {a w : Fin d → ℚ} : (∀ i, ta < a i) → (∀ i, tw < w i) →
    ∀ t, (W.slope (B.obj (M.center a w t))).put 0 = 0
  conserved : Amp.Conserved M ta tw (fun u => W.d (B.obj u))

/-- Factorization and reference Gram data. -/
structure Base [W.Linear KB] (Q : HMat ℕ) : Prop extends Ambient M B ta tw where
  left : Mixed A M.markers {M.vl} (M.tail ta tw)
  ref : Reference H M.refs Q
  entry (i j k) : Q (M.mu i j) (M.mu i k) = qb j * star (qb k)
  joint : B.Joint A H

structure Chain (F : Pen T W.C) (p : ℕ → HMat ℕ → W.G.Cut) (n : ℕ) : Prop where
  initial {x} : x ∈ F.dom → p 0 x = F.gen.full x
  final {x} : x ∈ F.dom → p n x = ⊥
  step (k : ℕ) {x} : x ∈ F.dom → p (k+1) x ≤ p k x

def cellLen {C : Sheet} [C.Length] (p : ℕ → HMat ℕ → C.Cut) (k : ℕ) (x : HMat ℕ) : ℝ :=
  len (p k x) - len (p (k+1) x)

def cellDeg (F : Pen T W.C) (p : ℕ → HMat ℕ → W.G.Cut) (k : ℕ) (x : HMat ℕ) : ℝ :=
  F.cutDeg (p k) x - F.cutDeg (p (k+1)) x

def cap {C : Sheet} (p : ℕ → HMat ℕ → C.Cut) (X : HMat ℕ → C.Cut)
    (k : ℕ) (x : HMat ℕ) : C.Cut :=
  p k x ⊓ X x

def quat (q : Fin 4 → ℚ) : ℍ :=
  ∑ j, (q j : ℝ) • qb j

def refRow (i : Fin d) (q : Fin 4 → ℚ) : QRow ℕ :=
  ∑ j, q j • QMat.unitRow (M.mu i j)

/-- Error in modeling λ by reference combination. -/
def err (i : Fin d) (q : Fin 4 → ℚ) : QRow ℕ :=
  QMat.unitRow M.vl - refRow M i q

structure Partition (W : Coh) where
  n : ℕ
  p : ℕ → HMat ℕ → W.G.Cut
  p' : ℕ → HMat ℕ → W.G.Cut
  q : ℕ → Fin 4 → ℚ

/-- A partition with small dispersion. -/
structure Good (ν ε : ℝ) (P : Partition W) : Prop where
  chain : Chain A P.p P.n
  lift (k : ℕ) : Lift A H B (P.p k) (P.p' k)
  lower : ∀ k < P.n, ν ≤ ‖quat (P.q k)‖ ^ 2
  dispersion {a w : Fin d → ℚ} : (∀ i, ta < a i) → (∀ i, tw < w i) →
    ∀ i, ∀ k < P.n, ∀ {x : HMat ℕ}, x.Width M.free → ∀ t : ℚ, 0 ≤ t →
      cellDeg B P.p' k (M.diag a w + x + t • (err M i (P.q k)).sq) -
          cellDeg B P.p' k (M.diag a w + x) ≤
        (t : ℝ) * ε ^ 2 * cellLen P.p' k (M.diag a w)

/-- Arbitrarily fine partitions. -/
def Phase (ν : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ P, Good M A H B ta tw ν ε P

/-- Defect testing a marker pair: desired relation is y − s z null. -/
def deficit (h : HMat ℕ) (y z : ℕ) (s : ℍ) : ℝ :=
  h.diagonal y + ‖s‖ ^ 2 * h.diagonal z - 2 * ⟪s, h y z⟫

/-- Calibration for one pair at current widths on one phase cell.
`r` is rank, `h` the rank Gram form, and `h₀` side information
used just to bound the error. -/
structure CellCal (y z : ℕ) (ε : ℝ) (s : ℍ) (a w : ℚ)
    (r : ℝ) (h h₀ : HMat ℕ) : Prop where
  rank : r = a * h.diagonal y + w * h.diagonal z
  bound : deficit h y z s ≤ ε ^ 2 * h₀.diagonal z

def cellGram {C : Sheet} (Gm : (HMat ℕ → C.Cut) → HMat ℕ → HMat ℕ)
    (p : ℕ → HMat ℕ → C.Cut) (k : ℕ) (x : HMat ℕ) : HMat ℕ :=
  Gm (p k) x - Gm (p (k+1)) x

variable (Gm : (HMat ℕ → W.G.Cut) → HMat ℕ → HMat ℕ)

/-- Calibration hypothesis for one constraint X and partition P.
Evaluate rank and rank Gram on the A-factor: graded differences
on the quotient by X, i.e. the prefix difference minus the same
difference using intersections of prefixes with X.

`Gm` to be instantiated with the rank Gram of a flat cut. -/
structure Cal (X : HMat ℕ → W.G.Cut) (ε : ℝ) (P : Partition W) : Prop where
  meet (k : ℕ) : A.gen.FlatCut (cap P.p X k)
  cell {a w : Fin d → ℚ} : (∀ i, ta < a i) → (∀ i, tw < w i) →
    ∀ i, ∀ k < P.n,
      let x := M.diag a w
      CellCal (M.Y i) (M.Z i) ε (quat (P.q k)) (a i) (w i)
        (cellLen P.p k x - cellLen (cap P.p X) k x)
        (cellGram Gm P.p k x - cellGram Gm (cap P.p X) k x)
        (cellGram Gm P.p k x)

/-- Calibrated constraint. -/
structure Calibrated (ν : ℝ) (X X' : HMat ℕ → W.G.Cut) : Prop where
  lift : Lift A H B X X'
  calibrated : ∀ ε : ℝ, 0 < ε →
    ∃ P, Good M A H B ta tw ν ε P ∧ Cal M A ta tw Gm X ε P

theorem Calibrated.phase {M A H B ta tw Gm ν} {X X' : HMat ℕ → W.G.Cut}
    (h : Calibrated (T := T) (d := d) M A H B ta tw Gm ν X X') :
    Phase M A H B ta tw ν := by
  exact fun ε hε => (h.calibrated ε hε).imp fun _ => And.left

end OAI.NumberTheory.BSD.RADCOM.C13.Conservation

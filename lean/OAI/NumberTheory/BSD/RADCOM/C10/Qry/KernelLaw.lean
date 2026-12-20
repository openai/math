module

public import OAI.NumberTheory.BSD.RADCOM.C10.Qry.Geo
public import OAI.NumberTheory.BSD.RADCOM.C10.Qry.Repeat
public import OAI.NumberTheory.BSD.RADCOM.C10.PP.Term
public import OAI.NumberTheory.BSD.RADCOM.C10.Actual.AtomLaw
public import OAI.NumberTheory.BSD.RADCOM.C10.Sweep.Defs

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C10
open Sheet OAI.NumberTheory.HeckeWeil.AR Filter

/-- Individual queries on `I`, indexed by K. -/
structure Solo (I K : Type) where
  ind : K → Ind I
  ink : K ↪ ℕ

namespace Solo

variable {I K : Type} [Fintype I] [Fintype K] (B : Solo I K)

/-- Individual-only atom. -/
@[instance_reducible]
def atom : Atom I := .ofInd B.ind B.ink 0

def asks : QMat I K := B.atom.asks

/-- Effective residual. -/
def res (a : ℕ) (X : HMat I) : HMat K :=
  HMat.diag (fun k => (B.ind k).b / a) - X.pull B.asks

/-- Cross residual of pin list and individual queries. -/
def cross (R : Pins I) (X : HMat I) : QMat R.J K :=
  -(R.mat.adj * X.mat * B.asks)

/-- Joint query section term. -/
def «section» (s : Kit) (P : Pins I) :
    Term s P (s.tray B.atom) :=
  (Term.atom s P B.atom).map _ (s.tray B.atom).id

end Solo

namespace Kit

class KernelLaw (s : Kit) : Prop where
  /-- Exit to heads: image and kernel for identity residual,
  provided effective widths at least one (already implied here by residual). -/
  unit_tray {I K : Type} [Fintype I] [Fintype K] (B : Solo I K)
      {P : Pins I} {c : Ctx P} {X : HMat I}
      (w : c.Weighs X)
      (h : B.res s.a X = (s.a : ℝ)⁻¹ • 1)
      (hw : ∀ k, 1 ≤ (B.ind k).b) :
    let g := (c.board s).id * s.trayProject B.atom 0 1
    let U := (B.section s P).eval c
    U ⊓ g.ker = ⊥ ∧ g.map U = c.core s * (s.trayWindows B.atom 0 1).full
  /-- Section rank for individual expansion of positive-definite C. -/
  eventually_len_tray {D : Type} [Fintype D] {C : HMat D} (hC : C.PosDef)
      {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ (n : ℕ) in atTop, ∀ {I : Type} [Fintype I] (B : Solo I (D × Fin n))
      {P : Pins I} {c : Ctx P} {X : HMat I},
    c.Weighs X →
    B.res s.a X = repDiag s.a n C →
    |len ((B.section s P).eval c) - len (c.core s) * C.det ^ s.a| ≤
      ε * len (c.core s)
  /-- Individual exit for positive-definite collapsed residual C,
  common parameter p above diagonal entries. -/
  eventually_ker_tray {D : Type} [Fintype D] {C : HMat D} (hC : C.PosDef)
      {p : ℝ} (hp : 0 < p) (hd : ∀ i, C.diagonal i ≤ p)
      {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ (n : ℕ) in atTop, ∀ {I : Type} [Fintype I] (B : Solo I (D × Fin n))
      {P : Pins I} {c : Ctx P} {X : HMat I} {l : D × Fin n → ℝ},
    c.Weighs X →
    B.res s.a X = repDiag s.a n C →
    (∀ k, Sweep.length s.a p k.2 ≤ l k) →
    (∀ k, l k ≤ (B.ind k).h) →
    len ((B.section s P).eval c ⊓
          ((c.board s).id * s.trayProject B.atom 0 l).ker) ≤
      ε * len (c.core s)
  /-- Spread exit through installation, with mixed (spread, individual)
  positive-definite collapsed residual. The common exit parameter p is
  at least each Schur diagonal after eliminating individuals. -/
  eventually_ker_pin {J D : Type} [Fintype J] [Fintype D]
      {A : HMat J} {G : QMat J D} {C : HMat D} (h : (HMat.block A G C).PosDef)
      {p : ℝ} (hp : p ∈ Set.Ioc (0 : ℝ) 1)
      (hd : ∀ j, (C.schur G.adj A).diagonal j ≤ p)
      {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ (n : ℕ) in atTop, ∀ {I : Type} [Fintype I] (M : QMat I J),
      let R : Pins I := ⟨J, M⟩
      ∀ {P Q : Pins I} {t : PinSplit P R Q} {α c d} (_ : t.Pair α c d)
        (B : Solo I (D × Fin n)) {X : HMat I},
      c.Weighs X →
      R.res X = A →
      B.cross R X = G * (repMat D n).adj →
      B.res s.a X = repDiag s.a n C →
      let g := (c.board s).id * s.pinProject R (pinTint α) (fun _ => p) * (s.tray B.atom).id
      len ((B.section s Q).eval d ⊓ g.ker) ≤ ε * len (c.core s)

export KernelLaw (unit_tray eventually_len_tray eventually_ker_tray eventually_ker_pin)

end Kit

end OAI.NumberTheory.BSD.RADCOM.C10

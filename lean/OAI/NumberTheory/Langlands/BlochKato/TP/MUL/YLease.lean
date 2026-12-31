module

public import OAI.NumberTheory.Langlands.BlochKato.TP.MUL.Manifest
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Raw.Dust
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Readway
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Aura.StageLights.Rub

/-!
# Reading the wall from Cadre etchings

A lease the movement provider can supply to computations made in
the finite rectangular layers. Two conclusions at the edge slot:

* A raw ball estimate by testing on each trimmed tooth separately.
* Compatibility of a Fleet move with the lane computation of
  that label on each tooth.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.MUL

open Studio Scale Pixel Filter

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [Stabilizers K] [MeasurableSpace K] [BorelSpace K]
  [SecondCountableTopology K] [HasContact K]
variable {R : Rates K}
variable {A : Aura K} {I : ℕ → Type}

variable (h : A.StageLights R) (q : QBatch I)
variable {d d' : HD I K} {f f' : ∀ n, I n → Paint K}

local notation "D" => A.ink.dust I A.veil
local notation "F" => A.ink.F I

namespace Entry

variable (p : Entry I K)

variable (A) in
/-- The finite tooth kernel in the rectangular layer. -/
abbrev toothKer (n : ℕ) (i : I n) (j) :=
  (A.D.rect (dark n)).J p.x p.y (Reads ((p.brush.c n i).F j))

/-- Looking low on each tooth. -/
def ToothLow (t : A.Tableau d f) (Z : (F).W d) (r : ℕ → ℝ) : Prop :=
  ∀ᶠ ω in A.T.env, let n := A.T.idx ω
    ∀ i j, ∃ v ∈ A.dye.low (mg n) (f n i).1 (r n),
      (h.etched q t Z ω i).val - v ∈ toothKer A p n i j (f n i).1

/-- Matching integer labels on each tooth. -/
def ToothMove (t : A.Tableau d f) (t' : A.Tableau d' f')
    (Z : (F).W d) (Z' : (F).W d') (z : Zrows p.brush.teeth) : Prop :=
  ∀ᶠ ω in A.T.env, let n := A.T.idx ω
    ∀ i j, (h.etched q t' Z' ω i).val - z n ⟨i,j⟩ • (h.etched q t Z ω i).val
      ∈ toothKer A p n i j (f' n i).1

end Entry

structure YLease (h : A.StageLights R) (q : QBatch I)
    (l : LieQuotient K) (S : Finset (Place ℚ)) (M : Fleet (D).X) : Prop where
  low {p : Entry I K} (v : p.Valid R) (ok : (D).OK)
      {d f} (t : A.Tableau d f) {Z s r} (hs : 1 ≤ s) (hr : ∀ᶠ n in uf.f, 1 ≤ r n)
      (qp : QP (uf.cls r / s)) (read : p.ToothLow h q t Z r) :
    ((F).castZ {p.wall} d Z).val ∈ (ok.ball {p.wall} d).b s
  move {p : Entry I K} (v : p.Valid R) (g : (D).Good {p.wall})
      {r α} (envoy : Envoy S p.x p.y p.edge r) (fee : p.fee ≤ r) (letter : Letter l α)
      {a : HZ} {z w} (large : Q.intReal ≤ a.intReal)
      (round : Round a z w) (tags : p.Exhibits w (fun _ _ => α))
      {d d' f f'} (k : d+r ≤ d') (t : A.Tableau d f) (t' : A.Tableau d' f')
      {Z Z'} (read : p.ToothMove h q t t' Z Z' z)
      {e x} (he : Den e)
      (rep : (g.win d).Rep e ((F).castZ {p.wall} d Z).val x) :
    (g.win d').Rep (a*e) ((F).castZ {p.wall} d' Z').val
      (((M.move α p.x p.y p.edge r).map k).f x)

end OAI.NumberTheory.Langlands.BlochKato.TP.MUL

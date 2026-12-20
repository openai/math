module

public import OAI.NumberTheory.BSD.C02.Landing.Lift
public import OAI.NumberTheory.BSD.C02.Landing.Dial
public import OAI.NumberTheory.BSD.C02.Fixed.Separates

/-!
# Sample specifications for the landing step

Wanted of the **same** comparison system (a Persona, equipped with quotes):

* `Manifest`: temperatures, model diagrams, solutions.
* `Fleet`: graphs.
* `Separates`: separating witnesses.

These are the enhanced inputs to synchronization.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.C02.Landing

open HeckeWeil AR G Ent Sync

variable {B : Bench} {M : Mesh B.wt} {T : Frame} [Copies T]

/-- At sample ω read a quoted ray at **scaled** duration. -/
abbrev scaleRead {D : Persona M T} {U : T} (x : D.Family U) (ω : M.Ω) (t : ℝ) :
    D.W ω U :=
  x ω (M.scale ω.1 * t)

/-- Recorded model geometry on comparison samples. -/
structure Manifest (D : Persona M T) {d : B.F.Pl → Diorama B.size.ent}
    (goals : Set (Set (Request d))) where
  r : Recode (frame B.size.ent) T
  anc (A : Reg B.size.ent) : D.Family (r A)
  ticket (A) : D.Quote (anc A) 0
  picture (ω : M.Ω) : Single.Picture r (D.W ω) (d ω.2.1)
  lineage (ω) : Single.Lineage (M.scale ω.1) (fun A => scaleRead (anc A) ω)
  accurate (ω) :
    Single.Accurate (M.scale ω.1) (fun A => scaleRead (anc A) ω) (picture ω)
  solves (g : goals) :
    ∃ q ∈ g.val, ∃ x : D.Family (r q.lab), D.Quote x q.price ∧
      ∀ ω, Single.Answer (M.scale ω.1) q ω.2.1 (picture ω) (scaleRead x ω)

open Graphs

/-- Margin in the rank estimate. -/
def Dial.slack (d : Dial B) {j : ℕ} (m : Sq B.F j) : ℝ :=
  B.F.deg * (d.σ * m.growth.choose + 2)

namespace Single

variable {W : Web T} [Lat W]

/-- Shape of the graph points. -/
def Shape {A : T} (s p : ℝ) (x : W A) : Prop :=
  0 ≤ x ∧ x ≤ anchor s ∧ len x = p * s ∧ dist 0 x ^ 2 = p * s ^ 2

variable [Blocks W]

/-- Local graph conditions at one duration. -/
structure Formation (d : Dial B) (v : B.V) (r : Regs T) (l s : ℝ)
    (G : ∀ {j}, Sq B.F j → W (pairReg (r.reg j)))
    (K : ∀ {j}, Sq B.F j → Sq B.F j → W (pairReg (pairReg (r.reg j)))) : Prop where
  graph {j} (m : Sq B.F j) : Shape s (1/2) (G m)
  target {j} (m : Sq B.F j) : G m ⊔ (0 ⊕ᵍ anchor s) = anchor s
  source {j} (m : Sq B.F j) :
    2 * len (G m ⊔ (anchor s ⊕ᵍ 0)) - s ∈ Set.Icc (s * d.frac m - l * d.slack m) (s * d.frac m)
  cylinder {i j k} {e : i + j = k} {m : Sq B.F i} {n : Sq B.F k} :
    IsCyl e m n → G n = r.cylGate e ▷ᵍ (G m ⊗ᵍ 0)
  swap {i j k} {e : i + j = k} {e' : j + i = k} {m : Sq B.F k} :
    IsSwap e e' m → G m = sndGate (r.swapGate e e') ▷ᵍ shear (anchor s) 0
  depth {m : Sq B.F 0} {t} :
    0 < t → m.Deeper v t → s = l * (d.σ*t) → G m = anchor s ⊕ᵍ 0
  fork {j} (m n : Sq B.F j) : Shape s (1/4) (K m n)
  thin {j} (m n : Sq B.F j) : K m n ≤ G m ⊕ᵍ G n
  diag {j} (m n : Sq B.F j) :
    transposeGate _ ▷ᵍ K m n ≤ shear (anchor s) 0 ⊕ᵍ anchor s
  mul {j} {m n p : Sq B.F j} :
    (∀ D, n D = p D * m D) →
      transposeGate _ ▷ᵍ K m n ≤ anchor s ⊕ᵍ G p
  add {j} {m n p : Sq B.F j} :
    (∀ D, m D + n D = p D + p D) →
      mix .two Slots.boolShear (K m n) ≤ anchor s ⊕ᵍ G p

end Single

/-- Quoted graph and fork families, with local conditions on every sample.
Here durations are not scaled; `l` features in the rank and depth estimates. -/
structure Fleet (D : Persona M T) (d : Dial B) where
  r : Regs T
  graph {j} (m : Sq B.F j) : D.Family (pairReg (r.reg j))
  fork {j} (m n : Sq B.F j) : D.Family (pairReg (pairReg (r.reg j)))
  graph_quote {j} {m : Sq B.F j} {b} :
    Growth m b → D.Quote (graph m) (d.σ * b / 2)
  fork_quote {j} {m n : Sq B.F j} {b} :
    Growth m b → Growth n b → D.Quote (fork m n) (d.σ * b / 4)
  fork_any {j} (m n : Sq B.F j) : ∃ b, D.Quote (fork m n) b
  formation (ω : M.Ω) {s : ℝ} : 0 ≤ s →
    Single.Formation d ω.2.1 r (M.scale ω.1) s
      (fun m => graph m ω s) (fun m n => fork m n ω s)

/-- Ready for synchronization. -/
structure Ready (D : Persona M T) {d : B.F.Pl → Diorama B.size.ent}
    (goals : Set (Set (Request d))) (σ : Sep.Schedule) : Prop where
  valid : D.Valid
  windows (ω) : Windows (D.W ω)
  separates : D.Separates σ
  manifest : Nonempty (Manifest D goals)
  fleet (δ : Dial B) : Nonempty (Fleet D δ)

end OAI.NumberTheory.BSD.C02.Landing

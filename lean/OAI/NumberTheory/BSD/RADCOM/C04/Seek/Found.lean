module
public import OAI.NumberTheory.BSD.RADCOM.C04.Seek.Params
public import OAI.NumberTheory.BSD.RADCOM.C04.Search.Indices
public import OAI.NumberTheory.BSD.RADCOM.C04.Seek.Prices
public import OAI.NumberTheory.BSD.RADCOM.C04.Seek.Charts
public import OAI.NumberTheory.BSD.RADCOM.C04.Seek.Link
public import OAI.NumberTheory.BSD.RADCOM.C04.Join.Trial

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Find
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness Filter OAI.NumberTheory.BSD.RADCOM.C04.Join

abbrev SeekIdx (g : ℕ) := (Axis g → ℕ) × ℕ
abbrev seekFilter (g : ℕ) : Filter (SeekIdx g) := (findUF (g + 1)).toFilter

/-- Data per n: embedding-indexed ambients, generators, Gaussian map. -/
structure Input (E : Curve) (g : ℕ) where
  field : NF
  A : Arith.{1} (placeWeight field)
  B : Arith.{1} (placeWeight field)
  S : Tuner E g A.X
  G : A.X → B.X

variable {E : Curve} {g : ℕ}

/-- Input requirements for one component. -/
structure Input.Ok (p : Input E g) (R W C : ℝ) (k : ℕ) : Prop where
  sub : E.packetField k ≤ p.field
  prices : Prices p.A p.S R W C k sub
  charts : ∃ U, Charts p.S U R W k
  link : IsLink p.A p.B p.G

variable (p : ℕ → Input E g)

def seekTrial (c : ∀ i : SeekIdx g, (p i.2).B.L) :
    Trial (seekFilter g) Prod.snd where
  L n := (p n).A.L
  R n := (p n).B.L
  G n := canonLift (p n).G
  C := c
  scale i := lam i.2 i.1

/-- Output specifications for the common cut. -/
structure Found (W : ℝ) (ε : SeekIdx g → ℝ) (c : ∀ i : SeekIdx g, (p i.2).B.L) : Prop where
  sound : (seekTrial p c).Sound
  sim (s : Sim E g) : s.Fixed W →
    (seekTrial p c).Good (fun n => canonical ((p n).S.sim s))
  digit (q) : E.PGood q →
    (seekTrial p c).Good (fun n => canonical ((p n).S.digit q))
  scale : ∀ᶠ i in seekFilter g, 1 ≤ lam i.2 i.1
  height : ∀ᶠ i in seekFilter g, (p i.2).B.ht (c i) ≤ ↑(ε i * lam i.2 i.1 * len (c i) : ℝ)

class FoundAPI : Prop where
  find {E : Curve} {g : ℕ} (p : ℕ → Input E g)
      (R W C : ℝ) (hR : 1 ≤ R) (hW : 1 ≤ W)
      (hp : ∀ᶠ n in hyperfilter ℕ, (p n).Ok R W C (torStage g n))
      (ε : SeekIdx g → ℝ) (hε : ∀ i, 0 < ε i) :
    ∃ c, Found p W ε c

end OAI.NumberTheory.BSD.RADCOM.Find

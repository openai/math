module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Engine.Plan
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Placement

/-!
# The nodes of literal interpolation

We index the config and the layout prices over

* two supporting nodes (mid and left),
* measuring nodes (measured primes),
* archimedean nodes.

At archimedean nodes no actual reading is done: this gives a bill
for coefficient growth. There is **exact** balance of prices between
the nodes.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Engine

open Meters Mask
open scoped NNRat

inductive Node (K : GField)
  | mid
  | left
  | meas (q : Nat.Primes)
  | arch (σ : K →+* ℂ)

variable {I J W L : Type} {K : GField}
namespace Plan
variable (p : Plan I J W L K)

def scale : Node K → ℝ
  | .mid | .left => p.t
  | .meas q => p.γ q
  | .arch _ => 0

def offset : Node K → I → ℝ
  | .mid => p.shift
  | .arch σ => fun i => p.o.D i σ
  | _ => 0

def tilt : Node K → ℝ
  | .left => p.ρ
  | .arch _ => 1
  | _ => 0

def config (B : Band) (x : Node K) :=
  p.stage B (p.scale x) (p.offset x) (p.tilt x)

def surcharge (k : ℕ) : Node K → I → ℕ → ℝ
  | .mid => p.penalty k
  | .arch σ => fun i j => -p.curve σ i (p.rate k i * j)
  | _ => 0

def letterScore [Fintype I] : Node K → L → ℝ
  | .mid => p.ticket
  | .arch σ => fun l => ∑ i, p.o.A i * p.o.b i σ l
  | _ => 0

variable [Fintype I]

def price (B : Band) (k n : ℕ) (x : Node K) :=
  (p.config B x).price p.o.n n (p.letterScore x) (p.surcharge k x)


variable [Fintype J]
variable [Fintype W] [Finite L] {s : OC.Scale}
variable (f : Oscillator.Frame s)

/-- Placement at each node. -/
def place (B : Band) (k n : ℕ) (d : Layout I J W) (x : Node K) :
    Placement (d.A f) (d.B f) (d.fmt L) where
  inp := d.inp f (p.price B k n x)
  outp := d.outp f (p.price B k n x)
  score := d.score (step k) (p.price B k n x)
  ok := d.ok _ _
  tin := -(p.config B x).span n
  tout := (p.config B x).span n
  coord := (p.config B x).sites

def bill (B : Band) (k n : ℕ) (d : Layout I J W) (σ : K →+* ℂ) :=
  (p.place f B k n d (.arch σ)).toBill

variable {N : Type} {f}

def raw (X : Framed f N) (a : Apt N) (B : Band) (k n : ℕ) (x : Node K) :
    X.samples.Pack L :=
  fun q i => (p.config B x).raw (p.tape.map (X.embed K q i))
    a (X.samples.loc q i) k n (p.letterScore x) (p.surcharge k x)

def cap (X : Framed f N) (a : Apt N) (B : Band) (k n : ℕ)
    (d : Layout I J W) (x : Node K) :=
  X.read K a (p.place f B k n d x) (d.matrix f (step k) p.tape)

variable (X : Framed f N) (a : Apt N) (B : Band) (k n : ℕ)

lemma raw_eq (x : Node K) (q i) :
    p.raw X a B k n x q i = ⨆ d, p.cap X a B k n d x q i := by
  unfold raw Config.raw
  refine iSup_congr fun d => ?_
  simp only [cap,Framed.read,Layout.map_matrix]
  rfl

lemma cap_le (d x) :
    p.cap X a B k n d x ≤ p.raw X a B k n x :=
  fun q i => by rw [raw_eq]; exact le_iSup (fun d => p.cap X a B k n d x q i) d

end Plan
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Engine

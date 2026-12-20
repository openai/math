module

public import OAI.NumberTheory.BSD.C02.Format
public import OAI.NumberTheory.BSD.C02.Wall

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C02

/-- Row tensor.
Ordinary legs given by a sparse format on the pricing plane;
additional unscored legs together indexed by `B`; row index `A`. -/
structure Spray (K : Type) (B A : Slot) where
  fmt : Format Arena2
  val : fmt → B → A → K

/-- No additional legs. -/
abbrev Spit (K : Type) (A : Slot) := Spray K 1 A

namespace Spray

variable {K : Type} {B A D C : Slot}

@[implicit_reducible] def core (S : Slot) (w : S → ℝ) (t : S → B → A → K) : Spray K B A where
  fmt := Format.atom 0 S w
  val := t

/-- Identity tensor on both the row and extra legs. -/
@[implicit_reducible] def origin (K : Type) [Zero K] [One K] (B A : Slot) : Spray K B A := by
  classical
  exact core (A*B) 0 (fun s b a => if s = (a,b) then 1 else 0)

@[implicit_reducible] def map (f : Arena2 → Arena2) (x : Spray K B A) : Spray K B A where
  fmt := x.fmt.map f
  val := x.val

@[implicit_reducible] def offset (j : ℝ) (x : Spray K B A) : Spray K B A := map (· + wall j) x

@[implicit_reducible] def shift (t : ℝ) (x : Spray K B A) : Spray K B A where
  fmt := x.fmt.shift t
  val := x.val

@[implicit_reducible] def dilate (t : ℝ) (x : Spray K B A) : Spray K B A where
  fmt := (x.fmt.rescore (fun i => t * x.fmt.score i) (x.fmt.valid.smul t)).map (t • ·)
  val := x.val

@[implicit_reducible] def reindex (e : A ≃ D) (x : Spray K B A) : Spray K B D where
  fmt := x.fmt
  val i b d := x.val i b (e.symm d)

@[implicit_reducible] def remap (e : B ≃ C) (x : Spray K B A) : Spray K C A where
  fmt := x.fmt
  val i c := x.val i (e.symm c)

@[implicit_reducible] def post [Mul K] [AddCommMonoid K] (m : Matrix D A K) (x : Spray K B A) : Spray K B D where
  fmt := x.fmt
  val i b d := ∑ a, m d a * x.val i b a

@[implicit_reducible] def kron [Mul K] (x : Spray K B A) (y : Spray K C D) : Spray K (B * C) (A * D) where
  fmt := x.fmt * y.fmt
  val i e r := x.val i.1 e.1 r.1 * y.val i.2 e.2 r.2

@[implicit_reducible] def merge (sites : Finset Arena2) (hs : sites.Nonempty) (x y : Spray K B A) :
    Spray K B A where
  fmt := x.fmt.direct y.fmt sites hs
  val := Sum.elim x.val y.val

abbrev Match [Zero K] (x y : Spray K B A) := x.fmt.Match y.fmt x.val y.val

instance [Zero K] : Zero (Spray K B A) := ⟨⟨1, 0⟩⟩

abbrev field (j : ℝ) (x : Spit K A) (y : Spray K B A) : Format Arena2 :=
  (x.offset j).fmt * y.fmt

/-- Contract with ordinary left input translating its sites by `wall j`. -/
def contract [Mul K] [AddCommMonoid K] (j : ℝ) (x : Spit K A) (y : Spray K B A)
    (i : field j x y) (b : B) : K :=
  ∑ a, x.val i.1 () a * y.val i.2 b a

end Spray

namespace Spit

variable {K : Type} {A D : Slot}

@[implicit_reducible] def prod [Mul K] (x : Spit K A) (y : Spit K D) : Spit K (A * D) :=
  (x.kron y).remap (Equiv.punitProd _)

def contract [Mul K] [AddCommMonoid K] (j : ℝ) (x y : Spit K A)
    (i : Spray.field j x y) : K :=
  Spray.contract j x y i ()

end Spit

universe u

variable {I : Type u}

/-- Internal row tensor (sequence of raw row tensors). -/
abbrev Stream (K : Type) (B : Slot) (A : Row I) := ∀ i, Spray K B (A i)

open Filter Topology

/-- Uniformly close to zero in the ultrafilter. -/
def Tiny (U : Ultrafilter I) (sites : I → Set Arena2) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ i in U, ∀ s ∈ sites i, ‖s‖ ≤ ε

def Stream.Near {K : Type} {B : Slot} {A : Row I} (x : Stream K B A)
    (U : Ultrafilter I) : Prop :=
  Tiny U (fun i => (x i).fmt.supp)

/-- Internal row tensor with near-zero ordinary support. -/
structure Mist (U : Ultrafilter I) (K : Type) (B : Slot) (A : Row I) where
  val : Stream K B A
  near : val.Near U

instance {U : Ultrafilter I} {K : Type} {B : Slot} {A : Row I} :
    CoeFun (Mist U K B A) (fun _ => Stream K B A) := ⟨Mist.val⟩

end OAI.NumberTheory.BSD.C02

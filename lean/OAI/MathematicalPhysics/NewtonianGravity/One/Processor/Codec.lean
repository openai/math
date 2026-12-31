module

public import OAI.MathematicalPhysics.NewtonianGravity.Three.Dim
public import OAI.MathematicalPhysics.NewtonianGravity.NC.LateBasic
public import OAI.MathematicalPhysics.NewtonianGravity.One.Defs

/-!
# Processor codecs (§O)

The interface between link geometry and the reversible permutation proof.
Cf. §§L,O; this uses the compact ellipsoid variant, with its normalization
already built into the chart. We also allow a determinant-one prealignment
of graph coordinates, and don't need a graph *per se*: see `Access`.

Two scales in play: a slack scale `a` (about $L^A$), and $L$.
Operations in the codec part of the permutation can be done with errors
smaller than any inverse power of $L$. The central stretch (including
a **discrete node** coordinate) will only need to match up to errors
tiny w.r.t. the slack scale. Such errors are tolerable in *standardized*
coordinates.

`S : Late κ α`. Think of α as indexing core arrivals, including settings,
program and design, with all the read-only operands of the processor available
to `Free`, `Cheap` computations. Geometry can use additional data not available
to these computations. Each scenario has both an inbound and an outbound
codec. For each we ask for access properties under supplying some coordinates;
thanks to the use of `Cheap`, supplying coordinates up to super-power precision
is enough.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.One.Processor

open Three Filter
open NC (Late Free Cheap)
open scoped Topology

/-- Chart data at one scenario. -/
structure Codec (D : Dim) where
  /-- Center for node integers -/
  p : ℝ
  /-- Node scale -/
  r : ℝ
  /-- Apertures -/
  h : D.Z
  center : D.Z
  P : Matrix (Axis D.d) (Axis D.d) ℝ
  C : ℤ → Matrix (Axis D.d) (Axis D.d) ℝ
  c : ℤ → Fin D.d → ℝ
  g : ℤ → D.Z → Fin D.d → ℝ
  deriving Inhabited

namespace Codec

variable {D : Dim}

section
variable (e : Codec D) (k : ℤ) (Y : D.Z)

/-- Standardized node -/
def standard : ℝ := (k - e.p) / e.r

def raw : D.Z :=
  e.h * (e.C k).mulVec Y

/-- Coordinates in pre-aligned frame -/
def aligned : D.Z :=
  e.raw k Y + Sum.elim (e.c k) (e.g k Y)

/-- Thick coordinates -/
def q : Fin D.d → ℝ :=
  fun i => e.aligned k Y (.inl i)

/-- Thin coordinates -/
def t : Fin D.d → ℝ :=
  fun i => e.aligned k Y (.inr i)

/-- Processor coordinates -/
def decode : D.Z :=
  e.center + e.P.mulVec (e.aligned k Y)

end

/-- Thin axis that will free up space for a node code. -/
def last (D : Dim) : Axis D.d :=
  .inr ⟨D.d - 1, by have := D.two_le; omega⟩

variable {κ α : Type} (S : Late κ α) (a : α → ℝ)

/-- Scratch headroom needed (as a factor). -/
def headroom (x : α) : ℝ := S.L x ^ S.rate (S.proj x)

variable (e : α → Codec D) (k : α → ℤ) (Y : α → D.Z)

/-- Access conditions. In application, `S` here is the context *extended*
with some more polynomial bits as a read-only operand.

E.g., in `cheap_g` the value to compute could be a graph function of node and
thick coordinates, but the interface does not require an exact factorization. -/
structure Access : Prop where
  recover :
    Cheap S (fun x => (e x).q (k x) (Y x)) →
    Cheap S (fun x => (e x).t (k x) (Y x) 0) →
    Free S k
  cheap_C : Free S k → ∀ i j, Cheap S (fun x => (e x).C (k x) i j)
  cheap_c : Free S k → Cheap S (fun x => (e x).c (k x))
  cheap_g :
    Free S k →
    Cheap S (fun x => (e x).q (k x) (Y x)) →
    Cheap S (fun x => (e x).g (k x) (Y x))

structure GoodAt : Prop where
  det_C : ∀ᶠ x in S.l, |((e x).C (k x)).det| = 1
  moderate_C (i j) : Moderate S.l a (fun x => (e x).C (k x) i j)
  tiny_c : Tiny S.l a (fun x => (e x).c (k x))
  tiny_g : Tiny S.l a (fun x => (e x).g (k x) (Y x))
  access (u : α → ℕ) (hu) : Access (S.more u hu) e k Y

def Bounded (r : ℝ) : Prop :=
  ∀ᶠ x in S.l, |(e x).standard (k x)| ≤ r ∧ ‖Y x‖ ≤ r

/-- Codec conditions. -/
structure Good : Prop where
  pos_r : ∀ᶠ x in S.l, 0 < (e x).r
  tiny_p_div : Tiny S.l a (fun x => (e x).p / S.L x)
  tiny_r_div : Tiny S.l a (fun x => (e x).r / S.L x)
  tiny_r_inv : Tiny S.l a (fun x => (e x).r⁻¹)
  cheap_p : Cheap S (fun x => (e x).p)
  cheap_r : Cheap S (fun x => (e x).r)

  pos_h : ∀ᶠ x in S.l, ∀ i, 0 < (e x).h i
  tiny_h : Tiny S.l a (fun x => (e x).h)
  tiny_last : Tiny S.l a (fun x => (e x).h (last D) * S.L x)
  moderate_h_inv : Moderate S.l S.L (fun x => (e x).h⁻¹)
  cheap_h : Cheap S (fun x => (e x).h)

  small_center : Tendsto (fun x => headroom S x • (e x).center) S.l (𝓝 0)
  cheap_center : Cheap S (fun x => (e x).center)
  det_P : ∀ᶠ x in S.l, |(e x).P.det| = 1
  moderate_P (i j) : Moderate S.l a (fun x => (e x).P i j)
  cheap_P (i j) : Cheap S (fun x => (e x).P i j)

  goodAt : ∀ {k Y}, Bounded S e k Y 2 → GoodAt S a e k Y

/-- Pair compatibility. In particular, the determinant condition
(volume per unit normalized volume, including the node scale), up to
a tiny relative error — e.g. the codecs could be constructed at two
slightly different bases. -/
structure Stretch (e f : α → Codec D) : Prop where
  r : Moderate S.l a (fun x => (f x).r / (e x).r)
  r' : Moderate S.l a (fun x => (e x).r / (f x).r)
  h : Moderate S.l a (fun x => (f x).h / (e x).h)
  h' : Moderate S.l a (fun x => (e x).h / (f x).h)
  det : Tiny S.l a (fun x => (f x).r / (e x).r * (∏ i, (f x).h i / (e x).h i) - 1)

end Codec
end OAI.MathematicalPhysics.NewtonianGravity.One.Processor

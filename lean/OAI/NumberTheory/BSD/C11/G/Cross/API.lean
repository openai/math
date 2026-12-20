module
public import OAI.NumberTheory.BSD.C11.C.Gauge.Test
public import OAI.NumberTheory.BSD.AG.Rel.Semi
public import OAI.NumberTheory.BSD.AG.VB.Pi
public import OAI.NumberTheory.BSD.C11.G.Cross.Mat

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C11.G.Cross
open AG AuxGeom
open scoped AuxFast Classical Matrix

variable {ι : Type} {u w : ι → ℤ}

/-- Finite paths with given direction w on the auxiliary power,
with sample arguments on each path. -/
structure Paths (w : ι → ℤ) where
  m : ℕ
  t : Fin m → ι → Tors
  samples : Fin m → Finset Tors

namespace Paths
variable (P : Paths w)

abbrev Samples := (i : Fin P.m) × (P.samples i)

/-- Image of a sample on the power. -/
def z (s : P.Samples) : ι → Tors := walk (P.t s.1) w s.2.val

abbrev Twist := Fin P.m → Line M.sp

/-- Add the restriction of U to each path. -/
def adjust (H : P.Twist) (U : Line (pow ι).sp) : P.Twist :=
  fun i => H i + U.pull (track (P.t i) w).hom

lemma adjust_apply (H : P.Twist) (U : Line (pow ι).sp) (i) :
    P.adjust H U i = H i + U.pull (track (P.t i) w).hom := rfl

lemma adjust_zero (H : P.Twist) : P.adjust H 0 = H := by
  funext i; rw [adjust_apply, Line.zero_pull, add_zero]

/-- All twists have the given torsion degree and enough samples. -/
structure Good (H : P.Twist) (d : ℤ) : Prop where
  pos : 0 < d
  deg (i) : Deg (H i) d
  large (i) : d < (P.samples i).card

variable [Fintype ι]

abbrev slot (s : P.Samples) : VB (pow ι).sp := (taut (P.z s)).vb

/-- Ambient sample bundle. -/
abbrev Base : VB (pow ι).sp := VB.pi P.slot

abbrev test (H : P.Twist) (i : Fin P.m) : VB (pow ι).sp :=
  testVB (P.t i) w (H i)

/-- Tuple of section bundles over paths. -/
abbrev Sec (H : P.Twist) : VB (pow ι).sp := VB.pi (P.test H)

def read (H : P.Twist) : P.Sec H ⟶ᵥ P.Base :=
  VB.Hom.pi (fun s : P.Samples =>
    (readVB (P.t s.1) w (H s.1) s.2.val).comp (VB.proj (P.test H) s.1))

lemma proj_read (H : P.Twist) (s : P.Samples) :
    (VB.proj P.slot s).comp (P.read H) =
      (readVB (P.t s.1) w (H s.1) s.2.val).comp (VB.proj (P.test H) s.1) :=
  VB.proj_pi _ s

end Paths

/-- Sparse comparison matrix, independent of all twists. -/
structure Hit (P : Paths u) (N : Paths w) where
  cell : N.Samples → Option P.Samples
  spec {t s} : cell t = some s → P.z s = N.z t

namespace Hit
variable [Fintype ι] {P : Paths u} {N : Paths w} (j : Hit P N)

def wire : P.Base ⟶ᵥ N.Base :=
  VB.Hom.pi (fun t => (j.cell t).elim 0 (fun s =>
    (lineCast (taut (P.z s)) (taut (N.z t))).comp (VB.proj P.slot s)))

lemma proj_wire (t : N.Samples) :
    (VB.proj N.slot t).comp j.wire = (j.cell t).elim 0 (fun s =>
      (lineCast (taut (P.z s)) (taut (N.z t))).comp (VB.proj P.slot s)) :=
  VB.proj_pi _ t

end Hit

/-- Common crossing layout, w giving the four directions. -/
structure Plan (w : Bool → Bool → ι → ℤ) where
  path (pos a) : Paths (w pos a)
  hit (a b) : Hit (path true a) (path false b)

namespace Plan
variable {w : Bool → Bool → ι → ℤ} (R : Plan w)

abbrev Twist := (pos a : Bool) → (R.path pos a).Twist

def adjust (H : R.Twist) (U : Line (pow ι).sp) : R.Twist :=
  fun pos a => (R.path pos a).adjust (H pos a) U

lemma adjust_zero (H : R.Twist) : R.adjust H 0 = H :=
  funext fun _ => funext fun _ => Paths.adjust_zero ..

variable [Fintype ι]

/-- The same bundle V is presented from each positive family of paths,
injects into each negative quotient, and all positive-to-negative
comparisons are given by the fixed hit matrices. -/
structure Cert (H : R.Twist) (V : VB (pow ι).sp) where
  read_inj (pos a) : ((R.path pos a).read (H pos a)).Inj
  onto (a) : (R.path true a).Sec (H true a) ⟶ᵥ V
  surj (a) : (onto a).Surj
  K (b : Bool) : VB (pow ι).sp
  proj (b) : (R.path false b).Base ⟶ᵥ K b
  ses (b) : VB.SES ((R.path false b).read (H false b)) (proj b)
  into (b) : V ⟶ᵥ K b
  inj (b) : (into b).Inj
  square (a b) :
    (proj b).comp ((R.hit a b).wire.comp ((R.path true a).read (H true a))) =
      (into b).comp (onto a)

/-- Middle V comes from the surface along Cᵗ and has prescribed rank
and semihomogeneous score there. -/
structure Realizes (C : Matrix ι (Fin 2) ℤ) (A : Mat)
    (H : R.Twist) (d : Bool → Bool → ℤ) : Prop where
  good (pos a) : (R.path pos a).Good (H pos a) (d pos a)
  det_neg : A.det < 0
  cert : ∃ W : VB surf.sp, (W.rank : ℤ) = -A.det ∧
    Semi W (-(A.map (↑))⁻¹) ∧
    Nonempty (R.Cert H (W.pull (Map.lin Cᵀ).hom))

end Plan

/-- Geometric crossing theorem. Uniform in the finite list of labels:
all paths, sample sets, initial twists and hits simultaneously.
`low` is a common positive lower bound sought for initial degrees;
we need it on D only on the positive directions.

Each label offset U is a line on the auxiliary power; it suffices
to know its form after C restriction to the surface. -/
class API : Prop where
  cross {ι Λ : Type} [Fintype ι] [Finite Λ]
    (C : Matrix ι (Fin 2) ℤ) (D : Mat) (v : Bool → Bool → Vec)
    (low : ℤ) (hlow : 0 < low)
    (symm : D.IsSymm)
    (prim : ∀ pos a, Prim (v pos a))
    (transverse : area (v true false) (v true true) ≠ 0)
    (large : ∀ a, low ≤ form D (v true a))
    (neg : ∀ b, form D (v false b) < 0)
    (U : Λ → Line (pow ι).sp) (T : Λ → Mat)
    (offset : ∀ l, Form ((U l).pull (Map.lin C).hom) (T l))
    (label_pos : ∀ l a, 0 < form (D + T l) (v true a))
    (label_neg : ∀ l b, form (D + T l) (v false b) < 0) :
    ∃ (R : Plan (fun pos a => C *ᵥ v pos a)) (H : R.Twist) (d : Bool → Bool → ℤ),
      (∀ pos a, low ≤ d pos a) ∧
      R.Realizes C D H d ∧
      ∀ l, R.Realizes C (D + T l) (R.adjust H (U l))
        (fun pos a => d pos a + form (T l) (v pos a))

end OAI.NumberTheory.BSD.C11.G.Cross

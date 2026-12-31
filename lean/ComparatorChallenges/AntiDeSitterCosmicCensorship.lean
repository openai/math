module

public import Mathlib

/-!
# Strong cosmic censorship with a reflecting anti-de Sitter boundary
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

open Set Filter Topology

-- Use the same geometric instances as the proof library.
attribute [-instance] LocallyConvexSpace.toPolynormableSpace CompleteLattice.toCompletePartialOrder

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

section

variable {ι κ F : Type*} [DecidableEq ι]
variable [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]

def pd (i : ι) (f : (ι → ℝ) → F) (x : ι → ℝ) : F :=
  fderiv ℝ f x (Pi.single i 1)

variable {n : ℕ}

def tx (t : ℝ) (x : Fin n → ℝ) : Fin (n + 1) → ℝ := Fin.cons t x

def sp (z : Fin (n + 1) → ℝ) : Fin n → ℝ := fun i => z i.succ

end

section

attribute [-instance] PolynormableSpace.continuousSMul Matrix.finiteDimensional

open Set TopologicalSpace
open scoped ContDiff

/-! ## Manifold calculus -/

abbrev V (n : ℕ) := Fin n → ℝ
abbrev Mat (m n : ℕ) := Matrix (Fin m) (Fin n) ℝ

structure Mfd (n : ℕ) where
  carrier : Type
  [top : TopologicalSpace carrier]
  [t2 : T2Space carrier]
  [second : SecondCountableTopology carrier]
  chart : carrier → OpenPartialHomeomorph carrier (V n)
  mem (p : carrier) : p ∈ (chart p).source
  compat (p q : carrier) :
    ContDiffOn ℝ 1 (chart q ∘ (chart p).symm) ((chart p).target ∩ (chart p).symm ⁻¹' (chart q).source)

instance {n} : CoeSort (Mfd n) Type := ⟨Mfd.carrier⟩

attribute [instance] Mfd.top Mfd.t2 Mfd.second

variable {m n : ℕ} (M : Mfd m) (N : Mfd n)

def inCharts (f : M → N) (p : M) (q : N) := N.chart q ∘ f ∘ (M.chart p).symm

def CdWithinAt (k : ℕ∞ω) (f : M → N) (s : Set M) (x : M) : Prop :=
  ContinuousWithinAt f s x ∧
  ∀ (p : M) (q : N), x ∈ (M.chart p).source → f x ∈ (N.chart q).source →
    ContDiffWithinAt ℝ k (inCharts M N f p q) ((M.chart p).symm ⁻¹' s) (M.chart p x)

def CdAt (k : ℕ∞ω) (f : M → N) (x : M) : Prop :=
  CdWithinAt M N k f univ x

def CdOn (k : ℕ∞ω) (f : M → N) (s : Set M) : Prop :=
  ∀ x ∈ s, CdWithinAt M N k f s x

def Cd (k : ℕ∞ω) (f : M → N) : Prop :=
  ∀ x, CdAt M N k f x

def Reg (k : ℕ∞ω) : Prop :=
  Cd M M k id

-- Use the free module instance for ℝ over itself, as in ManBase.
attribute [local instance high] Module.Free.self in
def matCL (m n : ℕ) : Mat m n ≃L[ℝ] (V n →L[ℝ] V m) :=
  (Matrix.toLin'.trans LinearMap.toContinuousLinearMap).toContinuousLinearEquiv

def jac (f : M → N) (x : M) : Mat n m :=
  (matCL n m).symm (fderiv ℝ (inCharts M N f x (f x)) (M.chart x x))

def HasJacWithinAt (f : M → N) (A : Mat n m) (s : Set M) (x : M) : Prop :=
  ContinuousWithinAt f s x ∧
  HasFDerivWithinAt (inCharts M N f x (f x)) (matCL n m A)
    ((M.chart x).symm ⁻¹' s) (M.chart x x)

abbrev flat (n : ℕ) : Mfd n where
  carrier := V n
  chart _ := OpenPartialHomeomorph.refl _
  mem _ := trivial
  compat _ _ := contDiffOn_id

abbrev line : Mfd 1 where
  carrier := ℝ
  chart _ := (Homeomorph.piUnique (fun _ : Fin 1 => ℝ)).symm.toOpenPartialHomeomorph
  mem _ := trivial
  compat p q := by
    refine contDiffOn_id.congr ?_
    intro v _
    funext i
    change v default = v i
    rw [Subsingleton.elim (default : Fin 1) i]

def HasVelWithinAt (f : ℝ → M) (v : V m) (s : Set ℝ) (t : ℝ) : Prop :=
  HasJacWithinAt line M f (Matrix.replicateCol _ v) s t

def vprod (m n : ℕ) : (V m × V n) ≃L[ℝ] V (m + n) :=
  (ContinuousLinearEquiv.sumPiEquivProdPi ℝ _ _ (fun _ => ℝ)).symm.trans
    (ContinuousLinearEquiv.piCongrLeft ℝ (fun _ => ℝ) finSumFinEquiv)

end

section

open Set TopologicalSpace
open scoped ContDiff

variable {n : ℕ}

namespace sph

/-! ## The round sphere and its stereographic charts -/

abbrev Points (n : ℕ) := {x : V (n+1) // x ⬝ᵥ x = 1}

def sign (b : Bool) : ℝ := if b then 1 else -1

def denom (b : Bool) (x : V (n+1)) : ℝ := 1 + sign b * x (Fin.last n)

def factor (y : V n) : ℝ := 2 / (1 + y ⬝ᵥ y)

def proj (b : Bool) (x : V (n+1)) : V n :=
  (denom b x)⁻¹ • fun i => x i.castSucc

def param (b : Bool) (y : V n) : V (n+1) :=
  Fin.snoc (factor y • y) (sign b * (factor y - 1))

def side (x : Points n) : Bool := decide (0 ≤ x.1 (Fin.last n))

end sph

end

section

open scoped Matrix
variable {m n : ℕ}

def bil (g : Mat n n) (v w : V n) : ℝ := v ⬝ᵥ g *ᵥ w

def pull (g : Mat n n) (A : Mat n m) : Mat m m := Aᵀ * g * A

/-! ## Lorentzian geometry -/

structure Lorentz (g : Mat n n) : Prop where
  isSymm : g.IsSymm
  exists_neg : ∃ v, bil g v v < 0
  perp_pos : ∀ {v w}, bil g v v < 0 → bil g v w = 0 → w ≠ 0 → 0 < bil g w w

structure Cone (n : ℕ) where
  g : Mat n n
  time : V n → Prop
deriving Inhabited

section

variable (c : Cone n)

namespace Cone

structure Good : Prop extends Lorentz c.g where
  exists_time : ∃ v, c.time v
  time_iff : ∀ {u v}, c.time u → (c.time v ↔ bil c.g v v < 0 ∧ bil c.g u v < 0)

def causal (v : V n) : Prop := bil c.g v v ≤ 0 ∧ ∀ u, c.time u → bil c.g u v ≤ 0

def scale (r : ℝ) : Cone n := ⟨r • c.g, c.time⟩

def pull (A : Mat n m) : Cone m :=
  ⟨SmoothBranching.pull c.g A, fun v ↦ c.time (A *ᵥ v)⟩

def ofSlice [NeZero n] (g : Mat n n) : Cone n :=
  ⟨g, fun v ↦ bil g v v < 0 ∧ 0 < v 0⟩

def normal (c : Cone (m + 1)) (A : Mat (m+1) m) : V (m+1) :=
  Classical.epsilon fun v ↦ c.time v ∧ bil c.g v v = -1 ∧ Aᵀ *ᵥ (c.g *ᵥ v) = 0

instance : TopologicalSpace (Cone n) :=
  TopologicalSpace.generateFrom {s |
    (∃ t, IsOpen t ∧ s = g ⁻¹' t) ∨
    (∃ v, s = {c | c.time v}) ∨
    s = {c | c.Good} ∨
    (∃ c, ¬ c.Good ∧ s = {c})}

end Cone

end

end

section

open scoped ContDiff Matrix Matrix.Norms.Elementwise Topology

structure Lor (M : Mfd 4) where
  cone : M → Cone 4

section

variable {M N : Mfd 4} (g : Lor M)

namespace Lor

abbrev mat (x : M) : Mat 4 4 := (g.cone x).g

abbrev time (x : M) (v : V 4) := (g.cone x).time v

abbrev causal (x : M) (v : V 4) := (g.cone x).causal v

def pullback (N : Mfd 4) (f : N → M) : Lor N :=
  ⟨fun x => (g.cone (f x)).pull (jac N M f x)⟩

def ofSlice (a : V 4 → Mat 4 4) : Lor (flat 4) :=
  ⟨fun x => Cone.ofSlice (a x)⟩

def inChart (e : OpenPartialHomeomorph M (V 4)) : Lor (flat 4) :=
  g.pullback (flat 4) e.symm

structure GoodOn (U : Set M) : Prop where
  good : ∀ x ∈ U, (g.cone x).Good
  cont : ∀ x ∈ U, ∀ p : M, x ∈ (M.chart p).source →
    ContinuousWithinAt (fun y => (g.inChart (M.chart p)).cone (M.chart p y)) U x

structure Regular (k : ℕ∞ω) (U : Set M) : Prop extends g.GoodOn U where
  isOpen : IsOpen U
  reg₂ : Reg M 2
  reg : CdOn M M (k + 1) id U
  smooth : ∀ x ∈ U, ∀ p : M, x ∈ (M.chart p).source →
    ContDiffAt ℝ k (fun z : V 4 => (g.inChart (M.chart p)).mat z) (M.chart p x)

structure LocalIso (h : Lor N) (k : ℕ∞ω) (U : Set M) (W : Set N) (f : M → N) : Prop where
  isOpen : IsOpen U
  mapsTo : MapsTo f U W
  cd : CdOn M N (k + 1) f U
  cone : ∀ x ∈ U, (h.cone (f x)).pull (jac M N f x) = g.cone x
  det : ∀ x ∈ U, (jac M N f x).det ≠ 0

end Lor

end

end

section

open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
variable {m n : ℕ}

-- Keep automatically generated proofs local to their original source module.
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}

abbrev T3 (n : ℕ) := Fin n → Fin n → Fin n → ℝ

abbrev T4 (n : ℕ) := Fin n → Fin n → Fin n → Fin n → ℝ

namespace Coord

def christ (g : V n → Mat n n) (x : V n) : T3 n :=
  fun i j k => 2⁻¹ * ∑ l, (g x)⁻¹ i l * (pd j g x k l + pd k g x j l - pd l g x j k)

def christApply (g : V n → Mat n n) (x v w : V n) : V n :=
  fun i => ∑ j, ∑ k, christ g x i j k * v j * w k

def riemannUp (g : V n → Mat n n) (x : V n) : T4 n :=
  fun i j k l => pd k (christ g) x i l j - pd l (christ g) x i k j +
    ∑ a, (christ g x i k a * christ g x a l j - christ g x i l a * christ g x a k j)

def ricci (g : V n → Mat n n) (x : V n) : Mat n n :=
  Matrix.of fun j l => ∑ i, riemannUp g x i j i l

end Coord

namespace Mfd

def pullback (M : Mfd m) (N : Mfd n) (f : M → N) (g : N → Mat n n) (x : M) : Mat m m :=
  pull (g (f x)) (jac M N f x)

variable (M : Mfd n)

def inChart (g : M → Mat n n) (φ : OpenPartialHomeomorph M (V n)) : V n → Mat n n :=
  (flat n).pullback M φ.symm g

def ricci (g : M → Mat n n) (x : M) : Mat n n :=
  Coord.ricci (M.inChart g (M.chart x)) (M.chart x x)

end Mfd

end

section

open scoped ContDiff
variable {M : Mfd 4}

namespace Lor

structure Einstein (g : Lor M) (Λ : ℝ) (k : ℕ∞ω) (U : Set M) : Prop
    extends g.Regular k U where
  ricci : ∀ x ∈ U, M.ricci g.mat x = Λ • g.mat x

end Lor

end

namespace Coord

open scoped Matrix Matrix.Norms.Elementwise
variable {m n : ℕ}
variable (g : V n → Mat n n) (f : V m → V n)

def along (v : V m → V n) (x : V m) (i : Fin m) : V n :=
  pd i v x + christApply g (f x) (pd i f x) (v x)

def acc (x : V m) (i j : Fin m) : V n :=
  along g f (pd j f) x i

def second (x : V m) (ν : V n) : Mat m m :=
  Matrix.of fun i j => -bil (g (f x)) ν (acc g f x i j)

end Coord

section

namespace Lor

variable {N : Mfd 4} {m : ℕ}

def first (g : Lor N) (M : Mfd m) (f : M → N) : M → Mat m m :=
  M.pullback N f g.mat

def second (g : Lor N) (M : Mfd m) (f : M → N) (x : M) (ν : V 4) : Mat m m :=
  Coord.second (N.inChart g.mat (N.chart (f x)))
    (inCharts M N f x (f x)) (M.chart x x) ν

def normal (g : Lor N) (M : Mfd 3) (f : M → N) (x : M) : V 4 :=
  (g.cone (f x)).normal (jac M N f x)

def dataK (g : Lor N) (M : Mfd 3) (f : M → N) (x : M) : Mat 3 3 :=
  g.second M f x (g.normal M f x)

end Lor

end

section

open Matrix Filter Set
variable {M : Mfd 4} (g : Lor M)

namespace Lor

structure WTimeAt (f : M → ℝ) (x : M) : Prop where
  cdAt : CdAt M line 1 f x
  nonneg : ∀ v, g.causal x v → 0 ≤ (jac M line f x *ᵥ v) 0

structure CausalOn (p : ℝ → M) (I : Set ℝ) : Prop where
  continuousOn : ContinuousOn p I
  test_le : ∀ (f : M → ℝ) {a b : ℝ}, a ≤ b → Icc a b ⊆ I →
    (∀ t ∈ Icc a b, g.WTimeAt f (p t)) → f (p a) ≤ f (p b)

def Causal (U : Set M) (x y : M) : Prop :=
  ∃ p : ℝ → M, g.CausalOn p (Icc 0 1) ∧ MapsTo p (Icc 0 1) U ∧ p 0 = x ∧ p 1 = y

end Lor

end

namespace Lor

variable {M : Mfd 4} (g : Lor M)

def Acausal (U S : Set M) : Prop :=
  ∀ ⦃a⦄, a ∈ S → ∀ ⦃b⦄, b ∈ S → ∀ ⦃x⦄, g.Causal U a x → g.Causal U x b → a = x

structure Line (U : Set M) (p : ℝ → M) : Prop where
  causalOn : g.CausalOn p univ
  mem : ∀ t, p t ∈ U
  future : ∀ x ∈ U, ¬ Tendsto p atTop (𝓝 x)
  past : ∀ x ∈ U, ¬ Tendsto p atBot (𝓝 x)

structure Cauchy (U S : Set M) : Prop where
  subset : S ⊆ U
  acausal : g.Acausal U S
  meets : ∀ ⦃p⦄, g.Line U p → ∃ t, p t ∈ S

def StrongAt (U : Set M) (x : M) : Prop :=
  ∀ V ∈ 𝓝 x, ∃ W ∈ 𝓝 x, ∀ ⦃a⦄, a ∈ W → ∀ ⦃b⦄, b ∈ W →
    ∀ ⦃z⦄, g.Causal U a z → g.Causal U z b → z ∈ V

def StronglyCausal (U : Set M) : Prop :=
  ∀ ⦃x⦄, x ∈ U → g.StrongAt U x

def PastSet (U S : Set M) : Prop :=
  ∀ ⦃x y⦄, g.Causal U x y → y ∈ S → x ∈ S

end Lor

section

open Set Filter TopologicalSpace
open scoped ContDiff Matrix Topology
variable {m n : ℕ}

/-! ## Geodesics and observers -/

structure Tangent (M : Mfd m) where
  base : M
  vec : V m

end

section

attribute [-instance] PolynormableSpace.continuousSMul

open scoped ContDiff Matrix Topology

open scoped Mfd

namespace Mfd

variable {n : ℕ} (M : Mfd n) (g : M → Mat n n)

def pchrist (x : M) (u v : V n) : V n :=
  Coord.christApply (M.inChart g (M.chart x)) (M.chart x x) u v

structure HasCovWithinAt (c : ℝ → M) (v : ℝ → V n) (u w : V n)
    (s : Set ℝ) (t : ℝ) : Prop where
  hasVel : HasVelWithinAt M c u s t
  hasDeriv : HasDerivWithinAt
    (fun r => jac M (flat n) (M.chart (c t)) (c r) *ᵥ v r)
    (w - M.pchrist g (c t) u (v t)) s t

end Mfd

end

section

structure Evolution (X : Type*) where
  domain : Set (ℝ × X)
  Sol : (ℝ → X) → Set ℝ → Prop

variable {X : Type*} (P : Evolution X)

namespace Evolution

def Lives (s : ℝ) (x : X) (t : ℝ) : Prop :=
  ∃ γ, P.Sol γ (uIcc s t) ∧ γ s = x

open Classical in
def flow (s : ℝ) (x : X) (t : ℝ) : X :=
  if h : P.Lives s x t then h.choose t else x

end Evolution

end

section

open scoped Matrix

open scoped Mfd

namespace Lor

variable {M : Mfd 4} (g : Lor M) (U : Set M)

def GeoOn (γ : ℝ → Tangent M) (I : Set ℝ) : Prop :=
  ∀ t ∈ I, M.HasCovWithinAt g.mat (fun r => (γ r).base) (fun r => (γ r).vec) (γ t).vec 0 I t

def geoEvolution : Evolution (Tangent M) where
  domain := {z | z.2.base ∈ U}
  Sol γ I := g.GeoOn γ I ∧ MapsTo (fun t => (γ t).base) I U

def Lives (p : Tangent M) (t : ℝ) : Prop := (g.geoEvolution U).Lives 0 p t

def flow (p : Tangent M) (t : ℝ) : Tangent M := (g.geoEvolution U).flow 0 p t

abbrev pos (p : Tangent M) (t : ℝ) : M := (g.flow U p t).base

end Lor

end

section

open Set MeasureTheory Filter Topology
open scoped Matrix

open scoped Mfd

abbrev Initial := V 3 × V 3

def Cone.unitLift (c : Cone 4) (A : Mat 4 3) (p : V 3) : V 4 :=
  A *ᵥ p + Real.sqrt (1 + bil (SmoothBranching.pull c.g A) p p) • c.normal A

section

variable {N : Mfd 4} (g : Lor N)

namespace Lor

def launch (σ : V 3 → N) (l : Initial) : Tangent N :=
  ⟨σ l.1, (g.cone (σ l.1)).unitLift (jac (flat 3) N σ l.1) l.2⟩

end Lor

end

end

namespace ADS

open scoped ContDiff Matrix

-- Keep automatically generated proofs local to their original source module.
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}

def disk : Set (V 3) := {x | x ⬝ᵥ x ≤ 1}

def defZ (p : V 4) : ℝ := sph.factor (sp p) - 1

def sheet : Set (V 4) := tx 0 '' disk

def bg (p : V 4) : Mat 4 4 :=
  Matrix.diagonal fun i => if i = 0 then -1 else sph.factor (sp p) ^ 2

structure RelOpen {X : Type*} [TopologicalSpace X] (U V : Set X) : Prop where
  subset : U ⊆ V
  mem : ∀ x ∈ U, U ∈ 𝓝[V] x

def CdNear {i j : ℕ} (M : Mfd i) (N : Mfd j) (k : ℕ∞ω) (f : M → N) (U : Set M) : Prop :=
  ∃ O, IsOpen O ∧ U ⊆ O ∧ CdOn M N k f O

structure IData where
  h : V 3 → Mat 3 3
  k : V 3 → Mat 3 3

namespace Coordinates

open scoped ContDiff Matrix Topology

/-! ## Reflecting boundary in stereographic coordinates -/

open sph in
/-- Stereographic inverse as a point of the unit sphere. -/
def spherePoint {n : ℕ} (b : Bool) (y : V n) : Points n := ⟨param b y, by
  have hs : sign b * sign b = 1 := by
    cases b
    · exact (neg_one_mul (-1 : ℝ)).trans (neg_neg _)
    · exact one_mul _
  have hp : 0 < 1 + y ⬝ᵥ y :=
    add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun i _ => mul_self_nonneg (y i))
  have hf : factor y * (1 + y ⬝ᵥ y) = 2 := div_mul_cancel₀ _ hp.ne'
  delta param
  rw [dotProduct, Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]
  change (factor y • y) ⬝ᵥ (factor y • y) + _ = _
  rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  linear_combination factor y * hf + (factor y - 1)^2 * hs⟩

abbrev WallCylinder := ℝ × sph.Points 2

instance : Nonempty (sph.Points 2) := ⟨spherePoint true 0⟩

def cylMap (q : WallCylinder) : V 4 := tx q.1 q.2.1

def coords (p q : WallCylinder) : V 3 :=
  vprod 1 2 ((fun _ => q.1), sph.proj (sph.side p.2) q.2.1)

def uncoords (p : WallCylinder) (y : V 3) : WallCylinder :=
  let u := (vprod 1 2).symm y
  (u.1 default, spherePoint (sph.side p.2) u.2)

def cylJac (M : Mfd 4) (f : WallCylinder → M) (q : WallCylinder) : Mat 4 3 :=
  (matCL 4 3).symm (fderiv ℝ (M.chart (f q) ∘ f ∘ uncoords q) (coords q q))

/-- Cylinder metric −dt² + the round metric on the unit sphere. -/
def cylMetric (q : WallCylinder) : Mat 3 3 :=
  pull (bg (cylMap q)) (cylJac (flat 4) cylMap q)

def cylCdOn (M : Mfd 4) (k : ℕ∞ω) (f : WallCylinder → M) (D : Set WallCylinder) : Prop :=
  ∀ x ∈ D, ContinuousWithinAt f D x ∧
    ∀ (p : WallCylinder) (q : M), sph.denom (sph.side p.2) x.2.1 ≠ 0 →
      f x ∈ (M.chart q).source →
      ContDiffWithinAt ℝ k (M.chart q ∘ f ∘ uncoords p) (uncoords p ⁻¹' D) (coords p x)

structure Wall (M : Mfd 4) where
  h : Lor M
  Ω : M → ℝ
  mark : M → WallCylinder

section

variable {M N : Mfd 4} (W : Wall M)

namespace Wall

def g : Lor M := ⟨fun x => (W.h.cone x).scale (if 0 < W.Ω x then (W.Ω x ^ 2)⁻¹ else 1)⟩

def face (U : Set M) : Set M := {x ∈ U | W.Ω x = 0}

abbrev Open (U : Set M) : Prop := RelOpen U {x | 0 ≤ W.Ω x}

structure Basic (k : ℕ∞ω) (U : Set M) : Prop where
  low : 2 ≤ k
  high : k ≤ ∞
  isOpen : W.Open U
  regularNear : ∃ O, U ⊆ O ∧ W.h.Regular k O
  cdNear : CdNear M line k W.Ω U
  transverse : ∀ x ∈ W.face U, jac M line W.Ω x ≠ 0

structure IsParam (k : ℕ∞ω) (U : Set M) (D : Set WallCylinder) (f : WallCylinder → M) : Prop where
  isOpen : IsOpen D
  maps : MapsTo f D (W.face U)
  mark : ∀ q ∈ D, W.mark (f q) = q
  cdCoords : cylCdOn M k f D
  conformalCoords : ∀ q ∈ D, ∃ a : ℝ, 0 < a ∧ pull (W.h.mat (f q)) (cylJac M f q) = a • cylMetric q
  timeCoords : ∀ q ∈ D, W.h.time (f q) (cylJac M f q *ᵥ Pi.single 0 1)

structure Dirichlet (k : ℕ∞ω) (U : Set M) : Prop extends W.Basic k U where
  param_exists : ∀ x ∈ W.face U, ∃ D f, W.IsParam k U D f ∧ x ∈ f '' D

structure Local (k : ℕ∞ω) (U : Set M) : Prop extends W.Dirichlet k U where
  einstein : W.g.Einstein (-3) k (interior U)

structure Good (k : ℕ∞ω) (U : Set M) : Prop extends W.Local k U where
  injOn : InjOn W.mark (W.face U)

structure Imm (X : Wall N) (k : ℕ∞ω) (U : Set M) (V : Set N) (f : M → N) : Prop where
  cdNear : CdNear M N (k + 1) f U
  det : ∀ x ∈ U, (jac M N f x).det ≠ 0
  phys : W.g.LocalIso X.g k (interior U) (interior V) f
  face : MapsTo f (W.face U) (X.face V)
  mark : EqOn (X.mark ∘ f) W.mark (W.face U)

structure Emb (X : Wall N) (k : ℕ∞ω) (U : Set M) (V : Set N) (f : M → N) : Prop
    extends W.Imm X k U V f where
  injOn : InjOn f U

end Wall

end

section

variable {M : Mfd 4} (W : Wall M)

namespace Wall

def data (σ : V 3 → M) : IData where
  h := (interior disk).indicator (W.g.first (flat 3) σ)
  k := (interior disk).indicator (W.g.dataK (flat 3) σ)

structure Slice (U : Set M) (σ : V 3 → M) : Prop where
  cdNear : CdNear (flat 3) M ∞ σ disk
  spacelike : ∀ x ∈ disk, (W.h.first (flat 3) σ x).PosDef
  maps : MapsTo σ disk U
  boundary : ∀ x : sph.Points 2, σ x.1 ∈ W.face U
  mark : ∀ x : sph.Points 2, W.mark (σ x.1) = (0, x)
  injOn : InjOn σ disk

structure Dev (U : Set M) (σ : V 3 → M) : Prop extends W.Good ∞ U where
  slice : W.Slice U σ
  cauchy : W.h.Cauchy U (σ '' disk)

structure MG (U : Set M) (σ : V 3 → M) : Prop extends W.Dev U σ where
  terminal {M' : Mfd 4} {W' : Wall M'} {U' : Set M'} {σ' : V 3 → M'} :
    W'.Dev U' σ' → W'.data σ' = W.data σ →
    ∃ f, W'.Emb W ∞ U' U f ∧ EqOn (f ∘ σ') σ disk

end Wall

end

abbrev Rep := V 4 → Mat 4 4

section

variable (a : Rep)

namespace Rep

def wall : Wall (flat 4) where
  h := Lor.ofSlice a
  Ω := defZ
  mark := Function.invFun cylMap

def data : IData := a.wall.data (tx 0)

open scoped Matrix.Norms.Elementwise

structure Adapted : Prop where
  spacelike : ∀ x ∈ disk, (a.wall.h.first (flat 3) (tx 0) x).PosDef
  time : ∀ p ∈ sheet, a.wall.h.time p (tx 1 0)

structure Compatible : Prop extends a.Adapted where
  regular : ∃ U, sheet ⊆ U ∧ a.wall.Dirichlet ∞ U
  formal : ∀ x ∈ interior disk, ∀ j : ℕ,
    iteratedFDeriv ℝ j ((flat 4).ricci a.wall.g.mat + (3:ℝ) • a.wall.g.mat) (tx 0 x) = 0

end Rep

end

def Admissible (d : IData) : Prop :=
  ∃ a : Rep, a.Compatible ∧ a.data = d

/-! ## Reflecting developments -/

structure Universe where
  M : Mfd 4
  W : Wall M
  U : Set M
  σ : V 3 → M

section

variable (X : Universe)

namespace Universe

abbrev h := X.W.h

abbrev g := X.W.g

abbrev phys := interior X.U

abbrev data := X.W.data X.σ

abbrev MG := X.W.MG X.U X.σ

def baseSlice (x : V 3) : X.M :=
  X.σ ((Real.sqrt (1 + x ⬝ᵥ x))⁻¹ • x)

end Universe

end

section

open scoped Matrix.Norms.Elementwise UniformConvergence

/-! ## Uniform convergence of all compactified spatial jets -/

structure Datum where
  data : IData
  admissible : Admissible data

def forms (d : Datum) (x : V 3) : Mat 3 3 × Mat 3 3 :=
  (defZ (tx 0 x)) ^ 2 • (d.data.h x, d.data.k x)

def spatialJets (d : Datum) (j : ℕ) :
    interior disk →ᵤ (V 3 [×j]→L[ℝ] (Mat 3 3 × Mat 3 3)) :=
  UniformFun.ofFun fun x => iteratedFDeriv ℝ j (forms d) x.val

instance : UniformSpace Datum := .comap spatialJets inferInstance

end

namespace Datum

/-! ## Smooth extension and the nonresiduality theorem -/

def HasCrossing (d : Datum) : Prop :=
  ∃ X : Universe, X.MG ∧ X.data = d.data ∧
    ∃ D : Set X.M, X.W.Good ∞ D ∧ IsConnected D ∧ X.h.StronglyCausal D ∧
      X.U ⊆ D ∧ X.h.PastSet D X.U ∧ (interior D \ X.U).Nonempty ∧
      ∃ l, ∃ t > (0 : ℝ),
        let p := X.g.launch X.baseSlice l
        X.g.Lives (interior D) p t ∧
        (∀ s ∈ Ico 0 t, X.g.pos (interior D) p s ∈ X.phys) ∧
        X.g.pos (interior D) p t ∉ X.phys

end Datum

/-- Inside every open neighborhood of empty AdS, some nonempty open set of
compatible data admits smooth future crossing. The data without such a crossing
do not form a residual set in that neighborhood. -/
def NonResidual : Prop :=
  ∃ empty : Datum, empty.data = Rep.data bg ∧ ∀ O : Set Datum, IsOpen O → empty ∈ O →
    (∃ S ⊆ O, IsOpen S ∧ S.Nonempty ∧ ∀ d ∈ S, d.HasCrossing) ∧
    {x : O | ¬ x.val.HasCrossing} ∉ residual O

theorem nonResidual : NonResidual := by
  sorry

end Coordinates

end ADS

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

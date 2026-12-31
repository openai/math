module

public import Mathlib

/-!
# Simultaneous failure of weak and strong cosmic censorship in vacuum
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

open Set Filter Topology

-- Match the geometric instances from the individual source modules.
attribute [-instance] LocallyConvexSpace.toPolynormableSpace CompleteLattice.toCompletePartialOrder

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

section

open Set TopologicalSpace
open scoped ContDiff

attribute [-instance] PolynormableSpace.continuousSMul Matrix.finiteDimensional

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

def vel (f : ℝ → M) (t : ℝ) : V m :=
  (jac line M f t).col 0

def HasVelWithinAt (f : ℝ → M) (v : V m) (s : Set ℝ) (t : ℝ) : Prop :=
  HasJacWithinAt line M f (Matrix.replicateCol _ v) s t

end

abbrev Data := V 3 → Mat 3 3 × Mat 3 3

namespace Data

abbrev h (d : Data) (x : V 3) : Mat 3 3 := (d x).1

abbrev k (d : Data) (x : V 3) : Mat 3 3 := (d x).2

structure ValidAt (d : Data) (x : V 3) : Prop where
  pos : (d.h x).PosDef
  symm : (d.k x).IsSymm

def euclidean : Data := fun _ => (1, 0)

end Data

section

variable {ι κ F : Type*} [DecidableEq ι]
variable [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]

def pd (i : ι) (f : (ι → ℝ) → F) (x : ι → ℝ) : F :=
  fderiv ℝ f x (Pi.single i 1)

end

section

open scoped Matrix
variable {m n : ℕ}

def bil (g : Mat n n) (v w : V n) : ℝ := v ⬝ᵥ g *ᵥ w

def pull (g : Mat n n) (A : Mat n m) : Mat m m := Aᵀ * g * A

structure Lorentz (g : Mat n n) : Prop where
  isSymm : g.IsSymm
  exists_neg : ∃ v, bil g v v < 0
  perp_pos : ∀ {v w}, bil g v v < 0 → bil g v w = 0 → w ≠ 0 → 0 < bil g w w

structure Cone (n : ℕ) where
  g : Mat n n
  time : V n → Prop
deriving Inhabited

namespace Cone

variable (c : Cone n)

structure Good : Prop extends Lorentz c.g where
  exists_time : ∃ v, c.time v
  time_iff : ∀ {u v}, c.time u → (c.time v ↔ bil c.g v v < 0 ∧ bil c.g u v < 0)

def causal (v : V n) : Prop := bil c.g v v ≤ 0 ∧ ∀ u, c.time u → bil c.g u v ≤ 0

def reverse : Cone n := ⟨c.g, fun v ↦ c.time (-v)⟩

def pull (A : Mat n m) : Cone m :=
  ⟨SmoothBranching.pull c.g A, fun v ↦ c.time (A *ᵥ v)⟩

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

section

section

open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
variable {m n : ℕ}

abbrev T3 (n : ℕ) := Fin n → Fin n → Fin n → ℝ

abbrev T4 (n : ℕ) := Fin n → Fin n → Fin n → Fin n → ℝ

namespace Coord

def christ (g : V n → Mat n n) (x : V n) : T3 n :=
  fun i j k => 2⁻¹ * ∑ l, (g x)⁻¹ i l * (pd j g x k l + pd k g x j l - pd l g x j k)

def christApply (g : V n → Mat n n) (x v w : V n) : V n :=
  fun i => ∑ j, ∑ k, christ g x i j k * v j * w k

def nabla (g h : V n → Mat n n) (x : V n) : T3 n :=
  fun i j k => pd i h x j k -
    ∑ l, (christ g x l i j * h x l k + christ g x l i k * h x j l)

def riemannUp (g : V n → Mat n n) (x : V n) : T4 n :=
  fun i j k l => pd k (christ g) x i l j - pd l (christ g) x i k j +
    ∑ a, (christ g x i k a * christ g x a l j - christ g x i l a * christ g x a k j)

def riemann (g : V n → Mat n n) (x : V n) : T4 n :=
  fun i j k l => ∑ a, g x i a * riemannUp g x a j k l

def ricci (g : V n → Mat n n) (x : V n) : Mat n n :=
  Matrix.of fun j l => ∑ i, riemannUp g x i j i l

def scalar (g : V n → Mat n n) (x : V n) : ℝ :=
  ∑ i, ∑ j, (g x)⁻¹ i j * ricci g x i j

end Coord

namespace Mfd

def pullback (M : Mfd m) (N : Mfd n) (f : M → N) (g : N → Mat n n) (x : M) : Mat m m :=
  pull (g (f x)) (jac M N f x)

variable (M : Mfd n)

def inChart (g : M → Mat n n) (φ : OpenPartialHomeomorph M (V n)) : V n → Mat n n :=
  (flat n).pullback M φ.symm g

def riemann (g : M → Mat n n) (x : M) : T4 n :=
  Coord.riemann (M.inChart g (M.chart x)) (M.chart x x)

def ricci (g : M → Mat n n) (x : M) : Mat n n :=
  Coord.ricci (M.inChart g (M.chart x)) (M.chart x x)

end Mfd

end

end

section

open scoped Matrix Matrix.Norms.Elementwise
variable {m n : ℕ}

namespace Coord

def ham (h k : V n → Mat n n) (x : V n) : ℝ :=
  let A := (h x)⁻¹ * k x
  scalar h x + A.trace ^ 2 - (A * A).trace

def mom (h k : V n → Mat n n) (x : V n) : V n :=
  fun i => ∑ a, ∑ b, (h x)⁻¹ a b *
    (nabla h k x a b i - nabla h k x i a b)

variable (g : V n → Mat n n) (f : V m → V n)

def along (v : V m → V n) (x : V m) (i : Fin m) : V n :=
  pd i v x + christApply g (f x) (pd i f x) (v x)

def acc (x : V m) (i j : Fin m) : V n :=
  along g f (pd j f) x i

def second (x : V m) (ν : V n) : Mat m m :=
  Matrix.of fun i j => -bil (g (f x)) ν (acc g f x i j)

end Coord

end

namespace Data

open scoped ContDiff Matrix.Norms.Elementwise

abbrev ham (d : Data) (x : V 3) : ℝ := Coord.ham d.h d.k x
abbrev mom (d : Data) (x : V 3) : V 3 := Coord.mom d.h d.k x

structure VacAt (d : Data) (x : V 3) : Prop extends d.ValidAt x where
  ham : d.ham x = 0
  mom : d.mom x = 0

structure SmoothVac (d : Data) : Prop where
  cd : ContDiff ℝ ∞ d
  vac : ∀ x, d.VacAt x

end Data

section

open scoped ContDiff
variable {n : ℕ}

def rad (x : V n) : ℝ := √(x ⬝ᵥ x)

end

section

open MeasureTheory
open scoped Matrix.Norms.Elementwise

-- Keep generated proofs local to the source module whose definitions follow.
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}

/-! ## Weighted topology on vacuum Cauchy data -/

namespace WideNorm

def zone : ℕ → Set (V 3)
  | 0 => {x | rad x < 2}
  | _ + 1 => {x | 1/2 < rad x ∧ rad x < 2}

def scale : ℕ → ℝ
  | 0 => 1
  | n + 1 => 2^n

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

def energy (j : ℕ) (f : V 3 → F) (x : V 3) : ENNReal :=
  ∑ i ∈ Finset.range (j + 1), ‖iteratedFDeriv ℝ i f x‖ₑ ^ 2

def wtSq (j w : ℕ) (f : V 3 → F) : ENNReal :=
  ∑' n, ENNReal.ofReal (scale n) ^ w *
    ∫⁻ x in zone n, energy j (fun y => f (scale n • y)) x

end WideNorm

def wideSq (j : ℕ) (d : Data) : ENNReal :=
  WideNorm.wtSq j 1 d.h + WideNorm.wtSq (j - 1) 3 d.k

end

structure Wide (j : ℕ) (d : Data) : Prop extends d.SmoothVac where
  finite : wideSq j (d - Data.euclidean) < ⊤

structure WideOpen (j : ℕ) (s : Set Data) : Prop where
  wide : ∀ d ∈ s, Wide j d
  isOpen : ∀ d ∈ s, ∃ ε > 0, ∀ e, Wide j e → wideSq j (e - d) < ε → e ∈ s

section

open scoped ContDiff Matrix Matrix.Norms.Elementwise Topology

structure Lor (M : Mfd 4) where
  cone : M → Cone 4

namespace Lor

variable {M N : Mfd 4} (g : Lor M)

abbrev mat (x : M) : Mat 4 4 := (g.cone x).g

abbrev time (x : M) (v : V 4) := (g.cone x).time v

abbrev causal (x : M) (v : V 4) := (g.cone x).causal v

def reverse : Lor M :=
  ⟨fun x => (g.cone x).reverse⟩

def pullback (N : Mfd 4) (f : N → M) : Lor N :=
  ⟨fun x => (g.cone (f x)).pull (jac N M f x)⟩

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

structure IsoEmb (h : Lor N) (k : ℕ∞ω) (U : Set M) (W : Set N) (f : M → N) : Prop
    extends g.LocalIso h k U W f where
  injOn : InjOn f U

end Lor

end

section

open scoped ContDiff Matrix Matrix.Norms.Elementwise Topology

namespace Lor

variable {M : Mfd 4}

structure RicciFlat (g : Lor M) (k : ℕ∞ω) (U : Set M) : Prop extends g.Regular k U where
  ricci : ∀ x ∈ U, M.ricci g.mat x = 0

structure Vacuum (g : Lor M) (k : ℕ∞ω) (U : Set M) : Prop extends g.RicciFlat k U where
  connected : IsConnected U

end Lor

end

namespace Lor

open Matrix Filter Set
variable {M : Mfd 4} (g : Lor M)

structure WTimeAt (f : M → ℝ) (x : M) : Prop where
  cdAt : CdAt M line 1 f x
  nonneg : ∀ v, g.causal x v → 0 ≤ (jac M line f x *ᵥ v) 0

structure CausalOn (p : ℝ → M) (I : Set ℝ) : Prop where
  continuousOn : ContinuousOn p I
  test_le : ∀ (f : M → ℝ) {a b : ℝ}, a ≤ b → Icc a b ⊆ I →
    (∀ t ∈ Icc a b, g.WTimeAt f (p t)) → f (p a) ≤ f (p b)

def TimelikeGerm (p : ℝ → M) (I : Set ℝ) (t : ℝ) :=
  ∃ q : ℝ → M, (p =ᶠ[𝓝[I] t] q) ∧ CdAt line M 1 q t ∧
    ∃ c : ℝ, 0 < c ∧ g.time (q t) (c • vel M q t)

structure TimelikeOn (p : ℝ → M) (I : Set ℝ) : Prop where
  left : ∀ t ∈ I, g.TimelikeGerm p (I ∩ Iic t) t
  right : ∀ t ∈ I, g.TimelikeGerm p (I ∩ Ici t) t

def Causal (U : Set M) (x y : M) : Prop :=
  ∃ p : ℝ → M, g.CausalOn p (Icc 0 1) ∧ MapsTo p (Icc 0 1) U ∧ p 0 = x ∧ p 1 = y

def Chron (U : Set M) (x y : M) : Prop :=
  ∃ p : ℝ → M, g.TimelikeOn p (Icc 0 1) ∧ MapsTo p (Icc 0 1) U ∧ p 0 = x ∧ p 1 = y

end Lor

namespace Lor

variable {M : Mfd 4} (g : Lor M)

def Acausal (U S : Set M) : Prop :=
  ∀ ⦃a⦄, a ∈ S → ∀ ⦃b⦄, b ∈ S → ∀ ⦃x⦄, g.Causal U a x → g.Causal U x b → a = x

structure Ray (U : Set M) (p : ℝ → M) : Prop where
  causalOn : g.CausalOn p (Ici 0)
  mapsTo : MapsTo p (Ici 0) U
  future : ∀ x ∈ U, ¬ Tendsto p atTop (𝓝 x)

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

def chronPast (U S : Set M) : Set M := {x | ∃ y ∈ S, g.Chron U x y}

def PastSet (U S : Set M) : Prop :=
  ∀ ⦃x y⦄, g.Causal U x y → y ∈ S → x ∈ S

end Lor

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

section

open Set Topology
open scoped ContDiff

namespace Lor

variable {N : Mfd 4}

def data (g : Lor N) (σ : V 3 → N) : Data :=
  fun x => (g.first (flat 3) σ x, g.dataK (flat 3) σ x)

structure DevAt (g : Lor N) (k : ℕ∞ω) (U : Set N) (σ : V 3 → N) : Prop
    extends g.Vacuum k U where
  cd : CdOn (flat 3) N k σ univ
  embedding : IsEmbedding σ
  spacelike : ∀ x, ((g.data σ).h x).PosDef
  cauchy : g.Cauchy U (range σ)

structure MG (g : Lor N) (U : Set N) (σ : V 3 → N) : Prop extends toDev : g.DevAt ∞ U σ where
  terminal40 {N' : Mfd 4} {g' : Lor N'} {U' : Set N'} {σ' : V 3 → N'} :
    g'.DevAt 40 U' σ' → g'.data σ' = g.data σ →
    ∃ f : N' → N, g'.IsoEmb g 40 U' U f ∧ f ∘ σ' = σ

end Lor

end

abbrev DevPred := (N : Mfd 4) → Lor N → Set N → (V 3 → N) → Prop

def HasDev (conclusion : DevPred) (d : Data) : Prop :=
  ∃ (N : Mfd 4) (g : Lor N) (M : Set N) (σ : V 3 → N),
    g.MG M σ ∧ g.data σ = d ∧ conclusion N g M σ

section

open Set Filter TopologicalSpace
open scoped ContDiff Matrix Topology
variable {m : ℕ}

structure Tangent (M : Mfd m) where
  base : M
  vec : V m

end

section

open scoped ContDiff Matrix Topology

attribute [-instance] PolynormableSpace.continuousSMul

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

def ParallelOn (c : ℝ → M) (v : ℝ → V n) (s : Set ℝ) : Prop :=
  ∀ t ∈ s, ∃ u, M.HasCovWithinAt g c v u 0 s t

end Mfd

end

section

structure Evolution (X : Type*) where
  domain : Set (ℝ × X)
  Sol : (ℝ → X) → Set ℝ → Prop

namespace Evolution

variable {X : Type*} (P : Evolution X)

def Lives (s : ℝ) (x : X) (t : ℝ) : Prop :=
  ∃ γ, P.Sol γ (uIcc s t) ∧ γ s = x

open Classical in
def flow (s : ℝ) (x : X) (t : ℝ) : X :=
  if h : P.Lives s x t then h.choose t else x

end Evolution

end

section

open scoped Matrix

namespace Lor

variable {M : Mfd 4} (g : Lor M) (U : Set M)

abbrev IsCausal (p : Tangent M) : Prop := g.causal p.base p.vec

abbrev normSq (p : Tangent M) : ℝ := bil (g.mat p.base) p.vec p.vec

def GeoOn (γ : ℝ → Tangent M) (I : Set ℝ) : Prop :=
  ∀ t ∈ I, M.HasCovWithinAt g.mat (fun r => (γ r).base) (fun r => (γ r).vec) (γ t).vec 0 I t

def geoEvolution : Evolution (Tangent M) where
  domain := {z | z.2.base ∈ U}
  Sol γ I := g.GeoOn γ I ∧ MapsTo (fun t => (γ t).base) I U

def Lives (p : Tangent M) (t : ℝ) : Prop := (g.geoEvolution U).Lives 0 p t

def life (p : Tangent M) : Set ℝ := {t | g.Lives U p t}

def flow (p : Tangent M) (t : ℝ) : Tangent M := (g.geoEvolution U).flow 0 p t

abbrev pos (p : Tangent M) (t : ℝ) : M := (g.flow U p t).base

def PastComplete : Prop := ∀ p : Tangent M, p.base ∈ U → g.IsCausal p → Iic 0 ⊆ g.life U p

end Lor

end

section

open scoped Real

run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}

/-! ## Curvature and incomplete emitting geodesics -/

namespace Curvature

def raise (g : Mat 4 4) (r : T4 4) : T4 4 := fun i j k l =>
  ∑ a, ∑ b, g⁻¹ i a * g⁻¹ j b * r a b k l

def swapped (r : T4 4) : T4 4 := fun i j k l => r k l i j

def contract (u v : T4 4) : ℝ := ∑ i, ∑ j, ∑ k, ∑ l, u i j k l * v k l i j

def k (g : Mat 4 4) (r : T4 4) : ℝ :=
  contract (raise g r) (raise g (swapped r))

end Curvature

namespace Lor

variable {M : Mfd 4} (g : Lor M)

def kretsch (x : M) : ℝ := Curvature.k (g.mat x) (M.riemann g.mat x)

end Lor

end

section

variable {N : Mfd 4}

def Lor.Seen (g : Lor N) (M : Set N) (x : N) : Prop :=
  ∃ p : Tangent N, g.Chron M x p.base ∧ g.IsCausal p ∧ p.vec ≠ 0 ∧
    g.normSq p = 0 ∧ Ici 0 ⊆ g.life M p

end

namespace Cau.Plus

open scoped ContDiff Topology
open scoped Matrix Matrix.Norms.Elementwise
variable {N X : Mfd 4}

def Light (g : Lor N) (p : Tangent N) : Prop :=
  g.IsCausal p ∧ g.normSq p = 0 ∧ p.vec ≠ 0

end Cau.Plus

namespace Lor

open scoped ContDiff Topology
variable {N : Mfd 4} (g : Lor N)

def depend (P A : Set N) : Set N :=
  {x ∈ P | ∀ p, g.Line P p → x ∈ range p → ∃ t, p t ∈ A}

def futureDepend (P A : Set N) : Set N :=
  {x ∈ P | ∀ p, g.reverse.Ray P p → p 0 = x → ∃ t : ℝ, 0 ≤ t ∧ p t ∈ A}

def horizon (P A : Set N) : Set N :=
  (P ∩ closure (g.futureDepend P A)) \ g.chronPast P (g.futureDepend P A)

end Lor

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

namespace OAI.MathematicalPhysics.VacuumCollapse.CosmicCensorship

open SmoothBranching Set Filter Topology
open scoped ContDiff

variable {N : Mfd 4}

/-- An intrinsic test of incompleteness. Along every future-complete light ray,
transverse light rays launched with parallel initial velocities eventually
have finite remaining affine length, with a finite limit. -/
def FiniteArrival (g : Lor N) (M : Set N) : Prop :=
  ∀ p, Cau.Plus.Light g p → Ici 0 ⊆ g.life M p →
  ∀ W : ℝ → V 4, Cau.Plus.Light g ⟨p.base, W 0⟩ → bil (g.mat p.base) p.vec (W 0) < 0 →
    N.ParallelOn g.mat (g.pos M p) W (Ici 0) →
    let w : ℝ → Tangent N := fun t => ⟨g.pos M p t, W t⟩
    (∀ᶠ t in atTop, BddAbove (g.life M (w t))) ∧
      ∃ L : ℝ, Tendsto (fun t => sSup (g.life M (w t))) atTop (𝓝 L)

/-- A causal geodesic ending in finite parameter with unbounded curvature.
The two normalizations give a null ray and a unit timelike geodesic. -/
def Singular (g : Lor N) (M : Set N) (massive : Bool) : Prop :=
  ∃ a < (0 : ℝ), ∃ γ : ℝ → Tangent N,
    g.GeoOn γ (Ioo a 0) ∧
    (∀ t ∈ Ioo a 0, (γ t).base ∈ M ∧ g.IsCausal (γ t) ∧ (γ t).vec ≠ 0 ∧
      g.normSq (γ t) = if massive then -1 else 0) ∧
    ∀ K : ℝ, ∃ᶠ t in 𝓝[<] (0 : ℝ), K < t ^ 2 * |g.kretsch (γ t).base|

/-- The same metric extends smoothly through a nonempty future Cauchy
horizon. The original spacetime is exactly the domain of dependence. -/
def SmoothExtension (g : Lor N) (M : Set N) (σ : V 3 → N) : Prop :=
  ∃ S, M ⊂ S ∧ g.Vacuum ∞ S ∧ g.StronglyCausal S ∧ g.PastSet S M ∧
    g.depend S (range σ) = M ∧
    g.horizon S (range σ) = S ∩ frontier M ∧ (S ∩ frontier M).Nonempty

/-- Joint failure of weak and strong cosmic censorship on a nonempty open
set of smooth asymptotically flat vacuum data. Every event can signal a
future-complete null ray, including events arbitrarily near the singularities.
The same maximal globally hyperbolic development admits a smooth extension. -/
theorem cosmicCensorship :
    ∀ᶠ j : ℕ in atTop, ∃ u, WideOpen j u ∧ u.Nonempty ∧
      ∀ d ∈ u, HasDev (fun _ g M σ =>
        g.PastComplete M ∧ (∀ x ∈ M, g.Seen M x) ∧ FiniteArrival g M ∧
        (∀ massive, Singular g M massive) ∧ SmoothExtension g M σ) d := by
  sorry

end OAI.MathematicalPhysics.VacuumCollapse.CosmicCensorship

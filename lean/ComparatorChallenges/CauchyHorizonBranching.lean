module

public import Mathlib

/-!
# Branching across smooth and creased vacuum Cauchy horizons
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

structure IsChart (k : ℕ∞ω) (e : OpenPartialHomeomorph M (V m)) : Prop where
  cdOn : CdOn M (flat m) k e e.source
  symm_cdOn : CdOn (flat m) M k e.symm e.target

def vprod (m n : ℕ) : (V m × V n) ≃L[ℝ] V (m + n) :=
  (ContinuousLinearEquiv.sumPiEquivProdPi ℝ _ _ (fun _ => ℝ)).symm.trans
    (ContinuousLinearEquiv.piCongrLeft ℝ (fun _ => ℝ) finSumFinEquiv)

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

def pds (l : List ι) (f : (ι → ℝ) → F) : (ι → ℝ) → F :=
  List.rec (motive := fun _ => (ι → ℝ) → F) f (fun i _ => pd i) l

def jacmat (f : (ι → ℝ) → (κ → ℝ)) (x : ι → ℝ) : Matrix κ ι ℝ :=
  Matrix.of fun j i => pd i f x j

variable {n : ℕ}

def tx (t : ℝ) (x : Fin n → ℝ) : Fin (n + 1) → ℝ := Fin.cons t x

def sp (z : Fin (n + 1) → ℝ) : Fin n → ℝ := fun i => z i.succ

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

def eta (n : ℕ) : Mat n n :=
  Matrix.diagonal fun i => if i.val = 0 then -1 else 1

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

structure Sliced [NeZero n] (g : Mat n n) : Prop extends Lorentz g where
  inv_neg : g⁻¹ 0 0 < 0

end

section

section

open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
variable {m n : ℕ}

abbrev T3 (n : ℕ) := Fin n → Fin n → Fin n → ℝ

abbrev T4 (n : ℕ) := Fin n → Fin n → Fin n → Fin n → ℝ

def eval4 (r : T4 n) (a b c d : V n) : ℝ :=
  ∑ i, ∑ j, ∑ k, ∑ l, r i j k l * a i * b j * c k * d l

namespace Coord

def pullback (f : V m → V n) (g : V n → Mat n n) (x : V m) : Mat m m :=
  pull (g (f x)) (jacmat f x)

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

def riemannApply (g : M → Mat n n) (x : M) (a b c d : V n) : ℝ :=
  eval4 (M.riemann g x) a b c d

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

def dir (x : V n) := (rad x)⁻¹ • x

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

structure Region where
  M : Mfd 4
  g : Lor M
  U : Set M

namespace Region

variable (X Y : Region)

abbrev IsoEmb (k : ℕ∞ω) (f : X.M → Y.M) : Prop := X.g.IsoEmb Y.g k X.U Y.U f

end Region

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

namespace Region

variable (X : Region)

abbrev Vacuum (k : ℕ∞ω) : Prop := X.g.Vacuum k X.U

end Region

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

section Change

structure SameCones (g h : Lor M) : Prop where
  time : g.time = h.time
  causal : g.causal = h.causal

end Change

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
variable {m n : ℕ}

structure Tangent (M : Mfd m) where
  base : M
  vec : V m

def Tangent.coord (M : Mfd m) (e : M → V m) (p : Tangent M) : V m :=
  jac M (flat m) e p.base *ᵥ p.vec

def tangentMap (M : Mfd m) (N : Mfd n) (f : M → N) (p : Tangent M) : Tangent N :=
  ⟨f p.base, jac M N f p.base *ᵥ p.vec⟩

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

abbrev Time (p : Tangent M) : Prop := g.time p.base p.vec

abbrev IsCausal (p : Tangent M) : Prop := g.causal p.base p.vec

abbrev normSq (p : Tangent M) : ℝ := bil (g.mat p.base) p.vec p.vec

def UnitTime (p : Tangent M) : Prop := g.Time p ∧ g.normSq p = -1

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

def epsilon : T4 4 := fun i j k l =>
  ((1 : Mat 4 4).submatrix ![i, j, k, l] id).det

def dual (g : Mat 4 4) (r : T4 4) : T4 4 := fun i j k l =>
  (-(Real.sqrt |g.det|)⁻¹ / 2) * ∑ a, ∑ b, epsilon i j a b * r a b k l

def swapped (r : T4 4) : T4 4 := fun i j k l => r k l i j

def contract (u v : T4 4) : ℝ := ∑ i, ∑ j, ∑ k, ∑ l, u i j k l * v k l i j

def k (g : Mat 4 4) (r : T4 4) : ℝ :=
  contract (raise g r) (raise g (swapped r))

def p (g : Mat 4 4) (r : T4 4) : ℝ :=
  contract (dual g r) (raise g (swapped r))

end Curvature

namespace Coord

variable (g : V 4 → Mat 4 4)

def K (x : V 4) : ℝ := Curvature.k (g x) (riemann g x)
def P (x : V 4) : ℝ := Curvature.p (g x) (riemann g x)

end Coord

namespace Emitter

def phase (z : ℂ) : ℂ := z / ‖z‖

def Spins (f : ℝ → ℂ) (a : ℝ) : Prop :=
  ∀ b < (0 : ℝ), ∀ B > (0 : ℝ), ∃ u v, a < u ∧ b < u ∧ u < v ∧ v < 0 ∧
    (∀ t ∈ Icc u v, B < t ^ 2 * ‖f t‖) ∧
    ∀ z : ℂ, ‖z‖ = 1 → ∃ t ∈ Icc u v, phase (f t) = z

end Emitter

namespace Lor

variable {M : Mfd 4} (g : Lor M)

def kretsch (x : M) : ℝ := Curvature.k (g.mat x) (M.riemann g.mat x)

def curvaturePair (e : OpenPartialHomeomorph M (V 4)) (x : M) : ℂ :=
  ⟨Coord.K (g.inChart e).mat (e x), Coord.P (g.inChart e).mat (e x)⟩

def Winds (a : ℝ) (γ : ℝ → M) : Prop :=
  ∃ e, IsChart M 3 e ∧ MapsTo γ (Ioo a 0) e.source ∧
    ∀ z : ℂ, Emitter.Spins (fun t => g.curvaturePair e (γ t) - z) a

end Lor

end

namespace Lor

open scoped Topology Matrix
variable {M : Mfd 4}

run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}

attribute [-instance] PolynormableSpace.continuousSMul in
def IsJacobiOn (g : Lor M) (γ : ℝ → Tangent M) (J : ℝ → V 4) (I : Set ℝ) : Prop :=
  ∃ (D : Set (ℝ × ℝ)) (F : ℝ × ℝ → Tangent M),
    IsOpen D ∧
    (∀ t ∈ I, (0, t) ∈ D ∧ F (0, t) = γ t) ∧
    ContinuousOn (fun p => (F p).base) D ∧
    (∀ u, g.GeoOn (fun t => F (u, t)) {t | (u, t) ∈ D}) ∧
    ∀ e, IsChart M 2 e →
      (∀ p ∈ D, (F p).base ∈ e.source →
        ContDiffAt ℝ 1 (fun q => (e (F q).base,
          jac M (flat 4) e (F q).base *ᵥ (F q).vec)) p) ∧
      ∀ t ∈ I, (γ t).base ∈ e.source →
        HasDerivAt (fun u => e (F (u, t)).base)
          (jac M (flat 4) e (γ t).base *ᵥ J t) 0

def JacobiCollapse (g : Lor M) (massive : Bool) (a : ℝ) (γ : ℝ → Tangent M) : Prop :=
  ∀ b, a ≤ b → b < 0 → ∀ k : ℕ, (if massive then 2 else 1) ≤ k → ∀ J : Fin k → ℝ → V 4,
    (∀ i, g.IsJacobiOn γ (J i) (Ioo b 0)) →
    (∀ i t, t ∈ Ioo b 0 →
      bil (g.mat (γ t).base) (γ t).vec (J i t) = 0 ∧
      bil (g.mat (γ t).base) (J i t) (γ t).vec = 0) →
    Tendsto (fun t => (Matrix.of fun i j =>
      bil (g.mat (γ t).base) (J i t) (J j t)).det) (𝓝[<] 0) (𝓝 0)

structure IsEmitter (g : Lor M) (U : Set M) (winding massive : Bool) (a : ℝ)
    (γ : ℝ → Tangent M) : Prop where
  neg : a < 0
  geo : g.GeoOn γ (Ioo a 0)
  mem : ∀ t ∈ Ioo a 0, (γ t).base ∈ U
  causal : ∀ t ∈ Ioo a 0, g.IsCausal (γ t)
  ne : ∀ t ∈ Ioo a 0, (γ t).vec ≠ 0
  norm : ∀ t ∈ Ioo a 0, g.normSq (γ t) = if massive then -1 else 0
  jacobi : g.JacobiCollapse massive a γ
  k_fast : ∀ B : ℝ, ∃ᶠ t in 𝓝[<] (0 : ℝ), B < t ^ 2 * |g.kretsch (γ t).base|
  winds : winding → g.Winds a (fun t => (γ t).base)

end Lor

section

open Set TopologicalSpace
open scoped ContDiff
variable {n : ℕ}

run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}

namespace sph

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

namespace Lor

open scoped Matrix
variable {M : Mfd 4} (g : Lor M)

structure WeakTrap (U : Set M) (P : Mfd 2) (i : P → M) : Prop where
  nonempty : Nonempty P
  compact : IsCompact (univ : Set P)
  reg : Reg P 2
  cd : Cd P M 2 i
  mem : ∀ p, i p ∈ U
  spacelike : ∀ p, (g.first P i p).PosDef
  trap : ∀ p k, g.causal (i p) k → k ≠ 0 → bil (g.mat (i p)) k k = 0 →
    (∀ v, bil (g.mat (i p)) k (jac P M i p *ᵥ v) = 0) →
    ((g.first P i p)⁻¹ * g.second P i p k).trace ≤ 0

def NoWeakTrap (U : Set M) : Prop :=
  ¬ ∃ P i, g.WeakTrap U P i

end Lor

section

variable {N : Mfd 4}

def Lor.Visible (h : Lor N) (M B : Set N) (x : N) : Prop :=
  ∃ q ∈ B \ M, h.Chron B x q

end

section

open Set MeasureTheory Filter Topology
open scoped Matrix

abbrev Initial := V 3 × V 3

structure Typical (S : Set Initial) : Prop where
  isOpen : IsOpen S
  full : volume Sᶜ = 0

def Cone.unitLift (c : Cone 4) (A : Mat 4 3) (p : V 3) : V 4 :=
  A *ᵥ p + Real.sqrt (1 + bil (SmoothBranching.pull c.g A) p p) • c.normal A

namespace Lor

variable {N : Mfd 4} (g : Lor N)

def launch (σ : V 3 → N) (l : Initial) : Tangent N :=
  ⟨σ l.1, (g.cone (σ l.1)).unitLift (jac (flat 3) N σ l.1) l.2⟩

def endTime (M : Set N) (σ : V 3 → N) (l : Initial) : ℝ :=
  sSup (g.life M (g.launch σ l))

structure Cross (P M H : Set N) (σ : V 3 → N) (l : Initial) (t : ℝ) : Prop where
  pos : 0 < t
  lives : g.Lives P (g.launch σ l) t
  before : ∀ s ∈ Ico 0 t, g.pos P (g.launch σ l) s ∈ M
  outside : g.pos P (g.launch σ l) t ∉ M
  atH : g.pos P (g.launch σ l) t ∈ H

def crossings (P M H : Set N) (σ : V 3 → N) : Set Initial :=
  {l | ∃ t, g.Cross P M H σ l t}

structure ObserverExit (P M H : Set N) (σ : V 3 → N) : Prop where
  finite : ∀ l, BddAbove (g.life M (g.launch σ l))
  typical : Typical (g.crossings P M H σ)

end Lor

end

section

variable {N : Mfd 4}

def Lor.Seen (g : Lor N) (M : Set N) (x : N) : Prop :=
  ∃ p : Tangent N, g.Chron M x p.base ∧ g.IsCausal p ∧ p.vec ≠ 0 ∧
    g.normSq p = 0 ∧ Ici 0 ⊆ g.life M p

end

run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}

/-! ## Conformal completion at future null infinity -/

namespace Cau.Plus

open scoped ContDiff Topology
open scoped Matrix Matrix.Norms.Elementwise
variable {N X : Mfd 4}

def Light (g : Lor N) (p : Tangent N) : Prop :=
  g.IsCausal p ∧ g.normSq p = 0 ∧ p.vec ≠ 0

structure Collar (X : Mfd 4) where
  g : Lor X
  h : Lor X
  Ω : X → ℝ
  P : Set X
  D : Set X

namespace Collar

variable (c : Collar X)

def normal (x : X) : V 4 := (c.h.mat x)⁻¹ *ᵥ jac X line c.Ω x 0

structure Chart (x : X) (e : OpenPartialHomeomorph X (V 4)) : Prop where
  source : x ∈ e.source
  chart : IsChart X 2 e
  side : ∀ᶠ z in 𝓝 x, (z ∈ c.D ↔ 0 ≤ e z 0) ∧ (z ∈ c.P ↔ 0 < e z 0)
  ratio : ∃ f : X → ℝ, 0 < f x ∧ CdAt X line 1 f x ∧
    ∀ᶠ z in 𝓝 x, c.Ω z = e z 0 * f z
  trace : ContDiffWithinAt ℝ 1 (c.h.inChart e).mat {z | z 0 = 0} (e x)
  bound : ∃ C, ∀ᶠ z in 𝓝 (e x), 0 < z 0 →
    ∀ v, √(z 0) * ‖fderiv ℝ (c.h.inChart e).mat z v‖ ≤ C * ‖v‖

structure Good : Prop where
  atlas : Reg X 3
  regular : c.g.Regular 2 c.P
  regular_h : c.h.Regular 2 c.P
  continuous : c.h.GoodOn c.D
  subset : c.P ⊆ c.D
  cd : ∀ x ∈ c.D, CdAt X line 2 c.Ω x
  pos : ∀ x ∈ c.P, 0 < c.Ω x
  conformal : ∀ x ∈ c.P, c.h.mat x = c.Ω x ^ 2 • c.g.mat x
  same : c.g.SameCones c.h
  future : ∀ x ∈ c.D \ c.P, Light c.h ⟨x, c.normal x⟩
  chart : ∀ x ∈ c.D \ c.P, ∃ e, c.Chart x e

end Collar

end Cau.Plus

namespace Lor

open scoped ContDiff Matrix
variable {N : Mfd 4}

run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}

def Panels (g : Lor N) (M H : Set N) : Prop :=
  ∀ x ∈ H, ∃ (f : N → ℝ) (U : Set N), IsOpen U ∧ x ∈ U ∧ CdOn N line ∞ f U ∧
    ∀ y ∈ U, (y ∈ M ↔ f y < 0) ∧ (y ∈ H ↔ f y = 0) ∧
      (f y = 0 → ∃ k : V 4, k ≠ 0 ∧ g.causal y k ∧ bil (g.mat y) k k = 0 ∧
        jac N line f y 0 = -(g.mat y *ᵥ k))

end Lor

namespace Lor

open scoped ContDiff Topology
variable {N : Mfd 4} (g : Lor N)

def depend (P A : Set N) : Set N :=
  {x ∈ P | ∀ p, g.Line P p → x ∈ range p → ∃ t, p t ∈ A}

def futureDepend (P A : Set N) : Set N :=
  {x ∈ P | ∀ p, g.reverse.Ray P p → p 0 = x → ∃ t : ℝ, 0 ≤ t ∧ p t ∈ A}

def horizon (P A : Set N) : Set N :=
  (P ∩ closure (g.futureDepend P A)) \ g.chronPast P (g.futureDepend P A)

structure Passage (k : ℕ∞ω) (M : Set N) (σ : V 3 → N) (P H : Set N) : Prop where
  vacuum : g.Vacuum k P
  strong : g.StronglyCausal P
  subset : M ⊆ P
  past : g.PastSet P M
  frontier_eq : P ∩ frontier M = H
  nonempty : H.Nonempty
  observers : g.ObserverExit P M H σ
  acausal : g.Acausal P (range σ)
  depend_eq : g.depend P (range σ) = M
  horizon_eq : g.horizon P (range σ) = H

def Light (M : Set N) (x y : N) : Prop :=
  ∃ (p : Tangent N) (t : ℝ),
    p.base = x ∧ p.vec ≠ 0 ∧ g.IsCausal p ∧ g.normSq p = 0 ∧
      0 < t ∧ g.Lives M p t ∧ g.pos M p t = y

def Receives (M : Set N) (σ : V 3 → N)
    (γ : ℝ → Tangent N) (l : Initial) (T : ℝ) : Prop :=
  let p := g.launch σ l
  (∀ t ∈ Ico 0 T, g.Lives M p t) ∧
  ∀ s ∈ Ico 0 T, ∀ᶠ t in 𝓝[<] 0, ∃ u, s < u ∧
    IsLeast {v ∈ Ico 0 T | g.Causal M (γ t).base (g.pos M p v)} u ∧
    g.Light M (γ t).base (g.pos M p u)

end Lor

/-! ## Conformal comparison of extensions and tidal readings -/

namespace Future

open scoped ContDiff

structure Conformal (M N : Mfd 4) (g : M → Mat 4 4) (h : N → Mat 4 4)
    (U : Set M) (V : Set N) (f : M → N) : Prop where
  isOpen : IsOpen U
  cd : CdOn M N ∞ f U
  mapsTo : MapsTo f U V
  det : ∀ x ∈ U, (jac M N f x).det ≠ 0
  pull : ∀ x ∈ U, ∃ c : ℝ, 0 < c ∧ pull (h (f x)) (jac M N f x) = c ^ 2 • g x

def Immerses (X : Region) (N : Mfd 4) (h : N → Mat 4 4) (V : Set N) : Prop :=
  ∃ f, Conformal X.M N X.g.mat h X.U V f

def Mutual (X Y : Region) : Prop :=
  Immerses X Y.M Y.g.mat Y.U ∧ Immerses Y X.M X.g.mat X.U

end Future

section

open scoped ContDiff

def Region.IsMaximal (X : Region) : Prop :=
  ∀ Y : Region, Y.Vacuum ∞ → ∀ f, X.IsoEmb Y ∞ f → SurjOn f X.U Y.U

end

section

open scoped ContDiff Topology
variable {N : Mfd 4}

namespace Future

def Rest (g : Lor N) (p : Tangent N) (v : V 4) : Prop :=
  bil (g.mat p.base) p.vec v = 0 ∧ bil (g.mat p.base) v v = 1

def Axis (X : Region) (p : Tangent X.M) (e : ℝ → V 4) : Prop :=
  X.M.ParallelOn X.g.mat (X.g.pos X.U p) e (X.g.life X.U p) ∧
    ∀ t ∈ X.g.life X.U p, Rest X.g (X.g.flow X.U p t) (e t)

def reading (X : Region) (p : Tangent X.M) (e : ℝ → V 4) (t : ℝ) : ℝ :=
  let v := X.g.flow X.U p t
  X.M.riemannApply X.g.mat v.base v.vec (e t) v.vec (e t)

structure Crossing (g : Lor N) (M : Set N) (p : Tangent N) (T δ : ℝ)
    (X : Region) (mark : N → X.M) (q : Tangent X.M) : Prop where
  lives : Icc 0 (T + δ) ⊆ X.g.life X.U q
  unit : ∀ t ∈ X.g.life X.U q, X.g.UnitTime (X.g.flow X.U q t)
  before : ∀ t ∈ Ico 0 T, X.g.flow X.U q t = tangentMap N X.M mark (g.flow M p t)
  exit : X.g.pos X.U q T ∉ mark '' M
  panel : ∃ H ⊆ X.U, X.g.Panels (mark '' M) H ∧ X.g.pos X.U q T ∈ H
  after : ∀ t ∈ Ioc T (T + δ), X.g.pos X.U q t ∉ closure (mark '' M)
  axis : ∃ e, Axis X q e
  through : ∀ t ∈ X.g.life X.U q, ∀ v, Rest X.g (X.g.flow X.U q t) v →
    ∃ e, Axis X q e ∧ e t = v

end Future

end

section

open Set Filter MeasureTheory
open Topology
open scoped ContDiff Matrix Matrix.Norms.Elementwise
variable {N : Mfd 4}

def Lor.haul (g : Lor N) (U : Set N) (p : Tangent N) : ℝ → Mat 4 4 :=
  Classical.epsilon fun b =>
    b 0 = 1 ∧ ∀ a, N.ParallelOn g.mat (g.pos U p) (fun t => b t *ᵥ a) (g.life U p)

namespace Future

def Tetrad (g : Lor N) (p : Tangent N) (b : Mat 4 4) : Prop :=
  pull (g.mat p.base) b = eta 4 ∧ b.col 0 = p.vec

structure Carriage (g : Lor N) (U : Set N) (p : Tangent N) : Prop where
  init : g.haul U p 0 = 1
  parallel (v) : N.ParallelOn g.mat (g.pos U p) (fun t => g.haul U p t *ᵥ v) (g.life U p)
  frame {b} : Tetrad g p b → ∀ t ∈ g.life U p, Tetrad g (g.flow U p t) (g.haul U p t * b)
  rest {v} : Rest g p v → Axis ⟨N, g, U⟩ p (fun t => g.haul U p t *ᵥ v)
  unique {v} : N.ParallelOn g.mat (g.pos U p) v (g.life U p) →
    ∀ t ∈ g.life U p, v t = g.haul U p t *ᵥ v 0

def tide (X : Region) (p : Tangent X.M) (v : V 4) : ℝ → ℝ :=
  reading X p (fun t => X.g.haul X.U p t *ᵥ v)

end Future

end

run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}

/-! ## Incoming gravitational radiation -/

namespace NP

-- Lean reuses the index proof from cone in scri and inside.
def cone : Set (V 4) := {z | rad (sp z) ≤ z 0}

def topTime : ℝ := 1 / 4

def scri : Set (V 4) := {z | rad (sp z) = z 0 ∧ z 0 < topTime}

def inside : Set (V 4) := {z | rad (sp z) < z 0 ∧ z 0 < topTime}

def cyl : Set (V 4) := {p | rad (sp p) = 1}

def q (p : V 4) : Mat 3 3 := 1 - Matrix.vecMulVec (sp p) (sp p)

def ea (i : Fin 3) (p : V 4) : V 4 := tx 0 (fun j => q p j i)

def da {F : Type*} [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
    (i : Fin 3) (f : V 4 → F) (p : V 4) : F :=
  fderiv ℝ f p (ea i p)

end NP

section

open Set Filter NP
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise

run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}

abbrev News := V 4 → Mat 3 3

namespace News

structure AngularAt (f : News) (p : V 4) : Prop where
  cd : ContDiffAt ℝ ∞ f p
  symm : (f p).IsSymm
  tangent : f p *ᵥ sp p = 0
  trace : (f p).trace = 0

def Angular (f : News) : Prop := ∀ p ∈ cyl, AngularAt f p

structure Smooth (f : News) : Prop where
  angular : Angular f
  degree : ∀ p, f p = f (tx (p 0) (dir (sp p)))
  zero : ∀ u, f (tx u 0) = 0

def Control (k : ℕ) (w : ℝ) (f : News) (c : ℝ) : Prop :=
  ∀ l : List (Fin 4), l.length ≤ k → ∀ p ∈ cyl,
    ‖pds l f p‖ * (1 + |p 0|) ^ (w + l.count 0) ≤ c

structure Schwartz (f : News) : Prop extends Smooth f where
  rapid : ∀ k w, ∃ c, Control k w f c

def CompactTime (f : News) : Prop :=
  ∃ R : ℝ, ∀ p, R ≤ |p 0| → f p = 0

structure OpenAtOrder (k : ℕ) (s : Set News) : Prop where
  schwartz : ∀ f ∈ s, Schwartz f
  contains : ∀ f ∈ s, ∃ ε > 0, ∀ g, Schwartz g → Control k 3.9 (g - f) ε → g ∈ s

def PulseDense (s : Set News) : Prop :=
  ∀ f ∈ s, ∃ p : ℕ → News, (∀ n, p n ∈ s ∧ CompactTime (p n)) ∧
    ∀ k w ε, 0 < ε → ∀ᶠ n in atTop, Control k w (p n - f) ε

def sky : Set (V 3) := {x | rad x = 1}

def SkyDiffeo (ψ : V 3 → V 3) : Prop :=
  MapsTo ψ sky sky ∧ (∀ n ∈ sky, ContDiffAt ℝ ∞ ψ n) ∧
    ∃ χ, MapsTo χ sky sky ∧ (∀ n ∈ sky, ContDiffAt ℝ ∞ χ n) ∧
      LeftInvOn χ ψ sky ∧ LeftInvOn ψ χ sky

structure Parametrizes (z : V 4 → V 4) : Prop where
  cd : ∀ p ∈ cyl, ContDiffAt ℝ ∞ z p
  bij : BijOn z cyl (scri \ {0})
  angle : ∃ ψ, SkyDiffeo ψ ∧ ∀ p ∈ cyl, sp (z p) = z p 0 • ψ (sp p)
  decreasing : ∀ p ∈ cyl, pd 0 z p 0 < 0

def d₂ (g : V 4 → Mat 4 4) (z : V 4 → V 4) (i j : Fin 3) (p : V 4) : V 4 :=
  da i (da j z) p + Coord.christApply g (z p) (da i z p) (da j z p)

structure RoundAt (g : V 4 → Mat 4 4) (Ω : V 4 → ℝ) (z : V 4 → V 4)
    (w : V 4 → ℝ) (v : V 4 → V 4) (p : V 4) : Prop where
  positive : 0 < w p
  cdW : ContDiffAt ℝ ∞ w p
  cdV : ContDiffAt ℝ ∞ v p
  cut : ∀ i j, w p ^ 2 * bil (g (z p)) (da i z p) (da j z p) = q p i j
  gradient : ∀ x,
    fderiv ℝ Ω (z p) x = w p * bil (g (z p)) (pd 0 z p) x
  null : bil (g (z p)) (v p) (v p) = 0
  normal : ∀ i, bil (g (z p)) (v p) (da i z p) = 0
  transverse : w p ^ 2 * bil (g (z p)) (v p) (pd 0 z p) = 1

def Round (g : V 4 → Mat 4 4) (Ω : V 4 → ℝ) (z : V 4 → V 4)
    (w : V 4 → ℝ) (v : V 4 → V 4) : Prop :=
  ∀ p ∈ cyl, RoundAt g Ω z w v p

def ShearAt (g : V 4 → Mat 4 4) (z : V 4 → V 4)
    (w : V 4 → ℝ) (v : V 4 → V 4) (σ : News) (p : V 4) : Prop :=
  AngularAt σ p ∧ ∃ a : ℝ, ∀ i j,
    σ p i j + w p ^ 2 * bil (g (z p)) (v p) (d₂ g z i j p) = a * q p i j

def Shear (g : V 4 → Mat 4 4) (z : V 4 → V 4)
    (w : V 4 → ℝ) (v : V 4 → V 4) (σ : News) : Prop :=
  ∀ p ∈ cyl, ShearAt g z w v σ p

def Primitive (σ f : News) : Prop :=
  (∀ n ∈ sky, Tendsto (fun u => σ (tx u n)) atTop (𝓝 0)) ∧
    ∀ p ∈ cyl, f p = (-2 : ℝ) • pd 0 σ p

structure Collar where
  U : Set (V 4)
  g : V 4 → Mat 4 4
  Ω : V 4 → ℝ
  z : V 4 → V 4

namespace Collar

variable (X : Collar)

def body : Set (V 4) := X.U ∩ inside

def physical : V 4 → Mat 4 4 := fun x => ((X.Ω x)⁻¹ ^ 2) • X.g x

def lor : Lor (flat 4) := ⟨fun x => Cone.ofSlice (X.physical x)⟩

structure Valid (f : News) : Prop where
  isOpen : IsOpen X.U
  sub : scri ⊆ X.U
  cdG : ContDiffOn ℝ ∞ X.g X.U
  sliced : ∀ x ∈ X.U, Sliced (X.g x)
  cdΩ : ContDiffOn ℝ ∞ X.Ω X.U
  positive : ∀ x ∈ X.body, 0 < X.Ω x
  zero : ∀ x ∈ scri, X.Ω x = 0
  flat : X.g 0 = eta 4
  critical : fderiv ℝ X.Ω 0 = 0
  hessian : ∃ c : ℝ, c < 0 ∧ ∀ i j : Fin 4, pd i (pd j X.Ω) 0 = c * eta 4 i j
  vacuum : ∀ x ∈ X.body, Coord.ricci X.physical x = 0
  parametrizes : Parametrizes X.z
  mark : ∃ w v σ, Round X.g X.Ω X.z w v ∧ Shear X.g X.z w v σ ∧ Primitive σ f

structure Identifies (Y : Collar) (U : Set (V 4)) (φ : V 4 → V 4) (a : V 4 → ℝ) :
    Prop where
  isOpen : IsOpen U
  sub : scri ⊆ U
  cd : ContDiffOn ℝ ∞ φ U
  cdA : ContDiffOn ℝ ∞ a U
  positive : ∀ x ∈ U, 0 < a x
  tip : φ 0 = 0
  mark : ∀ p ∈ cyl, φ (X.z p) = Y.z p
  inside : MapsTo φ (U ∩ X.body) Y.body
  conformal : ∀ x ∈ U ∩ (scri ∪ X.body), Coord.pullback φ Y.g x = a x ^ 2 • X.g x
  scale : ∀ x ∈ U ∩ (scri ∪ X.body), Y.Ω (φ x) = a x * X.Ω x

def EarlyMinkowski : Prop :=
  ∃ (U : Set (V 4)) (φ : V 4 → V 4) (a : V 4 → ℝ),
    IsOpen U ∧ 0 ∈ U ∧ ContDiffOn ℝ ∞ φ U ∧ ContDiffOn ℝ ∞ a U ∧
    0 < a 0 ∧ φ 0 = 0 ∧
    (∀ x ∈ U ∩ inside, φ x ∈ X.body ∧
      Coord.pullback φ X.g x = a x ^ 2 • eta 4 ∧
      X.Ω (φ x) = a x * ((x 0 ^ 2 - rad (sp x) ^ 2) / 2)) ∧
    (∀ᶠ u : ℝ in atTop, ∀ n ∈ sky,
      φ (tx u⁻¹ (u⁻¹ • n)) = X.z (tx u n))

end Collar

variable {N N' : Mfd 4}

structure Retarded (g : Lor N) (M : Set N) (X : Collar) (e : V 4 → N) (f : News) :
    Prop where
  vacuum : g.Vacuum ∞ M
  collar : X.Valid f
  iso : X.lor.IsoEmb g ∞ X.body M e
  separated : ∀ x ∈ scri, ∀ y ∈ M,
    (x, y) ∉ closure ((fun z => (z, e z)) '' X.body)
  past : ∀ p, g.Line M p → ∃ x ∈ scri, ∃ z : ℝ → V 4,
    Tendsto z atBot (𝓝 x) ∧ (∀ᶠ t in atBot, z t ∈ X.body ∧ e (z t) = p t)

def MarkedEmbedding (g : Lor N) (M : Set N) (X : Collar) (e : V 4 → N)
    (g' : Lor N') (M' : Set N') (Y : Collar) (e' : V 4 → N') (F : N → N') : Prop :=
  g.IsoEmb g' ∞ M M' F ∧
    ∃ U φ a, X.Identifies Y U φ a ∧
      ∀ x ∈ U ∩ X.body, F (e x) = e' (φ x)

def Universal (g : Lor N) (M : Set N) (X : Collar) (e : V 4 → N) (f : News) : Prop :=
  Retarded g M X e f ∧
    ∀ (N' : Mfd 4) (g' : Lor N') (M' : Set N') (Y : Collar) (e' : V 4 → N'),
      Retarded g' M' Y e' f →
      ∃ F, MarkedEmbedding g' M' Y e' g M X e F ∧
        ∀ H, MarkedEmbedding g' M' Y e' g M X e H → EqOn H F M'

end News

def Lor.Retarded {N : Mfd 4} (g : Lor N) (M : Set N) (f : News) : Prop :=
  ∃ X e, News.Universal g M X e f ∧ (News.CompactTime f → X.EarlyMinkowski)

end

namespace News

open Set Filter MeasureTheory NP
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise

def memory (f : News) (n : V 3) : Mat 3 3 := ∫ t, f (tx t n)

namespace Power

def sq (A : Mat 3 3) : ℝ := ∑ i, ∑ j, A i j ^ 2

def power (f : News) (p : V 4) : ℝ := sq (f p)

abbrev HilbertCube := ℕ → Set.Icc (0:ℝ) 1

end Power

end News

section

open MeasureTheory Set Filter
open scoped ENNReal Topology

def roundArea (n : ℕ) : Measure (V n) :=
  (n : ℝ≥0∞) • ((volume.restrict (rad ⁻¹' Iio 1)).map dir)

end

section

open scoped ContDiff Topology Matrix Matrix.Norms.Elementwise

namespace Data

run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}

def admEnergy (d : Data) (x : V 3) : V 3 :=
  fun i => ∑ j, (pd j d.h x i j - pd i d.h x j j)

def admMom (d : Data) (x : V 3) : Mat 3 3 :=
  (d.k x).trace • 1 - d.k x

def admFlux (d : Data) (R : ℝ) : V 4 :=
  tx (R^2 / (16 * Real.pi) * ∫ n, d.admEnergy (R • n) ⬝ᵥ n ∂roundArea 3)
    ((R^2 / (8 * Real.pi)) • ∫ n, d.admMom (R • n) *ᵥ n ∂roundArea 3)

def HasADM (d : Data) (P : V 4) : Prop :=
  Tendsto d.admFlux atTop (𝓝 P)

end Data

end

section

open scoped ContDiff
variable {N : Mfd 4}

open scoped Mfd

namespace Lor

variable {g : Lor N} {H : Set N} {x : N} {v : V 4}

structure Incoming (g : Lor N) (H : Set N) (x : N) (v : V 4) : Prop where
  causal : g.causal x v
  null : bil (g.mat x) v v = 0
  ne : v ≠ 0
  seg : ∃ γ : ℝ → Tangent N, ∃ t > (0 : ℝ),
    g.GeoOn γ (Icc 0 t) ∧ γ t = ⟨x, v⟩ ∧ ∀ s ∈ Icc 0 t, (γ s).base ∈ H

def CreaseAt (g : Lor N) (H : Set N) (x : N) : Prop :=
  ∃ v w, g.Incoming H x v ∧ g.Incoming H x w ∧ ¬ SameRay ℝ v w

end Lor

end

open scoped ContDiff in
def NewsConclusion (u : Set Data) : Prop :=
  ∃ (k : ℕ) (s : Set News), s.Nonempty ∧ News.OpenAtOrder k s ∧ News.PulseDense s ∧
    ∀ f ∈ s, ∃ d ∈ u, ∀ ⦃N : Mfd 4⦄ ⦃g : Lor N⦄ ⦃M : Set N⦄ ⦃σ : V 3 → N⦄,
      g.MG M σ → g.data σ = d → g.Retarded M f

namespace Future

open scoped ContDiff
variable {N : Mfd 4}

def Observation (g : Lor N) (M : Set N) (p : Tangent N)
    (X : (ℕ → Bool) → Region) (mark : ∀ i, N → (X i).M) : Prop :=
  let T := sSup (g.life M p)
  let q i := tangentMap N (X i).M (mark i) p
  0 < T ∧ Ico 0 T ⊆ g.life M p ∧ T ∉ g.life M p ∧
    ∃ δ > 0, (∀ i, Crossing g M p T δ (X i) (mark i) (q i)) ∧
      ∀ i j, i ≠ j → ∀ e e', Axis (X i) (q i) e → Axis (X j) (q j) e' →
        ∀ t ∈ Ioo T (T + δ), ∀ᶠ s in 𝓝[≠] t,
          reading (X i) (q i) e s ≠ reading (X j) (q j) e' s

end Future

namespace News.Power

open scoped ContDiff

def Similar {N N' : Mfd 4} (g : Lor N) (M : Set N) (g' : Lor N') (M' : Set N') : Prop :=
  ∃ f, BijOn f M M' ∧ CdOn N N' ∞ f M ∧
    ∃ c : ℝ, 0 < c ∧ ∀ x ∈ M, pull (g'.mat (f x)) (jac N N' f x) = c ^ 2 • g.mat x

end News.Power

namespace Last

structure Development where
  N : Mfd 4
  g : Lor N
  M : Set N
  σ : V 3 → N

end Last

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

namespace OAI.MathematicalPhysics.VacuumCollapse.CosmicCensorship

open SmoothBranching

/-! ## Inequivalent extensions and observers crossing the horizon -/

section

open scoped ContDiff Matrix Topology
open SmoothBranching.Future
variable {N : Mfd 4}

structure Branch (N : Mfd 4) where
  X : Region
  mark : N → X.M
  h : Lor N

namespace Branch

variable (b : Branch N)

structure Valid (g : Lor N) (M : Set N) (σ : V 3 → N) (E : Set N) : Prop where
  vacuum : b.X.Vacuum ∞
  maximal : b.X.IsMaximal
  embedding : g.IsoEmb b.X.g ∞ M b.X.U b.mark
  proper : b.mark '' M ≠ b.X.U
  subextension : b.h.Vacuum ∞ E
  agree : EqOn b.h.cone g.cone M
  strong : b.h.StronglyCausal E
  past : b.h.PastSet E M
  horizon : b.h.horizon E (range σ) = E ∩ frontier M
  inclusion : b.h.IsoEmb b.X.g ∞ E b.X.U b.mark

def observer (p : Tangent N) : Tangent b.X.M :=
  SmoothBranching.tangentMap N b.X.M b.mark p

def vector (p : Tangent N) (v : V 4) : V 4 :=
  jac N b.X.M b.mark p.base *ᵥ v

def record (p : Tangent N) (v : V 4) : ℝ → ℝ :=
  tide b.X (b.observer p) (b.vector p v)

structure Ride (g : Lor N) (M S E : Set N) (p : Tangent N) (T δ : ℝ) : Prop where
  passage : Crossing g M p T δ ⟨N, b.h, E⟩ id p
  point : b.h.pos E p T = g.pos S p T
  crossing : Crossing g M p T δ b.X b.mark (b.observer p)
  carriage : Carriage b.X.g b.X.U (b.observer p)
  rest : ∀ v, Rest g p v → Rest b.X.g (b.observer p) (b.vector p v)
  smooth : ∀ v, ContDiffAt ℝ ∞ (b.record p v) T

end Branch

end


open SmoothBranching.Future
open scoped ContDiff Matrix Matrix.Norms.Elementwise

section

variable {N : Mfd 4}

/-- The same observers hear both emitters and cross the same horizon points.
Matching launch axes give identical jets at exit. Even independently chosen
parallel axes distinguish the branches except at locally finite times. -/
def BranchObservation (g : Lor N) (M : Set N) (σ : V 3 → N) (S J : Set N)
    (γ : Bool → ℝ → Tangent N) (E : Set N) (b : ℝ → Branch N) (l : Initial) : Prop :=
  let p := g.launch σ l
  ∃ T δ, 0 < δ ∧
    g.Cross S M J σ l T ∧ g.endTime M σ l = T ∧ Ico 0 T ⊆ g.life M p ∧ T ∉ g.life M p ∧
    (∀ k, g.Receives M σ (γ k) l T) ∧
    (∀ i, (b i).Ride g M S E p T δ) ∧
    ∀ i j, i ≠ j →
      (∀ v, Rest g p v → ∀ n,
        iteratedDeriv n ((b i).record p v) T = iteratedDeriv n ((b j).record p v) T) ∧
      (∀ e e', Axis (b i).X ((b i).observer p) e → Axis (b j).X ((b j).observer p) e' →
        ∀ t ∈ Ioo T (T + δ), ∀ᶠ s in 𝓝[≠] t,
          reading (b i).X ((b i).observer p) e s ≠ reading (b j).X ((b j).observer p) e' s)

/-- A continuum of maximal extensions and one open full-measure observer set. -/
def ObservableBranches (g : Lor N) (M : Set N) (σ : V 3 → N) (S J : Set N)
    (γ : Bool → ℝ → Tangent N) : Prop :=
  ∃ (E : Set N) (b : ℝ → Branch N) (L : Set Initial),
    M ⊂ E ∧ E ⊆ S ∧
    (∀ i, (b i).Valid g M σ E) ∧
    (Pairwise fun i j => ¬ Mutual (b i).X (b j).X) ∧
    Typical L ∧ ∀ l ∈ L, BranchObservation g M σ S J γ E b l

end

run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}

namespace Visibility

/-! ## Round coordinates at future null infinity -/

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

abbrev SkyLabels := ℝ × sph.Points 2

def coords (p q : SkyLabels) : V 3 :=
  vprod 1 2 ((fun _ => q.1), sph.proj (sph.side p.2) q.2.1)

def uncoords (p : SkyLabels) (y : V 3) : SkyLabels :=
  let u := (vprod 1 2).symm y
  (u.1 default, spherePoint (sph.side p.2) u.2)

def cylJac (M : Mfd 4) (f : SkyLabels → M) (q : SkyLabels) : Mat 4 3 :=
  (matCL 4 3).symm (fderiv ℝ (M.chart (f q) ∘ f ∘ uncoords q) (coords q q))

def cylCdOn (M : Mfd 4) (k : ℕ∞ω) (f : SkyLabels → M) (D : Set SkyLabels) : Prop :=
  ∀ x ∈ D, ContinuousWithinAt f D x ∧
    ∀ (p : SkyLabels) (q : M), sph.denom (sph.side p.2) x.2.1 ≠ 0 →
      f x ∈ (M.chart q).source →
      ContDiffWithinAt ℝ k (M.chart q ∘ f ∘ uncoords p) (uncoords p ⁻¹' D) (coords p x)

def round (x : sph.Points 2) : Mat 2 2 :=
  let A := (matCL 3 2).symm (fderiv ℝ (sph.param (sph.side x)) (sph.proj (sph.side x) x.1))
  Aᵀ * A

variable {N : Mfd 4}

attribute [-instance] PolynormableSpace.continuousSMul in
/-- The ordinary conformal boundary has a finite last Bondi time in every
direction. The endpoint is excluded. The clock is normalized by the
conformal gradient and the unit round metric. -/
structure LastCut (g h : Lor N) (M B P D : Set N) (Ω : N → ℝ)
    (e : SkyLabels → N)
    (cut : sph.Points 2 → ℝ) (clock : SkyLabels → ℝ) : Prop where
  continuous : Continuous cut
  last : Continuous (fun θ => clock (cut θ, θ))
  time : ∀ θ, (fun u => clock (u, θ)) '' Iio (cut θ) = Iio (clock (cut θ, θ))
  sub : B ⊆ D
  good : h.GoodOn D
  cd : ∀ x ∈ D, CdAt N line 2 Ω x
  conformal : ∀ x ∈ P, h.mat x = Ω x ^ 2 • g.mat x
  defining : ∀ x ∈ D, ∀ᶠ y in 𝓝 x, (y ∈ D ↔ 0 ≤ Ω y) ∧ (y ∈ P ↔ 0 < Ω y)
  extension : ∃ top : ℝ, (∀ θ, cut θ < top) ∧
    let U := {p : SkyLabels | p.1 < top}
    e '' U = D \ P ∧ IsEmbedding (U.domRestrict e) ∧ cylCdOn N 1 e U
  exhausts : ∀ p, Cau.Plus.Light g p → Ici 0 ⊆ g.life M p →
    ∃ u θ, u ≤ cut θ ∧ Tendsto (g.pos M p) atTop (𝓝 (e (u, θ)))
  frame :
    let D := {p : SkyLabels | p.1 < cut p.2}
    (Cau.Plus.Collar.mk g h Ω M B).Good ∧
      e '' D = B \ M ∧
      ∀ p ∈ D, let J := cylJac N e p
        (∀ v w : V 3, bil (h.mat (e p)) (J *ᵥ v) (J *ᵥ w) =
          bil (round p.2) ((vprod 1 2).symm v).2 ((vprod 1 2).symm w).2) ∧
        ∃ l > 0, HasDerivAt (fun u => clock (u, p.2)) l p.1 ∧
          h.mat (e p) *ᵥ J.col 0 = l • jac N line Ω (e p) 0

attribute [-instance] PolynormableSpace.continuousSMul in
/-- Along an escaping null ray, the affine lifetimes of transverse rays
converge to the remaining Bondi time divided by the positive scale of
the limiting velocity relative to the Bondi generator. -/
def AffineLimit (g : Lor N) (M : Set N) (e : SkyLabels → N)
    (cut : sph.Points 2 → ℝ) (clock : SkyLabels → ℝ) : Prop :=
  ∀ p, Cau.Plus.Light g p → Ici 0 ⊆ g.life M p →
  ∀ W : ℝ → V 4, Cau.Plus.Light g ⟨p.base, W 0⟩ → bil (g.mat p.base) p.vec (W 0) < 0 →
    N.ParallelOn g.mat (g.pos M p) W (Ici 0) →
    let w : ℝ → Tangent N := fun t => ⟨g.pos M p t, W t⟩
    ∃ u θ, u ≤ cut θ ∧ ∃ b > (0 : ℝ), ∃ l > (0 : ℝ),
      HasDerivAt (fun s => clock (s, θ)) l u ∧
      (let q : Tangent N := ⟨e (u, θ), (b / l) • (cylJac N e (u, θ)).col 0⟩
       let coord := Tangent.coord N (N.chart q.base)
       Tendsto (Tangent.base ∘ w) atTop (𝓝 q.base) ∧
         Tendsto (coord ∘ w) atTop (𝓝 (coord q))) ∧
      (∀ᶠ t in atTop, BddAbove (g.life M (w t))) ∧
      Tendsto (fun t => sSup (g.life M (w t))) atTop (𝓝 ((clock (cut θ, θ) - clock (u, θ)) / b))

/-- H is an embedded null cylinder up to and including the final cut.
The smooth passage retains exactly the generators other than star. -/
def HorizonCylinder (r : ℕ) (h : Lor N) (H J D : Set N) (Ω : N → ℝ)
    (last : Set N) : Prop :=
  ∃ (c : SkyLabels → N) (star : sph.Points 2),
    let U := {p : SkyLabels | p.1 ≤ 1}
    let V₀ := {p : SkyLabels | p.1 < 1}
    let V₁ := {p ∈ V₀ | p.2 ≠ star}
    H = c '' V₀ ∧ J = c '' V₁ ∧ D ∩ closure H = c '' U ∧
    IsEmbedding (U.domRestrict c) ∧ cylCdOn N 1 c U ∧
    cylCdOn N r c V₀ ∧ cylCdOn N ∞ c V₁ ∧
    (∀ p ∈ U, let A := cylJac N c p
      Function.Injective A.mulVec ∧ h.causal (c p) (vel N (fun t => c (t, p.2)) p.1) ∧
      ∀ v : V 3, bil (h.mat (c p)) (vel N (fun t => c (t, p.2)) p.1) (A *ᵥ v) = 0) ∧
    range (fun θ => c (1, θ)) = last ∧
    ∀ θ, (jac N line Ω (c (1, θ)) *ᵥ vel N (fun t => c (t, θ)) 1) 0 < 0

/-- First signals from either emitter reach the entire sky by complete
light rays. Their arrival times converge uniformly to the last cut. -/
def AllDirections (g h : Lor N) (M B : Set N) (e : SkyLabels → N)
    (cut : sph.Points 2 → ℝ) (clock : SkyLabels → ℝ) (a : ℝ) (γ : ℝ → Tangent N) : Prop :=
  ∃ arrival : ℝ → sph.Points 2 → ℝ,
    (∀ t ∈ Ioo a 0, ∀ θ,
      IsLeast {u | u < cut θ ∧ h.Causal B (γ t).base (e (u, θ))} (arrival t θ) ∧
      ∃ p : Tangent N, p.base = (γ t).base ∧ Cau.Plus.Light g p ∧
        Ici 0 ⊆ g.life M p ∧ Tendsto (g.pos M p) atTop (𝓝 (e (arrival t θ, θ)))) ∧
    ∀ ε : ℝ, 0 < ε → ∀ᶠ t in 𝓝[<] (0 : ℝ),
      ∀ θ, clock (cut θ, θ) - clock (arrival t θ, θ) ∈ Ioo 0 ε

end Visibility

open Visibility

/-- The emitters wind in curvature, in particular reaching unbounded
curvature of either sign. Each can signal every point of the horizon. -/
def VisibleBranching (r : ℕ) : DevPred := fun N g M σ =>
  g.PastComplete M ∧ g.NoWeakTrap M ∧
  ∃ h B P D Ω e cut clock, LastCut g h M B P D Ω e cut clock ∧
    AffineLimit g M e cut clock ∧
    (∀ x ∈ M, h.Visible M B x ∧ g.Seen M x) ∧
    ∃ H S J, g.Passage r M σ P H ∧ g.Passage ∞ M σ S J ∧
      S ⊆ P ∧ S ∩ H = J ∧ g.Panels M J ∧
      HorizonCylinder r h H J D Ω (range (fun θ => e (cut θ, θ))) ∧
      ∃ (a : Bool → ℝ) (γ : Bool → ℝ → Tangent N),
        (∀ d, g.IsEmitter M true d (a d) (γ d) ∧
          (∀ t ∈ Ioo (a d) 0, ∀ y ∈ H, g.Chron P (γ d t).base y) ∧
          AllDirections g h M B e cut clock (a d) (γ d)) ∧
        ObservableBranches g M σ S J γ

/-- ADM four-momentum and decay of the data after mass subtraction. -/
def Asymptotics (d : Data) (m : ℝ) : Prop :=
  d.HasADM (tx m 0) ∧
  let f := fun x => d.h x - (1 + 2 * m / rad x) • 1
  ∀ j : ℕ, ∃ C R : ℝ, ∀ x, R ≤ rad x →
    rad x ^ (1.6 + (j : ℝ)) * ‖iteratedFDeriv ℝ j f x‖ ≤ C ∧
    rad x ^ (2.6 + (j : ℝ)) * ‖iteratedFDeriv ℝ j d.k x‖ ≤ C

/-- An open set of incoming gravitational radiation produces data in the same
Cauchy family. It contains a Hilbert cube of pulses with common pointwise
power, memory and positive ADM mass, and zero ADM momentum. The chosen
developments are pairwise inequivalent even up to constant rescaling. -/
def Incoming (u : Set Data) (X : Data → Last.Development) : Prop :=
  ∃ (k : ℕ) (s : Set News) (recover : News → Data),
    s.Nonempty ∧ News.OpenAtOrder k s ∧ News.PulseDense s ∧
    (∀ f ∈ s, recover f ∈ u ∧
      ∀ (N : Mfd 4) (g : Lor N) (M : Set N) (σ : V 3 → N),
        g.MG M σ → g.data σ = recover f → g.Retarded M f) ∧
    ∃ (m : ℝ) (F : News.Power.HilbertCube → News), 0 < m ∧ IsEmbedding F ∧
      (∃ R, ∀ t q, R ≤ |q 0| → F t q = 0) ∧
      (∀ t k w ε, 0 < ε → ∀ᶠ t' in 𝓝 t, News.Control k w (F t' - F t) ε) ∧
      (∀ t t', ∀ q ∈ NP.cyl, News.Power.power (F t) q = News.Power.power (F t') q) ∧
      (∀ t t', ∀ n ∈ News.sky, News.memory (F t) n = News.memory (F t') n) ∧
      (∀ t, F t ∈ s ∧ Asymptotics (recover (F t)) m) ∧
      Pairwise fun t t' =>
        let A := X (recover (F t))
        let B := X (recover (F t'))
        ¬ News.Power.Similar A.g A.M B.g B.M

/-- At each finite order r the full horizon is a null cylinder. Smooth
passage retains all but one generator. The same developments exhibit
observable branching and the quantitative last-cut law. -/
theorem fullyVisibleBranching :
    ∀ r : ℕ, r ≥ 100 → ∀ᶠ j : ℕ in atTop,
      ∃ (u : Set Data) (X : Data → Last.Development), WideOpen j u ∧ u.Nonempty ∧
        (∀ d ∈ u, let A := X d
          A.g.MG A.M A.σ ∧ A.g.data A.σ = d ∧ VisibleBranching r A.N A.g A.M A.σ) ∧
        Incoming u X := by
  sorry

end OAI.MathematicalPhysics.VacuumCollapse.CosmicCensorship

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

open Future
open scoped ContDiff

/-! ## Smooth passage through a creased horizon -/

/-- A single continuum of maximal smooth vacuum extensions, distinguished by
each observer in a common open set of full measure. No two admit conformal
immersions in both directions. -/
def Branching : DevPred := fun N g M σ =>
  ∃ (X : (ℕ → Bool) → Region) (mark : ∀ i, N → (X i).M),
    (∀ i, (X i).Vacuum ∞ ∧ (X i).IsMaximal ∧
      g.IsoEmb (X i).g ∞ M (X i).U (mark i) ∧ mark i '' M ≠ (X i).U) ∧
    Pairwise (fun i j => ¬ Mutual (X i) (X j)) ∧
    ∃ S, Typical S ∧ ∀ l ∈ S, Observation g M (g.launch σ l) X mark

/-- In this second open family the whole horizon admits smooth passage,
including a crease. The initial slice is visible, but an open black region
forms. Each singular emitter can signal every horizon point. -/
theorem branchingThroughCreases :
    ∀ᶠ j : ℕ in atTop,
      ∃ u : Set Data, WideOpen j u ∧ u.Nonempty ∧ NewsConclusion u ∧
        ∀ d ∈ u, HasDev (fun _ g M σ =>
          g.PastComplete M ∧ (∀ x ∈ range σ, g.Seen M x) ∧
          (∃ T, IsOpen T ∧ T.Nonempty ∧ T ⊆ M ∧ ∀ x ∈ T, ¬ g.Seen M x) ∧
          Branching _ g M σ ∧
          ∃ P H, g.Passage ∞ M σ P H ∧ (∃ x, g.CreaseAt H x) ∧
            ∀ b, ∃ a γ, g.IsEmitter M false b a γ ∧
              ∀ t ∈ Ioo a 0, ∀ y ∈ H, g.Chron P (γ t).base y) d := by
  sorry

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

module

public import Mathlib

/-!
# Black hole formation and concealment of a vacuum singularity
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

open Set Filter Topology

-- Match the geometric instances from the individual source modules.
attribute [-instance] LocallyConvexSpace.toPolynormableSpace CompleteLattice.toCompletePartialOrder

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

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

def jacWithin (f : M → N) (s : Set M) (x : M) : Mat n m :=
  (matCL n m).symm (fderivWithin ℝ (inCharts M N f x (f x))
    ((M.chart x).symm ⁻¹' s) (M.chart x x))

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

section

open scoped ContDiff
variable {n : ℕ}

def rad (x : V n) : ℝ := √(x ⬝ᵥ x)

def dir (x : V n) := (rad x)⁻¹ • x

end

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

open scoped ContDiff Matrix Matrix.Norms.Elementwise Topology

structure Lor (M : Mfd 4) where
  cone : M → Cone 4

namespace Lor

variable {M N : Mfd 4} (g : Lor M)

abbrev mat (x : M) : Mat 4 4 := (g.cone x).g

abbrev time (x : M) (v : V 4) := (g.cone x).time v

abbrev causal (x : M) (v : V 4) := (g.cone x).causal v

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

abbrev Regular (k : ℕ∞ω) : Prop := X.g.Regular k X.U

end Region

end

section

section

open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
variable {m n : ℕ}

abbrev T3 (n : ℕ) := Fin n → Fin n → Fin n → ℝ

abbrev T4 (n : ℕ) := Fin n → Fin n → Fin n → Fin n → ℝ

namespace Coord

def pullback (f : V m → V n) (g : V n → Mat n n) (x : V m) : Mat m m :=
  pull (g (f x)) (jacmat f x)

def christ (g : V n → Mat n n) (x : V n) : T3 n :=
  fun i j k => 2⁻¹ * ∑ l, (g x)⁻¹ i l * (pd j g x k l + pd k g x j l - pd l g x j k)

def christApply (g : V n → Mat n n) (x v w : V n) : V n :=
  fun i => ∑ j, ∑ k, christ g x i j k * v j * w k

def riemannUp (g : V n → Mat n n) (x : V n) : T4 n :=
  fun i j k l => pd k (christ g) x i l j - pd l (christ g) x i k j +
    ∑ a, (christ g x i k a * christ g x a l j - christ g x i l a * christ g x a k j)

def riemann (g : V n → Mat n n) (x : V n) : T4 n :=
  fun i j k l => ∑ a, g x i a * riemannUp g x a j k l

def ricci (g : V n → Mat n n) (x : V n) : Mat n n :=
  Matrix.of fun j l => ∑ i, riemannUp g x i j i l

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

open Coord
open scoped Matrix Matrix.Norms.Elementwise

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

structure Line (U : Set M) (p : ℝ → M) : Prop where
  causalOn : g.CausalOn p univ
  mem : ∀ t, p t ∈ U
  future : ∀ x ∈ U, ¬ Tendsto p atTop (𝓝 x)
  past : ∀ x ∈ U, ¬ Tendsto p atBot (𝓝 x)

structure Cauchy (U S : Set M) : Prop where
  subset : S ⊆ U
  acausal : g.Acausal U S
  meets : ∀ ⦃p⦄, g.Line U p → ∃ t, p t ∈ S

def PastSet (U S : Set M) : Prop :=
  ∀ ⦃x y⦄, g.Causal U x y → y ∈ S → x ∈ S

end Lor

section

section

open scoped Matrix Matrix.Norms.Elementwise
variable {m n : ℕ}

namespace Coord

variable (g : V n → Mat n n) (f : V m → V n)

def along (v : V m → V n) (x : V m) (i : Fin m) : V n :=
  pd i v x + christApply g (f x) (pd i f x) (v x)

def acc (x : V m) (i j : Fin m) : V n :=
  along g f (pd j f) x i

def second (x : V m) (ν : V n) : Mat m m :=
  Matrix.of fun i j => -bil (g (f x)) ν (acc g f x i j)

end Coord

end

open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open Filter Coord

end

section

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

open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise

end

abbrev Data := V 3 → Mat 3 3 × Mat 3 3

namespace Data

abbrev h (d : Data) (x : V 3) : Mat 3 3 := (d x).1

abbrev k (d : Data) (x : V 3) : Mat 3 3 := (d x).2

end Data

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

section

open Set Filter NP
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise

-- Keep generated proofs local to the source module whose definitions follow.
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

section

open Set Filter TopologicalSpace
open scoped ContDiff Matrix Topology
variable {m n : ℕ}

structure Tangent (M : Mfd m) where
  base : M
  vec : V m

open Tangent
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

variable {N : Mfd 4}

def Lor.Visible (h : Lor N) (M B : Set N) (x : N) : Prop :=
  ∃ q ∈ B \ M, h.Chron B x q

end

run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}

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

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation

open SmoothBranching
open Set Filter Topology SmoothBranching.Cau.Plus
open scoped Matrix Matrix.Norms.Elementwise

structure Bridge (M N : Mfd 4) extends Collar N where
  map : N → M

variable {M N : Mfd 4}

namespace Bridge

variable (a : Bridge M N)

def scri : Set N := a.D \ a.P

def visible : Set M := a.map '' {x ∈ a.P | a.h.Visible a.P a.D x}

def black (R : Set M) : Set M := R \ a.visible

def Separated (R : Set M) : Prop :=
  ∀ ⦃x⦄, x ∈ R → ∀ ⦃y⦄, y ∈ a.scri →
    ∃ U ∈ 𝓝 x, ∀ᶠ z in 𝓝[a.P] y, a.map z ∉ U

def Represents (R : Set M) : Prop :=
  ∀ K ⊆ R, IsCompact K →
    ∃ y ∈ a.scri, ∀ x ∈ a.P, a.map x ∈ K → ¬a.h.Causal a.D x y

structure Good (g : Lor M) (R : Set M) : Prop extends collar : a.toCollar.Good where
  reg : ∃ U, a.D ⊆ U ∧ a.h.Regular 1 U
  iso : a.g.IsoEmb g 2 a.P R a.map
  past : g.PastSet R (a.map '' a.P)

structure End (g : Lor M) (R : Set M) : Prop extends bridge : a.Good g R where
  separated : a.Separated R
  connected : IsConnected a.scri
  represents : a.Represents R

def Closed : Prop :=
  IsClosed {p : a.D × a.D | a.h.Causal a.D p.1 p.2}

variable {X : Mfd 4}

def joint (b : Bridge M X) : Set X :=
  {x ∈ b.D | x ∈ b.P → b.map x ∈ a.map '' a.P}

structure Match (b : Bridge M X) (S : Set N) (f : N → X) (j : X → N) (r : N → ℝ) : Prop where
  subset : S ⊆ a.D
  open_left : ∀ x ∈ S, S ∈ 𝓝[a.D] x
  open_right : ∀ y ∈ a.joint b, a.joint b ∈ 𝓝[b.D] y
  maps : MapsTo f S (a.joint b)
  maps_inv : MapsTo j (a.joint b) S
  inv : InvOn j f S (a.joint b)
  cd : CdOn N X 1 f S
  cd_inv : CdOn X N 1 j (a.joint b)
  mem : ∀ x ∈ S, f x ∈ b.P ↔ x ∈ a.P
  agree : ∀ x ∈ S, x ∈ a.P → b.map (f x) = a.map x
  cont : ContinuousOn r S
  pos : ∀ x ∈ S, 0 < r x
  ratio : ∀ x ∈ S, b.Ω (f x) = r x * a.Ω x
  conformal : ∀ x ∈ S,
    let J := jacWithin N X f S x
    Jᵀ * b.h.mat (f x) * J = r x ^ 2 • a.h.mat x
  normal : ∀ x ∈ S ∩ a.scri,
    jacWithin N X f S x *ᵥ a.normal x = r x • b.normal (f x)

end Bridge

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

section

open scoped Real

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

end Lor

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation

open scoped ContDiff
open SmoothBranching

structure Source extends Region where
  emit : Bool → ℝ → M
  a : Bool → ℝ

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

section

open MeasureTheory Set Filter
open scoped ENNReal Topology

def roundArea (n : ℕ) : Measure (V n) :=
  (n : ℝ≥0∞) • ((volume.restrict (rad ⁻¹' Iio 1)).map dir)

end

section

open scoped ContDiff Topology Matrix Matrix.Norms.Elementwise

namespace Data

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

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation

open SmoothBranching
open scoped Matrix Matrix.Norms.Elementwise ContDiff

def Asymp (d : Data) : Prop :=
  ∀ j : ℕ, ∃ C R : ℝ, ∀ x, R ≤ rad x →
    rad x ^ (1 + j) * ‖iteratedFDeriv ℝ j (fun y => d.h y - 1) x‖ ≤ C ∧
    rad x ^ (2 + j) * ‖iteratedFDeriv ℝ j d.k x‖ ≤ C

structure EndChart (F : OpenPartialHomeomorph (V 3) (V 3)) : Prop where
  source : ∃ r > (0 : ℝ), F.source = {x | r < rad x}
  compact : IsCompact F.targetᶜ
  smooth : ContDiffOn ℝ ∞ F F.source
  smooth_symm : ContDiffOn ℝ ∞ F.symm F.target
  tendsto : Filter.Tendsto F (Filter.cocompact _) (Filter.cocompact _)
  tendsto_symm : Filter.Tendsto F.symm (Filter.cocompact _) (Filter.cocompact _)

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}

namespace News

open Set Filter MeasureTheory NP
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise

def fluxPair (A B : Mat 3 3) : ℝ := 1/8 * ∑ i, ∑ j, A i j * B i j

def bracket (f g : News) (n : V 3) : ℝ :=
  ∫ t, fluxPair (f (tx t n)) (g (tx t n))

def energy (f : News) : V 3 → ℝ := bracket f f

def memory (f : News) (n : V 3) : Mat 3 3 := ∫ t, f (tx t n)

end News

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation

open scoped ContDiff Topology Matrix Matrix.Norms.Elementwise
open SmoothBranching

def newsSmall : Filter News :=
  ⨅ n : ℕ, 𝓟 {f | f.Schwartz ∧ News.Control n n f (1 / (n + 1))}

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation

open SmoothBranching

run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}

def restMass (p : V 4) : ℝ :=
  Real.sqrt ((p 0) ^ 2 - sp p ⬝ᵥ sp p)

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation

run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Thresholds

open Set Filter Topology SmoothBranching
open scoped ContDiff Matrix

/-! ## Round Bondi coordinates on the attached null boundary -/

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

abbrev Cylinder := ℝ × sph.Points 2

def coords (p q : Cylinder) : V 3 :=
  vprod 1 2 ((fun _ => q.1), sph.proj (sph.side p.2) q.2.1)

def uncoords (p : Cylinder) (y : V 3) : Cylinder :=
  let u := (vprod 1 2).symm y
  (u.1 default, spherePoint (sph.side p.2) u.2)

def cylJac (M : Mfd 4) (f : Cylinder → M) (q : Cylinder) : Mat 4 3 :=
  (matCL 4 3).symm (fderiv ℝ (M.chart (f q) ∘ f ∘ uncoords q) (coords q q))

def cylCdOn (M : Mfd 4) (k : ℕ∞ω) (f : Cylinder → M) (D : Set Cylinder) : Prop :=
  ∀ x ∈ D, ContinuousWithinAt f D x ∧
    ∀ (p : Cylinder) (q : M), sph.denom (sph.side p.2) x.2.1 ≠ 0 →
      f x ∈ (M.chart q).source →
      ContDiffWithinAt ℝ k (M.chart q ∘ f ∘ uncoords p) (uncoords p ⁻¹' D) (coords p x)

def round (x : sph.Points 2) : Mat 2 2 :=
  let A := (matCL 3 2).symm (fderiv ℝ (sph.param (sph.side x)) (sph.proj (sph.side x) x.1))
  Aᵀ * A

/-- A maximal future end with round cuts and an affine Bondi clock. -/
structure EndAtInfinity {M N : Mfd 4} (a : Bridge M N) (g : Lor M) (R : Set M)
    (last : sph.Points 2 → WithTop ℝ) (e : Cylinder → N) (short : Prop) : Prop where
  valid : a.End g R
  closed : a.Closed
  maximal : ∀ {X : Mfd 4} (b : Bridge M X), b.End g R → (short ∨ b.Closed) →
    ∃ S f j r, a.Match b S f j r
  frame :
    let D := {p : Cylinder | ↑p.1 < last p.2}
    IsOpen D ∧ e '' D = a.scri ∧ IsEmbedding (D.domRestrict e) ∧ cylCdOn N 1 e D ∧
    ∃ scale : N → ℝ, CdOn N line 2 scale a.scri ∧ ∀ p ∈ D,
      let J := cylJac N e p
      0 < scale (e p) ∧ scale (e p) • J.col 0 = a.normal (e p) ∧
      ∀ v w : V 3, scale (e p) ^ 2 * bil (a.h.mat (e p)) (J *ᵥ v) (J *ᵥ w) =
        bil (round p.2) ((vprod 1 2).symm v).2 ((vprod 1 2).symm w).2

/-- At every angle the earliest causal signal is realized by a complete
physical null ray. As emission approaches the singularity, first arrivals
pass every compact cut, uniformly over the sky. -/
def FirstLight {M N : Mfd 4} (a : Bridge M N) (last : sph.Points 2 → WithTop ℝ)
    (e : Cylinder → N) (start : ℝ) (γ : ℝ → Tangent M) : Prop :=
  let first := fun (x : M) (θ : sph.Points 2) (u : ℝ) =>
    IsLeast {v : ℝ | ↑v < last θ ∧ ∃ y ∈ a.P, a.map y = x ∧ a.h.Causal a.D y (e (v, θ))} u
  (∀ t ∈ Ioo start 0, (γ t).base ∈ a.visible ∧
    ∀ θ, ∃ u, first (γ t).base θ u ∧ ∃ p : Tangent N,
      a.map p.base = (γ t).base ∧ Cau.Plus.Light a.g p ∧
      Ici 0 ⊆ a.g.life a.P p ∧ Tendsto (a.g.pos a.P p) atTop (𝓝 (e (u, θ)))) ∧
  ∀ K ⊆ {p : Cylinder | ↑p.1 < last p.2}, IsCompact K →
    ∀ᶠ t in 𝓝[<] (0 : ℝ), ∀ p ∈ K, ∀ u, first (γ t).base p.2 u → p.1 < u

/-- One run of the experiment. The null and unit timelike geodesics in the
common source have collapsing transverse Jacobi volumes and approach
unbounded curvature in finite affine or proper time. -/
def Phase (X : Source) (news : News) (b B C : ℝ) (p : V 4) : Prop :=
  ∃ (M N : Mfd 4) (g : Lor M) (R : Set M) (a : Bridge M N)
      (last : sph.Points 2 → WithTop ℝ) (e : Cylinder → N),
    g.Retarded R news ∧ g.PastComplete R ∧
    (∃ σ, g.MG R σ ∧ ∃ F, EndChart F ∧
      let d := g.data (σ ∘ F)
      Asymp d ∧ d.HasADM p) ∧
    EndAtInfinity a g R last e (b < C) ∧
    (b ≤ B → R ⊆ a.visible) ∧
    (B < b → (interior (a.black R)).Nonempty) ∧
    (b < C → ∃ t : sph.Points 2 → ℝ, Continuous t ∧ ∀ θ, last θ = t θ) ∧
    (C ≤ b → ∀ θ, last θ = ⊤) ∧
    (C < b → ∃ K : ℝ, ∀ x ∈ a.visible, |g.kretsch x| ≤ K) ∧
    ∃ f, X.g.IsoEmb g ∞ X.U R f ∧
      ∀ d : Bool, X.a d < 0 ∧ ∃ γ : ℝ → Tangent M,
        g.GeoOn γ (Ioo (X.a d) 0) ∧
        (∀ t ∈ Ioo (X.a d) 0, X.emit d t ∈ X.U ∧ f (X.emit d t) = (γ t).base ∧
          (γ t).base ∈ R ∧ g.IsCausal (γ t) ∧ (γ t).vec ≠ 0 ∧
          g.normSq (γ t) = if d then -1 else 0) ∧
        g.JacobiCollapse d (X.a d) γ ∧
        (∀ K : ℝ, ∃ᶠ t in 𝓝[<] (0 : ℝ), K < g.kretsch (γ t).base) ∧
        (∀ K : ℝ, ∃ᶠ t in 𝓝[<] (0 : ℝ), g.kretsch (γ t).base < K) ∧
        (b ≤ C → FirstLight a last e (X.a d) γ) ∧
        (C < b → ∀ᶠ t in 𝓝[<] (0 : ℝ), (γ t).base ∈ a.black R)

/-- Along a line of incoming pulses, even after any sufficiently small Schwartz
perturbation, formation at B precedes concealment at C. At C null infinity is
complete and both emitters remain visible in every direction, with
first arrivals tending uniformly to infinite Bondi time. -/
theorem twoThresholds :
    ∃ (l : ℝ) (u v : News), l < 1 ∧
      (∀ b ∈ Ioo l 1, News.Schwartz (u + b • v) ∧ News.CompactTime (u + b • v)) ∧
      ∀ᶠ h in newsSmall, ∃ (B C : ℝ) (X : Source) (p : ℝ → V 4),
        l < B ∧ B < C ∧ C < 1 ∧ X.Regular ∞ ∧ IsConnected X.U ∧
        (∀ b ∈ Ioo l 1, Phase X (u + b • v + h) b B C (p b)) ∧
        ∀ a ∈ Ioo l 1, ∀ b ∈ Ioo l 1, a < b →
          let first := u + a • v + h
          let second := u + b • v + h
          restMass (p a) < restMass (p b) ∧
          (∀ n, rad n = 1 → first.energy n < second.energy n) ∧
          first.memory = second.memory := by
  sorry

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Thresholds

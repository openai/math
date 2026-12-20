module
public import OAI.NumberTheory.BSD.RADCOM.C02.Graph.Has

/-!
# Power-register packages

Adapted from `Enlarge.Plots` (#48).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Graph

open OAI.NumberTheory.HeckeWeil AR G Filter

open scoped Topology

variable {F : Frame}

structure Powers (F : Frame) where
  obj : ℕ → F
  glue (n m k : ℕ) : n + m = k → obj n ▣ obj m ⟶ᵍ obj k

theorem powers_eq (p q : Powers F) (e : p.obj = q.obj)
    (h : ∀ n m k h, p.glue n m k h ≍ q.glue n m k h) : p = q := by
  cases p; cases q; cases e
  congr
  funext n m k t
  exact eq_of_heq (h n m k t)

abbrev usual (A : F) : Powers F := ⟨powReg A, powGlue A⟩

theorem zero_heq {M M' : F} (e : M = M') :
    (F.swap F.unit M ≫ᵍ F.unitor _) ≍ (F.swap F.unit M' ≫ᵍ F.unitor _) := by
  cases e; rfl

theorem succ_heq (A : F) {N N' M M' T T' : F}
    {g : N ▣ M ⟶ᵍ T} {g' : N' ▣ M' ⟶ᵍ T'}
    (e : N = N') (e' : M = M') (e'' : T = T') (h : g ≍ g') :
    (F.assoc A N M ≫ᵍ F.id A ⊠ᵍ g) ≍ (F.assoc A N' M' ≫ᵍ F.id A ⊠ᵍ g') := by
  cases e; cases e'; cases e''; cases eq_of_heq h; rfl

variable [Copies F]

-- Generalization of Graph.Laws and Graph.Sample,
-- replacing the register A with an arbitrary package of powers.
namespace General
variable {K : Type} [Field K]
abbrev reg (A : Powers F) (I : Slots) (n : ℕ) := F.copy I ▣ A.obj n

def sumGate (A : Powers F) (J I L : Slots) (n : ℕ) (e : (J × I) ≃ L) :
    F.copy J ▣ reg A I n ⟶ᵍ reg A L n :=
  ((F.assoc _ _ _)⁻¹ᵍ ≫ᵍ F.fuse J I ⊠ᵍ F.id _) ≫ᵍ F.perm (J.prod I) L e ⊠ᵍ F.id _

def cylGate (A : Powers F) (I : Slots) (n m k : ℕ) (h : n + m = k) :
    reg A I n ▣ A.obj m ⟶ᵍ reg A I k :=
  F.assoc _ _ _ ≫ᵍ F.id _ ⊠ᵍ A.glue n m k h

def swapGate (A : Powers F) (n m k : ℕ) (h : n + m = k) :
    reg A .two k ⟶ᵍ reg A .two k :=
  F.ctrl .two fun
    | false => F.id _
    | true => (A.glue n m k h)⁻¹ᵍ ≫ᵍ F.swap _ _ ≫ᵍ A.glue m n k (by omega)

/-- A graph family in the web, on powers of A. -/
abbrev Plots (K : Type) [Field K] (W : Web F) (A : Powers F) :=
  ∀ {I n}, Code K I n → W (reg A I n)

/-- Equational laws at a fixed time (indicator shape and covariance).
All laws are probability-normalized. -/
structure Laws {W : Web F} [Lat W] [BlockData W] {A : Powers F}
    (t : ℝ) (g : Plots K W A) : Prop where
  range {I n} (c : Code K I n) : anchor (-t) ≤ g c ∧ g c ≤ 0
  shape {I n} (c : Code K I n) : size (g c)^2 = -t * len (g c)

  axes {I n} (c : Code K I n) : (∀ D, c.mat D = 0) →
    g c = stack I (fun i => if c.src i then anchor (-t) else 0)
  sum (J I L : Slots) (n : ℕ) (e : (J × I) ≃ L) (c : J → Code K I n) (u : Code K L n) :
    Code.Sum e c u → g u = sumGate A J I L n e ▷ᵍ stack J (fun j => g (c j))
  cyl (I n m k) (h : n + m = k) (c : Code K I n) (u : Code K I k) :
    Code.Cyl n m k h c u → g u = cylGate A I n m k h ▷ᵍ (g c ⊗ᵍ 0)
  swap (n m k) (h : n + m = k) (u : Code K .two k) :
    Code.Swap n m k h u →
      g u = swapGate A n m k h ▷ᵍ mix .two dualShear (anchor (-t) ⊕ᵍ 0)

variable {P : Type}
/-! ## Samples -/

open C02

variable {σ : Type*} {S : Signals F}

/-- Sample witness in final units. All places active. -/
structure Sample (K : Type) [Field K] (v : P → K → ℝ) (place : σ → P)
    (room : σ → Room S) (r : ℝ) (A : Powers F) where
  U : Ultrafilter ℕ
  fine : (U : Filter ℕ) ≤ divFilter
  signal {I n} : Code K I n → S.Var (reg A I n)
  bound {I n} (c : Code K I n) : S.cost (signal c) ≤ c.price r
  laws (a : σ) (t : ℝ) : 0 < t →
    Laws t (fun c => (room a).play (signal c) t)
  rank {I n} (c c' : Code K I n) :
    ∃ x B : ℝ, Tendsto (c.overlap c') U (𝓝 x) ∧
      ∀ (a : σ) (t : ℝ), 0 < t →
        |len ((room a).play (signal c) t ⊔ (room a).play (signal c') t) + t * x| ≤ B
  spec (a : σ) {I n} (c c' : Code K I n) (d t : ℝ) :
    Code.Close (v (place a)) d c c' → 0 < t → r * t < d →
    (room a).play (signal c) t = (room a).play (signal c') t


variable {ν : P → ℝ}

/-! ## Stage -/

/-- Witness on a stage, at scale r. -/
structure Witness (K : Type) [Field K] (v : P → K → ℝ) (active : P → Prop)
    (S : Stage ν) (r : ℝ) (A : Powers S.F) where
  U : Ultrafilter ℕ
  fine : (U : Filter ℕ) ≤ divFilter
  g : Plots K S.X A
  bound {I n} (c : Code K I n) : S.h (g c) ≤ ↑(c.price r)
  laws : Laws 1 g
  rank {I n} (c c' : Code K I n) :
    Tendsto (c.overlap c') U (𝓝 (-len (g c ⊔ g c')))
  spec (p : P) {I n} (c c' : Code K I n) (d t : ℝ) :
    active p → Code.Close (v p) d c c' → 0 < t → r * t < d →
    S.R p (dil t (g c)) = S.R p (dil t (g c'))

end General


omit [Copies F] in
theorem Powers.eq_usual (p : Powers F) (A : F)
    (o : p.obj 0 = F.unit)
    (s : ∀ n, p.obj (n+1) = A ▣ p.obj n)
    (z : ∀ m, p.glue 0 m m (Nat.zero_add m) ≍
      (F.swap F.unit (p.obj m) ≫ᵍ F.unitor _))
    (g : ∀ n m k h, p.glue (n+1) m (k+1) h ≍
      (F.assoc A (p.obj n) (p.obj m) ≫ᵍ F.id A ⊠ᵍ p.glue n m k (by omega))) :
    p = usual A := by
  have e (n) : p.obj n = powReg A n := by
    induction n with
    | zero => exact o
    | succ n ih => exact (s n).trans (congrArg _ ih)
  refine powers_eq _ _ (funext e) ?_
  intro n m
  induction n with
  | zero =>
    intro k h
    obtain rfl : m = k := by omega
    exact (z m).trans (zero_heq (e m))
  | succ n ih =>
    rintro (_|k) h
    · omega
    · exact (g n m k h).trans (succ_heq _ (e n) (e m) (e k) (ih k (by omega)))

variable {P : Type} {ν : P → ℝ} {K : Type} [Field K]
  {v : P → K → ℝ} {active : P → Prop} {S : Stage ν} {r : ℝ}

def Witness.general (w : Witness K v active S r) :
    General.Witness K v active S r (usual w.A) :=
  { w with laws := { w.laws with } }

def General.Witness.witness {A : S.F}
    (w : General.Witness K v active S r (usual A)) : Graph.Witness K v active S r :=
  { w with A, laws := { w.laws with } }

end OAI.NumberTheory.BSD.RADCOM.Graph

module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Reg.Germ

/-!
# A Schauder stability condition

We will use both full space and closed half-space (normal coordinate `ν`).
Bulk equations order two, boundary conditions order one. Potentially
overdetermined.

For frozen principal symbols we formulate an open condition
`Stable α A` (full space), `StableSide α ν A B` (half-space).
This will give local Schauder estimates with exponent α. The key test
here is an *improvement*: given overall a ≤1 bound in the appropriate
norm, smallness of the residuals (in their own norms), together with
smallness just in sup norm, should force a strictly smaller bound on
a slightly smaller ball.

The main way to discharge this condition will be an algebraic test,
see `BulkTest`, `BoundaryTest`. It uses scalar Laplacians; the point of
openness is to also treat nearby operators which needn't satisfy such
a test. We need no uniformity as α varies.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Reg

set_option autoImplicit false
@[expose] public section
noncomputable section

open Metric Set

/-! ## Derivatives -/

abbrev Grad (n : ℕ) (E : Type*) := Fin n → E
abbrev Hess (n : ℕ) (E : Type*) := Fin n → Grad n E
abbrev State (n : ℕ) (E : Type*) := E × Grad n E × Hess n E

section

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def grad (u : V n → E) (x : V n) : Grad n E :=
  fun i => pd i u x

def hess (u : V n → E) (x : V n) : Hess n E :=
  fun i j => pd i (pd j u) x

def state (u : V n → E) (x : V n) : State n E :=
  (u x, grad u x, hess u x)

end

/-! ## Operators -/

section

variable (n : ℕ) (E G F : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

abbrev Bulk := State n E →L[ℝ] G
abbrev BulkSym := Hess n E →L[ℝ] G

abbrev Boundary := E × Grad n E →L[ℝ] F
abbrev BoundarySym := Grad n E →L[ℝ] F

end

variable {n : ℕ} {E G F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

def principalL : Bulk n E G →L[ℝ] BulkSym n E G :=
  let incl : Hess n E →L[ℝ] State n E := (0 : _ →L[ℝ] E).prod (.inr ..)
  incl.precomp G

def boundaryPrincipalL : Boundary n E F →L[ℝ] BoundarySym n E F :=
  (ContinuousLinearMap.inr ℝ E (Grad n E)).precomp F

def principal (L : Bulk n E G) : BulkSym n E G :=
  principalL (n:=n) (E:=E) (G:=G) L

def boundaryPrincipal (L : Boundary n E F) : BoundarySym n E F :=
  boundaryPrincipalL (n:=n) (E:=E) (F:=F) L

theorem principal_apply (L : Bulk n E G) (H) :
    principal L H = L (0, 0, H) := rfl

theorem boundaryPrincipal_apply (L : Boundary n E F) (p) :
    boundaryPrincipal L p = L (0, p) := rfl

/-! ## Frozen stability -/

def half (ν : Fin n) : Set (V n) := {x | 0 ≤ x ν}
def plane (ν : Fin n) : Set (V n) := {x | x ν = 0}

namespace Frozen

/-- Parameter `none` for full space; `some ν` for half-space with inward coordinate ν. -/
def domain : Option (Fin n) → Set (V n)
  | none => univ
  | some ν => half ν

def edge : Option (Fin n) → Set (V n)
  | none => ∅
  | some ν => plane ν

def patch (s : Option (Fin n)) (R : ℝ) : Set (V n) := ball 0 R ∩ domain s

/-- Injectivity in the normal-normal entry. -/
def Normal (s : Option (Fin n)) (A : BulkSym n E G) : Prop :=
  ∀ ν, s = some ν →
    Function.Injective fun z : E => A (Pi.single ν (Pi.single ν z))

/-- Smallness-improvement test for the constant-coefficient system.

The 1/256 leaves slack to absorb factors from scaling. -/
def Improves (α : ℝ) (s : Option (Fin n)) (A : BulkSym n E G)
    (B : BoundarySym n E F) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ R : ℝ, 1 ≤ R → ∀ u : V n → E,
    HB α 2 (patch s (R+1)) u 1 →
    (∀ x ∈ patch s (R+1), ‖u x‖ ≤ δ) →
    HB α 0 (patch s (R+1)) (fun x => A (hess u x)) δ →
    ∀ g : V n → F, HB α 1 (patch s (R+1)) g δ →
    (∀ x ∈ ball 0 (R+1) ∩ edge s, B (grad u x) = g x) →
    HB α 2 (patch s R) u (1/256)

def stableSet (α : ℝ) (s : Option (Fin n)) : Set (BulkSym n E G × BoundarySym n E F) :=
  interior {p | Improves α s p.1 p.2 ∧ Normal s p.1}

end Frozen

/-- Frozen stable symbol for interior estimates. -/
def Stable (α : ℝ) (A : BulkSym n E G) : Prop :=
  (A, (0 : BoundarySym n E ℝ)) ∈ Frozen.stableSet α none

/-- Frozen stable pair of symbols for estimates at the boundary. -/
def StableSide (α : ℝ) (ν : Fin n) (A : BulkSym n E G) (B : BoundarySym n E F) : Prop :=
  (A, B) ∈ Frozen.stableSet α (some ν)

theorem isOpen_stable (α : ℝ) :
    IsOpen {A : BulkSym n E G | Stable α A} :=
  (show IsOpen (Frozen.stableSet (n:=n) (E:=E) (G:=G) (F:=ℝ) α none)
    from isOpen_interior).preimage (continuous_id.prodMk continuous_const)

theorem isOpen_stableSide (α : ℝ) (ν : Fin n) :
    IsOpen {p : BulkSym n E G × BoundarySym n E F | StableSide α ν p.1 p.2} :=
  (show IsOpen (Frozen.stableSet (E:=E) (G:=G) (F:=F) α (some ν)) from isOpen_interior)

/-! ## Algebraic tests -/

open scoped Matrix

structure SPD (g : Mat n n) : Prop where
  symm : g.IsSymm
  pos : ∀ v : V n, v ≠ 0 → 0 < v ⬝ᵥ (g *ᵥ v)

/-- On symmetric Hessians in the kernel of A, the g-trace vanishes. -/
def BulkTest (g : Mat n n) (A : BulkSym n E G) : Prop :=
  ∀ H : Hess n E, (∀ i j, H i j = H j i) → A H = 0 →
    ∑ i, ∑ j, g i j • H i j = 0

/-- Algebraic test for boundary conditions. Consider symmetric H with
`A H = 0` and each row in the kernel of B. We ask that the normal second
derivative vanish; or, somewhat more generally, belong to some subspace
and then actually vanish if *all* second derivatives belong to that
subspace. -/
def BoundaryTest (ν : Fin n) (A : BulkSym n E G) (B : BoundarySym n E F) : Prop :=
  ∃ S : Submodule ℝ E, ∀ H : Hess n E,
    (∀ i j, H i j = H j i) → A H = 0 → (∀ i, B (H i) = 0) →
    H ν ν ∈ S ∧ ((∀ i j, H i j ∈ S) → H ν ν = 0)

theorem BoundaryTest.of_zero {ν : Fin n} {A : BulkSym n E G} {B : BoundarySym n E F}
    (h : ∀ H : Hess n E, (∀ i j, H i j = H j i) → A H = 0 →
      (∀ i, B (H i) = 0) → H ν ν = 0) : BoundaryTest ν A B :=
  ⟨⊤, fun H s a b => ⟨trivial, fun _ => h H s a b⟩⟩

theorem SPD.diag {g : Mat n n} (h : SPD g) (i : Fin n) : 0 < g i i := by
  simpa using h.pos (Pi.single i 1) (by intro e; simpa using congrFun e i)

variable {g : Mat n n} {ν : Fin n} {A : BulkSym n E G} {B : BoundarySym n E F}

theorem BulkTest.normal_zero (ht : BulkTest g A) (hg : SPD g)
    {H : Hess n E} (hs : ∀ i j, H i j = H j i) (ha : A H = 0)
    (h : ∀ i j, j ≠ ν → H i j = 0) : H ν ν = 0 := by
  have he (i) : ∑ j, g i j • H i j = g i ν • H i ν :=
    Finset.sum_eq_single_of_mem ν (Finset.mem_univ _)
      fun j _ hj => by rw [h i j hj, smul_zero]
  have eq := ht H hs ha
  simp_rw [he] at eq
  rw [Finset.sum_eq_single_of_mem ν (Finset.mem_univ _)] at eq
  · exact (smul_eq_zero.mp eq).resolve_left (hg.diag ν).ne'
  · intro i _ hi
    rw [hs i ν, h _ _ hi, smul_zero]

/-- For tangential derivatives of Dirichlet data. -/
theorem BoundaryTest.dirichlet (ht : BulkTest g A) (hg : SPD g)
    (h : ∀ p, B p = 0 → ∀ j, j ≠ ν → p j = 0) : BoundaryTest ν A B :=
  .of_zero fun _ hs ha hb => ht.normal_zero hg hs ha fun i => h _ (hb i)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Reg

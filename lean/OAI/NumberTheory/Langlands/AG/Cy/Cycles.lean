module

public import OAI.NumberTheory.Langlands.AG.ChowDimension
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.Data.Finsupp.Order

/-!
# Cycle modules

Cycles on ordinary schemes and on perfections use the same underlying
module. On perfections the basis will involve a choice of normalization
at each point.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG

variable {k : Type} [CommRing k] {X : Space k}

/-- Rational cycles. -/
abbrev Cy (X : Space k) := X.Pt →₀ ℚ

namespace Cy

variable {s t : Set X.Pt} {x y : X.Pt} {z : Cy X} {i : ℤ}

/-- Basis cycle. -/
def gen (x : X.Pt) : Cy X := Finsupp.single x 1

open Classical in
lemma gen_apply (x y : X.Pt) : gen x y = if y = x then 1 else 0 := by
  simp [gen, Finsupp.single_apply, eq_comm]

@[simp] lemma gen_self (x : X.Pt) : gen x x = 1 := by simp [gen]

@[simp] lemma gen_of_ne (h : y ≠ x) : gen x y = 0 := by simp [gen_apply, h]

lemma gen_nonneg (x : X.Pt) : 0 ≤ gen x := by
  intro y
  rw [Finsupp.zero_apply, gen_apply]
  split <;> simp

lemma gen_ne_zero (x : X.Pt) : gen x ≠ 0 := by simp [gen]

@[simp] lemma gen_support (x : X.Pt) : (gen x).support = {x} := by simp [gen]

lemma as_sum (z : Cy X) : z = ∑ x ∈ z.support, z x • gen x := by
  simpa [gen, Finsupp.sum] using z.sum_single.symm

/-- Cycles supported in `s` (i.e. linear combinations of generators
indexed by points of `s`). -/
def supported (s : Set X.Pt) : Submodule ℚ (Cy X) := Finsupp.supported ℚ ℚ s

lemma mem_supported : z ∈ supported s ↔ ↑z.support ⊆ s := Iff.rfl

@[simp] lemma gen_supported : gen x ∈ supported s ↔ x ∈ s := by simp [mem_supported]

lemma supported_mono (h : s ⊆ t) : supported s ≤ supported t :=
  fun _ hz _ hx => h (hz hx)

@[simp] lemma supported_univ : z ∈ supported Set.univ := Set.subset_univ _

lemma supported_span (s : Set X.Pt) : supported s = Submodule.span ℚ (gen '' s) :=
  Finsupp.supported_eq_span_single ℚ s

/-- Cycles of dimension `i`. -/
def graded (X : Space k) (i : ℤ) : Submodule ℚ (Cy X) :=
  supported {x | iDim x = i}

lemma mem_graded : z ∈ graded X i ↔ ∀ x ∈ z.support, iDim x = i := Iff.rfl

@[simp] lemma gen_mem_graded : gen x ∈ graded X i ↔ iDim x = i := gen_supported

lemma supported_graded :
    z ∈ supported {x ∈ s | iDim x = i} ↔ z ∈ supported s ∧ z ∈ graded X i :=
  Set.subset_inter_iff

/-- Closed support of a cycle. `z.support` instead means the **finite set**
of generators in `z`. -/
def carrier (z : Cy X) : Set X.Pt := ⋃ x ∈ z.support, closure {x}

lemma closed_carrier (z : Cy X) : IsClosed (carrier z) :=
  z.support.finite_toSet.isClosed_biUnion (fun _ _ => isClosed_closure)

lemma supported_carrier (z : Cy X) : z ∈ supported (carrier z) :=
  fun _ hx => Set.mem_iUnion₂.mpr ⟨_, hx, subset_closure rfl⟩

lemma carrier_subset (hs : IsClosed s) : carrier z ⊆ s ↔ z ∈ supported s := by
  refine ⟨fun h => supported_mono h (supported_carrier z), fun hz =>
    Set.iUnion₂_subset fun x hx => ?_⟩
  exact closure_minimal (Set.singleton_subset_iff.mpr (hz hx)) hs

lemma carrier_dimLE (h : dim X ≠ ⊤) (hz : z ∈ graded X i) :
    carrier z ⊆ dimLE X i :=
  Set.iUnion₂_subset fun x hx => by rw [← mem_graded.mp hz x hx]; exact dimLE_closurePt h x

@[simp] lemma carrier_gen (x : X.Pt) : carrier (gen x) = closure {x} := by simp [carrier]

/-- Induction within supported cycles. -/
@[elab_as_elim]
lemma supported_induction {P : Cy X → Prop} (hz : z ∈ supported s)
    (zero : P 0)
    (add : ∀ a b, P a → P b → P (a + b))
    (smul : ∀ (r : ℚ) a, P a → P (r • a))
    (gen : ∀ x ∈ s, P (gen x)) : P z := by
  rw [supported_span] at hz
  exact Submodule.span_induction (p := fun x _ => P x)
    (by rintro _ ⟨x,hx,rfl⟩; exact gen x hx) zero
    (fun a b _ _ => add a b) (fun r a _ => smul r a) hz

@[elab_as_elim]
lemma inductionOn {P : Cy X → Prop} (z : Cy X)
    (zero : P 0)
    (add : ∀ a b, P a → P b → P (a + b))
    (smul : ∀ (r : ℚ) a, P a → P (r • a))
    (gen : ∀ x, P (gen x)) : P z :=
  supported_induction (P := P) supported_univ zero add smul (fun x _ => gen x)

section
variable {M : Type*} [AddCommGroup M] [Module ℚ M]

lemma ext {f g : Cy X →ₗ[ℚ] M} (h : ∀ x, f (gen x) = g (gen x)) : f = g := by
  apply LinearMap.ext
  intro z
  induction z using Cy.inductionOn <;> simp [*]

/-- Linearly extend from generators. -/
def lift (f : X.Pt → M) : Cy X →ₗ[ℚ] M := Finsupp.linearCombination ℚ f

@[simp] lemma lift_gen (f : X.Pt → M) (x : X.Pt) : lift f (gen x) = f x := by
  simp [lift, gen]

lemma maps_supported (f : Cy X →ₗ[ℚ] M) {N : Submodule ℚ M}
    (h : ∀ x ∈ s, f (gen x) ∈ N) (hz : z ∈ supported s) : f z ∈ N := by
  refine supported_induction hz ?_ ?_ ?_ h
  · simp
  · intro a b ha hb; rw [map_add]; exact N.add_mem ha hb
  · intro r a ha; rw [map_smul]; exact N.smul_mem r ha

end

lemma smul_nonneg {r : ℚ} (hr : 0 ≤ r) (hz : 0 ≤ z) : 0 ≤ r • z :=
  fun x => mul_nonneg hr (hz x)

@[elab_as_elim]
lemma nonneg_induction {P : Cy X → Prop} (hz : z ∈ supported s) (hn : 0 ≤ z)
    (zero : P 0)
    (add : ∀ a b, P a → P b → P (a + b))
    (smul : ∀ r : ℚ, 0 ≤ r → ∀ a, P a → P (r • a))
    (gen : ∀ x ∈ s, P (gen x)) : P z := by
  rw [as_sum z]
  exact Finset.sum_induction _ P add zero (fun x hx => smul _ (hn x) _ (gen x (hz hx)))

lemma apply_pos_of_mem (hn : 0 ≤ z) (hx : x ∈ z.support) : 0 < z x :=
  lt_of_le_of_ne (hn x) (Finsupp.mem_support_iff.mp hx).symm

lemma smul_mem (hn : 0 ≤ z) (hx : x ∈ z.support) :
    ∃ r : ℚ, 0 < r ∧ r • gen x ≤ z := by
  refine ⟨z x, apply_pos_of_mem hn hx, fun y => ?_⟩
  by_cases h : y = x
  · subst y; simp
  · simpa [h] using hn y

lemma carrier_mono {w : Cy X} (hn : 0 ≤ z) (h : z ≤ w) : carrier z ⊆ carrier w :=
  (carrier_subset (closed_carrier w)).mpr fun x hx =>
    supported_carrier w (Finsupp.mem_support_iff.mpr ((apply_pos_of_mem hn hx).trans_le (h x)).ne')

end Cy
end OAI.NumberTheory.Langlands.AG

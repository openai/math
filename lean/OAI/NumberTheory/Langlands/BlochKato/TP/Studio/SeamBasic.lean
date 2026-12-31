module

public import OAI.NumberTheory.Langlands.TimeGroup
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Rapid
public import Mathlib.Topology.Algebra.OpenSubgroup

/-!
# Smooth Artin seams

Signed profiles at some finite level (open normal subgroup when G compact).
Our convention is that the value `p z` is the thickness in **first-axis units** at
relative label `z = z₁ * z₂⁻¹` of axes with labels `z₁, z₂`. We impose uniform decay at
rate 4 on the balanced profile `p.bal` and all its time derivatives.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

open Real (exp)
open scoped ContDiff

open Multiplicative

variable {G : Type*} [Group G] [TopologicalSpace G]

/-- Trivial level. -/
def coarse (G : Type*) [Group G] [TopologicalSpace G] : OpenNormalSubgroup G :=
  ⟨⊤, inferInstanceAs ((⊤ : Subgroup G).Normal)⟩

/-- Factors through an open normal subgroup in the group coordinate. -/
def Factors {A : Type*} (f : TimeGroup G → A) (K : OpenNormalSubgroup G) : Prop :=
  ∀ (s : Multiplicative ℝ) (g k : G), k ∈ K → f (s, g * k) = f (s, g)

def balanced : (TimeGroup G → ℝ) →ₗ[ℝ] (TimeGroup G → ℝ) where
  toFun f z := exp (z.1.toAdd / 2) * f z
  map_add' _ _ := funext fun _ => mul_add ..
  map_smul' _ _ := funext fun _ => mul_left_comm ..

def traceAt {G : Type*} (g : G) : (TimeGroup G → ℝ) →ₗ[ℝ] (ℝ → ℝ) where
  toFun f t := f (ofAdd t, g)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def Across (w : ℝ → ℝ) (j : ℕ) (f : TimeGroup G → ℝ) (C : ℝ) : Prop :=
  ∀ g, JetBound w j (traceAt g f) C

def seamSpace (G : Type*) [Group G] [TopologicalSpace G] :
    Submodule ℝ (TimeGroup G → ℝ) where
  carrier := {f | (∃ K, Factors f K) ∧ ∀ j, ∃ C, Across (cone 4) j (balanced f) C}
  zero_mem' := by
    refine ⟨⟨coarse G, fun _ _ _ _ => rfl⟩, fun j => ⟨0, fun g => ?_⟩⟩
    rw [map_zero, map_zero]
    exact JetBound.zero
  add_mem' := by
    rintro f g ⟨⟨K, hK⟩, hf⟩ ⟨⟨L, hL⟩, hg⟩
    refine ⟨⟨K ⊓ L, fun t x k hk => congrArg₂ (· + ·) (hK t x k hk.1) (hL t x k hk.2)⟩, fun j => ?_⟩
    obtain ⟨C, hC⟩ := hf j
    obtain ⟨D, hD⟩ := hg j
    refine ⟨C+D, fun x => ?_⟩
    rw [map_add, map_add]
    exact (hC x).add (hD x)
  smul_mem' := by
    rintro r f ⟨⟨K, hK⟩, hf⟩
    refine ⟨⟨K, fun t x k hk => congrArg (r • ·) (hK t x k hk)⟩, fun j => ?_⟩
    obtain ⟨C, hC⟩ := hf j
    refine ⟨|r| * C, fun x => ?_⟩
    rw [map_smul, map_smul]
    exact (hC x).smul r

def Seam (G : Type*) [Group G] [TopologicalSpace G] := ↥(seamSpace G)
deriving AddCommGroup, Module ℝ

namespace Seam

instance : FunLike (Seam G) (TimeGroup G) ℝ where
  coe := Subtype.val
  coe_injective := Subtype.val_injective

instance : PartialOrder (Seam G) := PartialOrder.lift _ DFunLike.coe_injective

instance : IsOrderedAddMonoid (Seam G) where
  add_le_add_left := fun _ _ h _ z => add_le_add_left (h z) _

instance : PosSMulMono ℝ (Seam G) where
  smul_le_smul_of_nonneg_left := fun _ hr _ _ h z => mul_le_mul_of_nonneg_left (h z) hr

variable (p q : Seam G) (z : TimeGroup G)

@[ext]
theorem ext (h : ∀ z, p z = q z) : p = q := DFunLike.ext _ _ h

theorem le_def : p ≤ q ↔ ∀ z, p z ≤ q z := Iff.rfl

@[simp] theorem zero_apply : (0 : Seam G) z = 0 := rfl
@[simp] theorem add_apply : (p + q) z = p z + q z := rfl
@[simp] theorem neg_apply : (-p) z = -p z := rfl
@[simp] theorem sub_apply : (p - q) z = p z - q z := rfl
@[simp] theorem smul_apply (r : ℝ) : (r • p) z = r * p z := rfl

def eval (z : TimeGroup G) : Seam G →ₗ[ℝ] ℝ where
  toFun p := p z
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Balanced profile. -/
def bal : Seam G →ₗ[ℝ] (TimeGroup G → ℝ) := balanced.comp (seamSpace G).subtype

theorem bal_apply : p.bal z = exp (z.1.toAdd / 2) * p z := rfl

theorem via_bal : p z = exp (-(z.1.toAdd / 2)) * p.bal z := by
  rw [bal_apply, ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]

@[simp]
theorem bal_le_bal : p.bal ≤ q.bal ↔ p ≤ q := by
  constructor <;> intro h x
  · rw [p.via_bal, q.via_bal]
    exact mul_le_mul_of_nonneg_left (h x) (Real.exp_pos _).le
  · rw [p.bal_apply, q.bal_apply]
    exact mul_le_mul_of_nonneg_left (h x) (Real.exp_pos _).le

theorem bal_injective : Function.Injective (bal (G := G)) :=
  fun _ _ h => le_antisymm ((bal_le_bal ..).mp h.le) ((bal_le_bal ..).mp h.ge)

/-- Level bounded by K. -/
def Level (K : OpenNormalSubgroup G) : Prop := Factors p K

theorem exists_level : ∃ K, p.Level K := p.2.1

def size (a : ℝ) (j : ℕ) : ℝ := sInf { C | Across (cone a) j p.bal C}

/-- Weighted sup norm (of balanced derivatives through order `j`). -/
abbrev weight := p.size 4

theorem bound (j : ℕ) : Across (cone 4) j p.bal (p.weight j) := by
  have h : Set.Nonempty { C | Across (cone 4) j p.bal C} := p.2.2 j
  intro g
  obtain ⟨_, hc⟩ := id h
  exact ⟨(hc g).smooth, fun hk x => le_csInf h (fun _ hd => (hd g).est hk x)⟩

theorem rapid (g : G) : Rapid (cone 4) (traceAt g p.bal) :=
  fun j => ⟨_, p.bound j g⟩

theorem weight_nonneg (j : ℕ) : 0 ≤ p.weight j :=
  (p.bound j 1).nonneg

variable {p q} {j : ℕ} {C : ℝ}

theorem size_le {a : ℝ} (h : Across (cone a) j p.bal C) : p.size a j ≤ C :=
  csInf_le ⟨0, fun _ hd => (hd 1).nonneg⟩ h

theorem weight_le (h : Across (cone 4) j p.bal C) : p.weight j ≤ C := size_le h

end Seam
end OAI.NumberTheory.Langlands.BlochKato.TP.Studio

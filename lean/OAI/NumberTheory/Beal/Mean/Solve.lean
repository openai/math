module

public import OAI.NumberTheory.Beal.Mean.Basic
import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Tactic.Linarith

set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Mean

variable {X : Type*}

/-- A mean can satisfy any additive family of bounded-cost inequalities
which is weakly feasible one inequality at a time. -/
public theorem solve (S : Set (X → ℝ))
    (hz : 0 ∈ S)
    (ha : ∀ f ∈ S, ∀ g ∈ S, ∃ h ∈ S, ∀ x, h x ≤ f x + g x)
    (hw : ∀ f ∈ S, ∀ ε : ℝ, 0 < ε → ∃ x, 0 ≤ f x + ε)
    (hb : ∀ f ∈ S, Bdd f) :
    ∃ m : Mean X, ∀ f ∈ S, 0 ≤ m f := by
  obtain ⟨x, -⟩ := hw 0 hz 1 zero_lt_one
  let V : Submodule ℝ (X → ℝ) := {
    carrier := {f | Bdd f}
    zero_mem' := Bdd.const _
    add_mem' := Bdd.add
    smul_mem' := fun c _ h => Bdd.smul h c
  }
  let C : PointedCone ℝ V := {
    carrier := {g | ∃ d : ℝ, ∀ t : ℝ, 0 ≤ t → ∃ f ∈ S, ∀ y, f y ≤ t * g.val y + d}
    zero_mem' := ⟨0, fun _ _ => ⟨0, hz, by simp⟩⟩
    add_mem' := by
      rintro a b ⟨d,hd⟩ ⟨e,he⟩
      refine ⟨d+e, fun t ht => ?_⟩
      obtain ⟨f,hf,hfa⟩ := hd t ht
      obtain ⟨g,hg,hgb⟩ := he t ht
      obtain ⟨h,hh,hhh⟩ := ha f hf g hg
      refine ⟨h, hh, fun y => (hhh y).trans ?_⟩
      change _ ≤ t * (a.val y + b.val y) + _
      linarith only [hfa y, hgb y]
    smul_mem' := by
      rintro ⟨r,hr⟩ g ⟨d,hd⟩
      refine ⟨d, fun t ht => ?_⟩
      obtain ⟨f,hf,hfg⟩ := hd (t*r) (mul_nonneg ht hr)
      refine ⟨f,hf,fun y => ?_⟩
      change _ ≤ t * (r * g.val y) + _
      rw [← mul_assoc]
      exact hfg y
  }
  let p : V →ₗ.[ℝ] ℝ := {
    domain := {
      carrier := {g | ∀ y, g.val y = g.val x}
      zero_mem' := fun _ => rfl
      add_mem' := fun h1 h2 y => congrArg₂ (·+·) (h1 y) (h2 y)
      smul_mem' := fun c _ h y => congrArg (c * ·) (h y)
    }
    toFun := {
      toFun := fun g => g.val.val x
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
    }
  }
  have hp : ∀ g : p.domain, g.val ∈ C → 0 ≤ p g := by
    rintro ⟨g,hg⟩ ⟨d,hd⟩
    change 0 ≤ g.val x
    by_contra! h
    obtain ⟨t, ht⟩ := exists_nat_gt ((d+1) / (-g.val x))
    obtain ⟨f,hf,hfg⟩ := hd t (Nat.cast_nonneg _)
    obtain ⟨y,hy⟩ := hw f hf 1 zero_lt_one
    specialize hfg y
    rw [hg y] at hfg
    rw [div_lt_iff₀ (by simpa using h)] at ht
    linarith only [hy, ht, hfg]
  have hc : ∀ g : V, (∀ y, 0 ≤ g.val y) → g ∈ C := by
    intro g hg
    exact ⟨0, fun t ht => ⟨0,hz, fun y => add_nonneg (mul_nonneg ht (hg y)) le_rfl⟩⟩
  have hdense : ∀ g : V, ∃ z : p.domain, z.val + g ∈ C := by
    intro g
    obtain ⟨d,h⟩ := g.prop
    refine ⟨⟨⟨fun _ => d,Bdd.const d⟩,fun _ => rfl⟩,hc _ fun y => ?_⟩
    change 0 ≤ d + g.val y
    exact neg_le_iff_add_nonneg.mp <| (neg_le_abs (g.val y)).trans (h y)
  obtain ⟨L, hL, hC⟩ := riesz_extension C p hp hdense
  obtain ⟨M,hM⟩ := L.exists_extend
  have eM (g : V) : M g.val = L g := DFunLike.congr_fun hM g
  let m : Mean X := {
    toLinearMap := M
    const' := fun c => (eM _).trans (hL ⟨⟨fun _ => c,Bdd.const c⟩,fun _ => rfl⟩)
    nonneg' := fun hg _ hd => (hC _ (hc ⟨_, Bdd.of_interval hg hd⟩ hg)).trans (eM _).ge
  }
  refine ⟨m, fun f hf => ?_⟩
  refine (hC _ ?_).trans (eM ⟨f,hb f hf⟩).ge
  have pow (n : ℕ) : ∃ g ∈ S, ∀ y, g y ≤ n * f y := by
    induction n with
    | zero => exact ⟨0,hz,by simp⟩
    | succ n ih =>
      obtain ⟨g,hg,h⟩ := ih
      obtain ⟨g',hg',h'⟩ := ha g hg f hf
      refine ⟨g',hg',fun y => (h' y).trans ?_⟩
      rw [Nat.cast_succ, add_mul, one_mul]
      exact add_le_add_left (h y) _
  obtain ⟨d, hd⟩ := hb f hf
  refine ⟨d, fun t ht => ?_⟩
  obtain ⟨g,hg,h⟩ := pow ⌊t⌋₊
  refine ⟨g,hg,fun y => (h y).trans ?_⟩
  have h₁ : (t-⌊t⌋₊) * (-f y) ≤ d :=
    (mul_le_mul_of_nonneg_left ((neg_le_abs _).trans (hd y))
        (sub_nonneg.mpr (Nat.floor_le ht))).trans
      (mul_le_of_le_one_left ((abs_nonneg _).trans (hd y))
        (by linarith only [Nat.lt_floor_add_one t]))
  change _ ≤ t * f y + _
  linarith only [h₁]

end OAI.NumberTheory.Beal.Mean

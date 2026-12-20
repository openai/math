module
public import OAI.NumberTheory.HeckeWeil.Flats.Speed.Box.Panel

/-!
# Box coefficients

A coefficient on a fixed summary, with the two phases
and all the tied edges contracted. We impose no truncation:
the coefficients recover the exact product of tag and catalyst tensors.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Flats.Speed.Box
open Stamp
open scoped Classical

-- Large nested data types
set_option synthInstance.maxSize 2048

namespace Data

variable {c : Scale} (g : Data c) (f : Focus c)
variable [PairAPI]

/-- Both panels with the assigned pins. Instead of explicitly
checking bridge ties, Phase 2 gets its demands from Phase 1. -/
def ink (x : g.Input f) (π : Perm f) (K : g.Book₁ f) (H : g.Book₂ f)
    (Y Z : g.Rolls f) : SignType :=
  (g.outer f).panel (g.pins₁ f x π) K Y *
  (g.inner f K).panel (g.pins₂ f x π K Y) H Z

def raw (x : g.Input f) (π : Perm f) (K : g.Book₁ f) (H : g.Book₂ f) : ℚ :=
  ∑ Y, ∑ Z, (g.ink f x π K H Y Z : ℚ)

/-- Integer coefficient, also summing over permutation and books
with checks for matching the tag and score. -/
def coeff (s : BoxScore f) (x : g.Input f) : ℚ :=
  ∑ π, ∑ K, ∑ H, if g.Matches f x π ∧ s = g.score f K H then g.raw f x π K H else 0

variable (x : g.Input f) (π : Perm f)

lemma coeff_matches (h : g.Matches f x π) (s) :
    g.coeff f s x =
      ∑ K, ∑ H, if s = g.score f K H then g.raw f x π K H else 0 := by
  unfold coeff
  rw [Fintype.sum_eq_single π]
  · simp [h]
  · intro j ne
    have : ¬ g.Matches f x j := by
      intro u
      apply ne
      exact DFunLike.coe_injective (u.symm.trans h)
    simp [this]

lemma coeff_bad (no : ¬ Function.Bijective x.1.dst) (s) : g.coeff f s x = 0 := by
  have nj (π) : ¬ g.Matches f x π := by
    intro h
    apply no
    rw [show x.1.dst = _ from h]
    exact π.bijective
  simp [coeff, nj]

omit [PairAPI] in
lemma has_perm (h : Function.Bijective x.1.dst) : ∃ π, g.Matches f x π :=
  ⟨Equiv.ofBijective x.1.dst h, rfl⟩

def weighted (K : g.Book₁ f) (H : g.Book₂ f) :=
  2 ^ (g.score f K H).exp.val * g.raw f x π K H

lemma coeff_tests (h : g.Matches f x π) (t : BoxScore f → ℚ) :
    ∑ s, 2 ^ s.exp.val * g.coeff f s x * t s =
    ∑ K, ∑ H, g.weighted f x π K H * t (g.score f K H) := by
  simp only [g.coeff_matches _ _ _ h, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun K _ => ?_
  rw [Finset.sum_comm]
  simp [mul_ite, ite_mul, weighted]

variable (K : g.Book₁ f)

/-- First phase, with bridges cut open. -/
def slice (Y : g.Rolls f) : ℚ :=
  2 ^ exponent K * ((g.outer f).panel (g.pins₁ f x π) K Y : ℚ)

lemma weighted_eq (H) :
    g.weighted f x π K H =
      ∑ Y, g.slice f x π K Y * (g.inner f K).closed (g.pins₂ f x π K Y) H := by
  unfold weighted raw
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun Y _ => ?_
  rw [← g.inner_eq]
  simp only [slice, ink, SignType.coe_mul, ← Finset.mul_sum, score]
  rw [zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0)]
  ring

/-- Sum with full exponent weights over Phase 2 keys; this checks
Phase 2 catalysts and Phase 1 bridges. Only closed Phase 1 left. -/
lemma integrate :
    ∑ H, g.weighted f x π K H =
    check (g.Paired₂ f x) * (g.outer f).closed (g.pins₁ f x π) K := by
  simp only [g.weighted_eq]
  rw [Finset.sum_comm, ← Layer.close_eq, ← mul_assoc, Finset.mul_sum]
  refine Finset.sum_congr rfl fun Y _ => ?_
  rw [← Finset.mul_sum, Layer.total _ _ (fun i => g.sound₂ f _), slice]
  by_cases v : g.Valid₁ f K
  · rw [g.ask₂ _ _ _ _ _ v]
    ring
  · rw [Layer.panel_zero (g.outer f) _ K Y v]
    simp

theorem total :
    ∑ s, 2 ^ s.exp.val * g.coeff f s x = x.1.eval * returnRail x.2 := by
  by_cases h : Function.Bijective x.1.dst
  · obtain ⟨π, m⟩ := g.has_perm f x h
    have eq := g.coeff_tests f x π m (fun _ => 1)
    simp only [mul_one, g.integrate] at eq
    rw [eq, ← Finset.mul_sum, Layer.total _ _ (fun _ => g.sound₁ f),
      g.ask₁ _ _ _ m, g.rail_eq]
    ring
  · simp [g.coeff_bad _ _ h, Call.eval, show ¬ x.1.Valid from fun e => h e.1]

end OAI.NumberTheory.HeckeWeil.Flats.Speed.Box.Data

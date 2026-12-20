module
public import OAI.NumberTheory.EllipticRank.Gate.Drum.Beam
public import OAI.NumberTheory.EllipticRank.ANG.Crossing

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gate

open Apex

open OAI.NumberTheory.RankCircuits DeskTheory
open Flow (Test)
open LEX LEX.Env LEX.Env.Trace
open ANG hiding tap
open Wind hiding Chart
open scoped Classical

variable {ι : Type} [Fintype ι] {E : Studio ι}

lemma agree_smul {A : Type} [AddCommGroup A] {x y : E.Ω → A}
    (a : ℤ) (h : Agree x y) : Agree (a • x) (a • y) :=
  h.map (a • AddMonoidHom.id A)

lemma color_smul {A : Type} [AddCommGroup A] {x : E.Ω → A}
    (a : ℤ) (h : Colorful x) : Colorful (a • x) :=
  h.map (a • ·)

lemma typed_lamp {l : Sector ι} {y : E.Ω → Dig} (n : ℕ) (h : Typed l y) :
    Typed l (lamp n y) :=
  h.map (fun d => (d.val : Bits n))

lemma color_lamp {y : E.Ω → Dig} (n : ℕ) (h : Colorful y) :
    Colorful (lamp n y) :=
  h.map (fun d => (d.val : Bits n))

variable {n : ℕ} {x : E.Ω → Bits n} {y : E.Ω → Dig}
    (j : Sector ι)

lemma proj_smul (a : ℤ) (h : Colorful x) :
    Agree (proj j (a • x)) (a • proj j x) :=
  proj_map j h (a • AddMonoidHom.id _)

lemma beam_smul (a : ℤ) (h : Colorful x) (g : Colorful y) :
    Agree (beam j (a • x) y) (a • beam j x y) := by
  rw [beam, smul_mul_assoc]
  exact proj_smul j a (h.mul (color_lamp _ g))

lemma proj_fin {I : Type} [Finite I] {x : I → E.Ω → Bits n} (h : ∀ i, Colorful (x i)) :
    Agree (proj j (∑ᶠ i, x i)) (∑ᶠ i, proj j (x i)) := by
  let := Fintype.ofFinite I
  rw [finsum_eq_sum_of_fintype,finsum_eq_sum_of_fintype]
  exact proj_sum _ fun _ _ => h _

lemma proj_beam {k : Sector ι} (e : j ≤ k) (h : Colorful x) (g : Colorful y) :
    Agree (proj j (beam k x y)) (beam j x y) :=
  proj_nested (h.mul (color_lamp _ g)) e

open Set
variable {k l m : Sector ι} {z : E.Ω → Dig}

abbrev DisjointSlope (m j : Sector ι) :=
  Disjoint (m : Set (Slope ι)) (j : Set (Slope ι))

lemma mirror_trip (via : Sector ι) (tx : Typed k x) (ty : Typed l y) (tz : Typed m z)
    (dis : DisjointSlope m j)
    (cover : ∀ p ∈ k.cone, ∀ q ∈ l.cone, ∀ r ∈ m.cone,
      p+q+r ∈ j.cone → (p+q+r) none = 1 → p+q ∈ via.cone) :
    Agree (beam j (beam via x y) z) (beam j (x * lamp n y) z) := by
  have a : Apart {()} (fun _ => via) := by simp [Apart]
  have h := triple_cover tx (typed_lamp _ ty) (typed_lamp _ tz) dis a
    (fun p hp q hq r hr ht e => ⟨(),by simp,cover p (interior_subset hp) q (interior_subset hq)
      r (interior_subset hr) (interior_subset ht) e⟩)
  rw [Finset.sum_singleton] at h
  exact h.symm

/-- Route through intermediate projection sectors. Under
disjointness, voting and coverage hypotheses we can effectively bypass
the intermediate projections. -/
lemma routed_trip {I : Type} [Finite I] (via : I → Sector ι)
    (tx : Typed k x) (ty : Typed l y) (tz : Typed m z)
    (dis : DisjointSlope m j)
    (c : ℤ) (w : I → ℤ) (value : ∀ i, w i ≠ 0 → w i = c)
    (apart : ∀ i u, i ≠ u → w i ≠ 0 → w u ≠ 0 →
      Disjoint (interior (via i : Set (Slope ι))) (interior (via u : Set (Slope ι))))
    (cover : c ≠ 0 → ∀ p ∈ k.cone, ∀ q ∈ l.cone, ∀ r ∈ m.cone,
      p+q+r ∈ j.cone → (p+q+r) none = 1 → ∃ i, w i ≠ 0 ∧ p+q ∈ (via i).cone) :
    Agree (∑ᶠ i, w i • beam j (beam (via i) x y) z) (c • beam j (x * lamp n y) z) := by
  let := Fintype.ofFinite I
  let s := Finset.univ.filter (w · ≠ 0)
  have a : Apart s via := fun i hi u hu ne =>
    apart i u ne (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hu).2
  have eq : (∑ᶠ i, w i • beam j (beam (via i) x y) z) =
      c • ∑ i ∈ s, beam j (beam (via i) x y) z := by
    rw [finsum_eq_sum_of_fintype,Finset.smul_sum,Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    split
    next h => rw [value i h]
    next h => simp [not_ne_iff.mp h]
  rw [eq]
  by_cases ne : c = 0
  · rw [ne,zero_smul,zero_smul]
  refine agree_smul c (triple_cover tx (typed_lamp _ ty) (typed_lamp _ tz) dis a ?_).symm
  intro p hp q hq r hr ht h
  obtain ⟨i,n,v⟩ := cover ne p (interior_subset hp) q (interior_subset hq)
    r (interior_subset hr) (interior_subset ht) h
  exact ⟨i,by simp [s,n],v⟩

section
variable {I : Type} [Finite I] {A : Type} [AddCommGroup A]

lemma fin_sub (f g : I → A) : (∑ᶠ i, (f i - g i)) = (∑ᶠ i, f i) - ∑ᶠ i, g i := by
  let := Fintype.ofFinite I
  simp only [finsum_eq_sum_of_fintype,Finset.sum_sub_distrib]

lemma fin_add (f g : I → A) : (∑ᶠ i, (f i + g i)) = (∑ᶠ i, f i) + ∑ᶠ i, g i := by
  let := Fintype.ofFinite I
  simp only [finsum_eq_sum_of_fintype,Finset.sum_add_distrib]

lemma smul_fin (c : ℤ) (f : I → A) : c • ∑ᶠ i, f i = ∑ᶠ i, c • f i := by
  let := Fintype.ofFinite I
  simp only [finsum_eq_sum_of_fintype,Finset.smul_sum]

lemma fin_smul (c : I → ℤ) (x : A) : (∑ᶠ i, c i) • x = ∑ᶠ i, c i • x := by
  let := Fintype.ofFinite I
  simp only [finsum_eq_sum_of_fintype,Finset.sum_smul]
end

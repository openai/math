module

public import OAI.NumberTheory.Langlands.BlochKato.TP.D1.Fills.Match
public import Mathlib.Algebra.Exact.Basic

/-!
# Filling by rising approximants
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.D1

open Function
open scoped ENNReal

variable {E : Point} {X Y Z W : Type}
 [AddCommGroup X] [Module E.R X] [AddCommGroup Y] [Module E.R Y]
 [AddCommGroup Z] [Module E.R Z] [AddCommGroup W] [Module E.R W]

abbrev miss (E : Point) {X Y : Type}
 [AddCommGroup X] [Module E.R X] [AddCommGroup Y] [Module E.R Y]
 (f : X →ₗ[E.R] Y) :=
  E.length (Y ⧸ f.range)

/-- If every element of U is congruent to some element of V modulo p,
the defect of containment in p can only go up from U to V. -/
lemma share {p U V : Submodule E.R X}
    (h : ∀ x ∈ U, ∃ y ∈ V, x-y ∈ p) :
    E.h (U : Set X) p ≤ E.h (V : Set X) p := by
  have t : U.map p.mkQ ≤ V.map p.mkQ := by
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨y,hy,k⟩ := h x hx
    have : p.mkQ (x-y) = 0 := by rwa [← LinearMap.mem_ker, Submodule.ker_mkQ]
    exact ⟨y,hy, (sub_eq_zero.mp (by rw [← map_sub]; exact this)).symm⟩
  simpa [Point.length_map] using E.length_mono t

lemma miss_desc {p : Submodule E.R X} (r : Y →ₗ[E.R] X) (l : Z →ₗ[E.R] Y)
    (gen : ∀ z, r (l z) ∈ p) :
    E.h (r.range : Set X) p ≤ miss E l := by
  have u : l.range ≤ (p.mkQ ∘ₗ r).ker := by
    rintro _ ⟨z,rfl⟩
    simpa using gen z
  have t := E.h_mono (Set.Subset.refl Set.univ) u
  rw [← E.length_range,LinearMap.range_comp,E.length_map,Submodule.ker_mkQ,
    ← E.length_quotient] at t
  exact t

lemma Fills.length {g : X → Prop} (s : E.Stone X) (fin : E.length X ≠ ⊤)
    (h : ∀ p : Submodule E.R X, (∀ x, g x → x ∈ p) → E.length X ≤ E.length p) :
    Fills E g := by
  intro p cp mem
  have z : E.h (Set.univ : Set X) (p : Set X) = 0 := by
    apply le_zero_iff.mp
    apply (ENNReal.add_le_add_iff_right
      (ne_top_of_le_ne_top fin (E.length_submodule_le p))).mp
    have t := E.h_add_length (le_top (a:=p))
    simpa using t.le.trans (by simpa using h p mem)
  exact fun x => s.reflect cp z (Set.mem_univ x)

/-- The length of a high approximant is bounded by the length spanned by generators
when it is obtainable modulo generators by a lower one already generated up to arbitrarily
small error. -/
lemma length_gush {p U : Submodule E.R X} {ε : ℝ≥0∞}
    (r : Y →ₗ[E.R] X) (l : Z →ₗ[E.R] Y) (small : miss E l ≤ ε)
    (gen : ∀ z, r (l z) ∈ p)
    (get : ∀ x ∈ U, ∃ y, x - r y ∈ p) :
    E.length U ≤ E.length p + ε := by
  rw [← E.h_add_length_inf U p, add_comm]
  refine add_le_add (E.length_mono inf_le_right)
    (le_trans ?_ ((miss_desc r l gen).trans small))
  apply share
  intro x hx
  obtain ⟨y,h⟩ := get x hx
  exact ⟨_,⟨y,rfl⟩,h⟩

lemma miss_surj {l : X →ₗ[E.R] Y} {k : Z →ₗ[E.R] W} (r : Y →ₗ[E.R] W)
    (s : Surjective r) (gen : ∀ x, r (l x) ∈ k.range) :
    miss E k ≤ miss E l := by
  simpa [LinearMap.range_eq_top.mpr s,miss,E.length_quotient] using miss_desc r l gen

lemma miss_exact {l : X →ₗ[E.R] Y} (r : Y →ₗ[E.R] Z) (h : Exact l r) :
    miss E l ≤ E.length Z := by
  have ker : r.ker = l.range := by ext; apply h
  rw [miss,E.length_quotient,← ker,← E.length_range]
  exact E.length_submodule_le _

end OAI.NumberTheory.Langlands.BlochKato.TP.D1

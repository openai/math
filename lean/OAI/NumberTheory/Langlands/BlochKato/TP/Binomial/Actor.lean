module

public import OAI.NumberTheory.Langlands.BlochKato.TP.MPoly.Poly

/-!
# Marker multiplier laws

Positive box widths; lower bound implicitly
zero. Amounts nonnegative rationals. Polynomial inputs integral.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Binomial

open MPoly MvPolynomial

variable {μ : Type}

/-- Cost at output. -/
def rate (f : Poly μ) : ℝ := h f + ((f.support.card - 1 : ℕ) : ℝ)

/-- Splitting intervals in the additivity relation. Interval i retains fractions
`front i` of the first operator and `back i` of the second.
Always `front + back + gap = 1`. -/
def front {d : ℕ} (i : Fin (d+1)) : ℚ := i.val / (d + 2)
def back {d : ℕ} (i : Fin (d+1)) : ℚ := ((d:ℚ) - i.val) / (d + 2)
def gap (d : ℕ) : ℚ := 2 / (d + 2)

/-- Marker degree bound for residual terms, both input and output. -/
def tailWidth (f g : Poly μ) (r : ℚ) (d : ℕ) : μ → ℝ :=
  (r * (gap d : ℝ)) • (width f ⊔ width g)

/-- Arithmetic cost for residual terms at source. -/
def tailFee (f g : Poly μ) (r : ℚ) (d : ℕ) : ℝ :=
  r * (1 + gap d * max (h f) (h g))

/-- Arithmetic cost for residual terms at output; no entropy saving needed. -/
def tailRate (f g : Poly μ) (r : ℚ) : ℝ :=
  r * (max (rate f) (rate g) + 1)

/-- Marker actors with a nonnegative-box predicate and principal multipliers.
Input side obtained from TF, then Diagonal Join; output side after
Spectral assembly. Typically only care about integral polynomials at
nonnegative amounts. -/
structure Ink (μ R : Type) where
  /-- Shift fits [0,h] on the arithmetic axis, respective [0,w j] on markers. -/
  ok : R → ℝ → (μ → ℝ) → Prop
  write : Poly μ → ℚ → R

namespace Ink

variable {R : Type} [CommSemiring R] (p : Ink μ R)

/-- Multiplication by a zero-shift unit, i.e. preserving in both directions. -/
def Twin (x y : R) : Prop :=
  ∃ a b : R, p.ok a 0 0 ∧ p.ok b 0 0 ∧ a * b = 1 ∧ x = y * a

structure Square : Prop where
  write_at_zero : ∀ f : Poly μ, Integral f → p.write f 0 = 1
  write_zero : ∀ r : ℚ, 0 < r → p.write 0 r = 0
  write_one : ∀ r : ℚ, 0 ≤ r → p.Twin (p.write 1 r) 1
  write_mul : ∀ f g : Poly μ, Integral f → Integral g → ∀ r : ℚ, 0 ≤ r →
    p.Twin (p.write (f*g) r) (p.write f r * p.write g r)
  write_both : ∀ f : Poly μ, Integral f → ∀ r s : ℚ, 0 ≤ r → 0 ≤ s →
    p.Twin (p.write f (r+s)) (p.write f r * p.write f s)

/-- A split at the indicated residual fee. -/
def Split (f g : Poly μ) (r : ℚ) (d : ℕ) (b : ℝ) : Prop :=
  ∃ R' : Fin (d+1) → R, (∀ i, p.ok (R' i) b (tailWidth f g r d)) ∧
    p.write (f+g) r = ∑ i, p.write f (r * front i) * p.write g (r * back i) * R' i

/-- Laws at source. -/
structure Raw : Prop extends p.Square where
  limit : ∀ f : Poly μ, Integral f → ∀ r : ℚ, 0 ≤ r →
    p.ok (p.write f r) (r * h f) ((r:ℝ) • width f)
  split : ∀ f g : Poly μ, Integral f → Integral g → ∀ r : ℚ, 0 < r →
    ∀ d : ℕ, 1 ≤ d → p.Split f g r d (tailFee f g r d)

/-- Laws at output. -/
structure Realized : Prop extends p.Square where
  limit : ∀ f : Poly μ, Integral f → ∀ r : ℚ, 0 ≤ r →
    p.ok (p.write f r) (r * rate f) ((r:ℝ) • width f)
  split : ∀ f g : Poly μ, Integral f → Integral g → ∀ r : ℚ, 0 < r →
    ∀ d : ℕ, 1 ≤ d → p.Split f g r d (tailRate f g r)

/-- Translation identifications; supplied after Join, inherited downstream. -/
structure Anchored (sca : K → ℚ → R) (mrk : μ → ℚ → R) : Prop where
  scalar : ∀ a : K, IsIntegral ℤ a → a ≠ 0 → ∀ r : ℚ, 0 ≤ r →
    p.Twin (p.write (C a) r) (sca a r)
  marker : ∀ i : μ, ∀ r : ℚ, 0 ≤ r →
    p.Twin (p.write (X i) r) (mrk i r)

end Ink

section bounds

lemma rate_nonneg (f : Poly μ) : 0 ≤ rate f :=
  add_nonneg (h_nonneg f) (Nat.cast_nonneg _)

lemma front_nonneg {d : ℕ} (i : Fin (d+1)) : 0 ≤ front i := by
  unfold front; positivity

lemma back_nonneg {d : ℕ} (i : Fin (d+1)) : 0 ≤ back i :=
  div_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr (Nat.lt_succ_iff.mp i.isLt))) (by positivity)

lemma gap_pos (d : ℕ) : 0 < gap d := by unfold gap; positivity

lemma whole {d : ℕ} (i : Fin (d+1)) : front i + back i + gap d = 1 := by
  unfold front back gap
  rw [← add_div, ← add_div, add_sub_cancel, div_self]
  positivity

lemma front_add_back_le {d : ℕ} (i : Fin (d+1)) : front i + back i ≤ 1 :=
  (le_add_of_nonneg_right (gap_pos d).le).trans_eq (whole i)

lemma tailWidth_nonneg (f g : Poly μ) {r : ℚ} (hr : 0 ≤ r) (d : ℕ) :
    0 ≤ tailWidth f g r d :=
  smul_nonneg (mul_nonneg (Rat.cast_nonneg.mpr hr) (Rat.cast_nonneg.mpr (gap_pos d).le))
    ((width_nonneg _).trans le_sup_left)

end bounds

namespace Ink

variable {R S : Type} [CommSemiring R] [CommSemiring S]

/-- Transport write along a ring map; can use any (possibly looser)
ok predicate preserved by it. -/
def render (p : Ink μ R) (map : R →+* S) (ok : S → ℝ → (μ → ℝ) → Prop) :
    Ink μ S :=
  ⟨ok, fun f r => map (p.write f r)⟩

variable {p : Ink μ R}
  (φ : R →+* S) {ok : S → ℝ → (μ → ℝ) → Prop}
  (hp : ∀ x h w, p.ok x h w → ok (φ x) h w)

include hp

lemma Twin.render {x y : R} (ht : p.Twin x y) :
    (p.render φ ok).Twin (φ x) (φ y) := by
  obtain ⟨a,b,ha,hb,hab,rfl⟩ := ht
  exact ⟨_,_, hp _ _ _ ha, hp _ _ _ hb, by rw [← map_mul, hab, map_one], map_mul ..⟩

lemma Square.render (hs : p.Square) : (p.render φ ok).Square := by
  constructor
  · intro f hf
    exact (congrArg φ (hs.write_at_zero _ hf)).trans (map_one _)
  · intro r hr
    exact (congrArg φ (hs.write_zero _ hr)).trans (map_zero _)
  · intro r hr
    simpa only [map_one] using! (hs.write_one _ hr).render φ hp
  · intro f g hf hg r hr
    simpa only [map_mul] using! (hs.write_mul _ _ hf hg _ hr).render φ hp
  · intro f hf r s hr hs'
    simpa only [map_mul] using! (hs.write_both _ hf _ _ hr hs').render φ hp

lemma Split.render {f g : Poly μ} {r : ℚ} {d : ℕ} {b : ℝ}
    (hs : p.Split f g r d b) : (p.render φ ok).Split f g r d b := by
  obtain ⟨R',ho,eq⟩ := hs
  refine ⟨fun i => φ (R' i), fun i => hp _ _ _ (ho i), ?_⟩
  simpa only [map_sum, map_mul] using! congrArg φ eq

lemma Raw.render (hs : p.Raw) : (p.render φ ok).Raw :=
  ⟨hs.toSquare.render φ hp,
   fun _ hf _ hr => hp _ _ _ (hs.limit _ hf _ hr),
   fun _ _ hf hg _ hr _ hd => (hs.split _ _ hf hg _ hr _ hd).render φ hp⟩

lemma Realized.render (hs : p.Realized) : (p.render φ ok).Realized :=
  ⟨hs.toSquare.render φ hp,
   fun _ hf _ hr => hp _ _ _ (hs.limit _ hf _ hr),
   fun _ _ hf hg _ hr _ hd => (hs.split _ _ hf hg _ hr _ hd).render φ hp⟩

lemma Anchored.render {sca : K → ℚ → R} {mrk : μ → ℚ → R}
    (hs : p.Anchored sca mrk) :
    (p.render φ ok).Anchored (fun a r => φ (sca a r)) (fun i r => φ (mrk i r)) :=
  ⟨fun _ ha hn _ hr => (hs.scalar _ ha hn _ hr).render φ hp,
   fun i _ hr => (hs.marker i _ hr).render φ hp⟩

end Ink

end OAI.NumberTheory.Langlands.BlochKato.TP.Binomial

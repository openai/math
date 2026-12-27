module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Base
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.CallLaw
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# The lift

A pointed isometric lift between arithmetic bodies, still isometric
on the specialized distances. We need:

* the dyadic Gaussian lift on the lifted points;
* intertwining of the minimizations (for bounded references);
* the upper bound on height.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Restrict
open H2 CAT SharedCat ProbabilityTheory
open scoped BigOperators

variable {Y : Type} [CompleteLattice Y] [MetricSpace Y] [LengthLattice Y]
variable {X : Type} [CompleteLattice X] [MetricSpace X] [LengthLattice X]
variable {V : Type} {wt : V → ℝ}

structure Twin (A : Body X wt) (B : Body Y wt) where
  lift : A.C → B.C
  lift_zero : lift 0 = 0
  dist_lift (c d) : dist (lift c) (lift d) = dist c d
  loc (v c d) : dist (B.R v (lift c)) (B.R v (lift d)) = dist (A.R v c) (A.R v d)
  height (c) : B.h (lift c) ≤ A.h c
  prox (s : Finset V) {c z} (hc : Bound 0 c) (hz : Bound 0 z) :
    B.mini s (lift c) (lift z) = lift (A.mini s c z)
  mass : H2.mass B.C = 1
  dyadic (k : ℕ) : ∃ g : (Fin (2^k) → A.C) → B.C,
    (∀ c, g (fun _ => c) = lift c) ∧
    (∀ c, disp 0 (g c) = gaussianReal 0 (dist 0 (g c)^2).toNNReal) ∧
    (∀ c d, dist (g c) (g d)^2 = 𝔼 i, dist (c i) (d i)^2)

namespace Twin
attribute [simp] lift_zero dist_lift

variable {A : Body X wt} {B : Body Y wt} (T : Twin A B)

/-- One level of the dyadic lift. -/
structure Fan (k : ℕ) where
  g : (Fin (2^k) → A.C) → B.C
  diag (c) : g (fun _ => c) = T.lift c
  gaussian (c) : disp 0 (g c) = gaussianReal 0 (dist 0 (g c)^2).toNNReal
  isom (c d) : dist (g c) (g d)^2 = 𝔼 i, dist (c i) (d i)^2

lemma fan (k) : Nonempty (T.Fan k) :=
  let ⟨_,d,g,i⟩ := T.dyadic k
  ⟨⟨_,d,g,i⟩⟩

namespace Fan
variable {T} {k : ℕ} (F : T.Fan k)

lemma norm_sq (c) : dist 0 (F.g c)^2 = 𝔼 i, dist 0 (c i)^2 := by
  simpa [F.diag] using F.isom (fun _ => 0) c

lemma g_scale (t : ℝ) (c : Fin (2^k) → A.C) :
    F.g (fun i => scale t (c i)) = scale t (F.g c) := by
  have ray : Ray (fun s => F.g (fun i => scale s (c i))) (dist 0 (F.g c)) := by
    intro u v hu hv
    apply (sq_eq_sq₀ dist_nonneg (by positivity)).mp
    rw [F.isom, mul_pow, F.norm_sq, Finset.mul_expect]
    simp only [ray_scale _ hu hv, mul_pow]
  simpa using ray.eq_scale (by simp [F.diag]) (le_max_right t 0)

lemma g_plus (c d : Fin (2^k) → A.C) :
    F.g (fun i => plus (c i) (d i)) = plus (F.g c) (F.g d) := by
  simp only [plus, mid, F.g_scale]
  congr 1
  have h : (1/2 : ℝ) ∈ Set.Icc 0 1 := by constructor <;> norm_num
  refine IsMix.eq_mix ⟨?_, ?_⟩ h
  · apply le_of_eq
    apply (sq_eq_sq₀ dist_nonneg (by positivity)).mp
    rw [F.isom, mul_pow, F.isom, Finset.mul_expect]
    simp only [(isMix_mix h _ _).left, mul_pow]
  · apply le_of_eq
    apply (sq_eq_sq₀ dist_nonneg (mul_nonneg (sub_nonneg.mpr h.2) dist_nonneg)).mp
    rw [F.isom, mul_pow, F.isom, Finset.mul_expect]
    simp only [(isMix_mix h _ _).right, mul_pow]

end Fan

lemma lift_scale (t : ℝ) (c) : T.lift (scale t c) = scale t (T.lift c) := by
  obtain ⟨F⟩ := T.fan 0
  rw [← F.diag (scale ..), ← F.diag c, ← F.g_scale]

lemma lift_plus (c d) : T.lift (plus c d) = plus (T.lift c) (T.lift d) := by
  obtain ⟨F⟩ := T.fan 0
  rw [← F.diag (plus ..), ← F.diag c, ← F.diag d, ← F.g_plus]

@[simp] lemma norm_lift (c) : dist 0 (T.lift c) = dist 0 c := by
  simpa using T.dist_lift 0 c

lemma gaussian (c) :
    disp 0 (T.lift c) = gaussianReal 0 (dist 0 c ^ 2).toNNReal := by
  obtain ⟨F⟩ := T.fan 0
  rw [← F.diag c, F.gaussian,F.diag,T.norm_lift]

def ports {V' : Type} {wt' : V' → ℝ} (e : V' ↪ V) (we : ∀ v, wt' v = wt (e v)) :
    Twin (A.ports e we) (B.ports e we) where
  lift := T.lift
  lift_zero := T.lift_zero
  dist_lift := T.dist_lift
  loc _ := T.loc _
  height := T.height
  mass := T.mass
  dyadic := T.dyadic
  prox s {_ _} hc hz := by rw [Body.mini_ports, Body.mini_ports]; exact T.prox _ hc hz

end Twin
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Restrict

module

public import OAI.NumberTheory.HeckeWeil.AR.BaryRelation
public import OAI.NumberTheory.HeckeWeil.AR.ConvexCost

/-!
# Jensen and contraction inequalities

Apply barycenter compatibility to epigraph relations, noting real
barycenter is the usual average.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.HeckeWeil.AR

open scoped BigOperators unitInterval

namespace RealCat

scoped instance : Cat ℝ where
  comparison := by
    constructor
    intro a b t
    refine ⟨(1 - (t : ℝ)) * a + t * b, fun z => ?_⟩
    simp only [Real.dist_eq, sq_abs]
    exact le_of_eq (by ring)
  complete := inferInstance

end RealCat

open scoped RealCat

lemma real_chord (a b : ℝ) (t : I) :
    chord a b t = (1 - (t : ℝ)) * a + t * b := by
  symm
  apply eq_chord
  · rw [dist_comm, Real.dist_eq, Real.dist_eq,
      show a - ((1 - (t : ℝ)) * a + t * b) = t * (a - b) by ring, abs_mul, abs_of_nonneg t.2.1]
  · rw [Real.dist_eq, Real.dist_eq,
      show (1 - (t : ℝ)) * a + t * b - b = (1 - (t : ℝ)) * (a - b) by ring, abs_mul,
      abs_of_nonneg (sub_nonneg.mpr t.2.2)]

variable {ι X : Type*} [Fintype ι] [Nonempty ι] [Cat X]

lemma real_bar (x : ι → ℝ) : bar x = 𝔼 i, x i := by
  have cost (p : ℝ) : barCost x p =
      (𝔼 i, (x i) ^ 2) + p ^ 2 - (𝔼 i, x i) * (2 * p) := by
    calc
      _ = 𝔼 i, ((x i) ^ 2 + p ^ 2 - x i * (2 * p)) :=
        Finset.expect_congr rfl fun i _ => by rw [Real.dist_eq, sq_abs]; ring
      _ = _ := by
        rw [Finset.expect_sub_distrib, Finset.expect_add_distrib,
          Fintype.expect_const, ← Finset.expect_mul]
  apply bar_eq
  rw [cost, cost]
  linarith [sq_nonneg (bar x - 𝔼 i, x i)]

lemma bar_jensen {f : X → WithTop ℝ} (hc : LowerSemicontinuous f)
    (hg : GeoConvex f) {x : ι → X} {b : ι → ℝ}
    (h : ∀ i, f (x i) ≤ b i) :
    f (bar x) ≤ ↑(𝔼 i, b i : ℝ) := by
  rw [← real_bar]
  refine bar_rel (fun x (b : ℝ) => f x ≤ b) ?_ ?_ h
  · exact hc.isClosed_epigraph.preimage (continuous_fst.prodMk
      (WithTop.continuous_coe.comp continuous_snd))
  · intro _ _ hx _ _ hy t
    rw [real_chord]; exact hg.bound hx hy t

lemma bar_dist (x y : ι → X) : dist (bar x) (bar y) ≤ 𝔼 i, dist (x i) (y i) := by
  rw [← real_bar]
  refine bar_rel₃ (fun x y b => dist x y ≤ b)
    (isClosed_le (continuous_fst.dist continuous_snd.fst) continuous_snd.snd)
    ?_ (fun _ => le_rfl)
  intro _ _ _ hx _ _ _ hy t
  rw [real_chord]
  exact (dist_chord_le ..).trans (add_le_add
    (mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr t.2.2))
    (mul_le_mul_of_nonneg_left hy t.2.1))

lemma bar_chord (x y : X) (u : ι → I) (t : I)
    (ht : (t : ℝ) = 𝔼 i, (u i : ℝ)) :
    bar (fun i => chord x y (u i)) = chord x y t := by
  apply eq_chord
  · have h := bar_dist (fun i => chord x y (u i)) (fun _ => x)
    simp only [bar_const, dist_chord_left, ← Finset.expect_mul, ← ht] at h
    exact h
  · have h := bar_dist (fun i => chord x y (u i)) (fun _ => y)
    simp only [bar_const, dist_chord_right, ← Finset.expect_mul, Finset.expect_sub_distrib,
      Fintype.expect_const, ← ht] at h
    exact h

end OAI.NumberTheory.HeckeWeil.AR

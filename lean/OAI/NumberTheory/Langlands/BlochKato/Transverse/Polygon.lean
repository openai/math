module

public import OAI.NumberTheory.Langlands.BlochKato.Transverse.Stripe
public import OAI.NumberTheory.Langlands.BlochKato.Transverse.Bands

/-!
# Polygon area

For nonnegative curvatures the joint loss of all mesh triangles
is half the squared curve norm times rank.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Transverse

open Section Filter
open scoped ENNReal

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {F : Fam B.D}

variable {g : Gap F} {p : Nat.Primes} {r : ℝ}

variable {m : Mesh} {P : Curve m} {x : F}

/-- Kernel of polygon reduction. Take inf together with x
(in case the mesh is empty). -/
def polygon (p : Nat.Primes) (P : Curve m) (x : F) :=
  x ⊓ ⨅ i : m.Index, F.triangle p i.val (P.eval i.val) x

variable (p P x)

lemma polygon_le : polygon p P x ≤ x := inf_le_left

lemma polygon_le_triangle (i : m.Index) :
    polygon p P x ≤ F.triangle p i.val (P.eval i.val) x :=
  inf_le_right.trans (iInf_le _ i)

lemma monoCut_le_polygon {a b} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : ∀ i : m.Index, P.eval i.val ≤ a + i.val * b) :
    F.monoCut p a b x ≤ polygon p P x :=
  le_inf (F.monoCut_le p ha hb _) (le_iInf fun i =>
    F.monoCut_le_triangle _ _ ha hb (h i) _)

variable {p P x}

lemma stripe_bands (h : 0 ≤ P.curv) (y) :
    stripe g p x y 0 (extent P) = ∑ i, stripe g p x y (start P i) (stop P i) :=
  bands_chain h _ (stripe_self ..) (fun _ _ => stripe_add g p x y)

open scoped RealInnerProductSpace in
lemma bands_sum (P Q : Curve m) (r : ℝ) :
    (∑ i, P.curv i * (Q.eval i.val - r * (i.val * (start P i + stop P i))/2)) =
      ⟪P,Q⟫ - r * ‖P‖^2 / 2 := by
  rw [← Curve.pair_eq_inner, Curve.pair, ← bands_moment, Finset.mul_sum, Finset.sum_div,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

lemma Film.polygon_area (f : Film g p x r) (h : 0 ≤ P.curv) :
    g x (polygon p P x) = ENNReal.ofReal (r * ‖P‖^2 / 2) := by
  let q (i : m.Index) := r * P.curv i * (P.eval i.val - i.val * (start P i + stop P i)/2)
  have qn (i) : 0 ≤ q i := by
    refine mul_nonneg (mul_nonneg f.nonneg (h i)) ?_
    rw [mul_div_assoc]
    exact band_nonneg h i (by linarith only [start_le_stop h i])
      (by linarith only [start_le_stop h i])
  have tail : F.monoCut p 0 (extent P) x ≤ polygon p P x :=
    monoCut_le_polygon _ _ _ le_rfl (extent_nonneg h) (fun i => by
      rw [zero_add]; exact extent_support h _)
  have cost (i : m.Index) :
      stripe g p x (polygon p P x) (start P i) (stop P i) = ENNReal.ofReal (q i) := by
    unfold q
    rw [← band_length]
    refine f.trapezoid _ _ (start_nonneg h i) (start_le_stop h i) fun v hv hv' => ?_
    have ha := band_nonneg h i hv hv'
    exact ⟨ha, g.zero (monoCut_le_polygon _ _ _ ha ((start_nonneg h i).trans hv)
      (fun j => band_support h i hv hv' _)),
      g.zero ((polygon_le_triangle _ _ _ i).trans
        (F.triangle_le_rect _ _ i.pos.le (sub_add_cancel ..).le _))⟩
  rw [stripe_tail g p x _ (extent_nonneg h), g.zero tail, add_zero, stripe_bands h]
  simp only [cost]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => qn i)]
  congr 1
  calc
    _ = r * (∑ i, P.curv i * (P.eval i.val - 1 * (i.val * (start P i + stop P i))/2)) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by simp [q,mul_assoc]
    _ = _ := by rw [bands_sum, real_inner_self_eq_norm_sq]; ring

end OAI.NumberTheory.Langlands.BlochKato.Transverse

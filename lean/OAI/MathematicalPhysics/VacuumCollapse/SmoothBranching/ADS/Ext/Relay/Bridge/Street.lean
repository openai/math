module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Bridge.Bulb
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.AxK.ExteriorEllAxialKAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.BigZ

/-!
# Bridge: passing to Cartesian coordinates

Some helpers for our convention of writing the polar map in terms
of *scaled* radial displacement.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Bridge

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped KArith

open Ultra ZoomCalc
open scoped Matrix

def cartRaw (s : ℝ) (x : Fin 4 → ℝ) :=
  Ax.polar ![x 0, x 1, 3 + s * x 2, x 3]

variable [Zoom]

variable {s : K} {x : KV 4}

section
variable [AxK.Theory]

lemma cart_reads {t : Hy ℝ} {y : Hy (Fin 4 → ℝ)}
    (hs : Reads s t) (hx : Reads x y) :
    Reads (cart s x) (cartRaw t y) := by
  apply AxK.model_polar (Set.mem_univ _)
  intro i
  fin_cases i
  · exact hx 0
  · exact hx 1
  · exact (Reads.ofNat 3).add (hs.mul (hx 2))
  · exact hx 3

lemma cart_lifts (s : K) : Lifts (cart s) :=
  let ⟨_, ht⟩ := exists_reads s
  ⟨_, fun _ _ _ hx => cart_reads ht hx⟩

lemma cart_hol (hs : Price 0 s) (x : KV 4) : Hol (cart s) (disc 0 x) := by
  apply (AxK.hol_polar (physical s x)).comp
  · have h : Hol (fun x => x) (disc 0 x) := .id
    apply hol_pi_iff.mpr
    intro i; fin_cases i
    · exact h.apply 0
    · exact h.apply 1
    · exact (Hol.const 3).add ((Hol.const s).mul (h.apply 2))
    · exact h.apply 3
  · intro y (hy : High 0 (y - x))
    apply high_pi_iff.mpr
    intro i; fin_cases i
    · exact hy.apply 0
    · exact hy.apply 1
    · change High 0 (3 + s * y 2 - (3 + s * x 2))
      rw [add_sub_add_left_eq_sub, ← mul_sub]
      exact zero_add (0 : ℝ) ▸ hs.mul_high (hy.apply 2)
    · exact hy.apply 3

variable [ArcTheory]

lemma cart_speed {A : Type} [Add A] [SMul K A] {f : A → KV 4} {a u : A} {v : KV 4}
    (h : HasDifZ f a u v) (s : K) :
    HasDifZ (fun t => cart s (f t)) a u (tangent s (f a) v) := by
  have d : HasDifZ (fun t => physical s (f t)) a u (bodily s v) := by
    apply hasDifZ_pi_iff.mpr
    intro i; fin_cases i
    · exact h.apply 0
    · exact h.apply 1
    · exact ((HasDifZ.const 3).add ((h.apply 2).const_smul s)).congr_value (zero_add _)
    · exact h.apply 3
  exact (d.comp ⟨0, AxK.hol_polar _⟩).congr_value (AxK.difZ_polar ..)

lemma cart_tangent (s : K) (x v : KV 4) : HasDifZ (cart s) x v (tangent s x v) :=
  cart_speed HasDifZ.id _

end

open ZoomCalc.Cart

private lemma weaken {x y c : K} (hx : |x| ≤ c) (hy : |y| ≤ 1) : |x * y| ≤ c := by
  rw [abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) hy).trans hx

section
variable [GenericTheory]
open ZoomCalc.BigZ

lemma polar_jac_bound (x : KV 4) (hx : |x 2| ≤ 4) : size (AxK.polarJac x) ≤ 4 := by
  have hn : |-(x 2)| ≤ 4 := by simpa using hx
  have z : |(0 : K)| ≤ 4 := by norm_num
  have o : |(1 : K)| ≤ 4 := by norm_num
  have cs (x : K) : |K.cos x| ≤ 4 := (K.abs_cos_le_one x).trans (by norm_num)
  apply size_matrixK_le_iff.mpr
  intro i j
  fin_cases i <;> fin_cases j <;> try exact z
  · exact o
  · exact weaken (weaken hn (K.abs_cos_le_one _)) (K.abs_sin_le_one _)
  · exact weaken (cs _) (K.abs_cos_le_one _)
  · exact weaken (weaken hn (K.abs_sin_le_one _)) (K.abs_cos_le_one _)
  · exact weaken (weaken hx (K.abs_cos_le_one _)) (K.abs_cos_le_one _)
  · exact weaken (cs _) (K.abs_sin_le_one _)
  · exact weaken (weaken hn (K.abs_sin_le_one _)) (K.abs_sin_le_one _)
  · exact (K.abs_sin_le_one _).trans (by norm_num)
  · exact weaken hx (K.abs_cos_le_one _)

lemma tangent_size (hx : |3 + s * x 2| ≤ 4) (v) :
    size (tangent s x v) ≤ 16 * size (bodily s v) := by
  refine (size_mulVec_le_of_le (polar_jac_bound (physical s x) hx) le_rfl).trans ?_
  rw [Fintype.card_fin, ← mul_assoc]
  norm_num

omit [GenericTheory] in
private lemma step {a b x y c p q : K} (ha : |a| ≤ c) (hy : |y| ≤ 1)
    (hab : |a - b| ≤ p) (hxy : |x - y| ≤ q) :
    |a * x - b * y| ≤ p + c * q := by
  rw [show a * x - b * y = (a - b) * y + a * (x - y) by ring]
  refine (abs_add_le ..).trans (add_le_add (weaken hab hy) ?_)
  rw [abs_mul]
  exact mul_le_mul ha hxy (abs_nonneg _) ((abs_nonneg _).trans ha)

lemma polar_lip (hx : |x 2| ≤ 4) (y : KV 4) :
    size (AxK.polar x - AxK.polar y) ≤ 10 * size (x - y) := by
  let d := size (x - y)
  have dd : 0 ≤ d := size_nonneg _
  have l (i) : |x i - y i| ≤ d := abs_apply_le_size (x - y) _
  have c (i) := (K.abs_cos_sub_cos_le _ _).trans (l i)
  have s (i) := (K.abs_sin_sub_sin_le _ _).trans (l i)
  have triple {a b : K} (hb : |b| ≤ 1) (e : |a - b| ≤ d) :
      |x 2 * (K.cos (x 3) * a) - y 2 * (K.cos (y 3) * b)| ≤ 10 * d :=
    (step hx (weaken (K.abs_cos_le_one _) hb) (l 2)
      (step (K.abs_cos_le_one _) hb (c 3) e)).trans (by karith [dd])
  apply size_vector_le_iff.mpr
  intro i
  change _ ≤ 10 * d
  fin_cases i
  · exact (l 0).trans (by karith [dd])
  · exact triple (K.abs_cos_le_one _) (c 1)
  · exact triple (K.abs_sin_le_one _) (s 1)
  · exact (step hx (K.abs_sin_le_one _) (l 2) (s 3)).trans (by karith [dd])

lemma cart_lip (hs : |s| ≤ 1) (hx : |3 + s * x 2| ≤ 4) (y : KV 4) :
    size (cart s x - cart s y) ≤ 10 * size (x - y) := by
  refine (polar_lip (x := physical s x) hx _).trans
    (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  apply size_vector_le_iff.mpr
  intro i
  have b := abs_apply_le_size (x - y) i
  fin_cases i <;> try exact b
  change |3 + s * x 2 - (3 + s * y 2)| ≤ _
  rw [add_sub_add_left_eq_sub, ← mul_sub, mul_comm]
  exact weaken b hs

end

open AxK

lemma tangent_eq (s : K) (x v : KV 4) :
    let r := 3 + s * x 2
    let c := K.cos (x 3)
    let b := K.sin (x 3)
    let cyl := r * c
    let A := s * v 2 * c - r * b * v 3
    tangent s x v = vec4 (v 0)
      (K.cos (x 1) * A - K.sin (x 1) * cyl * v 1)
      (K.sin (x 1) * A + K.cos (x 1) * cyl * v 1)
      (s * v 2 * b + cyl * v 3) := by
  dsimp only
  ext i
  fin_cases i <;>
    simp [tangent, polarJac, physical, bodily, Matrix.mulVec, dotProduct, rows4, Fin.sum_univ_four]
    <;> karith

lemma tangent_time (s : K) (x v : KV 4) : tangent s x v 0 = v 0 := by rw [tangent_eq]; rfl

lemma tangent_z (s : K) (x v : KV 4) :
    tangent s x v 3 = s * v 2 * K.sin (x 3) + (3 + s * x 2) * K.cos (x 3) * v 3 :=
  congrFun (tangent_eq ..) 3

lemma axis_tangent (s : K) (x v : KV 4) :
    axis (cart s x) ⬝ᵥ tangent s x v =
      ((3 + s * x 2) * K.cos (x 3)) ^ 2 * v 1 := by
  rw [tangent_eq]
  let r := 3 + s * x 2
  let c := K.cos (x 3)
  change vec4 0 (-(r * (c * K.sin (x 1)))) (r * (c * K.cos (x 1))) 0 ⬝ᵥ _ = _
  simp [dotProduct, Fin.sum_univ_four, r, c]
  karith [K.sin_sq_add_cos_sq (x 1) * (((3 + s * x 2) * K.cos (x 3)) ^ 2 * v 1)]

lemma cart_eq (s : K) (x : KV 4) : cart s x = ktx (x 0)
    ((3 + s * x 2) • AxK.unit (x 1) (x 3)) := rfl

variable [AxK.Theory]

lemma dr_cart (hx : physical s x ∈ polarDom) :
    dr (cart s x) = ktx 0 (AxK.unit (x 1) (x 3)) := by
  have r : srad (cart s x) = 3 + s * x 2 := srad_polar hx
  rw [dr, r, cart_eq, ksp_ktx, inv_smul_smul₀ (show 3 + s * x 2 ≠ 0 from hx.1.ne')]

lemma dr_tangent (hx : physical s x ∈ polarDom) (v) :
    dr (cart s x) ⬝ᵥ tangent s x v = s * v 2 := by
  rw [dr_cart hx, tangent_eq]
  change vec4 0 (K.cos (x 3) * K.cos (x 1)) (K.cos (x 3) * K.sin (x 1))
    (K.sin (x 3)) ⬝ᵥ _ = _
  simp [dotProduct, Fin.sum_univ_four]
  karith [K.sin_sq_add_cos_sq (x 1) * (K.cos (x 3) *
    (s * v 2 * K.cos (x 3) - (3 + s * x 2) * K.sin (x 3) * v 3)),
    K.sin_sq_add_cos_sq (x 3) * (s * v 2)]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Bridge

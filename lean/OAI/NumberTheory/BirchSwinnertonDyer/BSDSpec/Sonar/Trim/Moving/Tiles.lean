module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Trim.Moving.Circles
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Trim.Moving.Twin

/-!
# Toeplitz tiles

Generic moment-transfer bound for a good tile.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Trim.Moving

open Set MeasureTheory Filter Choir
open scoped Topology

open ProbabilityTheory Matrix
open scoped RealInnerProductSpace

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- Holds off a measurable exceptional set of mass ≤ b in finite μ. -/
def Outside (μ : Measure α) (b : ℝ) (P : α → Prop) : Prop :=
  ∃ s : Set α, MeasurableSet s ∧ μ.real s ≤ b ∧ ∀ x ∉ s, P x

section
variable {a b : ℝ} {P Q : α → Prop}

theorem Outside.weaken (h : Outside μ a P) (l : a ≤ b) (g : ∀ x, P x → Q x) :
    Outside μ b Q := by
  obtain ⟨s,m,u,v⟩ := h
  exact ⟨s,m,u.trans l,fun x hx => g x (v x hx)⟩

theorem Outside.and (h : Outside μ a P) (k : Outside μ b Q) :
    Outside μ (a+b) (fun x => P x ∧ Q x) := by
  obtain ⟨s,m,u,v⟩ := h
  obtain ⟨t,n,c,d⟩ := k
  exact ⟨_,m.union n,(measureReal_union_le ..).trans (add_le_add u c),
    fun x hx => ⟨v x (fun h => hx (.inl h)), d x (fun h => hx (.inr h))⟩⟩

theorem outside_all {I : Type*} [Fintype I] {P : I → α → Prop}
    (h : ∀ i, Outside μ b (P i)) :
    Outside μ (Fintype.card I * b) (fun x => ∀ i, P i x) := by
  choose s m u v using h
  refine ⟨_, .iUnion m, ?_, fun x hx i => v i x (fun h => hx (mem_iUnion.mpr ⟨i,h⟩))⟩
  simpa using (measureReal_biUnion_finset_le Finset.univ s).trans
    (Finset.sum_le_sum (fun i _ => u i))

theorem outside_markov {f : α → ℝ} (hf : ∀ x, 0 ≤ f x) (hi : Integrable f μ)
    (ha : 0 < a) (hav : (∫ x, f x ∂μ) ≤ a*b) :
    Outside μ b (fun x => f x < a) := by
  refine ⟨toMeasurable μ {x | a ≤ f x}, measurableSet_toMeasurable .., ?_,
    fun x hx => lt_of_not_ge (fun h => hx (subset_toMeasurable _ _ h))⟩
  rw [measureReal_def, measure_toMeasurable]
  exact le_of_mul_le_mul_left ((mul_meas_ge_le_integral_of_nonneg
    (.of_forall hf) hi a).trans hav) ha
end

variable {n : ℕ}

def edge (i : Fin n) : Band n := i.val
def offset (i j : Fin n) : Band n := edge i - edge j

def tile (x : Electra n) := (wheel x).submatrix edge edge

theorem val_offset (i j : Fin n) :
    ZMod.valMinAbs (offset i j) = (i.val:ℤ) - j.val := by
  have : NeZero n := ⟨by have := i.isLt; omega⟩
  rw [ZMod.valMinAbs_spec]
  refine ⟨by simp [offset,edge], by constructor <;> omega⟩

theorem edge_injective : Function.Injective (edge (n := n)) := by
  intro i j e
  have h := val_offset i j
  rw [offset,e,sub_self,ZMod.valMinAbs_zero] at h
  omega

theorem tile_apply (x : Electra n) (i j : Fin n) :
    tile x i j = spokes x (offset i j) := rfl

section
variable {J : Type} [Fintype J] [DecidableEq J]

def axis (j : J) : EuclideanSpace ℝ J := PiLp.single 2 j 1

theorem axis_inner (j : J) (x : EuclideanSpace ℝ J) : ⟪axis j,x⟫ = x j := by
  simpa [axis, EuclideanSpace.single] using EuclideanSpace.inner_single_left j (1:ℝ) x

theorem axis_norm (j : J) : ‖axis j‖ = 1 := by simp [axis]

theorem axis_var (M : Matrix J J ℝ) (j : J) :
    varForm M (axis j) = M j j := by
  simp [axis, varForm]
end

def location (p : Fin n × Fin n × Bool) : Tags n := (offset p.1 p.2.1,p.2.2)

def Balanced (M : Matrix (Tags n) (Tags n) ℝ) : Prop :=
  ∀ i j b,
    M (offset i j,b) (offset i j,b) + M (offset j i,b) (offset j i,b) = 1

variable [NeZero n]

private lemma total :
    ∑ _p : Fin n × Fin n × Bool, ((n:ℝ)^2)⁻¹ = 2 := by
  simp
  have p : 0 < (n:ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  field_simp

def lenses (n : ℕ) [NeZero n] : Frame (Tags n) (Fin n × Fin n × Bool) n where
  v p := axis (location p)
  w _ := ((n:ℝ)^2)⁻¹
  nonneg _ := by positivity
  mass := by rw [total]; norm_num
  raw := by rw [total]; norm_num
  row _ := by rw [axis_norm]; norm_num
  bessel x := by
    simp only [axis_inner, ← Finset.mul_sum]
    rw [Fintype.sum_prod_type]
    have row (i : Fin n) : ∑ s : Fin n × Bool, x (location (i,s)) ^ 2 ≤ ‖x‖^2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      refine sum_inj (f := fun s => location (i,s)) ?_ (fun t => x t ^ 2) (fun _ => sq_nonneg _)
      rintro ⟨j,b⟩ ⟨j',b'⟩ h
      simp [location,offset,edge_injective.eq_iff] at h
      exact Prod.ext h.1 h.2
    refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun i _ => row i)) (by positivity)).trans ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have p : 0 < (n:ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
    field_simp
    exact le_mul_of_one_le_right (sq_nonneg _) (by norm_num)

theorem lenses_stat (x : Electra n) : (lenses n).stat 2 x = power (tile x) / n := by
  simp only [Frame.stat, lenses, axis_inner, power, tile_apply, spokes_sq,
    ← Finset.mul_sum, Fintype.sum_prod_type, location]
  ring

omit [NeZero n] in
private lemma symmetrize_tile (f : Fin n → Fin n → Bool → ℝ)
    (hf : ∀ i j b, f i j b + f j i b = 1) :
    ∑ i, ∑ j, ∑ b, f i j b = (n:ℝ)^2 := by
  have e : (∑ i, ∑ j, ∑ b, f i j b) + (∑ i, ∑ j, ∑ b, f j i b) = (n:ℝ)^2 * 2 := by
    simp only [← Finset.sum_add_distrib, hf]
    simp
    ring
  rw [Finset.sum_comm] at e
  rw [Finset.sum_comm]
  linarith

variable {M : Matrix (Tags n) (Tags n) ℝ}

theorem lenses_mean (hM : M.PosSemidef) (hb : Balanced M) :
    (lenses n).mean M 2 = 1 := by
  refine ((lenses n).mean_eq hM 1).trans ?_
  norm_num [lenses, axis_var, pairs]
  simp only [← Finset.mul_sum, Fintype.sum_prod_type, location]
  rw [symmetrize_tile _ hb]
  exact inv_mul_cancel₀ (pow_ne_zero _ (NeZero.ne _))

def fee (d k : ℕ) (L : ℝ) :=
  (70^(2*k) + Frame.fluct d k) * L ^ k

lemma fee_nonneg (d k : ℕ) {L : ℝ} (hL : 0 ≤ L) : 0 ≤ fee d k L := by
  have := Frame.fluct_nonneg d k
  unfold fee
  positivity

variable {T : α → Electra n} {s L : ℝ} {k : ℕ}

private lemma event {I : Type} [Fintype I] (F : Frame (Tags n) I n) {d : ℕ} (hd : d ≤ 4)
    (hM : Contractive M) (hs : 0 < s) (hl : 1/(n:ℝ) ≤ L * s^4)
    (tw : Twin μ T (multivariateGaussian 0 M) (4*(2*k)) (1/(n:ℝ)^k))
    (hc : F.mean M d ∈ Icc (0:ℝ) 64) :
    Outside μ (fee d k L * s^(2*k)) (fun x => |F.stat d (T x) - F.mean M d| ≤ s) := by
  have p : 0 < (n:ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  obtain ⟨hi,h⟩ := F.transfer hM p d k (Nat.mul_le_mul_right _ hd) hc tw
  refine (outside_markov (fun _ => (even_two_mul _).pow_nonneg _) hi
    (pow_pos hs (2*k)) (h.trans ?_)).weaken le_rfl ?_
  · have := Frame.fluct_nonneg d k
    rw [div_eq_mul_one_div, ← one_pow k, ← div_pow]
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hl k)
      (by positivity)).trans ?_
    rw [fee,mul_pow]
    exact le_of_eq (by ring)
  · intro x hx
    rw [← (even_two_mul k).pow_abs] at hx
    exact le_of_not_gt fun h' => hx.not_ge (pow_le_pow_left₀ hs.le h'.le _)

/-- Generic single-direction bound, from covariance contraction and
balanced diagonal, typing real and imaginary coordinates separately. -/
theorem tile_event (hM : Contractive M) (hb : Balanced M) (hs : 0 < s)
    (hl : 1/(n:ℝ) ≤ L * s^4)
    (tw : Twin μ T (multivariateGaussian 0 M) (4*(2*k)) (1/(n:ℝ)^k)) :
    Outside μ ((fee 2 k L + fee 4 k L) * s^(2*k)) fun x =>
      |power (tile (T x))/n - 1| ≤ s ∧ flux (tile (T x))/n ≤ 64+s := by
  have m := lenses_mean hM.psd hb
  have w := event (lenses n) (d := 2) (by decide) hM hs hl tw (by rw [m]; constructor <;> norm_num)
  simp_rw [m, lenses_stat] at w
  obtain ⟨F, f⟩ := spectral_frame (n := n)
  have u := F.mean_four_le hM
  rw [add_mul]
  refine (w.and (event F le_rfl hM hs hl tw ⟨F.mean_nonneg M (by decide),u⟩)).weaken le_rfl ?_
  rintro x ⟨a,b⟩
  refine ⟨a,(div_le_div_of_nonneg_right
    (flux_submatrix _ edge_injective edge_injective) (by positivity)).trans ?_⟩
  rw [← f]
  linarith [(abs_le.mp b).2]

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Trim.Moving

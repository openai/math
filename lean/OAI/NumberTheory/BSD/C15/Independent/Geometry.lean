module

public import OAI.NumberTheory.BSD.C15.Mixed.Energy
public import OAI.NumberTheory.BSD.C15.Mixed.ShapeMore
public import OAI.NumberTheory.BSD.AG.FMat.Order
import OAI.NumberTheory.BSD.AG.Widths.Scale
import OAI.NumberTheory.BSD.AG.Widths.Cross
import OAI.NumberTheory.BSD.C13.CashRat
import OAI.NumberTheory.BSD.C15.Mixed.ShapeAPI
import OAI.NumberTheory.BSD.AG.FMat.PDLift
import OAI.NumberTheory.BSD.AG.Widths.Restrict

/-!
# The relation direction in the independence argument

Forms and inequalities we will use in the upward relation step.

Suppose v is an integral relation on the points. The starting
shape `base` (`Q`) is the sum of centered unary shapes with widths mᵢ > N, marker
coordinates zᵢ and centers cᵢuᵢ, with |cᵢ| ≥ R. The direction `delta` has
width s (v·z)² for s = N/(20∥v∥²). Show

  Q.width + delta ≥ ½ Q.width + (s/2)(∑ᵢ vᵢ cᵢ uᵢ)²

and that the marker block of Q is bounded below by

  (N/2) ∑ᵢ zᵢ² + 5 delta.

Also, the energy of (∑ᵢ vᵢ cᵢ uᵢ)² is ≥ R²∥v∥².
-/

@[expose] public section

noncomputable section
open scoped ComplexOrder InnerProductSpace

namespace OAI.NumberTheory.BSD.C15.Independent
open Mixed FMat

-- Cache the expensive synth (half_pos, positivity).
private local instance : PosMulReflectLT ℚ := inferInstance

private local instance : IsOrderedModule ℚ Width where
  smul_le_smul_of_nonneg_left c hc _ _ h := by
    simp only [← Rat.cast_smul_eq_qsmul ℝ]
    exact smul_le_smul_of_nonneg_left h (by positivity)
  smul_le_smul_of_nonneg_right _ hw c d h := by
    rw [← sub_nonneg, ← sub_smul, ← Rat.cast_smul_eq_qsmul ℝ]
    exact smul_nonneg (Rat.cast_nonneg.mpr (sub_nonneg.mpr h)) hw

section Algebra
variable {ι : Type*} [Fintype ι] (v : ι → ℤ)

/-- Squared length of the relation. -/
def mag : ℕ := ∑ i, (v i).natAbs ^ 2

theorem mag_int : (mag v : ℤ) = ∑ i, (v i)^2 := by simp [mag]

theorem mag_pos {v : ι → ℤ} (hv : v ≠ 0) : 0 < mag v := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hv
  exact Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨i, Finset.mem_univ _,
    pow_pos (Int.natAbs_pos.mpr hi) _⟩

variable (x : ι → MarkRow)

/-- Lagrange's identity, doubled (all ordered pairs). -/
theorem lagrange :
    2 • outer (∑ i, v i • x i) +
      ∑ i, ∑ j, outer (v i • x j - v j • x i) =
    2 • mag v • (∑ i, outer (x i)) := by
  simp only [outer_sub, outer_smul_of_trivial,
    crossW_smul_left, crossW_smul_right,
    Finset.sum_sub_distrib, Finset.sum_add_distrib]
  simp_rw [← Finset.smul_sum, ← Finset.sum_smul, ← mag_int v, natCast_zsmul]
  rw [← crossW_self, crossW_sum_right]
  simp_rw [crossW_sum_left, crossW_smul_left, crossW_smul_right]
  rw [← Finset.smul_sum, two_smul]
  abel

private theorem cauchy :
    outer (∑ i, v i • x i) ≤ (mag v : ℚ) • ∑ i, outer (x i) := by
  have h : 0 ≤ ∑ i, ∑ j, outer (v i • x j - v j • x i) :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => outer_nonneg _
  have h₂ := (le_add_of_nonneg_right h).trans_eq (lagrange v x)
  have := smul_le_smul_of_nonneg_left h₂ (show (0:ℚ) ≤ 1/2 by norm_num)
  simp only [← Nat.cast_smul_eq_nsmul ℚ, smul_smul] at this
  norm_num [← mul_assoc] at this
  exact this

/-- Step size in relation direction. -/
def size (N : ℕ) : ℚ := (N : ℚ)/(20*mag v)

theorem size_pos {v : ι → ℤ} (hv : v ≠ 0) {N : ℕ} (hn : 0 < N) :
    0 < size v N := by
  have := mag_pos hv
  unfold size
  positivity

theorem size_mul {v : ι → ℤ} (hv : v ≠ 0) (N : ℕ) :
    size v N * (mag v : ℚ) = (N:ℚ)/20 := by
  have := mag_pos hv
  unfold size
  field_simp

theorem tendsto_size {v : ι → ℤ} (hv : v ≠ 0) :
    Filter.Tendsto (size v) Filter.atTop Filter.atTop := by
  have := mag_pos hv
  exact tendsto_natCast_atTop_atTop.atTop_div_const (by positivity)

variable {v} {N : ℕ}

private theorem step_le (hv : v ≠ 0) (hn : 0 < N) :
    size v N • outer (∑ i, v i • x i) ≤ ((N:ℚ)/20) • ∑ i, outer (x i) :=
  (smul_le_smul_of_nonneg_left (cauchy v x) (size_pos hv hn).le).trans_eq (by
    rw [smul_smul, size_mul hv])

variable {m : ι → ℕ}

private theorem marker_le (hv : v ≠ 0) (hn : 0 < N) (hm : ∀ i, N < m i) :
    ((N:ℚ)/2) • (∑ i, outer (x i)) + (5:ℚ) • size v N • outer (∑ i, v i • x i) ≤
      ∑ i, (m i : ℚ) • outer (x i) := by
  refine (add_le_add le_rfl
    (smul_le_smul_of_nonneg_left (step_le x hv hn) (by norm_num))).trans ?_
  rw [smul_smul, ← add_smul, Finset.smul_sum]
  exact Finset.sum_le_sum (fun i _ =>
    smul_le_smul_of_nonneg_right (by cash only [hm i]) (outer_nonneg _))

private theorem compare (hv : v ≠ 0) (hn : 0 < N) (hm : ∀ i, N < m i)
    (z y : MarkRow) (he : z-y = ∑ i, v i • x i) :
    (∑ i, ((m i:ℚ)/2) • outer (x i)) + (size v N/2) • outer y ≤
      (∑ i, (m i:ℚ) • outer (x i)) + size v N • outer z := by
  have first : (size v N/2) • outer y ≤ size v N • outer (z-y) + size v N • outer z := by
    have en := smul_nonneg (half_pos (size_pos hv hn)).le (outer_nonneg (z+(z-y)))
    refine sub_nonneg.mp (en.trans_eq ?_)
    rw [outer_add, ← show outer z + outer (z-y) - crossW z (z-y) = outer y by
      rw [← outer_sub, sub_sub_cancel]]
    module
  refine (add_le_add le_rfl first).trans ?_
  rw [← add_assoc, he]
  refine add_le_add ((add_le_add le_rfl (step_le x hv hn)).trans ?_) le_rfl
  rw [Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum (fun i _ => ?_)
  rw [← add_smul]
  exact smul_le_smul_of_nonneg_right (by cash only [hm i]) (outer_nonneg _)

end Algebra

section Picture

variable (X : Case)

abbrev z (i : Fin X.a) := (slot X i 4).z
abbrev u (i : Fin X.a) := (slot X i 4).u

theorem z_inj : Function.Injective (z X) :=
  Function.injective_iff_pairwise_ne.mpr fun _ _ h => (slot_apart_i h).z

theorem u_inj : Function.Injective (u X) :=
  Function.injective_iff_pairwise_ne.mpr fun _ _ h => (slot_apart_i h).u

def markers : Scope := Finset.univ.image (z X)
def auxAxes : Scope := Finset.univ.image (u X)

theorem z_mem (i) : z X i ∈ markers X := Finset.mem_image_of_mem _ (Finset.mem_univ _)
theorem u_mem (i) : u X i ∈ auxAxes X := Finset.mem_image_of_mem _ (Finset.mem_univ _)

theorem sum_markers {M : Type*} [AddCommMonoid M] (f : Axis → M) :
    ∑ i ∈ markers X, f i = ∑ i, f (z X i) :=
  Finset.sum_image (z_inj X).injOn

theorem coords_frame : Frame (markers X) (auxAxes X) where
  disj := by
    rw [Finset.disjoint_iff_ne]
    intro ai hi aj hj
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hj
    rcases eq_or_ne i j with rfl | h
    · exact (slot_valid ..).ne
    · exact (slot_apart_i h).zu
  unif := by
    have h (ai) (ha : ai ∈ markers X ∪ auxAxes X) : ai.color = .E ∧ ai.div = true := by
      rcases Finset.mem_union.mp ha with hi|hi
      · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hi
        exact ⟨(slot_valid ..).color_z, (slot_valid ..).div_z⟩
      · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hi
        exact ⟨(slot_valid ..).color_u, (slot_valid ..).div_u⟩
    exact ⟨fun _ h' => (h _ h').1, fun _ h' => (h _ h').2⟩

theorem z_good (i) : GoodRowIn (markers X) .E (z X i).row :=
  (coords_frame X).row_z (z_mem X i)

theorem u_good (i) : GoodRowIn (auxAxes X) .E (u X i).row :=
  (coords_frame X).row_u (u_mem X i)

variable (c : Fin X.a → ℚ) (m : Fin X.a → ℕ) (v : Fin X.a → ℤ) (N : ℕ)

def base : Shape := ∑ i, (slot X i 4).line (c i) (m i)

/-- Marker row v·z. -/
def relation : MarkRow := ∑ i, v i • (z X i).row

/-- Center cᵢuᵢ. -/
def pt (i : Fin X.a) : MarkRow := c i • (u X i).row

/-- Row ∑ vᵢ cᵢ uᵢ. -/
def combination : MarkRow := ∑ i, v i • pt X c i

/-- Width increment. -/
def delta : Width := size v N • outer (relation X v)

/-- Auxiliary remainder. -/
def residual : Width := (size v N/2) • outer (combination X c v)

/-- Lower comparison shape: centered plus an auxiliary remainder. -/
def low : Shape where
  z := markers X
  u := auxAxes X
  w := (∑ i, ((m i:ℚ)/2) • outer ((z X i).row - pt X c i)) + residual X c v N

theorem base_z : (base X c m).z = markers X := by
  ext
  simp [base, Shape.sum_z, markers, z, eq_comm]

theorem base_u : (base X c m).u = auxAxes X := by
  ext
  simp [base, Shape.sum_u, auxAxes, u, eq_comm]

theorem base_w : (base X c m).w =
    ∑ i, (m i:ℚ) • outer ((z X i).row - pt X c i) :=
  Shape.sum_w ..

theorem low_same : (low X c m v N).Same (base X c m) :=
  ⟨(base_z ..).symm, (base_u ..).symm⟩

theorem relation_good : GoodRowIn (markers X) .E (relation X v) :=
  .sum (fun i _ => (z_good X i).zsmul _)

theorem pt_good (i) : GoodRowIn (auxAxes X) .E (pt X c i) :=
  (u_good X i).qsmul _

theorem combination_good : GoodRowIn (auxAxes X) .E (combination X c v) :=
  .sum (fun i _ => (pt_good X c i).zsmul _)

theorem delta_good : GoodWidthIn (markers X) (delta X v N) :=
  (relation_good X v).outer.qsmul (coords_frame X).unif_z.2 _

theorem residual_good : GoodWidthIn (auxAxes X) (residual X c v N) :=
  (combination_good X c v).outer.qsmul (coords_frame X).unif_u.2 _

theorem low_center (hm : ∀ i, 0 < m i) :
    ∃ a p, (low X c m v N).Center a p (residual X c v N) := by
  refine ⟨fun i => (m (label X i).1:ℚ)/2, fun i => pt X c (label X i).1,
    coords_frame X, fun i _ => half_pos (by exact_mod_cast hm _),
    fun _ _ => pt_good .., residual_good .., ?_⟩
  unfold low
  dsimp only
  rw [sum_markers]
  simp only [z, label_slot_z]

theorem compare_low (hv : v ≠ 0) (hn : 0 < N) (hm : ∀ i, N < m i) :
    (low X c m v N).w ≤ (base X c m).w + delta X v N := by
  rw [base_w]
  exact compare _ hv hn hm _ _ (by
    simp only [relation, combination, smul_sub, Finset.sum_sub_distrib])

private theorem energy_combo :
    energy X (outer (combination X c v)) = ∑ i, (v i : ℝ)^2 * (c i : ℝ)^2 := by
  rw [energy_outer X ((combination_good X c v).1.real rfl), ← real_inner_self_eq_norm_sq,
    combination]
  simp only [pt, ← Int.cast_smul_eq_zsmul ℝ, ← Rat.cast_smul_eq_qsmul ℝ,
    map_sum, map_smul, dotV_row]
  rw [sum_inner]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [inner_sum]
  simp only [real_inner_smul_left, real_inner_smul_right, inner_vec, u, label_slot_u]
  simp
  ring

theorem energy_lower (hv : v ≠ 0) (hn : 0 < N) {R : ℝ} (hr : 0 ≤ R)
    (hc : ∀ i, R ≤ |(c i : ℝ)|) :
    N * R^2 / 40 ≤ energy X (residual X c v N) := by
  have he : (mag v:ℝ) * R^2 ≤ energy X (outer (combination X c v)) := by
    rw [energy_combo, show (mag v:ℝ) = ∑ i, (v i:ℝ)^2 by exact_mod_cast mag_int v,
      Finset.sum_mul]
    exact Finset.sum_le_sum (fun i _ =>
      mul_le_mul_of_nonneg_left (by cash only [hc i, hr]) (sq_nonneg _))
  rw [residual, ← Rat.cast_smul_eq_qsmul ℝ, map_smul, smul_eq_mul]
  have hs := size_pos hv hn
  refine le_trans ?_ (mul_le_mul_of_nonneg_left he (by positivity))
  push_cast
  have hm : (size v N:ℝ) * (mag v:ℝ) = N/20 := by
    have h' := congrArg (fun r : ℚ => (r : ℝ)) (size_mul hv N)
    push_cast at h'
    exact h'
  rw [div_mul_eq_mul_div, ← mul_assoc, hm]
  exact le_of_eq (by ring)

theorem lines_apart :
    Pairwise fun i j =>
      ((slot X i 4).line (c i) (m i)).Apart ((slot X j 4).line (c j) (m j)) :=
  fun _ _ h => (slot_apart_i h).line

theorem base_valid : (base X c m).Valid :=
  .sum_univ (fun _ => (slot_valid ..).line ..) (lines_apart ..)

theorem base_good (hm : ∀ i, 0 < m i) : (base X c m).Good :=
  .sum_univ (fun i => (slot_valid ..).good _ (by exact_mod_cast hm i)) (lines_apart ..)

theorem base_marker :
    (base X c m).marker = ∑ i, (m i : ℚ) • outer (z X i).row := by
  rw [base, Shape.marker_sum_univ (fun _ => (slot_valid ..).line ..) (lines_apart ..)]
  exact Finset.sum_congr rfl fun i _ => (slot_valid ..).marker ..

private theorem diag_pd :
    (∑ i, outer (z X i).row).PD (markers X) := by
  have h := sum_sq (markers X)
  rw [sum_markers] at h
  change (∑ i, (z X i).sq).PD (markers X)
  rw [h]
  exact .proj

theorem delta_nonneg (hv : v ≠ 0) (hn : 0 < N) : 0 ≤ delta X v N :=
  smul_nonneg (size_pos hv hn).le (outer_nonneg _)

private theorem dec_good (d : Width) (hd : GoodWidthIn (markers X) d)
    {p : Width} (hp : p.PD (markers X))
    (hle : p + d ≤ ∑ i, (m i : ℚ) • outer (z X i).row) :
    ((base X c m).dec d).Good := by
  have hd' : GoodWidthIn (base X c m).z d := by rwa [base_z]
  refine (base_valid ..).good_dec_z hd' ?_
  refine PD.mono (A := p) (by rwa [base_z]) ((base ..).marker_in.sub hd'.2) ?_
  rwa [le_sub_iff_add_le, base_marker]

theorem base_room (hv : v ≠ 0) (hn : 0 < N) (hm : ∀ i, N < m i) :
    ((base X c m).dec ((5:ℚ) • delta X v N)).Good := by
  refine dec_good _ _ _ _ ((delta_good ..).qsmul (coords_frame X).unif_z.2 _) ?_
    (marker_le _ hv hn hm)
  rw [← Rat.cast_smul_eq_qsmul ℝ]
  exact (diag_pd X).smul (by positivity)

open Filter in
theorem base_grows {d : Width} (hd : GoodWidthIn (markers X) d) :
    ∀ᶠ N : ℕ in atTop, ∀ m : Fin X.a → ℕ, (∀ i, N < m i) →
      ((base X c m).dec d).Good := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    ((diag_pd X).eventually_add_big hd.2.neg (by rw [star_neg, hd.1.herm]))] with N hN m hm
  refine dec_good _ _ _ _ hd hN ?_
  rw [add_comm, ← add_assoc, add_neg_cancel, zero_add, Finset.smul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Nat.cast_smul_eq_nsmul, ← Nat.cast_smul_eq_nsmul ℚ]
  exact smul_le_smul_of_nonneg_right (by exact_mod_cast (hm i).le) (outer_nonneg _)

end Picture

end OAI.NumberTheory.BSD.C15.Independent

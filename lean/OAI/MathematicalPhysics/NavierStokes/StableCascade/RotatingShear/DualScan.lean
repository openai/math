module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.RotatingShear.Angle.ProfileRank
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.RotatingShear.WeakCalc
import OAI.Analysis.AsymptoticField.ElemBasic
import OAI.Analysis.AsymptoticField.MatrixJet
import OAI.LinearAlgebra.CrossProduct.Adjugate
import OAI.Analysis.AsymptoticField.Param
import OAI.Analysis.AsymptoticField.VectorOps
import OAI.Analysis.AsymptoticField.Tropical.NormRules

/-!
# Dual shear scan

Paper IV, CF. Recover the remaining unknown metric and scalar variations
weakly, after infinitesimal time changes have been treated. We take the
adjoint scan against carrier-modulated envelope tests on one time window.

* Switch scan-time integral to integration in the rescaled time
  displacement `y`.
* Truncate to a slightly large interval in `y` (only invisible angular
  signal omitted).
* The shift by `y / Ω` is costly for the carrier (phase shift, kept
  exactly), but cheap for the envelope. Also freeze the metric at
  identity here via the profile weight bound. These errors are small
  **relative** to the unknown weak size.
* This reduces to the profile rank computation for each harmonic.
  Absorption concludes the proof.

The first half develops the two necessary kernel estimates: invisibility
away from the scan direction, and weak stability when freezing. See
`Scan` at the start of the second half for the precise inputs.
-/

open OAI.Analysis OAI.LinearAlgebra.CrossProduct
open scoped NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace StableCascade.RotatingShear.Angle

open AsymptoticField Set Matrix
open Real (exp)
open scoped Matrix.Norms.Elementwise FastCol FastMatrix

variable [Scale]

/-!
## Stability bound for the scanner kernel

Freeze the metric in shear coordinates at the unit metric.
We need an error estimate for this freezing which is relative to the
unknown *weak* size of the input (variation and scalar). Derive this
from a band bound on the deviation of the metric.

The main estimate is `Near.weigh`: for fixed `y q`, kernel with
near-unit metric and that with unit metric are `Coupled`. This means
their outputs have weak cost bounded by the weak cost of the input,
and the difference gains a factor `exp (-W.ω)`. It is uniform,
including for `y` of large size.
-/

section Bounds

/-! ### Invisible profiles -/

section
variable (P : AsymptoticMatrix3) (y : 𝓡) (H : Ivar) (j : ℕ)

variable {r : ℝ}

private theorem disk_ray : DiskBdd (ray y) r := by
  rw [funext (ray_shift y)]
  exact .add (.const _) (.smul .id (.const _))

private theorem disk_quad : DiskBdd (fun q => quad P (ray y q)) r := by
  have u := disk_ray y (r := r)
  obtain ⟨a, h⟩ := u.bdd
  exact ⟨u.reg.dot ((RegularOn.const P).mulVec u.reg),
    _, fun q hq => (h q hq).dot ((JetBound.const P).mulVec (h q hq))⟩

private theorem disk_vec : DiskBdd (fun q => vecMulVec (ray y q) (ray y q)) r := by
  have u := disk_ray y (r := r)
  obtain ⟨a, h⟩ := u.bdd
  exact ⟨u.reg.vecMulVec u.reg, _, fun q hq => (h q hq).vecMulVec (h q hq)⟩

private theorem disk_density {A : AsymptoticMatrix3} {y : 𝓡} (hA : A.det ≠ 0)
    (h : r * ‖A *ᵥ asymptoticUnitVec 2‖ < ‖A *ᵥ ray y 0‖) :
    DiskBdd (fun q => density j (quad (gram A) (ray y q))) r := by
  have pos := (Pos.gram hA).ray y
  refine ⟨(density_reg j).comp (disk_quad _ _ (r := r)).reg (fun q _ => pos q),
    ‖A *ᵥ ray y 0‖⁻¹ ^ (2 * j + 1), fun q hq => ?_⟩
  have eq q : A *ᵥ ray y q = A *ᵥ ray y 0 + q • (A *ᵥ asymptoticUnitVec 2) := by
    rw [ray_shift, mulVec_add, mulVec_smul]
  have hn : ‖quad (gram A) (ray y q)‖ = ‖A *ᵥ ray y 0‖ ^ 2 := by
    rw [norm_quad_gram, eq q]
    have l : ‖q • (A *ᵥ asymptoticUnitVec 2)‖ < _ :=
      (norm_smul_le ..).trans_lt ((mul_le_mul_of_nonneg_right hq (norm_nonneg _)).trans_lt h)
    rw [um_add_eq_left l]
  have ju : JetBound {v | ‖v‖ ≤ r} (fun q => A *ᵥ ray y q) q ‖A *ᵥ ray y 0‖ := by
    rw [funext eq]
    exact ((JetBound.const _).add ((JetBound.id hq (fun _ hv => hv)).smul (.const _))).mono
      (max_le le_rfl h.le)
  have d := density_jet j (pos q)
  rw [norm_csqrt (pos q).le, hn, Real.sqrt_sq (norm_nonneg _)] at d
  apply d.comp (f := fun q => quad (gram A) (ray y q))
  simp only [quad_gram, sq]
  exact (ju.dot ju).map

/-- If we can avoid the third direction, there is no signal modulo
polynomials. -/
theorem invisible {A : AsymptoticMatrix3} {y : 𝓡} (hA : A.det ≠ 0)
    (h : ‖A *ᵥ asymptoticUnitVec 2‖ < ‖A *ᵥ ray y 0‖) :
    ModPoly (fun q => M (gram A) (ray y q) H) 0 := by
  obtain ⟨r, hr, l⟩ := ModPoly.margin (lt_of_eq_of_lt (mul_one _) h)
  rw [mul_comm] at l
  have d j := disk_density j hA l
  have v j : DiskBdd (fun q => vd j (gram A) (ray y q) H) r :=
    .add (.mul (.const _) (d j)) ((disk_quad ..).mul (.mul (.const _) (d _)))
  exact DiskBdd.tate (.add (.sub (.smul (.mul (.const _) (v 2)) (disk_vec y))
    (.smul (v 1) (.const _))) (.smul (d 1) (.const _))) hr

end

variable {W : Window} {m n : ℝ}

/-! ### Coupled weak estimates -/

section

variable {X Y Z : Type} {X₀ Y₀ Z₀ : ℕ → Type}
variable [Model X X₀] [NormedAddCommGroup X] [NormedSpace 𝓡 X]
variable [Model Y Y₀] [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]
variable [Model Z Z₀] [NormedAddCommGroup Z] [NormedSpace 𝓡 Z]

/-- Weak bound with a relative gain on the difference. -/
structure Coupled (W : Window) (f g : 𝓡 → X) (m : ℝ) : Prop where
  weak : Weak W f m
  diff : Weak W (fun t => f t - g t) (exp (-W.ω) * m)

/-- Band bound allowing us to freeze at a constant. -/
structure Frozen (W : Window) (v : 𝓡 → X) (x : X) (m : ℝ) : Prop where
  norm : ‖x‖ ≤ m
  diff : Band W (fun t => v t - x) (exp (-W.ω) * m)

theorem gain (W : Window) : exp (-W.ω) < 1 :=
  Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr W.ω_pos)

variable {f g f' g' v : 𝓡 → X} {x : X}

theorem Coupled.mono (h : Coupled W f g m) (l : m ≤ n) : Coupled W f g n :=
  ⟨h.weak.mono l, h.diff.mono (mul_le_mul_of_nonneg_left l (Real.exp_pos _).le)⟩

theorem Frozen.const (h : ‖x‖ ≤ m) : Frozen W (fun _ => x) x m where
  norm := h
  diff := by
    simp only [sub_self]
    exact Band.zero.mono (mul_nonneg (Real.exp_pos _).le ((norm_nonneg _).trans h))

theorem Frozen.band (h : Frozen W v x m) : Band W v m := by
  have l := mul_le_of_le_one_left ((norm_nonneg _).trans h.norm) (gain W).le
  simpa only [sub_add_cancel] using
    (h.diff.add (.const x)).mono (max_le l h.norm)

variable [ModelVectorSpace X X₀] [ModelVectorSpace Y Y₀] [ModelVectorSpace Z Z₀]

theorem Coupled.self (h : Weak W f m) : Coupled W f f m where
  weak := h
  diff := by
    simp only [sub_self]
    exact Weak.zero.mono (mul_nonneg (Real.exp_pos _).le h.nonneg)

theorem Coupled.add (h : Coupled W f g m) (k : Coupled W f' g' m) :
    Coupled W (fun t => f t + f' t) (fun t => g t + g' t) m where
  weak := (h.weak.add k.weak).mono (max_self _).le
  diff := by
    simp only [add_sub_add_comm]
    exact (h.diff.add k.diff).mono (max_self _).le

theorem Coupled.sub (h : Coupled W f g m) (k : Coupled W f' g' m) :
    Coupled W (fun t => f t - f' t) (fun t => g t - g' t) m where
  weak := (h.weak.sub k.weak).mono (max_self _).le
  diff := by
    simp_rw [sub_sub_sub_comm (f _) (f' _)]
    exact (h.diff.sub k.diff).mono (max_self _).le

theorem Coupled.bil {v : 𝓡 → Y} {y : Y} {B : X → Y → Z}
    (h : Coupled W f g m) (k : Frozen W v y n) (b : Bil B) :
    Coupled W (fun t => B (f t) (v t)) (fun t => B (g t) y) (m * n) where
  weak := h.weak.bil k.band b
  diff := by
    refine (((h.weak.bil k.diff b).add
      (h.diff.bil ((Band.const y).mono k.norm) b)).mono (max_le (mul_left_comm ..).le
        (mul_assoc ..).le)).congr fun t _ => ?_
    dsimp only
    apply sub_eq_iff_eq_add.mpr
    rw [add_assoc, ← b.add_left, sub_add_cancel, ← b.add_right, sub_add_cancel]

theorem Frozen.bil {v : 𝓡 → Y} {y : Y} {B : Y → X → Z}
    (k : Frozen W v y n) (h : Coupled W f g m) (b : Bil B) :
    Coupled W (fun t => B (v t) (f t)) (fun t => B y (g t)) (n * m) := by
  rw [mul_comm]
  exact h.bil k b.flip

end

/-! ### Density composition -/

/-- Freeze at `x`, with perturbation `z • v`. -/
private theorem compose {S : Set 𝓡} {x v : 𝓡} {f z : 𝓡 → 𝓡}
    (hf : RegularOn f S) (hs : IsOpen S) (mem : ∀ s : 𝓡, ‖s‖ < 1 → x + s • v ∈ S)
    (jet : ∀ s : 𝓡, ‖s‖ < 1 → JetBound {w | ‖w‖ ≤ ‖v‖} f (x + s • v) m)
    (hz : Band W z (exp (-W.ω))) :
    Frozen W (fun t => f (x + z t • v)) (f x) m := by
  have j := jet 0 (by simp)
  rw [zero_smul, add_zero] at j
  refine ⟨j.norm, ?_⟩
  have hv : v ∈ {w : 𝓡 | ‖w‖ ≤ ‖v‖} := by simp
  refine hz.taylor (gain W) (.const x) hf hs hv (fun _ _ s h => ⟨mem s h, jet s h⟩) ?_
  exact fun k => (Band.const _).mono (j.bound _ (fun _ h => (List.mem_replicate.mp h).2 ▸ hv))

private theorem freeze_density {d : 𝓡} {p : 𝓡 → 𝓡} (hd : 0 < d) (l : 1 ≤ ‖d‖)
    (hp : Band W (fun t => p t - d) (exp (-W.ω) * ‖d‖)) (j : ℕ) :
    Frozen W (fun t => density j (p t)) (density j d) (‖d‖⁻¹ ^ j) := by
  let z t := (p t - d) * d⁻¹
  have hz := hp.mul (.const d⁻¹)
  have dn := zero_lt_one.trans_le l
  rw [norm_inv, mul_assoc, mul_inv_cancel₀ dn.ne', mul_one] at hz
  have eq : p = fun t => d + z t • d := by
    funext t
    simp [z, hd.ne']
  have small (s : 𝓡) (hs : ‖s‖ < 1) : ‖s • d‖ < ‖d‖ := by
    rw [norm_smul]
    exact mul_lt_of_lt_one_left dn hs
  have pos (s : 𝓡) (hs : ‖s‖ < 1) : 0 < d + s • d := by
    exact neg_lt_iff_pos_add.mp (col_lt hd.le (by rw [norm_neg]; exact small s hs))
  rw [eq]
  refine compose (density_reg j) isOpen_Ioi pos (fun s hs => ?_) hz
  have h := density_jet j (pos s hs)
  rw [norm_csqrt (pos s hs).le, um_add_eq_left (small s hs), pow_succ,
    pow_mul, inv_pow _ 2, Real.sq_sqrt dn.le] at h
  exact h.mono (mul_le_of_le_one_right (by positivity)
    (inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr l)))

/-! ### Metrics near identity -/

theorem _root_.OAI.MathematicalPhysics.NavierStokes.StableCascade.RotatingShear.Band.inv_matrix
    {A : 𝓡 → AsymptoticMatrix3}
    (h : Band W A m) (d : ∀ t ∈ W.span, (A t).det = 1) :
    Band W (fun t => (A t)⁻¹) (m ^ 2) := by
  suffices Band W (fun t => (A t).adjugate) (m ^ 2) from
    this.congr (fun t ht => inv_of_det_one (d t ht))
  refine Band.of_entry (sq_nonneg _) fun i j => ?_
  simp only [adjugate_entry]
  refine (((h.entry _ _).mul (h.entry _ _)).sub ((h.entry _ _).mul (h.entry _ _))).mono ?_
  simp [sq]

private theorem lin_dot (u : AsymptoticVector3) : Lin (u ⬝ᵥ ·) ‖u‖ :=
  ⟨(NearlyInternalOn.const _).dot .id, dotProduct_add u, fun _ _ => dotProduct_smul ..,
    norm_dotProduct_le u, norm_nonneg _⟩

/-- Determinant-one metric, close to identity also as a band multiplier. -/
structure Near (W : Window) (P : 𝓡 → AsymptoticMatrix3) : Prop where
  band : Band W (fun t => P t - 1) (exp (-W.ω))
  form : ∀ t ∈ W.span, ∃ A, P t = gram A ∧ A.det = 1

variable {P : 𝓡 → AsymptoticMatrix3}

namespace Near

theorem one : Near W (fun _ => 1) where
  band := by
    simp only [sub_self]
    exact Band.zero.mono (Real.exp_pos _).le
  form _ _ := ⟨1, by simp [gram]⟩

variable (p : Near W P)
include p

theorem pos (t : 𝓡) (ht : t ∈ W.span) : Pos (P t) := by
  obtain ⟨A, e, d⟩ := p.form t ht
  rw [e]
  exact Pos.gram (d.symm ▸ one_ne_zero)

theorem det (t : 𝓡) (ht : t ∈ W.span) : (P t).det = 1 := by
  obtain ⟨A, e, d⟩ := p.form t ht
  rw [e, gram, det_mul, det_transpose, d, one_mul]

theorem unit : Band W P 1 := by
  have h := p.band.add (.const 1)
  simpa only [norm_one, max_eq_right (gain W).le, sub_add_cancel] using h

theorem inv_diff : Band W (fun t => 1 - (P t)⁻¹) (exp (-W.ω)) := by
  have h := p.unit.inv_matrix p.det
  rw [one_pow] at h
  refine ((h.matMul p.band).mono (one_mul _).le).congr fun t ht => ?_
  dsimp only
  rw [Matrix.mul_sub, Matrix.mul_one, inv_mul_of_det_one (p.det t ht)]

private theorem frozen_inv : Frozen W (fun t => (P t)⁻¹) (1 : AsymptoticMatrix3)⁻¹ 1 := by
  rw [inv_one]
  exact ⟨(norm_one).le, by simpa using p.inv_diff.neg⟩

private theorem qdiff (u : AsymptoticVector3) :
    Band W (fun t => quad (P t) u - quad 1 u) (exp (-W.ω) * ‖u‖ ^ 2) := by
  simp only [← quad_sub, sq]
  rw [mul_left_comm _ ‖u‖]
  exact (p.band.mulVec (.const u)).lin (lin_dot u)

omit p in
private theorem norm_quad_one (u : AsymptoticVector3) : ‖quad 1 u‖ = ‖u‖ ^ 2 := by
  rw [quad, one_mulVec, norm_dotProduct_self]

/-- Isometry of the motion in reduced coordinates. -/
theorem isometry {t : 𝓡} (ht : t ∈ W.span) {A : AsymptoticMatrix3} (e : P t = gram A)
    (u : AsymptoticVector3) : ‖A *ᵥ u‖ = ‖u‖ := by
  by_cases hu : u = 0
  · simp [hu]
  have sm := ((p.qdiff u).norm t ht).trans_lt (mul_lt_of_lt_one_left
    (pow_pos (norm_pos_iff.mpr hu) _) (gain W))
  rw [← norm_quad_one] at sm
  have h := um_eq_of_near sm
  rw [norm_quad_one, e, norm_quad_gram] at h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

/-- No signal from reduced rays with large shear parameter. -/
theorem far {y t : 𝓡} (hy : 1 < ‖y‖) (ht : t ∈ W.span) (H : Ivar) :
    ModPoly (fun q => profile (P t) y q H) 0 := by
  obtain ⟨A, e, d⟩ := p.form t ht
  have h : ‖A *ᵥ asymptoticUnitVec 2‖ < ‖A *ᵥ ray y 0‖ := by
    rw [p.isometry ht e, p.isometry ht e, AsymptoticField.norm_asymptoticUnitVec]
    exact hy.trans_le ((le_max_right ..).trans (ray_norm ..))
  rw [e]
  exact ((invisible H (d.symm ▸ one_ne_zero) h).lin (boost_lin y)).mono (mul_zero _).le

/-! ### Weight bound -/

variable {u : AsymptoticVector3} (l : 1 ≤ ‖u‖)
include l

private theorem freeze (j : ℕ) :
    Frozen W (fun t => density j (quad (P t) u)) (density j (quad 1 u))
      ((‖u‖ ^ 2)⁻¹ ^ j) := by
  have pos := quad_gram_pos (A := 1) (by simp) (norm_pos_iff.mp (zero_lt_one.trans_le l))
  rw [gram, transpose_one, Matrix.one_mul] at pos
  rw [← norm_quad_one]
  exact freeze_density pos (by rw [norm_quad_one]; exact one_le_pow₀ l)
    (by rw [norm_quad_one]; exact p.qdiff u) j

omit p l in
private theorem factor_norm (j : ℕ) : ‖factor j‖ ≤ 1 := by
  rw [factor, norm_div, norm_neg, norm_double_add_one, norm_ofNat_col, div_one]

variable {H : 𝓡 → Ivar} (h : Weak W H m)
include h

private theorem coupled_vd (j : ℕ) :
    Coupled W (fun t => vd j (P t) u (H t)) (fun t => vd j 1 u (H t))
      (m * (‖u‖ ^ 2)⁻¹ ^ j) := by
  have q : Weak W (fun t => quad (H t).1 u) (m * ‖u‖ ^ 2) := by
    rw [sq, mul_left_comm]
    exact (h.fst.mulVec (.const u)).lin (lin_dot u)
  have q' := q.mul ((Band.const (factor j)).mono (factor_norm j))
  rw [mul_one] at q'
  simp only [vd, ← mul_assoc]
  refine ((Coupled.self h.snd).bil (p.freeze l j) .smul).add
    (((Coupled.self q').bil (p.freeze l (j + 1)) .smul).mono ?_)
  rw [pow_succ' _ j, mul_assoc, mul_inv_cancel_left₀ (pow_pos (zero_lt_one.trans_le l) 2).ne']

private theorem coupled_M :
    Coupled W (fun t => M (P t) u (H t)) (fun t => M 1 u (H t)) (m * (‖u‖ ^ 2)⁻¹) := by
  have hi := p.frozen_inv
  unfold M
  refine Coupled.add (Coupled.sub ?_ ?_) ?_
  · have h3 : ‖(3 : 𝓡)‖ = 1 := by rw [norm_ofNat_col]
    have hv : ‖vecMulVec u u‖ ≤ ‖u‖ ^ 2 := by rw [sq]; exact norm_vecMulVec_le u u
    have s := (Frozen.const h3.le).bil (p.coupled_vd l h 2) .smul
    refine (s.bil (.const hv) .smul).mono ?_
    rw [one_mul, mul_assoc, sq (_⁻¹), mul_assoc, inv_mul_cancel₀
      (pow_pos (zero_lt_one.trans_le l) 2).ne', mul_one]
  · exact ((p.coupled_vd l h 1).bil hi .smul).mono (by rw [mul_one, pow_one])
  · have k := (hi.bil (.self h.fst) .matMul).bil hi .matMul
    exact ((p.freeze l 1).bil k .smul).mono (by rw [pow_one, one_mul, mul_one, mul_comm])

omit l in
/-- No loss profiling the unknown weak signal; gain for metric correction. -/
theorem weigh (y q : 𝓡) :
    Coupled W (fun t => profile (P t) y q (H t)) (fun t => profile 1 y q (H t)) m := by
  have n := ray_norm y q
  have l := (le_max_left ..).trans n
  have k := (norm_shear y).trans n
  have r : ‖(shear y)ᵀ‖ ≤ ‖ray y q‖ := (norm_transpose _).trans_le k
  refine (((Frozen.const k).bil (p.coupled_M l h) .matMul).bil (.const r) .matMul).mono ?_
  rw [mul_right_comm, ← sq, mul_left_comm _ m, mul_inv_cancel₀
    (pow_pos (zero_lt_one.trans_le l) 2).ne', mul_one]

end Near

/-- Unit profile is bounded cost as a linear map.
For a quick proof, test the weak estimate on constant signals
(on any one available window). -/
theorem unit_profile (W : Window) (y q : 𝓡) : Lin (profile 1 y q) 1 where
  ni := ni_profile (.const _) (fun _ _ => Pos.one) (.const _) (.const _) .id
  add := profile_add _ _ _
  smul _ _ := profile_smul ..
  bound H := by
    obtain ⟨φ, b, l⟩ := W.mass
    have h := (Near.one.weigh (.const H) y q).weak.test b.test
    rw [Window.pair_const b.ni, l, one_smul] at h
    rwa [one_mul]
  nonneg := zero_le_one

end Bounds

/-! ## Scan inversion -/

/-- Data of a shear-coordinate scan with small measured signal.
Pointwise hypotheses include the constraints on infinitesimal
determinant and on the `01` component. -/
structure Scan (W : Window) (P : 𝓡 → AsymptoticMatrix3) (H : 𝓡 → Ivar) (E : ℝ) : Prop where
  near : Near W P
  ni : NearlyInternalOn H W.span
  sym : ∀ t ∈ W.span, (H t).1.IsSymm
  trace : ∀ t ∈ W.span, ((P t)⁻¹ * (H t).1).trace = 0
  xy : ∀ t ∈ W.span, ‖(H t).1 0 1‖ ≤ E
  point : ∀ t ∈ W.span, exp (-W.δ) * ‖H t‖ ≤ E
  signal : ∀ u ∈ W.core, ModPoly (fun q =>
    intervalIntegral W.a W.b (fun t => profile (P t) (W.Ω * (u - t)) q (H t))) E

/-! ### Interval trimming -/

variable {m : ℝ}

section

variable {X : Type} {X₀ : ℕ → Type} [Model X X₀] [NormedAddCommGroup X]
  [NormedSpace 𝓡 X] [ModelVectorSpace X X₀]
variable {a b c d : 𝓡} {f : 𝓡 → X}

private theorem intervalIntegral_trim (h : NearlyInternalOn f (uIcc a b))
    (hc : c ∈ uIcc a b) (hd : d ∈ uIcc a b) :
    intervalIntegral c d f = intervalIntegral a b f -
      (intervalIntegral a c f + intervalIntegral d b f) := by
  rw [eq_sub_iff_add_eq, ← add_assoc, add_comm (intervalIntegral c d f),
    h.intervalIntegral_adjacent ordConnected_uIcc left_mem_uIcc hc hd,
    h.intervalIntegral_adjacent ordConnected_uIcc left_mem_uIcc hd right_mem_uIcc]

/-- Trim invisible edges. -/
theorem ModPoly.trim {F : 𝓡 → 𝓡 → X}
    (hn : NearlyInternalOn (fun p => F p.1 p.2) (uIcc a b ×ˢ disk))
    (hc : c ∈ uIcc a b) (hd : d ∈ uIcc a b)
    (edge : ∀ t ∈ uIcc a c ∪ uIcc d b, ModPoly (F t) 0)
    (h : ModPoly (fun q => AsymptoticField.intervalIntegral a b (fun t => F t q)) m) :
    ModPoly (fun q => AsymptoticField.intervalIntegral c d (fun t => F t q)) m := by
  have : IsUltrametricDist X := ModelVectorSpace.ultraDist
  have endpt {s t} (hs : s ∈ uIcc a b) (ht : t ∈ uIcc a b)
      (he : uIcc s t ⊆ uIcc a c ∪ uIcc d b) :=
    (ModPoly.ci (hn.mono (prod_mono (uIcc_subset_uIcc hs ht) (Subset.refl _)))
      (fun z hz => edge z (he hz))).mono (mul_zero _).le
  have ends := (endpt left_mem_uIcc hc subset_union_left).add
    (endpt hd right_mem_uIcc subset_union_right)
  have l := h.nonneg
  refine ((h.sub ends).mono (max_le le_rfl (max_le l l))).congr fun _ hq => ?_
  exact intervalIntegral_trim (hn.holdRight hq) hc hd

private theorem intervalIntegral_Ω {W : Window} {Y t : 𝓡}
    (ht : t ∈ W.span) (l : (W.b - W.a) * W.Ω ≤ Y)
    (h : NearlyInternal f) (van : ∀ u, u ∉ W.core → f u = 0) :
    intervalIntegral (-Y) Y (fun y => f (t + y * W.Ω⁻¹)) = W.Ω • intervalIntegral W.a W.b f := by
  have sub : W.core ⊆ Icc W.a W.b := by rw [← uIcc_of_le W.lt.le]; exact W.core_sub
  have e : W.b - W.a ≤ Y * W.Ω⁻¹ := by rw [← div_eq_mul_inv]; exact (le_div_iff₀ W.Ω_pos).mpr l
  rw [Window.span, uIcc_of_le W.lt.le] at ht
  have left : t + -Y * W.Ω⁻¹ ≤ W.a := by
    rw [neg_mul, ← sub_eq_add_neg, sub_le_comm]
    exact (sub_le_sub_right ht.2 _).trans e
  have right : W.b ≤ t + Y * W.Ω⁻¹ :=
    sub_le_iff_le_add'.mp ((sub_le_sub_left ht.1 _).trans e)
  rw [← intervalIntegral_on_support left right h (fun u hu => van u (fun hx => hu (sub hx))),
    ← intervalIntegral_affine h.onSet, smul_smul, mul_inv_cancel₀ W.Ω_pos.ne', one_smul]

end

namespace Scan

variable (W : Window) (P : 𝓡 → AsymptoticMatrix3) (H : 𝓡 → Ivar)
variable (ψ : 𝓡 → 𝓡)

/-- Integrand before switching the scan. -/
def row (u q t : 𝓡) : AsymptoticMatrix3 :=
  ψ u • profile (P t) (W.Ω * (u - t)) q (H t)

/-- After switching. -/
def col (y q t : 𝓡) : AsymptoticMatrix3 :=
  ψ (t + y * W.Ω⁻¹) • profile (P t) y q (H t)

def summed (y q : 𝓡) : AsymptoticMatrix3 :=
  intervalIntegral W.a W.b (col W P H ψ y q)

private theorem trcol (y q t : 𝓡) :
    row W P H ψ (t + y * W.Ω⁻¹) q t = col W P H ψ y q t := by
  unfold row col
  rw [add_sub_cancel_left, mul_left_comm, mul_inv_cancel₀ W.Ω_pos.ne', mul_one]

variable {W P H ψ} {E : ℝ} (s : Scan W P H E)
include s

theorem nonneg : 0 ≤ E :=
  (norm_nonneg _).trans (s.xy _ W.left_mem)

section
variable {X : Type} {X₀ : ℕ → Type} [Model X X₀] {S : Set X}
variable {t u q y : X → 𝓡}

private theorem ni_p (hy : NearlyInternalOn y S) (hq : NearlyInternalOn q S)
    (ht : NearlyInternalOn t S) (h : MapsTo t S W.span) :
    NearlyInternalOn (fun x => profile (P (t x)) (y x) (q x) (H (t x))) S :=
  ni_profile (s.near.unit.ni.comp ht h) (fun _ hx => s.near.pos _ (h hx)) hy hq (s.ni.comp ht h)

private theorem ni_row (p : Test W ψ) (hu : NearlyInternalOn u S)
    (hq : NearlyInternalOn q S) (ht : NearlyInternalOn t S)
    (h : MapsTo t S W.span) :
    NearlyInternalOn (fun x => row W P H ψ (u x) (q x) (t x)) S :=
  (p.reg.ni.after hu).smul (s.ni_p (.mul (.const _) (hu.sub ht)) hq ht h)

private theorem ni_col (p : Test W ψ) (hy : NearlyInternalOn y S)
    (hq : NearlyInternalOn q S) (ht : NearlyInternalOn t S)
    (h : MapsTo t S W.span) :
    NearlyInternalOn (fun x => col W P H ψ (y x) (q x) (t x)) S :=
  (p.reg.ni.after (ht.add (hy.mul (.const _)))).smul (s.ni_p hy hq ht h)

private theorem ni_sum (p : Test W ψ) (hy : NearlyInternalOn y S) (hq : NearlyInternalOn q S) :
    NearlyInternalOn (fun x => summed W P H ψ (y x) (q x)) S :=
  NearlyInternalOn.intervalIntegral_const
    (s.ni_col p hy.liftLeft hq.liftLeft (.snd .id) (fun _ h => h.2))

end

variable (p : Test W ψ)
include p

private theorem row_mod (u : 𝓡) :
    ModPoly (fun q => intervalIntegral W.a W.b (row W P H ψ u q)) E := by
  unfold row
  simp_rw [intervalIntegral_smul (s.ni_p (.mul (.const _) (.sub (.const _) .id)) (.const _) .id
    (mapsTo_id W.span))]
  by_cases hu : u ∈ W.core
  · exact ((s.signal u hu).smul (ψ u)).mono (mul_le_of_le_one_left s.nonneg (p.norm u))
  simp only [p.supp u hu, zero_smul]
  exact ModPoly.zero.mono s.nonneg

private theorem row_total :
    ModPoly (fun q => intervalIntegral W.a W.b
      (fun u => intervalIntegral W.a W.b (row W P H ψ u q))) E :=
  (ModPoly.ci (F := fun u q => intervalIntegral W.a W.b (row W P H ψ u q))
    (NearlyInternalOn.intervalIntegral_const (F := fun p : 𝓡 × 𝓡 => row W P H ψ p.1 p.2)
      (s.ni_row p (.fst (.fst .id)) (.snd (.fst .id)) (.snd .id)
        (fun _ h => h.2))) (fun u _ => s.row_mod p u)).mono (by rw [W.length, one_mul])

private theorem switch {Y : 𝓡} (l : (W.b - W.a) * W.Ω ≤ Y) (q : 𝓡) :
    intervalIntegral (-Y) Y (fun y => summed W P H ψ y q) =
      W.Ω • intervalIntegral W.a W.b (fun u => intervalIntegral W.a W.b (row W P H ψ u q)) := by
  have hn : NearlyInternalOn (fun a => row W P H ψ a.1 q a.2) (W.span ×ˢ W.span) :=
    s.ni_row p (.fst .id) (.const q) (.snd .id) (fun _ h => h.2)
  unfold summed
  have hn' : NearlyInternalOn
    (fun t => intervalIntegral W.a W.b (fun u => row W P H ψ u q t)) W.span :=
    NearlyInternalOn.intervalIntegral_const hn.swapPair
  rw [intervalIntegral_swap (F := fun u => row W P H ψ u q) hn,
    intervalIntegral_swap (F := fun y => col W P H ψ y q)
      (s.ni_col p (.fst .id) (.const q) (.snd .id) (fun _ h => h.2)), ← intervalIntegral_smul hn']
  refine intervalIntegral_congr (fun t ht => ?_)
  simp only [← trcol]
  exact intervalIntegral_Ω (f := fun u => row W P H ψ u q t) ht l
    (s.ni_row p .id (.const q) (.const t) (fun _ _ => ht))
    (fun u hu => by rw [row, p.supp u hu, zero_smul])

private theorem sum_far {y : 𝓡} (hy : 1 < ‖y‖) :
    ModPoly (summed W P H ψ y) 0 :=
  (ModPoly.ci (F := fun t q => col W P H ψ y q t)
    (s.ni_col p (.const _) (.snd .id) (.fst .id) (fun _ h => h.1))
    (fun t ht => ((s.near.far hy ht (H t)).smul _).mono (mul_zero _).le)).mono (mul_zero _).le

theorem truncated {R : 𝓡} (hr : 0 < R) (nr : 1 < ‖R‖) :
    ModPoly (fun q => intervalIntegral (-R) R (fun y => summed W P H ψ y q)) (exp W.ω * E) := by
  let Y := max R ((W.b - W.a) * W.Ω)
  have le : R ≤ Y := le_max_left ..
  have big : ModPoly (fun q => intervalIntegral (-Y) Y (fun y => summed W P H ψ y q)) (exp W.ω * E) :=
    (((s.row_total p).smul W.Ω).mono (by rw [W.norm_Ω])).congr
      fun q _ => s.switch p (le_max_right ..) q
  have l : -R ≤ R := neg_nonpos.mpr hr.le |>.trans hr.le
  have nl := neg_le_neg le
  refine ModPoly.trim (F := summed W P H ψ) (s.ni_sum p (.fst .id) (.snd .id))
    (mem_uIcc_of_le nl (l.trans le)) (mem_uIcc_of_le (nl.trans l) le) ?_ big
  rw [uIcc_of_le nl, uIcc_of_le le]
  rintro y (h | h)
  · exact s.sum_far p (by
      rw [← norm_neg y]; exact nr.trans_le (norm_mono hr.le (by simpa using neg_le_neg h.2)))
  exact s.sum_far p (nr.trans_le (norm_mono hr.le h.1))

end Scan

/-! ### Envelope shift -/

section

variable {W : Window} {φ : 𝓡 → 𝓡}
variable {X : Type} {X₀ : ℕ → Type} [Model X X₀] [NormedAddCommGroup X] [NormedSpace 𝓡 X]
  [ModelVectorSpace X X₀]
variable {f g : 𝓡 → X} {e : ℝ}

private theorem phase_pair (hf : NearlyInternalOn f W.span) (p : Bump W φ 1) (k : ℤ) (r y : 𝓡) :
    W.pair (W.modulate k (r + k / 2 * y) φ) f =
      cw k y • W.pair (W.modulate k r φ) f +
      sw k y • W.pair (W.modulate k (r + cpi / 2) φ) f := by
  rw [← Window.smul_pair (p.modulate _ _).ni hf, ← Window.smul_pair (p.modulate _ _).ni hf,
    ← Window.add_pair (.mul (.const _) (p.modulate _ _).ni)
      (.mul (.const _) (p.modulate _ _).ni) hf]
  refine Window.pair_congr (fun t _ => ?_) (fun _ _ => rfl)
  simp only [Window.modulate, W.carrier_shift]
  simp only [Window.carrier, Window.freq, cw, sw]
  rw [← add_assoc _ r, ccos_add]
  ring

private theorem shift_mod (W : Window) (φ : 𝓡 → 𝓡) (k : ℤ) (r y t : 𝓡) :
    W.modulate k r φ (t + y * W.Ω⁻¹) - W.modulate k (r + k / 2 * y) φ t =
      W.modulate k (r + k / 2 * y) (fun t => φ (t + y * W.Ω⁻¹) - φ t) t := by
  simp only [Window.modulate, Window.carrier, sub_mul]
  have e (a : 𝓡) : a * W.Ω * (t + y * W.Ω⁻¹) + r = a * W.Ω * t + (r + a * y) := by
    rw [mul_add, mul_assoc _ _ (y * _), mul_left_comm W.Ω, mul_inv_cancel₀ W.Ω_pos.ne',
      mul_one, add_assoc, add_comm (a * y)]
  rw [e]

private theorem Coupled.shift (h : Coupled W f g m) (hg : NearlyInternalOn g W.span)
    (p : Bump W φ 1) (k : ℤ) (r y : 𝓡)
    (hy : ‖y * W.Ω⁻¹‖ < W.margin)
    (he : ‖y * W.Ω⁻¹‖ * W.rate ≤ e) (hω : exp (-W.ω) ≤ e) :
    ‖W.pair (fun t => W.modulate k r φ (t + y * W.Ω⁻¹)) f -
      W.pair (W.modulate k (r + k / 2 * y) φ) g‖ ≤ e * m := by
  have : IsUltrametricDist X := ModelVectorSpace.ultraDist
  have q := p.modulate k (r + k / 2 * y)
  rw [← sub_add_sub_cancel _ (W.pair (W.modulate k (r + k / 2 * y) φ) f),
    ← Window.pair_sub q.ni h.weak.ni hg, ← Window.sub_pair
      ((p.modulate _ _).reg.ni.after (.add .id (.const _))) q.ni h.weak.ni]
  simp_rw [shift_mod]
  exact um_add ((h.weak.test_mod (p.shift_sub hy) _ _).trans (mul_le_mul_of_nonneg_right
    (by rwa [mul_one]) h.weak.nonneg)) ((h.diff.test q).trans
      (mul_le_mul_of_nonneg_right hω h.weak.nonneg))

end

namespace Scan

/-! ### Freezing at the unit profile -/

variable (W : Window) (H : 𝓡 → Ivar) (φ : 𝓡 → 𝓡) (k : ℤ)

/-- Measured carrier coefficient of the input. -/
def hat (r : 𝓡) : Ivar := W.pair (W.modulate k r φ) H

def frozen (r q y : 𝓡) : AsymptoticMatrix3 :=
  profile 1 y q (hat W H φ k r)

variable {W H φ} {P : 𝓡 → AsymptoticMatrix3} {R : 𝓡} {E : ℝ}

private theorem mix_eq (h : NearlyInternalOn H W.span) (p : Bump W φ 1) (r q y : 𝓡) :
    mix k (frozen W H φ k) r q y =
      W.pair (W.modulate k (r + k / 2 * y) φ) (fun t => profile 1 y q (H t)) := by
  rw [(unit_profile W y q).pair_map (p.modulate _ _).ni h,
    phase_pair h p, profile_add, profile_smul, profile_smul]
  rfl

variable (s : Scan W P H E) (h : Weak W H m)
include s h

private theorem error (p : Bump W φ 1) (hr : 1 ≤ R) (cost : ‖R‖ = exp (W.ω / 40))
    (r q : 𝓡) :
    ‖intervalIntegral (-R) R (fun y => summed W P H (W.modulate k r φ) y q) -
      intervalIntegral (-R) R (mix k (frozen W H φ k) r q)‖ ≤ ‖R‖ * (exp (-W.ω / 8) * m) := by
  have n1 := s.ni_sum (p.modulate k r) (.id (S := uIcc (-R) R)) (.const q)
  have n2 : NearlyInternalOn (mix k (frozen W H φ k) r q) (uIcc (-R) R) :=
    mix_ni (fun _ _ => ni_profile (.const _) (fun _ _ => Pos.one) .id (.const _) (.const _))
      k r q
  rw [← intervalIntegral_sub n1 n2, ← length_norm]
  refine norm_intervalIntegral_le (n1.sub n2) (fun y hy => ?_)
  rw [mix_eq k s.ni p]
  have n : ‖y‖ ≤ ‖R‖ := by
    have l := zero_le_one.trans hr
    rw [uIcc_of_le ((neg_nonpos.mpr l).trans l)] at hy
    exact norm_le_norm_of_abs_le_abs ((abs_le.mpr hy).trans (le_abs_self R))
  refine (s.near.weigh h y q).shift ((unit_profile W y q).ni.after s.ni) p k r y ?_ ?_ ?_
  · unfold Window.margin
    trop [lin% W.ω_pos, W.norm_Ω, n, cost]
  · unfold Window.rate
    trop [lin% W.ω_pos, W.norm_Ω, n, cost]
  · trop [lin% W.ω_pos]

/-! ### Applying profile rank -/

private theorem trace_weak :
    Weak W (fun t => (H t).1.trace) (exp (-W.ω) * m) := by
  refine (s.near.inv_diff.matMul_weak h.fst).trace.congr fun t ht => ?_
  dsimp only
  rw [Matrix.sub_mul, trace_sub, Matrix.one_mul, s.trace t ht, sub_zero]

omit h in
private theorem pair_sym {ψ : 𝓡 → 𝓡} (p : Test W ψ) :
    (W.pair ψ H).1.IsSymm := by
  unfold Matrix.IsSymm
  rw [← Lin.fst.pair_map p.ni s.ni, ← Lin.transpose.pair_map p.ni s.ni.fst]
  exact Window.pair_congr (fun _ _ => rfl) s.sym

private theorem pair_trace {ψ : 𝓡 → 𝓡} (p : Test W ψ) :
    ‖(W.pair ψ H).1.trace‖ ≤ exp (-W.ω) * m := by
  rw [← Lin.fst.pair_map p.ni s.ni, ← Lin.trace.pair_map p.ni s.ni.fst]
  exact (s.trace_weak h).test p

omit h in
private theorem pair_xy {ψ : 𝓡 → 𝓡} (p : Test W ψ) :
    ‖(W.pair ψ H).1 0 1‖ ≤ E := by
  rw [← Lin.fst.pair_map p.ni s.ni, Window.pair_entry p.ni s.ni.fst]
  exact (Weak.of_bound (s.ni.fst.entry 0 1) s.xy).test p

omit h in
/-- Dual shear scan bound. -/
theorem invert : Weak W H (exp (2 * W.ω) * E) := by
  refine Weak.price.absorb (Weak.finite s.ni) (fun m hm h => ?_)
  have hω := W.ω_pos
  let R := cpowN (W.ω / 40)
  have cost : ‖R‖ = exp (W.ω / 40) := norm_cpowN _
  have large : 1 < ‖R‖ := by trop [lin% hω, cost]
  have hr : 1 ≤ R := (col_lt (cpowN_pos _).le (by rw [norm_one]; exact large)).le
  let price := ‖R‖ * (exp (-W.ω / 8) * m)
  have pos := (mul_nonneg (Real.exp_pos _).le s.nonneg).trans_lt hm
  have tiny : price * ‖R‖ ^ 3 < m := by unfold price; trop [lin% hω, cost, pos]
  have tr : exp (-W.ω) * m ≤ price := by unfold price; trop [lin% hω, cost, pos]
  have sig : exp W.ω * E ≤ price := by trop [hm, tr, s.nonneg, pos]
  have cheap : E ≤ price := by trop [sig, s.nonneg, lin% hω]
  refine ⟨_, tiny, s.ni, fun t ht => ?_, ?_⟩
  · trop [s.point t ht, cheap, s.nonneg, large]
  rintro _ ⟨φ, k, r, p, rfl⟩

  -- Carrier coefficients satisfy the side conditions for rank.
  refine profile_rank (H := hat W H φ k) (k := k) (fun y q v =>
    ((unit_profile W y q).bound v).trans (one_mul _).le) ?_
    (fun r => s.pair_sym (p.modulate k r))
    (fun r => (s.pair_trace h (p.modulate k r)).trans tr)
    (fun r => (s.pair_xy (p.modulate k r)).trans cheap) hr r
  -- Main input: frozen imprint at these coefficients is small, up to
  -- both signal cost and freezing/shift error (dominated by price).
  intro phase
  have t := s.truncated (p.modulate k phase) (zero_lt_one.trans_le hr) large
  have e := ModPoly.of_bound (fun q _ => s.error k h p hr cost phase q)
  simpa only [sub_sub_cancel] using! (t.sub e).mono (max_le sig le_rfl)

end Scan

end StableCascade.RotatingShear.Angle

end

end OAI.MathematicalPhysics.NavierStokes

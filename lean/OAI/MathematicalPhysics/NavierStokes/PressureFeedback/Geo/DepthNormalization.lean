module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Geo.Geometry
public import OAI.Analysis.AsymptoticField.SpacetimeFrames
import OAI.Analysis.AsymptoticField.MovingDomain.HolomorphicCalculus
import OAI.Analysis.AsymptoticField.Length
import OAI.Analysis.AsymptoticField.MatrixJet
import OAI.Analysis.AsymptoticField.VectorOps
import OAI.Analysis.AsymptoticField.Tropical.Trop.Tactic

/-!
# Using frames and their depth normalization

Tools supporting the movement geometry API in `Base` and `Geometry`.

* `scale`, `bar`, and boxes.
* Upper and lower stretch estimates in horizontal directions.
* Strain; frames and differentiation.
* Frame jets (spatial testing; temporal estimate from `Catch`).
* Elementary sector algebra.
-/

open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

public noncomputable section
namespace PressureFeedback.Geo

open Analysis.AsymptoticField MovingDomain Set Filter Function
open scoped FastCol Matrix Matrix.Norms.Elementwise Topology

variable [Scale]

local notation "ST" => 𝓡 × AsymptoticVector3
local notation "PathY" => ST → AsymptoticVector3

open Matrix

/-! ## Scaling the columns -/

section
variable {d x : ℝ}

lemma rod_ne (d : ℝ) : rod d ≠ 0 :=
  norm_pos_iff.mp (by rw [rod, norm_cpowN]; positivity)

@[simp] lemma det_scale (d : ℝ) : (scale d).det = 1 := by
  simp [scale, Fin.prod_univ_three]
  rw [← pow_two, mul_inv_cancel₀ (pow_ne_zero _ (rod_ne d))]

@[simp] lemma det_bar (d : ℝ) (F : AsymptoticMatrix3) : (bar d F).det = F.det := by
  simp [bar]

lemma bar_ratio (d : ℝ) (F G : AsymptoticMatrix3) :
    bar d F * (bar d G)⁻¹ = F * G⁻¹ :=
  ratio_cancel F G (by simp)

lemma scale_inv_bar (d : ℝ) (F : AsymptoticMatrix3) : scale d * (bar d F)⁻¹ = F⁻¹ := by
  simpa [bar] using bar_ratio d 1 F

lemma bar_unscale (d : ℝ) (F : AsymptoticMatrix3) : bar d F * (scale d)⁻¹ = F :=
  mul_nonsing_inv_cancel_right _ _ (by simp)

lemma norm_scale_le (hd : 1 ≤ d) : ‖scale d‖ ≤ d := by
  have hp := zero_lt_one.trans_le hd
  rw [scale, norm_diagonal, pi_norm_le_iff_of_nonneg hp.le]
  intro i
  fin_cases i <;> simp [norm_rod hp]
  exact (inv_le_one_of_one_le₀ (one_le_pow₀ hd)).trans hd

lemma norm_inv_of_bar {F : AsymptoticMatrix3} {C : ℝ} (hd : 1 ≤ d) (h : ‖(bar d F)⁻¹‖ ≤ C) :
    ‖F⁻¹‖ ≤ d * C := by
  rw [← scale_inv_bar d]
  exact norm_matMul_le_of_le (norm_scale_le hd) h

lemma inv_sq_le {F : AsymptoticMatrix3} {P} (h : F.det = 1) (hp : ‖F‖ ≤ P) :
    ‖F⁻¹‖ ≤ P ^ 2 :=
  norm_inv_matrix_unit (by simp [h]) hp

lemma scale_inverse (d : ℝ) :
    (scale d)⁻¹ = diagonal ![(rod d)⁻¹, (rod d)⁻¹, (rod d) ^ 2] := by
  apply Matrix.inv_eq_left_inv
  rw [scale, diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  funext i
  fin_cases i <;> simp [rod_ne]

lemma box_mono (hd : 0 < d) {x'} (h : x ≤ x') :
    box d x ⊆ box d x' :=
  fun _ hv => ⟨hv.1.trans h, hv.2.trans (by gcongr)⟩

lemma smul_box (c : 𝓡) {v : AsymptoticVector3} (hv : v ∈ box d x) :
    c • v ∈ box d (‖c‖ * x) := by
  constructor
  · simpa only [norm_smul] using mul_le_mul_of_nonneg_left hv.1 (norm_nonneg c)
  · rw [Pi.smul_apply, norm_smul, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hv.2 (norm_nonneg _)

lemma box_horizontal (hd : 0 < d) {i : Fin 3} (hi : i ≠ 2) :
    asymptoticUnitVec i ∈ box d 1 := by
  refine ⟨?_, ?_⟩
  · exact (norm_asymptoticUnitVec _).le
  · simp [asymptoticUnitVec, hi.symm]; positivity

lemma zero_box (hd : 0 < d) (hx : 0 ≤ x) : (0 : AsymptoticVector3) ∈ box d x := by
  constructor <;> simp [hx]
  positivity

/-- Boxes fit inside balls in the normalized coordinates. -/
lemma box_scaled (hd : 0 < d) {v : AsymptoticVector3} (hv : v ∈ box d x) :
    ‖(scale d)⁻¹ *ᵥ v‖ ≤ x / d := by
  have hx := (norm_nonneg _).trans hv.1
  rw [pi_norm_le_iff_of_nonneg (by positivity), scale_inverse]
  have h (i : Fin 3) : d⁻¹ * ‖v i‖ ≤ x / d := by
    rw [mul_comm, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right ((norm_le_pi_norm _ _).trans hv.1) hd.le
  intro i
  rw [mulVec_diagonal, norm_mul]
  fin_cases i <;> simp [norm_rod hd, h]
  exact (mul_le_mul_of_nonneg_left hv.2 (sq_nonneg d)).trans (by field_simp; exact le_rfl)

lemma bar_mulVec_box (hd : 0 < d) {F : AsymptoticMatrix3} {P : ℝ} (h : ‖bar d F‖ ≤ P) {v}
    (hv : v ∈ box d x) : ‖F *ᵥ v‖ ≤ P * (x / d) := by
  rw [← bar_unscale d F, ← mulVec_mulVec]
  exact norm_mulVec_le_of_le h (box_scaled hd hv)

end

/-! ## Stretch on the horizontal plane -/

namespace Tang

attribute [local trop_rule] norm_crossProduct_le

variable {F : AsymptoticMatrix3} {d P : ℝ} {u : AsymptoticVector3}

lemma duo (F : AsymptoticMatrix3) (hu : u 2 = 0) :
    F *ᵥ u = u 0 • (F *ᵥ asymptoticUnitVec 0) + u 1 • (F *ᵥ asymptoticUnitVec 1) := by
  rw [← mulVec_smul, ← mulVec_smul, ← mulVec_add]
  congr 1
  simpa [Fin.sum_univ_three, hu] using (sum_smul_asymptoticUnitVec u).symm

lemma upper' {H} (h : ∀ i, i ≠ 2 → ‖F *ᵥ asymptoticUnitVec i‖ ≤ H) (hu : u 2 = 0) :
    ‖F *ᵥ u‖ ≤ H * ‖u‖ := by
  rw [duo F hu]
  trop [h 0 (by decide), h 1 (by decide), norm_le_pi_norm u 0, norm_le_pi_norm u 1]

/-- Reverse inequality by Cramer's rule in the image plane:
a lower bound on the area element controls each coefficient. -/
lemma lower (h : Tang F d P) (hP : 0 < P) (hu : u 2 = 0) :
    ‖u‖ ≤ P ^ 2 * d * ‖F *ᵥ u‖ := by
  have hd := h.pos
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  fin_cases i
  · have e : u 0 • crossProduct (F *ᵥ asymptoticUnitVec 0) (F *ᵥ asymptoticUnitVec 1) =
        crossProduct (F *ᵥ u) (F *ᵥ asymptoticUnitVec 1) := by rw [duo F hu]; simp [cross_self]
    change ‖u 0‖ ≤ _
    trop [h.col 1 (by decide), h.cross, hP, hd, congrArg norm e]
  · have e : u 1 • crossProduct (F *ᵥ asymptoticUnitVec 0) (F *ᵥ asymptoticUnitVec 1) =
        crossProduct (F *ᵥ asymptoticUnitVec 0) (F *ᵥ u) := by rw [duo F hu]; simp [cross_self]
    change ‖u 1‖ ≤ _
    trop [h.col 0 (by decide), h.cross, hP, hd, congrArg norm e]
  · change ‖u 2‖ ≤ _
    rw [hu, norm_zero]
    positivity

end Tang

/-! ## Strain and differentiation -/

section

variable {Y : PathY} {p : ST}

lemma dirDerivWithin_fb (hr : RegularAt Y p) (d : ℝ) (w : ST) :
    dirDerivWithin univ w (fb Y d) p = fb (dirDerivWithin univ w Y) d p := by
  unfold fb bar
  rw [hr.frame.cdr.dirDerivWithin_matMul (RegularAt.const _).cdr,
    dirDerivWithin_frame hr, dirDerivWithin_const, mul_zero, add_zero]

lemma strain_fb (h : (frame Y p).det ≠ 0) (d : ℝ) :
    strain Y p * fb Y d p = fb (MovingDomain.dot Y) d p := by
  unfold strain fb bar
  rw [mul_assoc, nonsing_inv_mul_cancel_left _ _ (isUnit_iff_ne_zero.mpr h)]

/-- Spatial velocity gradient, expressed with the normalized frame. -/
lemma strain_eq (Y : PathY) (d : ℝ) (p : ST) :
    strain Y p = fb (MovingDomain.dot Y) d p * (fb Y d p)⁻¹ := (bar_ratio ..).symm

lemma reg_fb {S : Set ST} (hr : RegularOn Y S) (ho : IsOpen S) (d : ℝ) :
    RegularOn (fb Y d) S := (hr.frame ho).matMul (.const _)

lemma reg_strain {S : Set ST} (hr : RegularOn Y S) (ho : IsOpen S)
    (hdet : ∀ p ∈ S, (frame Y p).det ≠ 0) :
    RegularOn (strain Y) S :=
  ((hr.timeDot ho).frame ho).matMul ((hr.frame ho).matInv hdet)

/-- Pulling back the skew form; w is pulled velocity curl. -/
lemma skew_pull {w} (vol : (frame Y p).det = 1)
    (spin : curlY Y (MovingDomain.dot Y) p = frame Y p *ᵥ w) :
    (frame Y p)ᵀ * skew Y p * frame Y p = (crossHat w)ᵀ := by
  change axial (strain Y p) = _ at spin
  have e : axial ((frame Y p)ᵀ * strain Y p * frame Y p) = w := by
    rw [axial_pull, spin, adj_mulVec_cancel vol]
  rw [← e, crossHat_axial]
  simp [skew, mul_sub, sub_mul, mul_assoc]

/-- Horizontal test: zero two-form on horizontal slots if pulled-back vorticity
has no vertical component. -/
lemma tangent_of_spin {Y : ST → AsymptoticVector3} {q : ST} {w}
    (vol : (frame Y q).det = 1)
    (spin : curlY Y (MovingDomain.dot Y) q = frame Y q *ᵥ w) (hw : w 2 = 0)
    (i j : Fin 3) (hi : i ≠ 2) (hj : j ≠ 2) :
    ((frame Y q)ᵀ * skew Y q * frame Y q) i j = 0 := by
  rw [skew_pull vol spin, transpose_apply, crossHat_block hw hj hi]

end

/-! ## From motion jets to frame jets -/

section

variable {Y : ST → AsymptoticVector3} {D : Set ST} {z : ST} {P r : ℝ}

lemma jet_dirDerivWithin {E : Type} {E₀ : ℕ → Type} [Model E E₀] [NormedAddCommGroup E]
    [NormedSpace 𝓡 E] [ModelVectorSpace E E₀] {f : ST → E} (j : JetBound D f z P)
    {v : ST} (hr : 0 < r) (hv : rod r • v ∈ D) :
    JetBound D (dirDerivWithin univ v f) z (P / r) :=
  (j.dirDerivWithin_of_smul_mem (rod_ne _) hv).mono (by rw [norm_rod hr])

/-- Testing in three label directions. -/
lemma jet_frame_mul (j : JetBound D Y z P) (hr : 0 < r) (M : AsymptoticMatrix3)
    (h : ∀ i, rod r • ((0 : 𝓡), M *ᵥ asymptoticUnitVec i) ∈ D) :
    JetBound D (fun z => frame Y z * M) z (P / r) := by
  refine JetBound.of_entry (div_nonneg j.nonneg hr.le) fun i
    k => ((jet_dirDerivWithin j hr (h k)).apply i).congr ?_
  filter_upwards [j.reg.eventually] with z hz
  rw [← frame_mulVec hz, mulVec_mulVec, mulVec_asymptoticUnitVec]
  rfl

lemma jet_frame (j : JetBound D Y z P) (hr : 0 < r)
    (h : ∀ i, rod r • ((0 : 𝓡), asymptoticUnitVec i) ∈ D) :
    JetBound D (frame Y) z (P / r) := by
  simpa only [mul_one] using jet_frame_mul j hr 1 (by simpa using h)

section
variable {r' P' : ℝ} {t : 𝓡} {Ω : Set AsymptoticVector3}

lemma Catch.mono (c : Catch Y Ω t r P) (width : r' ≤ r) (cost : P ≤ P') :
    Catch Y Ω t r' P' :=
  have le : {s : 𝓡 | ‖s‖ ≤ r'} ⊆ {s | ‖s‖ ≤ r} := fun _ hs => le_trans hs width
  { position := fun a ha => ((c.position a ha).mono cost).mono_set le
    velocity := fun a ha => ((c.velocity a ha).mono cost).mono_set le
    accel := fun a ha => ((c.accel a ha).mono cost).mono_set le
    grad := fun a ha => ((c.grad a ha).mono cost).mono_set le
    dotGrad := fun a ha => ((c.dotGrad a ha).mono cost).mono_set le
    pair := fun a ha b hb =>
      ((c.pair a ha b hb).mono (mul_le_mul_of_nonneg_right cost (norm_nonneg _))).mono_set le
    relative := fun a ha => (c.relative a ha).mono_set le }

end

/-- Recovering temporal frame estimates multiplied by an arbitrary frozen seed,
in particular a second placement. -/
lemma Catch.frame_mul {q : ST} {Ω} (jets : Catch Y Ω q.1 r P)
    (x : q.2 ∈ Ω) (det : (frame Y q).det = 1) (M : AsymptoticMatrix3) :
    JetBound {w | ‖w‖ ≤ r} (fun s => frame Y (s, q.2) * M) q.1 ‖frame Y q * M‖ := by
  have e := nonsing_inv_mul_cancel_left (frame Y q) M (by simp [det])
  simpa only [one_mul, mul_assoc, e] using (jets.relative _ x).matMul (.const (frame Y q * M))

lemma Catch.frame {q : ST} {Ω} (jets : Catch Y Ω q.1 r P)
    (x : q.2 ∈ Ω) (det : (frame Y q).det = 1) :
    JetBound {w | ‖w‖ ≤ r} (fun s => frame Y (s, q.2)) q.1 ‖frame Y q‖ := by
  simpa only [mul_one] using jets.frame_mul (q := q) x det 1

end

/-! ## Elementary operations on sectors -/

lemma Mild.norm {M : AsymptoticMatrix3} (m : Mild M) : ‖M‖ ≤ 1 := by
  refine norm_matrix_le_iff_asymptoticUnitVec.mpr fun j => ?_
  have l := norm_mono (clen_nonneg _) (m 2 (by norm_num) (asymptoticUnitVec j))
  rw [norm_mul, norm_fixed (by norm_num), norm_clen, norm_clen, norm_asymptoticUnitVec, one_mul] at l
  exact l

variable {f g : 𝓡 → AsymptoticMatrix3} {a b : ℝ}

lemma Sector.mono (s : Sector f a) (h : a ≤ b) : Sector f b := by
  obtain ⟨M, m, r⟩ := s
  exact ⟨M, m, r.mono h⟩

lemma Sector.congr (s : Sector f a) (e : EqOn g f slit) : Sector g a := by
  obtain ⟨M, m, r⟩ := s
  exact ⟨M, m, r.congr fun _ hz => by rw [e hz, e zero_mem_slit]⟩

/-- The *whole* relative frame is cheap when the sector error is small. -/
lemma Sector.relative (s : Sector f a) (hp : a ≤ 1) :
    Fare (fun z => f z * (f 0)⁻¹) 1 := by
  obtain ⟨M, m, r⟩ := s.mono hp
  have k := (LineExtensionBound.fare_id.smul (LineExtensionBound.const _ M)).mono
    ((one_mul _).trans_le m.norm)
  exact (r.carry_same k).carry_same ((LineExtensionBound.const _ _).mono (by simp))

end PressureFeedback.Geo

end

end OAI.MathematicalPhysics.NavierStokes

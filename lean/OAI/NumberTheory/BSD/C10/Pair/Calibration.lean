module
public import OAI.NumberTheory.BSD.C10.Pair.Matrix
public import OAI.NumberTheory.BSD.C10.Pair.Accuracy
public import OAI.NumberTheory.BSD.C10.Pair.Geometry
import OAI.NumberTheory.BSD.C10.Pair.Regularity
import OAI.NumberTheory.BSD.C09.Quaternion.Calculus
import OAI.NumberTheory.RankCircuits.Cash

namespace OAI.NumberTheory.BSD.C10.Pair
noncomputable section
set_option autoImplicit false

open QHerm Set
open scoped Quaternion Matrix Matrix.Norms.Frobenius RealInnerProductSpace

variable {a : ℕ} {S : QHerm Bool}

public theorem derivative (ha : 0 < a) (h : S.PD) (X : QHerm Bool) :
    HasLineDerivAt ℝ (targetMass a)
      (targetMass a S * ⟪targetForm a S,X⟫) S X := by
  let f := fun t : ℝ => S + t • X + A⁻¹
  have h0 : f 0 = S + A⁻¹ := by simp [f]
  have hd : HasDerivAt f X 0 := by
    apply HasDerivAt.add_const
    apply HasDerivAt.const_add
    simpa using (hasDerivAt_id' (0:ℝ)).smul_const X
  have hpd : (f 0).PD := h0.symm ▸ h.add A_pd.inv
  apply ((hpd.hasDerivAt_det hd).pow a).congr_deriv
  rw [h0, targetMass, targetForm, resolvent, real_inner_smul_left]
  cases a with
  | zero => omega
  | succ n => rw [pow_succ]; simp; ring

theorem d_form (ha : 0 < a) (h : S.PD) (X : QHerm Bool) :
    HasLineDerivAt ℝ (targetForm a)
      (-((a:ℝ)⁻¹ • X.cong (targetForm a S).m)) S X := by
  let f := fun t : ℝ => S + t • X + A⁻¹
  have h0 : f 0 = S + A⁻¹ := by simp [f]
  have hd : HasDerivAt f X 0 := by
    apply HasDerivAt.add_const
    apply HasDerivAt.const_add
    simpa using (hasDerivAt_id' (0:ℝ)).smul_const X
  have hpd : (f 0).PD := h0.symm ▸ h.add A_pd.inv
  apply ((hpd.hasDerivAt_inv hd).const_smul (a : ℝ)).congr_deriv
  rw [h0, smul_neg, targetForm, resolvent]
  apply QHerm.ext
  rw [neg_m, neg_m, smul_m, smul_m, cong_m, cong_m,
    smul_m, Matrix.conjTranspose_smul, star_trivial, Matrix.smul_mul, Matrix.smul_mul,
    inv_smul_smul₀ (by positivity : (a:ℝ) ≠ 0), Matrix.mul_smul]

public theorem jet (ha : 0 < a) :
    Jet {S | Room S} a (targetMass a) (targetForm a) where
  open_s := isOpen_room
  pos _ h := targetMass_pos _ (Room.pd h)
  cont := (continuous_targetMass _).continuousOn
  cQ _ h := (continuousAt_targetForm _ (Room.pd h)).continuousWithinAt
  first _ h := derivative ha (Room.pd h)
  second S h X Y := by
    have h₁ := derivative ha (Room.pd h) X
    have h₂ := d_form ha (Room.pd h) X
    unfold HasLineDerivAt at h₁ h₂ ⊢
    apply (h₁.mul (h₂.inner ℝ (hasDerivAt_const _ Y))).congr_deriv
    simp only [inner_zero_right, zero_smul, add_zero, inner_neg_left, zero_add,
      real_inner_smul_left]
    rw [contract_apply, mixed_comm, real_inner_comm Y (X.cong (targetForm a S).m)]
    ring

@[expose] public section

def lower : QHerm Bool := (5/2:ℝ) • 1

/-- Tolerances (all positive, as small as needed). -/
structure Calibration (a : ℕ) (ε : ℝ) where
  ha : 0 < a
  /-- jet error -/
  u : ℝ
  u_le : u ≤ ε/2
  u_small : u ≤ a/100
  /-- pressure error -/
  d : ℝ
  d_pos : 0 < d
  d_le : d ≤ u
  /-- permitted relative mass error -/
  δ : ℝ
  δ_pos : 0 < δ
  δ_le : δ ≤ 1/2
  noise : Noise
  accurate : Accurate noise a (targetMass a) (targetForm a) center u d δ
  /-- permanent exit parameter -/
  η : ℝ
  η_pos : 0 < η
  η_le : η ≤ 1/4
  η_small :
    (1-δ/2) * (coeff a η * targetMass a (cornerS η)) < installedMass a
  /-- permitted relative error in volume -/
  c : ℝ
  c_pos : 0 < c
  c_le : c ≤ d / 2
  c_small : c * (cornerS η - lower).trace ≤ δ / 2

theorem point_center (θ : Bool → Θ) :
    Noise.point (fun i => rankOne (QCol.e i)) center θ = home θ := by
  simpa [center] using point_home θ 0

variable {ε : ℝ}
namespace Calibration

theorem exists_calibration [NoiseExistence] (ha : 0 < a) (hε : 0 < ε) :
    Nonempty (Calibration a ε) := by
  have hc : ∀ θ : Bool → Θ,
      Room (Noise.point (fun i => rankOne (QCol.e i)) center θ) := by
    intro θ; rw [point_center]; exact room_home θ
  obtain ⟨N,d,δ₀,hd,hdu,hδ₀,h⟩ := (jet ha).accurate hc
    (by positivity : 0 < min (ε/2) (a/100))
  let δ := min δ₀ (1/2)
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨η,hη,hη1,hη2⟩ := exists_eta a (half_pos hδ)
  let L := (cornerS η - lower).trace
  let c := min (d/2) (δ/2 / max 1 L)
  have hc0 : 0 < c := by unfold c; positivity
  refine ⟨⟨ha, _, min_le_left .., min_le_right .., d, hd, hdu, δ, hδ,
    min_le_right .., N, ⟨h.support, ?_⟩, η, hη, hη1, hη2, c, hc0, min_le_left .., ?_⟩⟩
  · exact fun f q h1 h2 => h.transfer f q h1 (fun θ => (h2 θ).trans
      (mul_le_mul_of_nonneg_right (min_le_left ..)
        (targetMass_pos _ (hc θ).pd).le))
  · exact (mul_le_mul_of_nonneg_left (le_max_right 1 L) hc0.le).trans
      ((le_div_iff₀ (by positivity)).mp (min_le_right ..))

variable (t : Calibration a ε)

abbrev upper := cornerS t.η

def box := Icc lower t.upper

def model (S : QHerm Bool) := coeff a t.η * targetMass a S

lemma room_box (h : S ∈ t.box) : Room S := room_of_le h.1

lemma compact_box : IsCompact t.box := by
  apply (isCompact_closedBall (0 : QHerm Bool) t.upper.trace).of_isClosed_subset isClosed_Icc
  intro S h
  rw [Metric.mem_closedBall, dist_zero_right]
  exact (norm_le_trace (t.room_box h).pd.nonneg).trans (trace_le h.2)

lemma home_box (θ : Bool → Θ) : home θ ∈ t.box := by
  have h : 4 ≤ t.η⁻¹ := by cash only [t.η_pos, t.η_le]
  exact ⟨(home_bounds θ).1, (home_bounds θ).2.trans
    (smul_le_smul_of_nonneg_right h zero_le_one)⟩

lemma upper_mem : t.upper ∈ t.box :=
  let θ : Bool → Θ := fun _ => ⟨0, by constructor <;> norm_num⟩
  ⟨(t.home_box θ).1.trans (t.home_box θ).2, le_rfl⟩

lemma model_pos (h : S ∈ t.box) : 0 < t.model S :=
  mul_pos (coeff_pos _ t.η_pos) (targetMass_pos _ (t.room_box h).pd)

lemma continuous_model : Continuous t.model :=
  continuous_const.mul (continuous_targetMass a)

/-- Input estimates for an actual merged-top mass function.
No external scales. -/
structure Bounds (m : QHerm Bool → ℝ) : Prop where
  continuous : ContinuousOn m t.box
  upper : ∀ S ∈ t.box, m S ≤ (1 + t.δ) * t.model S
  corner : (1 - t.δ/2) * t.model t.upper ≤ m t.upper
  jet : ∀ S ∈ t.box, ∃ r : QHerm Bool,
    (∀ d : QHerm Bool, 0 ≤ d →
      HasDerivWithinAt (fun u : ℝ => m (S + u • d)) ⟪r,d⟫ (Ici 0) 0) ∧
    r ≤ m S • targetForm a S + (t.c * t.model S) • 1

def Good (m : QHerm Bool → ℝ) : Prop :=
  ∀ S ∈ t.box, |m S - t.model S| ≤ t.δ * t.model S

variable {t} {m : QHerm Bool → ℝ}

theorem Bounds.good (h : t.Bounds m) : t.Good m := by
  intro S hs
  have hd (z) (hz : z ∈ t.box) (d : QHerm Bool) :
      HasLineDerivAt ℝ t.model (t.model z * ⟪targetForm a z,d⟫) z d := by
    rw [model, mul_assoc]
    exact HasDerivAt.const_mul _ (derivative t.ha (t.room_box hz).pd d)
  have hcorner := Pair.corner t.c_pos.le h.continuous
    t.continuous_model.continuousOn (fun _ => t.model_pos) h.jet hd hs
  have hlo : (1 - t.δ) * t.model S ≤ m S := by
    rw [← le_div_iff₀ (t.model_pos hs)]
    linarith only [hcorner, t.c_small, (le_div_iff₀ (t.model_pos t.upper_mem)).mpr h.corner]
  exact abs_le.mpr ⟨by linarith only [hlo], by linarith only [h.upper S hs]⟩

theorem Good.half_le (h : t.Good m) (hs : S ∈ t.box) : t.model S / 2 ≤ m S := by
  cash only [h S hs, t.δ_le, t.model_pos hs]

theorem Good.pos (h : t.Good m) (hs : S ∈ t.box) : 0 < m S :=
  (half_pos (t.model_pos hs)).trans_le (h.half_le hs)

theorem Good.error (h : t.Good m) (hs : S ∈ t.box) :
    t.c * t.model S ≤ t.d * m S := by
  cash only [t.c_le, t.d_pos, h.half_le hs, t.model_pos hs]

theorem Good.transfer (h : t.Good m) {f : (Bool → Θ) → ℝ} (hf : Continuous f)
    {σ : ℝ} (hσ : 0 < σ) (he : ∀ θ, f θ = σ * m (home θ))
    {q : QHerm Bool} (hq : q ≤ targetForm a center + (2*t.d) • 1)
    (hd : ∀ i, q.diag i = t.noise.D i f / t.noise.E f) :
    ‖q - targetForm a center‖ ≤ t.u ∧ ∀ i j,
    |t.noise.DD i j f / t.noise.E f -
      contract a q (rankOne (QCol.e i)) (rankOne (QCol.e j))| ≤ t.u := by
  refine t.accurate.scale (mul_pos hσ (coeff_pos a t.η_pos)) hf ?_ hq hd
  intro θ
  rw [he, point_center, mul_assoc, ← mul_sub, abs_mul, abs_of_pos hσ, mul_left_comm t.δ]
  exact mul_le_mul_of_nonneg_left (h _ (t.home_box θ)) hσ.le

end Calibration
end
end
end OAI.NumberTheory.BSD.C10.Pair

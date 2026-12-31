module

public import OAI.NumberTheory.Langlands.EN.Pixels
import OAI.MeasureTheory.Langlands.SectionLimit
import OAI.NumberTheory.Langlands.EN.GeoBasic
import OAI.NumberTheory.Langlands.CAT0Basic

/-! # Regular points -/

public section

namespace OAI.NumberTheory.Langlands.EN.PixelMap

open MeasureTheory.Langlands

open Lab _root_.Filter Topology _root_.MeasureTheory

variable {K : LabelKit} {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  {G : Geo K} {H : Ω → Geo K} {A B : Lab K}
  (P : PixelMap G μ H)

theorem reg_zero (A) : P.Reg (0 : State G A) :=
  ⟨0, .of_forall fun ω => by rw [P.image_zero, dist_self]⟩

theorem subseq {f : ℕ → State G A} {x} (h : Tendsto f atTop (𝓝 x)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ᵐ ω ∂μ, Tendsto (fun n => P.image (f (φ n)) ω) atTop (𝓝 (P.image x ω)) := by
  apply ae_subseq_of_dist_sq (fun n => P.integrable_dist_sq _ _)
  simp_rw [P.integral_dist_sq]
  simpa using (tendsto_iff_dist_tendsto_zero.mp h).pow 2

theorem closed_box (A) (M : ℝ) :
    IsClosed {x : State G A | ∀ᵐ ω ∂μ, dist (P.image x ω) 0 ≤ M} := by
  apply IsSeqClosed.isClosed
  rintro f x (hf : ∀ n, ∀ᵐ ω ∂μ, dist (P.image (f n) ω) 0 ≤ M) h
  obtain ⟨φ,-,hl⟩ := P.subseq h
  change ∀ᵐ _ ∂μ, _
  filter_upwards [hl, ae_all_iff.mpr hf] with ω h ht
  exact le_of_tendsto' (h.dist tendsto_const_nhds) (fun _ => ht _)

variable {P} {x z : State G A} {y : State G B}

theorem Reg.push (h : P.Reg x) (e : Gate A B) : P.Reg (push e x) := by
  obtain ⟨M,h⟩ := h
  refine ⟨M, ?_⟩
  filter_upwards [P.ae_push e x, h] with ω he h
  rwa [he, dist_push_zero]

theorem Reg.warm (h : P.Reg x) (t) : P.Reg (warm x t) := by
  obtain ⟨M,h⟩ := h
  refine ⟨dist (EN.warm x t) x + M, ?_⟩
  filter_upwards [P.ae_warm x t, h] with ω he h
  rw [he]
  refine (dist_triangle _ (P.image x ω) _).trans (add_le_add ?_ h)
  rw [← sq_le_sq₀ dist_nonneg dist_nonneg, dist_warm_self_sq, dist_warm_self_sq, P.rate_eq]

theorem Reg.tens (hx : P.Reg x) (hy : P.Reg y) : P.Reg (x ⊗ₑ y) := by
  obtain ⟨M,hx⟩ := hx
  obtain ⟨N,hy⟩ := hy
  refine ⟨M+N, ?_⟩
  filter_upwards [P.ae_tens x y, hx, hy] with ω he hx hy
  rw [he, ← zero_tens_zero]
  apply (dist_triangle _ ((0 : State (H ω) A) ⊗ₑ P.image y ω) _).trans
  rw [dist_tens_tens_right, dist_tens_tens_left]
  exact add_le_add hx hy

theorem Reg.interp (hx : P.Reg x) (hz : P.Reg z) (t) : P.Reg (interp x z t) := by
  obtain ⟨M,hx⟩ := hx
  obtain ⟨N,hz⟩ := hz
  rw [← interp_clamp]
  generalize ht : max (0:ℝ) (min t 1) = s
  have hs : 0 ≤ s := ht ▸ le_max_left ..
  have hs' : s ≤ 1 := ht ▸ max_le zero_le_one (min_le_right ..)
  refine ⟨(1-s)*M+s*N, ?_⟩
  filter_upwards [P.ae_interp x z s, hx, hz] with ω he hx hz
  rw [he]
  exact (dist_interp_le _ _ _ hs hs').trans
    (add_le_add (mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr hs'))
      (mul_le_mul_of_nonneg_left hz hs))

theorem reg_tens_iff : P.Reg (x ⊗ₑ y) ↔ P.Reg x ∧ P.Reg y := by
  constructor
  · rintro ⟨M,h⟩
    refine ⟨⟨M, ?_⟩, ⟨M, ?_⟩⟩ <;>
      filter_upwards [P.ae_tens x y, h] with ω he h <;>
      rw [he, ← zero_tens_zero] at h
    · exact (dist_left_le_dist_tens ..).trans h
    · exact (dist_right_le_dist_tens ..).trans h
  · exact fun ⟨h,k⟩ => h.tens k

theorem Nearest.reg_split (h : P.Nearest) {x : State G (A.prod B)} (hx : P.Reg x) :
    P.Reg (split x).1 ∧ P.Reg (split x).2 := by
  rw [← reg_tens_iff]
  obtain ⟨M,hx⟩ := hx
  refine ⟨M+M, ?_⟩
  filter_upwards [h x 0 0, hx] with ω h hx
  refine (dist_triangle _ (P.image x ω) _).trans (add_le_add ?_ hx)
  rw [zero_tens_zero, image_zero] at h
  rw [dist_comm]
  exact h.trans hx

end OAI.NumberTheory.Langlands.EN.PixelMap

module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Y.MW.Pitch
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Y.MW.Move.Timetable


noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Y.MW
open BSD.Common

namespace Move
open Filter
open Real (exp)
set_option autoImplicit false
set_option maxHeartbeats 40000
open Masks Proxy.Slide

variable {M : Dyad} {N k : ℕ} {b : ℝ} {D : Bud ℂ}

/-- Compare rounded point to exact motion. In spacing units, the
rounding error is measured before dividing by m. -/
theorem point (hd : D.Draft M b) (i : Cell M.m) (v : Box) (z x t : ℂ)
    (hv : ‖v - period.symm z‖ ≤ pinch N)
    (hx : ‖x - z‖ ≤ pinch N)
    (ht : ‖t‖ ≤ pinch N) :
    scale * (M.m * rad (D.put t + center v i - (center 0 i + d M x))) ≤
      miss b * pinch N := by
  have hm : (0:ℝ) < M.m := by exact_mod_cast M.m_pos
  have herr : ‖v - period.symm x‖ ≤ (1+scale) * pinch N := by
    rw [add_mul, one_mul]
    apply (norm_sub_le_norm_sub_add_norm_sub _ (period.symm z) _).trans
    apply add_le_add hv
    rw [norm_sub_rev, ← map_sub]
    exact (norm_period_symm_le _).trans (mul_le_mul_of_nonneg_left hx scale_pos.le)
  have he : d M x = roll ((M.m:ℝ)⁻¹ • period.symm x) := by
    rw [d, roll_apply, map_smul, LinearEquiv.apply_symm_apply, Complex.real_smul]
    push_cast
    congr 1
    ring
  have ec := center_shift i 0 v
  rw [zero_add] at ec
  rw [he, ec, add_sub_assoc, add_sub_add_left_eq_sub, ← map_sub, ← smul_sub]
  rw [miss, mul_assoc, add_mul]
  apply mul_le_mul_of_nonneg_left _ scale_pos.le
  apply le_trans (mul_le_mul_of_nonneg_left (rad_add_le ..) hm.le)
  rw [mul_add]
  refine add_le_add ((hd.rad_hi t (ht.trans pinch_le)).trans
    (mul_le_mul_of_nonneg_left ht (by linarith [hd.one_lt]))) ?_
  apply le_trans (mul_le_mul_of_nonneg_left (rad_le _) hm.le)
  rw [norm_smul, norm_inv, Real.norm_natCast, mul_inv_cancel_left₀ hm.ne']
  exact herr

variable {g : Pipe M} {e : Ω →+* ℂ} {W : Set (Cell M.m)}

local notation "𝕊" => g.S (depth N) k

/-- All data for one factorial scale. -/
structure Ride (N k : ℕ) (g : Pipe M) (e : Ω →+* ℂ) where
  K : Climate
  b : ℝ
  c : ℝ
  D : Bud ℂ
  large : Large K b c N
  draft : D.Draft M b
  s : Split N k (g.S (depth N) k)
  enough : 8 * M.m^2 ≤ g.S (depth N) k
  r : Car K M (g.S (depth N) k) s.a s.t s.p
  l : g.Lens e b (g.S (depth N) k)

namespace Ride

variable (R : Ride N k g e) (A : Seats M R.s.a R.s.J W)

/-- Transport in pencil coordinates, holomorphic in the displacement variable x. -/
def mat (x : ℂ) : (Fin A.dim → ℂ) →ₗ[ℂ] (g.P.HMon 𝕊 → ℂ) :=
  R.l.view.symm.toLinearMap ∘ₗ R.r.mat x ∘ₗ A.inMap

theorem hol (v i x) : AnalyticAt ℂ (fun z => R.mat A z v i) x :=
  R.r.hol (A.inMap v) (LinearMap.proj i ∘ₗ R.l.view.symm.toLinearMap) x

theorem view (x : ℂ) (v) : R.l.view (R.mat A x v) = R.r.mat x (A.inMap v) :=
  R.l.view.apply_symm_apply _

private theorem high (x : ℂ) (hx : ‖x‖ ≤ 1 / N) (v) :
    loud (R.l.view (R.mat A x v)) ≤ loss₁ k ^ 2 * ‖v‖ := by
  rw [R.view, sq (loss₁ k), mul_assoc]
  exact (R.r.upper ..).trans (mul_le_mul (R.s.car_fee R.large.weather R.r x hx).1
    ((A.basis v).2.trans (mul_le_mul_of_nonneg_right (R.s.seats_fee R.enough A) (norm_nonneg _)))
    (loud_nonneg _) loss_pos.le)

theorem upper (x : ℂ) (hx : ‖x‖ ≤ 1 / N) (v) :
    ‖R.mat A x v‖ ≤ exp k * ‖v‖ := by
  refine (R.l.back (loud_le.mp (R.high A x hx v))).trans ?_
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  calc
    _ ≤ loss₁ k * loss₁ k ^ 2 := by gcongr; exact R.s.lens_fee R.large.lens
    _ ≤ _ := by rw [← pow_succ']; exact loss_le (by decide)

theorem lower (x : ℂ) (hx : ‖x‖ ≤ 1 / N) (v) :
    ‖v‖ ≤ exp k * ‖R.mat A x v‖ := by
  refine (A.basis v).1.trans ((R.r.lower x _).trans ?_)
  rw [← R.view]
  refine le_trans (mul_le_mul (R.s.car_fee R.large.weather R.r x hx).2
    ((loud_le.mpr (R.l.forward _)).trans
      (mul_le_mul_of_nonneg_right (R.s.lens_fee R.large.lens) (norm_nonneg _)))
    (loud_nonneg _) loss_pos.le) ?_
  rw [← mul_assoc, ← sq]
  gcongr
  exact loss_le (by decide)

theorem damp (i : Cell M.m) (hi : i ∈ W) (x v) :
    Damp (R.l.view (R.mat A x v)) (center 0 i + d M x) R.s.J := by
  rw [R.view]
  apply Car.carries
  apply R.K.damp_of_order R.s.ℓ (R.s.ℓ_le M) _ _ _ (A.order v i hi)
  rw [mul_smul, mul_comm (M.m^2), mul_smul, sq M.m, mul_smul, mul_center M.m_pos, map_zero]
  simp

theorem silent (i : Cell M.m) (hi : i ∈ W) (x : ℂ) (hx : ‖x‖ ≤ 1 / N) (v)
    (w : T ℂ) (hw : scale * (M.m * rad (w - (center 0 i + d M x))) ≤ miss R.b * pinch N) :
    sz (R.l.view (R.mat A x v)) w ≤ loss₁ k ^ 4 * pinch N ^ R.s.J * ‖v‖ := by
  have hL := loss_pos (k := k)
  have hp := pinch_pos (N := N)
  refine (R.K.decay _ _ (R.damp A i hi x v) w).trans ?_
  calc
    _ ≤ loss₁ k * (loss₁ k ^ 2 * ‖v‖) * (loss₁ k * pinch N ^ R.s.J) := by
      have h0 : 0 ≤ scale * (M.m * rad (w - (center 0 i + d M x))) :=
        mul_nonneg scale_pos.le (mul_nonneg (by positivity) (rad_nonneg _))
      refine mul_le_mul (mul_le_mul (R.s.decay_fee R.large.weather)
        (R.high A x hx v) (loud_nonneg _) hL.le) ?_ ?_ (by positivity)
      · apply (pow_le_pow_left₀ h0 hw _).trans
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_right (R.s.miss_fee (by linarith [R.draft.one_lt]) R.large.error)
          (by positivity)
      · exact pow_nonneg h0 _
    _ = _ := by ring

variable {I : Type}

theorem tiny (z : ℂ) (G : Grid M Ω I) (B : Set I)
    (shade : ∃ u, ‖u - period.symm z‖ ≤ pinch N ∧ (G.map e).Shade W u B)
    (echo : g.Echo R.D R.b R.c e G (depth N) k)
    (x : ℂ) (hx : ‖x‖ ≤ 1 / N) (v) (hz : ‖x-z‖ ≤ pinch N) (j : I) (hj : j ∈ B) :
    ∃ f,
      ‖f‖ ≤ exp (k * (-(100 * (N:ℝ)^12))) * ‖v‖ ∧
      JetZero g.P (M.width (depth N)) e k (g.pts (G.p j)) (test N) (R.mat A x v - f) := by
  obtain ⟨u, hu, hshade⟩ := shade
  obtain ⟨i, hi, hmask⟩ := hshade j
  have hp := pinch_pos (N := N)
  obtain ⟨f, hf, hj0⟩ := echo R.l j (R.mat A x v) (test N) R.s.test_le
    (pinch N) hp pinch_le
    (loss₁ k ^ 4 * pinch N ^ R.s.J * ‖v‖) (by positivity) (by
      intro t ht
      rw [hi]
      exact R.silent A i (hmask.mp hj) x hx v _ (point R.draft i u z x t hu hz ht))
  refine ⟨f, hf.trans ?_, hj0⟩
  apply le_trans _ (mul_le_mul_of_nonneg_right R.s.suppressed (norm_nonneg v))
  rw [div_mul_eq_mul_div, show (5:ℕ)=4+1 from rfl, pow_succ' (loss₁ k) 4]
  rw [mul_assoc (loss₁ k), mul_assoc (loss₁ k)]
  gcongr
  exact R.s.echo_fee R.large.echo

include R in
theorem columns :
    Fintype.card (g.P.HMon 𝕊) = 2 * (M.m^2 * 𝕊) := by
  have hm := M.m_pos
  have hS := R.s.pos
  have h := R.l.view.finrank_eq
  rw [finrank_V _ (by positivity)] at h
  simpa using h

variable {α : Type} (z : α → ℂ) (G : α → Grid M Ω I)

local notation "Trip" =>
  Beam e k (radius N) (extra N) (precision N) (rate N) z (fun j => g.table (depth N) (G j))

/-- Supply one of the two beams for marker movement. -/
def beam (U : α → Set I)
    (h : ∀ j, ∃ v, ‖v - period.symm (z j)‖ ≤ pinch N ∧
      ((G j).map e).Shade W v (U j))
    (echo : ∀ j, g.Echo R.D R.b R.c e (G j) (depth N) k) :
    Trip U where
  I := Fin A.dim
  mat := R.mat A
  hol := R.hol A
  upper := R.upper A
  lower := R.lower A
  tiny x hx v i hi j hj := R.tiny A (z i) (G i) (U i) (h i) (echo i) x hx v hi j hj

theorem pair (U : α → Set I)
    (h : ∀ j, ∃ v, ‖v - period.symm (z j)‖ ≤ pinch N ∧
      ((G j).map e).Shade W v (U j))
    (echo : ∀ j, g.Echo R.D R.b R.c e (G j) (depth N) k) :
    ∃ (A : Trip U) (B : Trip Uᶜ),
      (1 - 8 * η N) * Fintype.card (g.P.HMon 𝕊) ≤
        (Fintype.card A.I : ℝ) + (Fintype.card B.I : ℝ) := by
  have hc (j) : ∃ v, ‖v - period.symm (z j)‖ ≤ pinch N ∧
      ((G j).map e).Shade Wᶜ v (Uᶜ j) := by
    obtain ⟨v, hv, hW⟩ := h j
    refine ⟨v, hv, fun i => ?_⟩
    obtain ⟨a, e, hi⟩ := hW i
    exact ⟨a, e, not_congr hi⟩
  obtain ⟨A⟩ := seats M _ R.s.J W R.s.a_pos
  obtain ⟨B⟩ := seats M _ R.s.J Wᶜ R.s.a_pos
  refine ⟨R.beam A z G U h echo, R.beam B z G Uᶜ hc echo, ?_⟩
  change _ ≤ (Fintype.card (Fin A.dim) : ℝ) + Fintype.card (Fin B.dim)
  rw [Fintype.card_fin, Fintype.card_fin, R.columns]
  apply le_trans _ (R.s.many A B)
  have : 0 ≤ η N := by unfold η; positivity
  gcongr; norm_num

end Ride

/-- For large N and all spacings, holomorphic movement with suppression
for families of grids (using the archimedean fixed estimates, section/pencil
bridge and one-point correction). -/
public theorem mobile (air : Airborne) (echoes : Echoes) : Mobile := by
  obtain ⟨K⟩ := climate air.1
  obtain ⟨b, hb, hD⟩ := air.2
  obtain ⟨c, -, echo⟩ := echoes b hb
  filter_upwards [large K b c] with N hL
  intro M g hg e I _ W α _ z G U h
  obtain ⟨D, hd⟩ := hD M
  have hu := depth_pos hL.big
  have he : ∀ᶠ n in atTop, ∀ j, g.Echo D b c e (G j) (depth N) (Nat.factorial n) :=
    eventually_all.mpr fun j => echo D hd g e _ hu
  refine ⟨M.width_pos hu, ?_⟩
  filter_upwards [he, split hL.big g,
    (g.tendsto_S hu).eventually (eventually_ge_atTop (8*M.m^2)),
    (g.tendsto_S hu).eventually (hg.lens e hd.one_lt hd.cap)]
    with n hen sn enough ln
  obtain ⟨s⟩ := sn
  obtain ⟨l⟩ := ln
  obtain ⟨r⟩ := Car.exists_car (p := s.p) K M s.sum rfl
  let R : Ride N n.factorial g e := ⟨K, b, c, D, hL, hd, s, enough, r, l⟩
  refine R.pair (W := W) z G U (fun j => ?_) hen
  obtain ⟨v, hv, hshade⟩ := h j
  refine ⟨v, hv.trans ?_, hshade⟩
  exact Real.exp_le_exp.mpr (neg_le_neg (pow_le_pow_right₀ s.n1 (by decide)))

end Move
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Y.MW

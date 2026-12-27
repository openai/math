module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Trim.Moving.Event

/-!
# Applying singular-value decoding to the restricted readings
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Trim.Moving

open Set MeasureTheory Filter Choir
open scoped Topology

/-- Template error curve: H is the norm, f the floor error, r **relative**
rank, e the nuclear-affecting error. -/
def curve (α β H f r e : ℝ) :=
  H * (f + r^β) + H^(1-α) * e^α + e

section
variable {α β H f r e : ℝ}

theorem curve_mono (ha : α ∈ Icc (0:ℝ) 1) (hb : 0 ≤ β)
    (hh : 0 ≤ H) (hf : 0 ≤ f) (hr : 0 ≤ r) (he : 0 ≤ e)
    {H' f' r' e' : ℝ} (h : H ≤ H') (s : f ≤ f') (u : r ≤ r') (v : e ≤ e') :
    curve α β H f r e ≤ curve α β H' f' r' e' := by
  have := ha.1
  have := sub_nonneg_of_le ha.2
  have := hh.trans h
  unfold curve
  gcongr

theorem curve_homo (ha : α ∈ Icc (0:ℝ) 1) (hh : 0 ≤ H) (he : 0 ≤ e)
    {k : ℝ} (hk : 0 ≤ k) :
    curve α β (k*H) f r (k*e) = k * curve α β H f r e := by
  have w : k^(1-α) * k^α = k := by
    rw [← Real.rpow_add_of_nonneg hk (by linarith [ha.2]) ha.1, sub_add_cancel,
      Real.rpow_one]
  rw [curve,curve,Real.mul_rpow hk hh,Real.mul_rpow hk he]
  linear_combination H^(1-α)*e^α * w

private theorem curve_first (hh : 0 ≤ H) (hr : 0 ≤ r) (he : 0 ≤ e) :
    H * f ≤ curve α β H f r e := by
  rw [curve,mul_add,add_assoc,add_assoc]
  exact le_add_of_nonneg_right (by positivity)


private theorem curve_max (ha : 1/3 ≤ α) (ha' : α ≤ 1)
    (hh : 0 ≤ H) (hr : 0 ≤ r) (he : 0 ≤ e)
    {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1) (htf : t ≤ f) :
    curve α β H 0 r (max e (H*t^3)) ≤ 2 * curve α β H f r e := by
  have hf := ht.le.trans htf
  unfold curve
  rw [zero_add]
  rcases max_choice e (H*t^3) with h|h
  · rw [h]
    linarith [show 0 ≤ H*r^β + H^(1-α)*e^α + H*f + H*f by positivity]
  · rw [h,Real.mul_rpow hh (by positivity),← mul_assoc (H^(1-α)),
      ← Real.rpow_add_of_nonneg hh (sub_nonneg.mpr ha') (by linarith : 0 ≤ α),
      sub_add_cancel, Real.rpow_one]
    have y : t^3 ≤ f := le_trans (pow_le_of_le_one ht.le ht' (by decide)) htf
    have x : (t^3)^α ≤ f := by
      rw [← Real.rpow_natCast_mul ht.le]
      exact (Real.rpow_le_self_of_le_one ht.le ht' (by push_cast; linarith)).trans htf
    grw [x,y]
    linarith [show 0 ≤ H*r^β by positivity, show 0 ≤ H^(1-α)*e^α by positivity]


private theorem curve_rank (hb : β ≤ 1) (hh : 0 ≤ H) (hr : 0 ≤ r) (he : 0 ≤ e)
    {j : ℝ} (hj : 1 ≤ j) :
    curve α β H 0 (j*r) e ≤ j * curve α β H 0 r e := by
  have s : j^β ≤ j := (Real.rpow_le_rpow_of_exponent_le hj hb).trans (Real.rpow_one j).le
  rw [curve,curve,zero_add,zero_add, Real.mul_rpow (by linarith : 0 ≤ j) hr]
  grw [s]
  linarith [mul_nonneg (sub_nonneg.mpr hj) (by positivity : 0 ≤ H^(1-α)*e^α + e)]

private theorem curve_adjust (ha : α ∈ Icc (1/3:ℝ) 1) (hb : β ∈ Icc (0:ℝ) 1)
    (hh : 0 ≤ H) (hr : 0 ≤ r) (he : 0 ≤ e)
    {t j k K s : ℝ} (ht : 0 < t) (ht' : t ≤ 1) (htf : t ≤ f)
    (hj : 1 ≤ j) (hk : 2 ≤ k) (hK : 0 ≤ K) (hs : 0 ≤ s) (hs' : s ≤ 2*H) :
    K * curve α β s 0 (j*r) (k * max e (H*t^3)) + 2*H*f ≤
      (K*k*j*2 + 2) * curve α β H f r e := by
  have h : α ∈ Icc (0:ℝ) 1 := ⟨by linarith [ha.1],ha.2⟩
  have : 0 ≤ j := by linarith
  have : 0 ≤ k := by linarith
  rw [add_mul]
  refine add_le_add ?_ ?_

  · simp only [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hK
    grw [curve_mono h hb.1 hs le_rfl (by positivity) (by positivity)
      (hs'.trans (mul_le_mul_of_nonneg_right hk hh)) le_rfl le_rfl le_rfl,
      curve_homo h hh (by positivity) (by positivity),
      curve_rank hb.2 hh hr (by positivity) hj,
      curve_max ha.1 ha.2 hh hr he ht ht' htf]
  · rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (curve_first hh hr he) (by norm_num)
end

def staticFloor (q : Pitch) (B : ℝ) :=
  loss q + Real.exp (-speed*B)

variable {P : Profile} {J : ℝ} {q : Pitch} {B y : ℝ}

theorem staticFloor_pos (hv : q.Valid) : 0 < staticFloor q B := by
  have := loss_pos hv
  unfold staticFloor
  positivity

theorem loss_floor : loss q ≤ staticFloor q B := le_add_of_nonneg_right (Real.exp_pos _).le

def Deep (q : Pitch) :=
  Real.exp (-rate*q.D/2) ≤ loss q ^ 3

private theorem Deep.pip (hv : q.Valid) (hd : Deep q) (hb : 1 ≤ B) :
    ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ t ≤ staticFloor q B ∧ whisper q B ≤ 2*t^3 := by
  let u := Real.exp (-speed*B)
  have hu : 0 < u := Real.exp_pos _
  have hu' : u ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr speed_pos.le) (by linarith))
  have e : Real.exp (-rate*B/2) = u^3 := by
    rw [show u^3 = _ from (Real.exp_nat_mul _ _).symm]
    congr 1
    unfold speed
    push_cast
    ring
  have := loss_pos hv
  refine ⟨max (loss q) u, by positivity, max_le (loss_le hv) hu',
    max_le loss_floor (le_add_of_nonneg_left (by positivity)), ?_⟩
  rw [whisper, two_mul,e]
  exact add_le_add (le_trans hd (by gcongr; apply le_max_left))
    (by gcongr; apply le_max_right)

variable {I : Type} [Fintype I]
variable {X : I → Voice} {a a' : I → ℂ} {A A' : Sq (N J q)}


/-- Error relative to the exact window matrix, after turning
observation noise into a matrix perturbation. Here r is the
relative sparse rank (compared to D). -/
def Noisy (P : Profile) (J C : ℝ) (q : Pitch) (X : I → Voice) (B y : ℝ)
    (a : I → ℂ) (r e : ℝ) (A : Sq (N J q)) : Prop :=
  Blurs (A - target P J q B y (mix X a)) (r*q.D) (2*C*e)

variable {r r' e e' C : ℝ}

theorem Noisy.r_nonneg (h : Noisy P J C q X B y a r e A) (hv : q.Valid) :
    0 ≤ r :=
  nonneg_of_mul_nonneg_left (Blurs.r_nonneg h) hv.D_pos

theorem Noisy.e_nonneg (h : Noisy P J C q X B y a r e A) (hc : 1 ≤ C) :
    0 ≤ e :=
  nonneg_of_mul_nonneg_right (Blurs.η_nonneg h) (by linarith)

theorem Noisy.sub (g : Tuned P J q X B y) (h : Noisy P J C q X B y a r e A)
    (h' : Noisy P J C q X B y a' r' e' A') :
    Noisy P J C q X B y (a-a') (r+r') (e+e') (A-A') := by
  change Blurs (_ - targets y X g.range.toRange g.taper _) _ _
  rw [map_sub, sub_sub_sub_comm, add_mul, mul_add]
  exact Blurs.sub h h'

private theorem Noisy.blurs_model (g : Tuned P J q X B y) (hc : 1 ≤ C)
    (h : Noisy P J C q X B y a r e A)
    {t : ℝ} (ht : whisper q B ≤ 2*t^3) :
    Blurs (A - model P J q y (mix X a)) ((8*J*r) * N J q)
      ((2*C+2)*max e (Trim.h X a*t^3)) := by
  have hr := h.r_nonneg g.range.valid
  have := g.quiet a
  unfold discord at this
  have b := Blurs.sub h (blurs_of_nuclear this)
  rw [add_zero, sub_sub_sub_cancel_right] at b
  refine b.mono ?_ ?_
  · grw [g.range.D_le]
    exact le_of_eq (by ring)
  · rw [add_mul]
    refine add_le_add (mul_le_mul_of_nonneg_left (le_max_left ..) (by linarith)) ?_
    grw [← le_max_right, mul_left_comm]
    exact mul_le_mul_of_nonneg_left ht (h_nonneg X a)

/-- Constants for decoding: C for observation conversion,
p an upper bound on r, K error prefactor. -/
structure Stable (P : Profile) (J C p K : ℝ) : Prop where
  mic : Clear P J C
  one_le : 1 ≤ C
  pos : 0 < p
  constant : 0 < K
  bound {I : Type} [Fintype I] {X : I → Voice} {q B y a r e A} :
    Tuned P J q X B y → Deep q → Noisy P J C q X B y a r e A → r ≤ p →
    |reading 10 A - h X a| ≤ K * curve (2/3) (1/2) (h X a) (staticFloor q B) r e ∧
      ∀ M, Sonar.Trim 10 A M → hs (M - model P J q y (mix X a)) ≤
        K * curve (1/3) (1/4) (h X a) (staticFloor q B) r e


theorem stable (hs' : Spacing P J) : ∃ C p K, Stable P J C p K := by
  obtain ⟨C, hc, mi⟩ := clear P J
  obtain ⟨p,K,hp,hK,d⟩ := decoder (C := 10) (by norm_num)
  let j := 8*J
  let k := 2*C+2
  have hj : 1 ≤ j := by unfold j; linarith [hs'.1]
  have hk : 2 ≤ k := by unfold k; linarith
  have : 0 < j := by linarith
  have : 0 < k := by linarith
  refine ⟨C,p/j,K*k*j*2+2, mi,hc, by positivity,by positivity, ?_⟩
  intro I _ X q B y a r e A g hd m rle
  have hr := m.r_nonneg g.range.valid
  have he := m.e_nonneg hc
  obtain ⟨t,ht,ht',htf,w⟩ := hd.pip g.range.valid g.taper
  let M := model P J q y (mix X a)
  obtain ⟨da,s,high⟩ := g.high a
  obtain ⟨scalar,mat⟩ := d high (show 0 ≤ j*r by positivity)
    ((le_div_iff₀' (by positivity)).mp rle)
    (m.blurs_model g hc w)
  have pay := fun α β ha hb =>
    curve_adjust (α:=α) (β:=β) ha hb (h_nonneg X a) hr he ht ht' htf hj hk
      hK.le (hs_nonneg M) s
  have := h_nonneg X a
  have := staticFloor_pos (B:=B) g.range.valid
  constructor
  · refine (abs_sub_le _ (hs M) _).trans (le_trans ?_
      (pay _ _ (by norm_num) (by norm_num)))

    rw [curve,zero_add, show (1:ℝ)-2/3=1/3 by norm_num]
    refine add_le_add scalar (da.trans ?_)
    exact mul_le_mul_of_nonneg_left loss_floor (by positivity)
  · intro R hR
    refine le_trans ?_ (pay _ _ (by norm_num) (by norm_num))
    rw [curve,zero_add, show (1:ℝ)-1/3=2/3 by norm_num]
    exact (mat hR).trans (le_add_of_nonneg_right (by positivity))

theorem Stable.noise {p K : ℝ} (s : Stable P J C p K)
    (g : Tuned P J q X B y)
    (m : Receives P J q B y (mix X a) r e A) :
    Noisy P J C q X B y a (r/q.D) e A := by
  rw [Noisy,div_mul_cancel₀ _ g.range.valid.D_pos.ne']
  exact m.blurs (mix_cloud ..) g.range.toRange g.taper s.mic s.one_le

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Trim.Moving

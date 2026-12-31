module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.VortexWinding.Bell.AmbientExtension
import OAI.Analysis.AsymptoticField.Tropical.Trop.Tactic

/-!
# Dumbbell expansion rates, marks and profiles
-/

open OAI.Analysis.Calculus.Gevrey OAI.Analysis.IncompressibleFlow.AmbientExtension
open OAI.Analysis.IncompressibleFlow.VolumePreserving OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace VorticityPreparation.VortexWinding.Bell

open Set Filter
open scoped Real Topology FastVector

open Clasp

/-! ## Stratified distortion bounds for the dumbbell -/

section

open Flux Motion.Frames

def Seed.cost (s : Seed) := diskCost s.b s.B
def Seed.charge (s : Seed) := tariff s.cost

def Seed.rates (s : Seed) (z : ℝ) := Icc (s.b * √z)⁻¹ z

def Action (s : Seed) (D A B : Mat 3 3) (z : ℝ) : Prop :=
  ∃ a ∈ s.rates z, ∃ b ∈ s.rates z, ∃ c ∈ s.rates z,
    a * b * c = 1 / s.b ^ 2 ∧
    D (A (unitVec 0)) = a • B (unitVec 0) ∧
    D (A (unitVec 1)) = b • B (unitVec 1)

/-- An expansion/contraction certificate for gap returns, with
a pointwise rate `q` on the ribbon and one adapted frame. Enough for Warp
estimates — no derivative shape is needed at exits from the gap. -/
structure Tracks (s : Seed) (g : Ribbon) (F : R3 → R3) (r : ℝ)
    (q : R3 → ℝ) (W : R3 → Mat 3 3) : Prop where
  continuous : ContinuousOn W g.field
  det : ∀ p ∈ g.field, (W p).det = 1
  one : ∀ x ∈ lit g r univ, 1 ≤ q x
  room_eq : ∀ x ∈ pair room, q x = s.m
  back : ∀ p ∈ g.field, |F p 0| < 1 →
    Action s (fderiv ℝ F p) (W p) (W (F p)) (q (board r p))

namespace Seed
variable (s : Seed)

theorem charge_ge : 1 ≤ s.charge := one_le_tariff (diskCost_ge ..)

theorem sqrt_m : √s.m = s.d := Real.sqrt_sq s.d_pos.le

theorem m_one : 1 ≤ s.m := le_trans (by norm_num) s.m_large

theorem d_le : (s.d : ℝ) ≤ s.m := le_self_pow₀ s.d_one (by decide)

theorem rates_m : s.rates s.m = Icc s.a s.m := by rw [rates, s.sqrt_m]; rfl

theorem between {z a : ℝ} (hz : 1 ≤ z) (ha : a ∈ s.rates z) :
    Between s.cost z (√z) (s.L * a) := by
  rw [cost, diskCost, max_eq_right (by pay [s.raw.b_ge, s.raw.B_ge])]
  exact ⟨by pay [s.raw.b_ge, s.raw.B_ge, s.tall, s.scale, hz, ha.1, ha.2],
    by pay [s.raw.b_ge, s.raw.B_ge, s.tall, s.scale, hz, ha.1]⟩

end Seed

variable {s : Seed} {g : Ribbon} {F : R3 → R3} {r : ℝ} {q : R3 → ℝ}
  {W : R3 → Mat 3 3} {M : Motion} {p x : R3} {σ : ℝ}

def gapFrame (r : ℝ) (W : R3 → Mat 3 3) (p : R3) : Mat 3 3 :=
  (fderiv ℝ (board r) p * W p) * matDiag ![1, 1, (r ^ 2)⁻¹]

theorem gapFrame_axis {i : Fin 3} (hi : i ≠ 2) :
    gapFrame r W p (unitVec i) = (fderiv ℝ (board r) p) (W p (unitVec i)) := by
  rw [gapFrame, mul_apply_eq_comp, matDiag_unitVec, mul_apply_eq_comp]
  fin_cases i <;> simp_all

/-- The Flux strata and frames. The gap uses rank one unless also
in a disk; that is then the active room, with rank two. -/
structure Tags (s : Seed) (g : Ribbon) (r : ℝ) (q : R3 → ℝ) (W : R3 → Mat 3 3)
    (u : R3 → Tag) : Prop where
  out : ∀ x, x ∉ body g r → u x = stillTag s.d s.m
  pocket {σ : ℝ} {x : R3} : |σ| = 1 → x - pole σ ∈ disk → u x = diskTag s.d s.d (x - pole σ)
  gap {p : R3} : p ∈ g.field → board r p ∉ pair disk →
    u (board r p) = ⟨1, q (board r p), √(q (board r p)), gapFrame r W p⟩

theorem Small.tags (h : Small g F r) (s q W) : ∃ u, Tags s g r q W u := by
  classical
  let u (x : R3) : Tag :=
    if hx : x ∈ pair disk then diskTag s.d s.d (x - pole hx.choose)
    else if hx : x ∈ board r '' g.field then ⟨1, q x, √(q x), gapFrame r W hx.choose⟩
    else stillTag s.d s.m
  refine ⟨u, ?_, ?_, ?_⟩
  · intro x hx
    exact (dite_eq_right (fun h => hx (.inl h))).trans (dite_eq_right (fun h => hx (.inr h)))
  · intro σ x hs hx
    have hd : x ∈ pair disk := ⟨_, hs, hx⟩
    unfold u; rw [dite_eq_left hd, side_unique hd.choose_spec.1 hs hd.choose_spec.2 hx]
  · intro p hp hx
    have hb := mem_image_of_mem (board r) hp
    unfold u; rw [dite_eq_right hx, dite_eq_left hb,
      smallAt.inj h.pos.ne' (h.small hb.choose_spec.1) (h.small hp) hb.choose_spec.2]

theorem lit_board (r) (hp : p ∈ g.field) : board r p ∈ lit g r univ :=
  .inr ⟨_, ⟨hp, trivial⟩, rfl⟩

theorem disk_lit (k : Small g F r) (hx : x ∈ lit g r univ) (hs : |σ| = 1)
    (hd : x - pole σ ∈ disk) : x - pole σ ∈ room := by
  rcases hx with ⟨τ, ht, hr⟩ | ⟨p, ⟨hp, _⟩, rfl⟩
  · rwa [side_unique hs ht hd (room_subset_disk hr)]
  · exact board_room hs (k.small hp) (seam_of_disk hp hs hd)

variable {u : R3 → Tag} (h : Model s g F r M)
  (t : Tracks s g F r q W) (hu : Tags s g r q W u)

include hu

theorem Tags.room_rank (hx : x ∈ pair room) : (u x).rank = 2 := by
  obtain ⟨_, hs, hx⟩ := hx
  rw [hu.pocket hs (room_subset_disk hx), diskTag, ite_eq_left hx]

theorem Tags.lit_rates (k : Small g F r) (t : Tracks s g F r q W)
    (hx : x ∈ lit g r univ) : (u x).fore = q x ∧ (u x).rear = √(q x) := by
  by_cases hd : x ∈ pair disk
  · obtain ⟨_, hs, hd⟩ := hd
    have hr := disk_lit k hx hs hd
    rw [hu.pocket hs hd, diskTag, ite_eq_left hr, t.room_eq _ ⟨_, hs, hr⟩, s.sqrt_m]
    simp [Seed.m, sq]
  obtain ⟨p, ⟨hp, _⟩, rfl⟩ := hx.resolve_left (mt (@pair_room_subset _) hd)
  rw [hu.gap hp hd]; exact ⟨rfl, rfl⟩

theorem Tags.dark_rates (hx : x ∉ lit g r univ) :
    (u x).fore = s.d ∧ (u x).rear = s.m := by
  by_cases hd : x ∈ pair disk
  · obtain ⟨σ, hs, hd⟩ := hd
    have hr : x - pole σ ∉ room := fun hr => hx (.inl ⟨_, hs, hr⟩)
    rw [hu.pocket hs hd, diskTag, ite_eq_right hr]
    simp [Seed.m, sq]
  rw [hu.out x]
  · exact ⟨rfl, rfl⟩
  · rintro (hd' | ⟨p, hp, rfl⟩)
    · exact hd hd'
    · exact hx (lit_board _ hp)

omit hu
include h

theorem frame_size (t : Tracks s g F r q W) :
    ∃ P ≥ 1, ∀ p ∈ g.field, Framed (gapFrame r W p) P := by
  apply frame_bound g.compact
  · exact ((show ContinuousOn (fderiv ℝ (board r)) g.field from fun _ hp =>
        (h.small hp).ratio.gev.fderiv_right.continuousAt.continuousWithinAt).mul
          t.continuous).mul continuousOn_const
  · intro p hp
    rw [gapFrame, mat_det_mul, mat_det_mul, t.det p hp, ← Ambient.detD,
      (h.small hp).ratio.eq]
    simp [det_matDiag, Fin.prod_univ_three, h.pos.ne']

theorem axis_map (hp : p ∈ g.field) {i} (hi : i ≠ 2) {a : ℝ}
    (he : fderiv ℝ F p (W p (unitVec i)) = a • W (F p) (unitVec i)) :
    (s.L • fderiv ℝ (Flux.next M s.L) (board r p)) (gapFrame r W p (unitVec i)) =
      (s.L * a) • gapFrame r W (F p) (unitVec i) := by
  have hg := h.toFits.ratio h.works h.toSmall (.inr ⟨_, hp, rfl⟩)
  have e : Flux.next M s.L ∘ board r =ᶠ[𝓝 p] board r ∘ F := h.gap hp
  have e' := e.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp _ hg.gev.differentiableAt (h.small hp).ratio.gev.differentiableAt,
    fderiv_comp _ (h.small_out hp).ratio.gev.differentiableAt
      (h.works.gev _ hp).differentiableAt] at e'
  rw [gapFrame_axis hi, gapFrame_axis hi, smul_apply,
    ← ContinuousLinearMap.comp_apply, e', ContinuousLinearMap.comp_apply, he, map_smul, smul_smul]

include t hu

theorem valid_gap {P : ℝ} (hp : p ∈ g.field) (hd : board r p ∉ pair disk)
    (hf : Framed (gapFrame r W p) P) :
    Valid s.cost P (u (board r p)) (u (Flux.next M s.L (board r p)))
      (s.L • fderiv ℝ (Flux.next M s.L) (board r p)) := by
  have hz := t.one _ (lit_board r hp)
  have hz' : 1 ≤ √(q (board r p)) := Real.one_le_sqrt.mpr hz
  rw [hu.gap hp hd, h.gap_eq hp]
  rcases le_or_gt 1 |F p 0| with hb | hb
  · have hr := h.lands hp hb
    exact ⟨hz, hz', Nat.le_succ _, hf, by rw [hu.room_rank hr]; exact Nat.le_succ _,
      fun e => by rw [hu.room_rank hr] at e; cases e⟩
  · obtain ⟨hy, hn⟩ := h.works.back hp hb.le
    have nd : board r (F p) ∉ pair disk := by
      rintro ⟨_, hs, hx⟩
      exact hb.not_ge (by simpa using (disk_side hs hx).2)
    rw [hu.gap ⟨hb.le, hy.le, hn.le⟩ nd]
    refine ⟨hz, hz', Nat.le_succ _, hf, le_rfl, fun _ => ?_⟩
    obtain ⟨a, ha, b, hb, c, hc, e, ea, eb⟩ := t.back p hp hb
    refine ⟨_, _, _, ?_, s.between hz ha, s.between hz hb, s.between hz hc, fun h => (by cases h),
      axis_map h hp (by decide) ea, axis_map h hp (by decide) eb⟩
    rw [show s.L * a * (s.L * b) * (s.L * c) = s.L ^ 3 * (a * b * c) by ring,
      s.scale, e, one_div, mul_inv_cancel₀ (pow_ne_zero _ s.b_pos.ne')]

theorem flux_rates :
    Rates M s.L s.cost (fun x => (u x).rank) (fun x => (u x).fore) (fun x => (u x).rear) := by
  obtain ⟨P, _, hp⟩ := valid_disk s.raw s.tall s.scale le_rfl
  obtain ⟨Q, hQ, hq⟩ := frame_size h t
  refine Rates.of_body h.bodyMove (by pay [s.tall]) (diskCost_ge ..) u s.d_one s.m_one
    (hQ.trans (le_max_right P Q)) hu.out ?_ ?_
  · intro x hx
    by_cases hd : x ∈ pair disk
    · obtain ⟨_, hs, hd⟩ := hd
      rw [hu.pocket hs hd]; exact diskTag_pos ..
    obtain ⟨p, hp, rfl⟩ := hx.resolve_left hd
    rw [hu.gap hp hd]; exact Nat.zero_lt_succ _
  intro x hx
  by_cases hd : x ∈ pair disk
  · obtain ⟨σ, hs, hd⟩ := hd
    rw [hu.pocket hs hd, hu.pocket hs (h.disk_next hs hd), h.disk_eq hs hd,
      add_sub_cancel_left, (h.onDisk hs hd).fderiv_eq, fderiv_const_add]
    simp only [sub_eq_add_neg, fderiv_comp_add_right]
    rw [← sub_eq_add_neg]
    exact (hp _ hd).enlarge (le_max_left ..)
  obtain ⟨p, hp, rfl⟩ := hx.resolve_left hd
  exact (valid_gap h t hu hp hd (hq p hp)).enlarge (le_max_right ..)

omit hu

structure Fees (s : Seed) (g : Ribbon) (r : ℝ) (q : R3 → ℝ) (M : Motion)
    (l v : R3 → ℝ) (C : ℝ) : Prop where
  C_ge : 1 ≤ C
  fore : ∀ x, 1 ≤ l x
  rear : ∀ x, 1 ≤ v x
  day {x : R3} : x ∈ lit g r univ → l x = q x ∧ v x = √(q x)
  night {x : R3} : x ∉ lit g r univ → l x = s.d ∧ v x = s.m
  warp (j : ℕ) (x : R3) (t : ℝ) : (rollPlain M s.L j).Warp t x (C * s.charge ^ j)
    (accum M s.L l j x) (accum M s.L v j x)
  bright (j : ℕ) (x : R3) : x ∈ lit g r univ →
    accum M s.L l j x = accum M s.L q j x ∧
    accum M s.L v j x = √(accum M s.L q j x)

theorem Model.fees : ∃ l v C, Fees s g r q M l v C := by
  obtain ⟨u, hu⟩ := h.toSmall.tags s q W
  have hr := flux_rates h t hu
  obtain ⟨C, hC, hc⟩ := hr.estimates
  refine ⟨_, _, C, hC, hr.fore, hr.rear, hu.lit_rates h.toSmall t,
    fun hx => hu.dark_rates hx, fun j x a => hc.warp j a x, ?_⟩
  have hm : MapsTo (next M s.L) (lit g r univ) (lit g r univ) :=
    fun _ hx => interior_subset (h.mapsLit h.works h.toSmall returns_univ hx)
  intro j x hx
  induction j with
  | zero => simp
  | succ j ih =>
    have hy := hm.iterate j hx
    obtain ⟨e₁, e₂⟩ := hu.lit_rates h.toSmall t hy
    rw [accum_succ, accum_succ, accum_succ, e₁, e₂, ih.1, ih.2,
      Real.sqrt_mul' _ (zero_le_one.trans (t.one _ hy))]
    exact ⟨rfl, rfl⟩

theorem Model.sharp {A K : ℝ} (hA : 1 ≤ A)
    (hq : ∀ x ∈ lit g r univ, q x ≤ A * s.m) (hs : s.charge ≤ K) (hk : A ^ 2 ≤ K) :
    ∃ C ≥ 1, ∀ (j : ℕ) (x : R3), ∃ l v : ℝ,
      l ≤ (K * s.m) ^ j ∧ v ≤ (K * s.m) ^ j ∧ l * v ≤ (K * s.d ^ 3) ^ j ∧
      (x ∈ lit g r univ → l = accum M s.L q j x ∧ v = √l) ∧
      ∀ a, (rollPlain M s.L j).Warp a x (C * K ^ j) l v := by
  obtain ⟨l, v, C, f⟩ := h.fees t
  have bd x : l x ≤ K * s.m ∧ v x ≤ K * s.m ∧ l x * v x ≤ K * s.d ^ 3 := by
    have hm : s.m = (s.d : ℝ) ^ 2 := rfl
    by_cases hx : x ∈ lit g r univ
    · rw [(f.day hx).1, (f.day hx).2]
      refine ⟨?_, ?_, ?_⟩ <;> pay [hk, hA, hq _ hx, t.one _ hx, s.d_one, hm]
    · rw [(f.night hx).1, (f.night hx).2]
      refine ⟨?_, ?_, ?_⟩ <;> pay [hk, hA, s.d_one, hm]
  refine ⟨C, f.C_ge, fun j x => ⟨accum M s.L l j x, accum M s.L v j x,
    accum_le_pow f.fore (fun y => (bd y).1) _ _,
    accum_le_pow f.rear (fun y => (bd y).2.1) _ _, ?_, ?_, ?_⟩⟩
  · rw [accum_mul]
    exact accum_le_pow (fun y => one_le_mul_of_one_le_of_one_le (f.fore y) (f.rear y))
      (fun y => (bd y).2.2) _ _
  · intro hx
    rw [(f.bright j x hx).1]; exact ⟨rfl, (f.bright j x hx).2⟩
  · exact fun a => (f.warp j x a).mono (by have := f.C_ge; have := s.charge_ge; gcongr)

omit t in
theorem Model.paired (t : Tracks s g F r (fun _ => s.m) W) :
    ∃ C ≥ 1, ∀ (j : ℕ) (x : R3), ∃ l v : ℝ,
      l ≤ s.m ^ j ∧ v ≤ s.m ^ j ∧ l * v = (s.m * s.d) ^ j ∧
      (x ∈ lit g r univ → l = s.m ^ j ∧ v = (s.d : ℝ) ^ j) ∧
      ∀ a, (rollPlain M s.L j).Warp a x (C * s.charge ^ j) l v := by
  obtain ⟨l, v, C, f⟩ := h.fees t
  have bd x : l x ≤ s.m ∧ v x ≤ s.m ∧ l x * v x = s.m * s.d := by
    by_cases hx : x ∈ lit g r univ
    · rw [(f.day hx).1, (f.day hx).2, s.sqrt_m]
      exact ⟨le_rfl, s.d_le, rfl⟩
    · rw [(f.night hx).1, (f.night hx).2]
      exact ⟨s.d_le, le_rfl, mul_comm ..⟩
  refine ⟨C, f.C_ge, fun j x => ⟨_, _,
    accum_le_pow f.fore (fun y => (bd y).1) _ _,
    accum_le_pow f.rear (fun y => (bd y).2.1) _ _,
    accum_paired (fun y => (bd y).2.2) _ _, ?_, f.warp j x⟩⟩
  intro hx
  have he : √(s.m ^ j) = (s.d : ℝ) ^ j := by
    rw [Seed.m, pow_right_comm, Real.sqrt_sq (by positivity)]
  simpa [accum, he] using f.bright j x hx

end

/-! ## Scalar profiles -/

section

variable {c t : ℝ}

def lap (c t : ℝ) := c - (1 - step 1.3 1.6 t) * (c - t)

/-- Monotone saturation at height c ≥ 1.6. -/
def sat (c t : ℝ) := - lap c (- lap c t)

@[fun_prop] theorem sat_gev {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℝ} {p} (hf : GevreyAt f p) (hg : GevreyAt g p) :
    GevreyAt (fun x => sat (f x) (g x)) p := by
  unfold sat lap; fun_prop

theorem lap_lo (ht : t ≤ 1.3) : lap c t = t := by
  simp [lap, step_zero (by norm_num : (1.3 : ℝ) < 1.6) ht]

theorem lap_hi (ht : 1.6 ≤ t) : lap c t = c := by
  simp [lap, step_one (by norm_num : (1.3 : ℝ) < 1.6) ht]

theorem lap_mono (hc : 1.6 ≤ c) : Monotone (lap c) := by
  intro x y he
  rcases le_total 1.6 x with h | h
  · rw [lap_hi h, lap_hi (h.trans he)]
  · unfold lap
    apply sub_le_sub_left
    apply (mul_le_mul_of_nonneg_left (sub_le_sub_left he c)
      (sub_nonneg.mpr (step_le ..))).trans
    exact mul_le_mul_of_nonneg_right
      (sub_le_sub_left (step_mono (by norm_num) he) 1) (sub_nonneg.mpr (h.trans hc))

theorem sat_mono (hc : 1.6 ≤ c) : Monotone (sat c) :=
  fun _ _ he => neg_le_neg (lap_mono hc (neg_le_neg (lap_mono hc he)))

theorem sat_middle (ht : |t| ≤ 1.3) : sat c t = t := by
  rw [sat, lap_lo (abs_le.mp ht).2, lap_lo (by linarith [(abs_le.mp ht).1]), neg_neg]

theorem sat_high (hc : 1.6 ≤ c) (ht : 1.6 ≤ t) : sat c t = c := by
  rw [sat, lap_hi ht, lap_lo (by linarith), neg_neg]

theorem sat_low (ht : t ≤ -1.6) : sat c t = -c := by
  rw [sat, lap_lo (ht.trans (by norm_num)), lap_hi (by linarith)]

theorem sat_end (hc : 1.6 ≤ c) {σ : ℝ} (hs : |σ| = 1) (ht : 1.6 ≤ σ * t) :
    sat c t = σ * c := by
  rcases sign_cases hs with rfl | rfl
  · rw [sat_high hc (by linarith), one_mul]
  · rw [sat_low (by linarith)]; ring

theorem sat_bound (hc : 1.6 ≤ c) : |sat c t| ≤ c := by
  have h₁ := sat_mono hc (min_le_left t (-1.6))
  have h₂ := sat_mono hc (le_max_left t 1.6)
  rw [sat_low (min_le_right ..)] at h₁
  rw [sat_high hc (le_max_right ..)] at h₂
  exact abs_le.mpr ⟨h₁, h₂⟩

theorem sat_small (hc : 1.6 ≤ c) (h : |sat c t| < 1.3) : sat c t = t := by
  apply sat_middle
  have e : |(-1.3 : ℝ)| ≤ 1.3 := by norm_num
  have e' : |(1.3 : ℝ)| ≤ 1.3 := by norm_num
  rw [abs_le]
  constructor
  · exact ((sat_mono hc).reflect_lt (by rw [sat_middle e]; exact (abs_lt.mp h).1)).le
  · exact ((sat_mono hc).reflect_lt (by rw [sat_middle e']; exact (abs_lt.mp h).2)).le

end

/-! ## Marked points in winding coordinates -/

def print (s : Seed) (M : Motion) (off : R3 → ℝ) (p : R3) : R3 :=
  let x := Flux.next M s.L (volumeCoordinates p)
  vec (x 0) (level x) (s.m * p 2 + off (volumeCoordinates p))

structure Shape (f : R3 → R3) (p : R3) (a q : ℝ) : Prop where
  vertical (v : R3) : fderiv ℝ f p v 2 = q * v 2
  horizontal (v : R3) : v 2 = 0 → fderiv ℝ f p v = a • v

/-- Active region marker in the circular chart: the lifted step has the
required triangular derivative with isotropic horizontal scaling and
vertical scaling given by `q`. The correction `off` to the nominal longitudinal
output is a function of physical position. -/
structure Stamp (s : Seed) (M : Motion) (off q : R3 → ℝ) (p : R3) : Prop
    extends Shape (print s M off) p (s.b * √(q (volumeCoordinates p)))⁻¹
      (q (volumeCoordinates p)) where
  placed : volumeCoordinates (print s M off p) = Flux.next M s.L (volumeCoordinates p)

variable {s : Seed} {g : Ribbon} {F : R3 → R3} {r : ℝ} {M : Motion}
  {p : R3} {off q : R3 → ℝ} {σ : ℝ} {w : Set ℝ}

theorem room_ctube (hp : volumeCoordinates p - pole σ ∈ room) : p - pole σ ∈ ctube 1 1 := by
  rw [pole, ← volumeCoordinates_sub] at hp
  exact volumeCoordinates_mem_room_iff.mp hp

theorem smallAt.radius_of {y} (h : smallAt r y) (e : volumeCoordinates p = board r y) : -π < p 1 :=
  level_volumeCoordinates_inv (by rw [e, h.level_board]; exact h.radius)

theorem Small.box (h : Small g F r) (hp : volumeCoordinates p ∈ lit g r w) :
    p 0 ∈ Icc (-1) 5 ∧ |p 1| ≤ 1 := by
  refine ⟨body_x (x := volumeCoordinates p) (lit_body hp), ?_⟩
  rcases hp with ⟨σ, _, hp⟩ | ⟨x, ⟨hx, -⟩, he⟩
  · simpa [pole] using (room_ctube hp).2
  · have hs := h.small hx
    rw [← level_volumeCoordinates (hs.radius_of he.symm), ← he]
    exact hs.abs_level.le.trans (by norm_num)

theorem print_shift (s M off p i) :
    print s M off (p + period i) = print s M off p + period (s.d ^ 2 * i) := by
  apply vec_ext <;> simp [print, volumeCoordinates_add_period, Seed.m]
  ring

theorem Stamp.shift (h : Stamp s M off q p) (i : ℤ) : Stamp s M off q (p + period i) := by
  constructor
  · rw [volumeCoordinates_add_period]
    have hd : fderiv ℝ (print s M off) (p + period i) = fderiv ℝ (print s M off) p := by
      rw [← fderiv_comp_add_right]
      simp_rw [print_shift]; rw [fderiv_add_const]
    exact ⟨fun v => by rw [hd, h.vertical], fun v hv => by rw [hd, h.horizontal _ hv]⟩
  · rw [print_shift, volumeCoordinates_add_period, volumeCoordinates_add_period, h.placed]

theorem print_eq {z : R3}
    (e : Flux.next M s.L (volumeCoordinates p) = volumeCoordinates z) (hy : -π < z 1)
    (hz : z 2 = s.m * p 2 + off (volumeCoordinates p)) :
    print s M off p = z := by
  simp only [print, e, level_volumeCoordinates hy, ← hz]
  exact vec_eta z

theorem Seed.wind_z (s : Seed) (p : R3) : s.wind p 2 = s.m * p 2 := by simp [s.wind_eq]

/-- Room step has outputs well inside the chamber. -/
theorem Seed.wind_mem (s : Seed) (hp : p ∈ ctube 1 1) :
    s.wind p ∈ ctube 0.304 0.304 := by
  have h := (abs_of_pos s.a_pos).trans_le s.a_small
  exact coil_maps s.raw.bound h h (by norm_num) hp

namespace Model
variable (h : Model s g F r M)
include h

theorem step_room (hs : |σ| = 1) (hp : p - pole σ ∈ ctube 1 1) :
    ∀ᶠ z in 𝓝 p, Flux.next M s.L (volumeCoordinates z) =
      volumeCoordinates (pole σ + s.wind (z - pole σ)) := by
  have hd : volumeCoordinates p - pole σ ∈ disk := by
    rw [pole, ← volumeCoordinates_sub]
    exact volumeCoordinates_mem_disk hp
  have hc : ContinuousAt (fun z => z - pole σ) p := by fun_prop
  filter_upwards [continuous_volumeCoordinates.continuousAt.eventually (h.onDisk hs hd),
    hc.eventually (s.raw.wind _ hp)] with z hz ez
  rw [hz, pole, ← volumeCoordinates_sub, volumeCoordinates_add]
  exact congrArg _ ez

theorem print_room (hs : |σ| = 1) (hp : p - pole σ ∈ ctube 1 1)
    (ho : ∀ᶠ x in 𝓝 (volumeCoordinates p), off x = 0) :
    print s M off =ᶠ[𝓝 p] fun z => pole σ + s.wind (z - pole σ) := by
  have hc : Continuous s.wind := (gev_coil s.raw.gev_c).continuous
  have hn : ∀ᶠ z in 𝓝 p, -π < s.wind (z - pole σ) 1 :=
    ContinuousAt.eventually_lt continuousAt_const
      (((show Continuous (fun x : R3 => x 1) by fun_prop).comp
        (hc.comp (continuous_id.sub continuous_const))).continuousAt)
      (ctube_radius (by linarith [Real.two_le_pi]) (s.wind_mem hp))
  filter_upwards [hn, h.step_room hs hp, continuous_volumeCoordinates.continuousAt.eventually ho]
    with z hn' e he
  exact print_eq e (by simpa [pole]) (by simp [pole, he, s.wind_z])

theorem stamp_room (hs : |σ| = 1) (hp : p - pole σ ∈ ctube 1 1)
    (ho : ∀ᶠ x in 𝓝 (volumeCoordinates p), off x = 0)
    (hq : ∀ᶠ x in 𝓝 (volumeCoordinates p), q x = s.m) :
    ∀ᶠ z in 𝓝 p, Stamp s M off q z := by
  filter_upwards [(h.print_room hs hp ho).eventuallyEq_nhds,
    h.step_room hs hp, continuous_volumeCoordinates.continuousAt.eventually hq] with z e he hz
  refine ⟨?_, by rw [he, e.self_of_nhds]⟩
  rw [hz, s.sqrt_m]
  constructor <;> intro v <;> rw [e.fderiv_eq, fderiv_const_add] <;>
    simp only [sub_eq_add_neg, fderiv_comp_add_right, Seed.wind, fderiv_coil s.raw.gev_c]
  · rw [Seed.m, sq]
    rfl
  · intro hv
    apply vec_ext <;> simp [hv, div_eq_mul_inv] <;> ring

theorem print_gap (hp : p ∈ g.field)
    (ho : ∀ᶠ y in 𝓝 p, r * F y 2 = s.m * (r * y 2) + off (board r y)) :
    print s M off ∘ mount r =ᶠ[𝓝 p] mount r ∘ F := by
  filter_upwards [h.gap hp, (h.works.gev _ hp).continuousAt.eventually (h.small_out hp).near,
    ho] with y e hy he
  exact print_eq e hy.radius he

omit h in
private theorem shape_mount {G : R3 → R3} {a b : ℝ} (hr : r ≠ 0)
    (hf : GevreyAt F p) (hs : Shape F p a b)
    (he : G ∘ mount r =ᶠ[𝓝 p] mount r ∘ F) :
    Shape G (mount r p) a b := by
  have h₁ := ratio_mount r p
  have h₂ := (ratio_mount r (F p)).gev
  have hg := h₁.of_post_gev (pow_ne_zero _ hr) ((hf.post h₂).congr he)
  have hd := he.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp _ hg.differentiableAt h₁.gev.differentiableAt,
    fderiv_comp _ h₂.differentiableAt hf.differentiableAt] at hd
  have eq (v) := DFunLike.congr_fun hd (axes 1 r⁻¹ r⁻¹ v)
  simp only [ContinuousLinearMap.comp_apply, fderiv_mount] at eq
  have ea v : axes 1 r r (axes 1 r⁻¹ r⁻¹ v) = v := by
    apply vec_ext <;> simp [axes, hr]
  simp_rw [ea] at eq
  constructor
  · intro v
    rw [eq, axes, vec_z, hs.vertical, axes, vec_z]
    field_simp
  · intro v hv
    rw [eq, hs.horizontal _ (by simp [axes, hv])]
    apply vec_ext <;> simp [axes] <;> field_simp

/-- Stamp across the whole active region: the local stamps computed
in gap coordinates transfer into circular coordinates. They match the
ones computed over the rooms (the inputs include compatible `off` and `q`). -/
theorem stamps
    (hroom : ∀ x ∈ pair room, ∀ᶠ y in 𝓝 x, off y = 0 ∧ q y = s.m)
    (hgap : ∀ y ∈ g.field, y 1 ∈ w → ∀ᶠ z in 𝓝 y,
      r * F z 2 = s.m * (r * z 2) + off (board r z) ∧
      Shape F z (s.b * √(q (board r z)))⁻¹ (q (board r z)))
    (hp : volumeCoordinates p ∈ lit g r w) :
    ∀ᶠ z in 𝓝 p, Stamp s M off q z := by
  rcases hp with ⟨σ, hs, hp⟩ | ⟨y, ⟨hy, hw⟩, he⟩
  · have ⟨ho, hq⟩ := eventually_and.mp (hroom _ ⟨_, hs, hp⟩)
    exact h.stamp_room hs (room_ctube hp) ho hq
  have h₀ := h.small hy
  obtain ⟨i, rfl⟩ := (volumeCoordinates_eq_volumeCoordinates h₀.radius (h₀.radius_of he.symm)).mp he
  obtain ⟨ho, hz⟩ := eventually_and.mp (hgap y hy hw)
  rw [← map_add_right_nhds, eventually_map,
    ← (ratio_mount r y).map (pow_ne_zero _ h.pos.ne'), eventually_map]
  filter_upwards [(h.print_gap hy ho).eventuallyEq_nhds, h.gap hy, hz,
    (h.works.gev _ hy).eventually] with z ep eg hs hf
  apply Stamp.shift
  refine ⟨shape_mount h.pos.ne' hf hs ep, ?_⟩
  exact (congrArg volumeCoordinates ep.self_of_nhds).trans eg.symm

end Model

end VorticityPreparation.VortexWinding.Bell

end

end OAI.MathematicalPhysics.NavierStokes

module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Motif.Workshop.Payoff
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.LatticePlayed
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.KTropic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ZMerge
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ZMove

/-!
# Playback

Reflecting synthesis. Given angular moments, construct motif targets by
Fourier synthesis on the copy grid. We arrange zero targets in a
small rim of copies, and handle the cotangent entry by a correction
on a small band of the remaining copies.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Motif.Workshop

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped ZoomCalc.KTropic ZoomCalc.ZMerge ZoomCalc.ZRead KArith
open ZoomCalc MomentVec

attribute [local zread] ZMerge.reads_sum

variable [Request] [Design] [Block] [Loom]

/-! ## Orthogonality -/

abbrev keys := gridBoxZ (-cap) cap

section
variable {k m : K}

omit [Loom] in
theorem key_iff : k ∈ keys.set ↔ Mode k := by
  rw [mem_gridBoxZ_set_k]
  constructor
  · rintro ⟨i, l, u⟩
    have h : k < cap+1 := by karith [u]
    exact ⟨⟨i, l, h.le⟩, h.ne⟩
  · intro h
    exact ⟨h.adm.1, abs_le.mp h.bound⟩

variable [IntegrationTheory]

theorem mid_sin (i : IntK k) (v : Price (-3) k) :
    (∫ᶻ j, K.sin (2*k*midpoint j) ∂copyZ) = 0 := by
  by_cases n : k = 0
  · simp [n]
  refine Eq.trans (integralZ_congr fun j _ => congrArg K.sin ?_)
    (cycle_sin i v n (k*K.pi/Loom.R))
  unfold midpoint; ring

theorem mid_cos (i : IntK k) (v : Price (-3) k) :
    (∫ᶻ j, K.cos (2*k*midpoint j) ∂copyZ) = if k = 0 then Loom.R else 0 := by
  split
  · next h => simp [h, integralZ_const, copyZ_mass]
  · refine Eq.trans (integralZ_congr fun j _ => congrArg K.cos ?_)
      (cycle_cos i v ‹_› (k*K.pi/Loom.R))
    unfold midpoint; ring

theorem cross_zero (h : Mode k) (g : Mode m) :
    (∫ᶻ j, K.sin (2 * -k * midpoint j) * K.cos (2 * m * midpoint j) ∂copyZ) = 0 := by
  apply mul_left_cancel₀ (show (2:K) ≠ 0 by karith)
  rw [mul_zero, ← add_zero (0 : K)]
  refine Eq.trans ?_ (congrArg₂ (·+·)
    (mid_sin (h.adm.1.neg.add g.adm.1) (h.cost.neg.add g.cost))
    (mid_sin (h.adm.1.neg.sub g.adm.1) (h.cost.neg.sub g.cost)))
  zmerge copyZ
  intro j _
  rw [mul_add, mul_sub, add_mul, sub_mul, K.sin_add, K.sin_sub]
  ring

/-- Fourier normalization for this label. -/
def boost (m : K) : K := if m = 0 then 1 else 2

theorem orthogonal (h : Mode k) (g : Mode m) :
    boost m * (∫ᶻ j, weight k (midpoint j) * weight m (midpoint j) ∂copyZ) =
      if m = k then Loom.R else 0 := by
  simp only [h.form, g.form]
  have u := mid_cos (g.adm.1.sub h.adm.1) (g.cost.sub h.cost)
  have v := mid_cos (g.adm.1.add h.adm.1) (g.cost.add h.cost)
  simp only [sub_eq_zero] at u
  by_cases p : k < 0 <;> by_cases q : m < 0 <;> simp only [p, q, ↓reduceIte]
  · rw [boost, ite_eq_right q.ne, ← u]
    rw [ite_eq_right (by karith [p, q])] at v
    refine Eq.trans ?_ (sub_eq_self.mpr v)
    zmerge copyZ; intro j _
    rw [mul_add, mul_sub, add_mul, sub_mul, K.cos_add, K.cos_sub]
    simp only [mul_neg, neg_mul, K.sin_neg]
    ring
  · rw [cross_zero h g, mul_zero, ite_eq_right (by karith [p, q])]
  · simp only [mul_comm (K.cos _)]
    rw [cross_zero g h, mul_zero, ite_eq_right (by karith [p, q])]
  · by_cases n : m = 0
    · subst m
      simp only [boost, ↓reduceIte, one_mul, mul_zero, zero_mul, K.cos_zero, mul_one]
      simp only [mid_cos h.adm.1 h.cost, eq_comm (a := k) (b := 0)]
    rw [boost, ite_eq_right n, ← u]
    rw [ite_eq_right (by intro e; apply n; karith [p, q, e])] at v
    refine Eq.trans ?_ (add_eq_left.mpr v)
    zmerge copyZ; intro j _
    rw [mul_add, mul_sub, add_mul, sub_mul, K.cos_add, K.cos_sub]
    ring

end

/-! ## Midpoint small divisors -/

variable {j k : K}

def rung (j : K) := min (|j-0|+1) (|j-(Loom.R-1)|+1)

theorem rung_pos (j) : 0 < rung j :=
  lt_min (by positivity) (by positivity)

theorem rung_eq (hj : j ∈ copyZ.set) : rung j = min (j+1) (Loom.R-j) := by
  obtain ⟨_, p, u⟩ := mem_copyZ.mp hj
  rw [rung, sub_zero, abs_of_nonneg p, abs_of_nonpos (sub_nonpos.mpr u)]
  congr 1
  karith

theorem lifts_midpoint : Lifts midpoint := by
  unfold midpoint; zread; exact Loom.R_pos.ne'

theorem mid_tail (j : K) :
    K.pi-midpoint j = K.pi*(Loom.R-j-1/2)/Loom.R := by
  unfold midpoint; field_simp [Loom.R_pos.ne']; ring

theorem mid_scale (hj : j ∈ copyZ.set) :
    rung j ≤ |K.sin (midpoint j)| * (4*Loom.R / K.pi) := by
  obtain ⟨_, p, u⟩ := mem_copyZ.mp hj
  have aux (x y : K) (h : x ≤ K.pi/2) (e : x = K.pi * (y-1/2) / Loom.R)
      (l : 1 ≤ y) (w : rung j ≤ y) :
      rung j ≤ |K.sin x| * (4*Loom.R / K.pi) := by
    have nx : 0 ≤ x := e ▸ div_nonneg (mul_nonneg K.pi_pos.le (by karith [l])) Loom.R_pos.le
    have b := K.abs_le_two_abs_sin ((abs_of_nonneg nx).symm ▸ h)
    have b' : x ≤ 2 * |K.sin x| := (le_abs_self _).trans b
    calc
      _ ≤ 2*(y-1/2) := by karith [l, w]
      _ = x * (2*Loom.R/K.pi) := by rw [e]; field_simp [K.pi_ne_zero, Loom.R_pos.ne']
      _ ≤ (2 * |K.sin x|) * (2*Loom.R/K.pi) :=
          mul_le_mul_of_nonneg_right b' (by ktropic [K.pi_pos, Loom.R_pos])
      _ = _ := by ring
  rcases le_total (midpoint j) (K.pi/2) with l|l
  · exact aux _ (j+1) l (by unfold midpoint; ring) (by karith [p])
      ((rung_eq hj).trans_le (min_le_left ..))
  · rw [← K.sin_pi_sub]
    exact aux _ (Loom.R-j) (by karith [l]) (mid_tail j) (by karith [u])
      ((rung_eq hj).trans_le (min_le_right ..))

theorem mid_ne (hj : j ∈ copyZ.set) : K.sin (midpoint j) ≠ 0 := by
  intro e
  have b := (rung_pos j).trans_le (mid_scale hj)
  rw [e, abs_zero, zero_mul] at b
  exact lt_irrefl _ b

theorem lifts_mid_weight (h : Allowed k) :
    LiftsOn (fun j => weight k (midpoint j)) copyZ.set := by
  by_cases n : k = spike
  · simp only [n, spike_weight]
    zread [lifts_midpoint]; exact fun _ => mid_ne
  · zread [Mode.lifts ⟨h, n⟩, lifts_midpoint]

section
variable [GenericTheory] [IntegrationTheory]

theorem rung_harmonic : Price 0 (∫ᶻ j, (rung j)⁻¹ ∂copyZ) := by
  have hh := price_gridBoxZ_harmonic_weight .zero (Loom.R_int.sub .one)
    (mem_copyZ.mp zero_copyZ).2.2
  exact price_inv_min_integralZ (by zread) (by zread)
    (fun _ _ => by positivity) (fun _ _ => by positivity) (hh 0) (hh _)

/-- Copy averages lose no price to a single midpoint denominator. -/
theorem harmonic_copy {f : K → K} {p} (l : LiftsOn f copyZ.set)
    (h : ∀ j ∈ copyZ.set, Price p (K.sin (midpoint j) * f j)) :
    Price p (integralZ copyZ f / Loom.R) := by
  suffices v : Price (p - c 65) (integralZ copyZ f) by zprice [v, Loom.R_price]
  refine price_integralZ_harmonic (by unfold rung; zread) (fun j _ => rung_pos j)
    rung_harmonic l (fun j hj => ?_)
  have v : Price (p - c 65) ((K.sin (midpoint j) * f j) * (4*Loom.R / K.pi)) := by
    zprice [h j hj, Loom.R_price]
  apply v.of_abs_le
  rw [smul_eq_mul, abs_mul, abs_of_pos (rung_pos _), mul_right_comm (K.sin ..), abs_mul]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  rw [abs_mul, abs_of_pos (show 0 < 4*Loom.R/K.pi by ktropic [Loom.R_pos, K.pi_pos])]
  exact mid_scale hj

end

/-! ## Rim and correction stage -/

theorem rim_int : IntK rimWidth := .floor _

theorem rim_price : ExactPrice (-(c 65 : ℝ) + c 64) rimWidth :=
  Angle.floor_exact (by zprice [Loom.R_price]) (by price [])

theorem rim_pos : 0 < rimWidth :=
  lt_of_le_of_ne
    (IntK.zero.le_floor_iff.mpr (mul_pos Loom.R_pos (mon_pos _)).le)
    rim_price.ne_zero.symm

theorem rim_fits : 3 * rimWidth < Loom.R := by
  zprice +sign [rim_price, Loom.R_price, Loom.R_pos]

theorem rim_patch : Angle.Patch copyZ.set Rim :=
  (Angle.Patch.lt .id (.const _) (fun _ h => (mem_copyZ.mp h).1)
    (fun _ _ => rim_int)).or
  (Angle.Patch.le (.const _) .id (fun _ _ => Loom.R_int.sub rim_int)
    (fun _ h => (mem_copyZ.mp h).1))

theorem mid_outer (hj : j ∈ copyZ.set) (n : ¬ Rim j) :
    Low (c 64) (K.sin (midpoint j)) := by
  have v : rimWidth ≤ rung j := by
    obtain ⟨a, b⟩ := not_or.mp n
    rw [rung_eq hj]
    exact le_min (by karith [a]) (by karith [b])
  have l := rim_price.low.of_abs_le
    ((abs_of_pos rim_pos).trans_le ((v.trans (mid_scale hj)).trans (le_abs_self _)))
  zprice [Loom.R_price, l]

abbrev Stage (j : K) := rimWidth ≤ j ∧ j < rimWidth + rimWidth

theorem stage_not_rim (s : Stage j) : ¬ Rim j := by
  rintro (a|a)
  · exact a.not_ge s.1
  · karith [s.2, rim_fits, a]

theorem stage_patch : Angle.Patch copyZ.set Stage :=
  (Angle.Patch.le (.const _) .id (fun _ _ => rim_int)
    (fun _ h => (mem_copyZ.mp h).1)).and
  (Angle.Patch.lt .id (.const _) (fun _ h => (mem_copyZ.mp h).1)
    (fun _ _ => rim_int.add rim_int))

theorem stage_size [IntegrationTheory] [GenericTheory] (x : K) :
    (∫ᶻ j, (if Stage j then x else 0) ∂copyZ) = rimWidth * x := by
  have v := Arithmetic.digit_slice (f := fun _ => x) Loom.R_int rim_int rim_int
    rim_pos.le rfl (by karith [rim_pos, rim_fits]) (.const x) fun _ _ _ => rfl
  rw [integralZ_const, Angle.grid_mass_zero rim_int rim_pos.le] at v
  exact v

theorem stage_price (p : 0 ≤ j) (u : j < rimWidth + rimWidth) :
    Price (c 64) (midpoint j) := by
  have v := (rim_price.price.add rim_price.price).of_abs_le
    ((abs_of_nonneg p).trans_le (u.le.trans (le_abs_self _)))
  unfold midpoint
  zprice [v, Loom.R_price]

theorem stage_near (s : Stage j) : Price (c 64) (midpoint j) :=
  stage_price (rim_pos.le.trans s.1) s.2

theorem stage_cos (s : Stage j) : ExactPrice 0 (K.cos (midpoint j)) := by
  have v : Price (c 64) (midpoint j - 0) := by simpa using stage_near s
  have l := v.cos_sub
  rw [K.cos_zero] at l
  zprice [l]

theorem rim_sin (hj : j ∈ copyZ.set) (h : Rim j) :
    Price (c 64) (K.sin (midpoint j)) := by
  obtain ⟨_, p, u⟩ := mem_copyZ.mp hj
  rcases h with l|l
  · exact (stage_price p (by karith [l, rim_pos])).sin_of
  rw [← K.sin_pi_sub]
  apply Price.sin_of
  have v := rim_price.price.of_abs_le (a := Loom.R-j)
    (by rw [abs_of_pos rim_pos]; exact abs_le.mpr ⟨by karith [u, rim_pos], by karith [l]⟩)
  rw [mid_tail]
  zprice [v, Loom.R_price]

def mic (j : K) :=
  if Stage j then Loom.R / rimWidth * (K.sin (midpoint j) / -K.cos (midpoint j)) else 0

theorem lifts_mic : LiftsOn mic copyZ.set := by
  refine stage_patch.ite ?_ (.const _)
  zread [lifts_midpoint]
  exact fun _ h => neg_ne_zero.mpr (stage_cos h.2).ne_zero

theorem price_mic (j : K) : Price 0 (mic j) := by
  unfold mic
  split
  next h => zprice [Loom.R_price, rim_price, (stage_near h).sin_of, stage_cos h]
  exact .zero

theorem spike_mic (hj : j ∈ copyZ.set) :
    weight spike (midpoint j) * mic j = if Stage j then Loom.R / rimWidth else 0 := by
  rw [spike_weight, mic]
  split
  next h =>
    rw [mul_left_comm, div_mul_div_cancel₀ (mid_ne hj),
      div_self (neg_ne_zero.mpr (stage_cos h).ne_zero), mul_one]
  rw [mul_zero]

/-! ## Copy targets -/

abbrev Chorus := K → KS2 → K

def midRead (Y : Chorus) : MomentVec := fun k x =>
  (∫ᶻ j, weight k (midpoint j) * Y j x ∂copyZ) / Loom.R

abbrev Audible (Y : Chorus) :=
  LiftsOn (fun p => Y p.1 p.2) (copyZ.set ×ˢ Set.univ)

/-- Copy targets, with their midpoint moments matching the request to positive price. -/
structure Album (r : ℝ) (M : MomentVec) (Y : Chorus) : Prop where
  lifts : Audible Y
  price {j : K} : j ∈ copyZ.set → Price (-10) (Y j)
  evenZ {j : K} : j ∈ copyZ.set → EvenZ0 r (Y j)
  axial {j : K} : j ∈ copyZ.set → M.Axial → KS2.Axial (Y j)
  rim {j : K} : j ∈ copyZ.set → Rim j → Y j = 0
  moments {k : K} : Allowed k → Price (c 63) (midRead Y k - M k)

variable {r : ℝ} {M : MomentVec}

omit [Loom] in
theorem even_sum [IntegrationTheory] [GenericTheory] [KBridgeTheory]
    {μ : MeasureZ K} [μ.Finite] {f : K → KS2 → K}
    (l : LiftsOn (fun p => f p.1 p.2) (μ.set ×ˢ Set.univ))
    (h : ∀ j ∈ μ.set, EvenZ0 r (f j)) :
    EvenZ0 r (fun x => ∫ᶻ j, f j x ∂μ) := by
  refine ⟨⟨fun x => integralZ_congr (fun _ hj => (h _ hj).even x),
    regularZ_integralZ_finite ?_ (fun _ hx _ hj => (h _ hj).reg.hol _ hx)⟩, ?_⟩
  · unfold Function.uncurry
    zread [l]; exact fun _ g => ⟨g.2, trivial⟩
  · rw [integralZ_swap_finite]
    · exact (integralZ_congr (g := fun _ => 0) (fun _ hj => (h _ hj).mean_zero)).trans (by simp)
    unfold Function.uncurry
    zread [l]; exact fun _ g => ⟨g.2, trivial⟩

variable {Y : Chorus}

theorem Audible.at_x (l : Audible Y) (x : KS2) :
    LiftsOn (fun j => Y j x) copyZ.set := by
  zread [l]; exact fun _ h => ⟨h, trivial⟩

variable [IntegrationTheory] [GenericTheory]

theorem mid_even [KBridgeTheory] (l : Audible Y)
    (e : ∀ j ∈ copyZ.set, EvenZ0 r (Y j)) (h : Allowed k) :
    EvenZ0 r (midRead Y k) := by
  unfold midRead
  simp only [div_eq_inv_mul]
  exact (even_sum (μ := copyZ)
    (f := fun j => weight k (midpoint j) • Y j)
    (LiftsOn.mul ((lifts_mid_weight h).comp (.fst .id) fun _ g => g.1) l)
    fun _ hj => (e _ hj).smul _).smul _

theorem spike_price (l : Audible Y) {p} (v : ∀ j ∈ copyZ.set, Price p (Y j)) :
    Price p (midRead Y spike) := by
  intro x
  refine harmonic_copy ((lifts_mid_weight spike_allowed).mul (l.at_x x)) (fun j hj => ?_)
  rw [spike_weight, ← mul_assoc, mul_div_cancel₀ _ (mid_ne hj)]
  zprice [v j hj x]

/-! ## Construction -/

variable (M) in
def track (j k : K) : KS2 → K :=
  (boost k * weight k (midpoint j)) • M k

variable (M) in
def song (j : K) (x : KS2) := ∫ᶻ k, track M j k x ∂keys

open Classical in
def cutSong (M : MomentVec) (j : K) (x : KS2) :=
  if Rim j then 0 else song M j x

def encore (M : MomentVec) : KS2 → K :=
  M spike - midRead (cutSong M) spike

def finalSong (M : MomentVec) (j : K) : KS2 → K :=
  cutSong M j + mic j • encore M

-- Group the input assumptions for the construction proof.

variable [KBridgeTheory]
variable (ok : OK r M) (p : Price 0 M)
include ok p
set_option linter.unusedSectionVars false

theorem lifts_track :
    LiftsOn (fun z => track M z.1 z.2.1 z.2.2) (Set.univ ×ˢ keys.set ×ˢ Set.univ) := by
  unfold track boost
  simp only [Pi.smul_apply, smul_eq_mul]
  refine LiftsOn.mul (LiftsOn.mul ?_ ?_) ?_
  · exact (Angle.Patch.eq (by zread) (.const _)
      (fun _ g => (key_iff.mp g.2.1).adm.1) (fun _ _ => .zero)).ite
      (.const _) (.const _)
  · let S := (Set.univ : Set K) ×ˢ keys.set ×ˢ (Set.univ : Set KS2)
    have hp : Angle.Patch S (fun z => z.2.1 < 0) :=
      Angle.Patch.lt (by zread) (.const _) (fun _ g => (key_iff.mp g.2.1).adm.1)
        (fun _ _ => .zero)
    refine LiftsOn.congr (hp.ite ?_ ?_) (fun _ g => ((key_iff.mp g.2.1).form _).symm)
    all_goals zread [lifts_midpoint]
  · zread [ok.lifts]; exact fun _ g => (key_iff.mp g.2.1).adm.1

theorem song_audible : Audible (song M) := by
  unfold Audible song; zread [lifts_track ok p]
  exact fun _ _ _ g => ⟨trivial, g, trivial⟩

theorem cut_audible : Audible (cutSong M) := by
  classical
  exact (rim_patch.comp (.fst .id) (fun _ h => h.1)).ite (.const _)
    (LiftsOn.mono (song_audible ok p) fun _ h => h.1)

theorem song_even (j) : EvenZ0 r (song M j) :=
  even_sum (by
    zread [lifts_track ok p]; exact fun _ g => ⟨trivial, g⟩)
    fun _ _ => (ok.evenZ _).smul _

theorem cut_even (j) : EvenZ0 r (cutSong M j) := by
  unfold cutSong; split
  · exact .zero
  · exact song_even ok p j

theorem encore_even : EvenZ0 r (encore M) :=
  (ok.evenZ _).sub (mid_even (cut_audible ok p) (fun _ _ => cut_even ok p _) spike_allowed)

theorem song_price (j) : Price (-3) (song M j) := by
  have v : Price (-3) keys.mass := by
    rw [Angle.grid_mass cap_int.neg cap_int (by karith [cap_nonneg])]
    zprice [cap_price]
  intro x
  unfold song
  refine (price_integralZ_finite (q := 0) v ?_ (fun m hm => ?_)).mono (by price [])
  · zread [lifts_track ok p]; exact fun _ g => ⟨trivial, g, trivial⟩
  · have b : Price 0 (boost m) := by unfold boost; split <;> zprice []
    rw [track, Pi.smul_apply, smul_eq_mul]
    zprice [b, (key_iff.mp hm).price (midpoint j), p m x]

theorem cut_price (j) : Price (-3) (cutSong M j) := by
  unfold cutSong; split; exact fun _ => .zero; exact song_price ok p j

theorem encore_price : Price (-3) (encore M) :=
  ((p spike).mono (by price [])).sub
    (spike_price (cut_audible ok p) (fun _ _ => cut_price ok p _))

theorem final_audible : Audible (finalSong M) := by
  unfold Audible finalSong; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  zread [cut_audible ok p, lifts_mic, (encore_even ok p).lifts]
  exact fun _ g => g.1

theorem final_price (j) : Price (-3) (finalSong M j) := by
  unfold finalSong; refine Price.add (cut_price ok p j) ?_
  intro x; rw [Pi.smul_apply, smul_eq_mul]
  zprice [price_mic j, encore_price ok p x]

theorem cut_axial (ax : M.Axial) (j) : KS2.Axial (cutSong M j) := by
  unfold cutSong
  split
  · exact .const _
  intro t x
  exact integralZ_congr fun _ _ => (ax _).smul _ t x

theorem encore_axial (ax : M.Axial) : KS2.Axial (encore M) := by
  refine (ax _).sub ?_
  intro t x
  unfold midRead
  congr 1
  exact integralZ_congr fun j _ => congrArg _ (cut_axial ok p ax j t x)

/-! ## Testing the targets -/

theorem trig_exact (h : Mode k) : midRead (song M) k = M k := by
  funext x
  let f j m := weight k (midpoint j) * track M j m x
  have per (m : K) (hm : m ∈ keys.set) :
      (∫ᶻ j, f j m ∂copyZ) = (if m = k then Loom.R else 0) * M m x := by
    rw [← orthogonal h (key_iff.mp hm)]
    zmerge copyZ
    intro j _
    simp only [f, track, Pi.smul_apply, smul_eq_mul]
    ring
  unfold midRead song
  simp only [← integralZ_const_mul]
  change (∫ᶻ j, integralZ keys (f j) ∂copyZ) / Loom.R = _
  rw [integralZ_swap_finite, gridBoxZ_eq_single (key_iff.mpr h), per k (key_iff.mpr h),
    ite_eq_left rfl, mul_div_cancel_left₀ _ Loom.R_pos.ne']
  · intro m hm n
    rw [per m hm, ite_eq_right n, zero_mul]
  · unfold Function.uncurry
    zread [h.lifts, lifts_midpoint, lifts_track ok p]
    exact fun _ g => ⟨trivial, g.2, trivial⟩

theorem trig_playback (h : Mode k) :
    Price (c 63) (midRead (finalSong M) k - M k) := by
  intro x
  rw [Pi.sub_apply, ← trig_exact ok p h, midRead, midRead,
    ← sub_div, ← integralZ_sub]
  simp only [← mul_sub]
  refine harmonic_copy ((lifts_mid_weight h.adm).mul
    (((final_audible ok p).at_x x).sub ((song_audible ok p).at_x x))) (fun j hj => ?_)
  by_cases n : Rim j ∨ Stage j
  · have v : Price (c 64) (K.sin (midpoint j)) := by
      rcases n with n|n
      · exact rim_sin hj n
      exact (stage_near n).sin_of
    zprice [v, h.price (midpoint j), final_price ok p j x, song_price ok p j x]
  obtain ⟨a,b⟩ := not_or.mp n
  simp [finalSong, cutSong, a, mic, b]

theorem spike_playback : midRead (finalSong M) spike = M spike := by
  funext x
  suffices e : midRead (finalSong M) spike x =
      midRead (cutSong M) spike x + encore M x by
    rw [e, encore, Pi.sub_apply, add_sub_cancel]
  unfold midRead finalSong
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, ← mul_assoc, integralZ_add,
    integralZ_mul_const, add_div]
  rw [integralZ_congr (fun _ h => spike_mic h), stage_size, mul_div_cancel₀ _ rim_pos.ne',
    mul_div_cancel_left₀ _ Loom.R_pos.ne']

theorem playback : Album r M (finalSong M) where
  lifts := final_audible ok p
  price _ := (final_price ok p _).mono (by price [])
  evenZ _ := (cut_even ok p _).add ((encore_even ok p).smul _)
  axial _ ax := (cut_axial ok p ax _).add ((encore_axial ok p ax).smul _)
  rim {j} _ h := by
    have n : ¬ Stage j := fun s => stage_not_rim s h
    funext x
    simp [finalSong, cutSong, h, mic, n]
  moments {k} h := by
    by_cases n : k = spike
    · rw [n, spike_playback ok p, sub_self]
      exact .zero
    exact trig_playback ok p ⟨h, n⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Motif.Workshop

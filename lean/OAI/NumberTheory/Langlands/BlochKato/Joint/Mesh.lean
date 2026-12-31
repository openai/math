module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Right-endpoint step estimates
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Joint

open Filter MeasureTheory Topology
open scoped ENNReal

open intervalIntegral

variable {a b : ℝ} {H F : ℝ → ℝ}

/-- Telescope a shared-step potential, absorbing right-endpoint
quadrature error by uniform continuity. -/
lemma mesh (ab : a ≤ b) (c : Continuous F)
    (K : ℝ → ℝ → ℝ) (cK : ∀ t, Continuous (K t)) (r : ℝ)
    (step : ∀ t d : ℝ, 0 < d → a ≤ t - d → t ≤ b →
      H t - H (t-d) ≤ d * (F t + r*d) + (K t d - K (t-d) d)) :
    H b - H a ≤ (∫ t in a..b, F t) + (K b 0 - K a 0) := by
  obtain rfl|ab := ab.eq_or_lt
  · simp
  let d (n : ℕ) := (b-a) / n
  have lim : Tendsto d atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  suffices ∀ ε > (0:ℝ),
      H b - H a ≤ (∫ t in a..b, F t) + (K b 0 - K a 0) + (b-a) * (ε + r*0) by
    apply le_of_forall_pos_le_add
    intro ε he
    simpa [mul_div_cancel₀ _ (sub_pos.mpr ab).ne'] using this (ε/(b-a))
      (div_pos he (sub_pos.mpr ab))
  intro ε he
  obtain ⟨η,hη,u⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous
      (c.continuousOn (s := Set.Icc a b))) ε he
  apply ge_of_tendsto ((tendsto_const_nhds.add
    (((cK b).tendsto 0 |>.comp lim).sub ((cK a).tendsto 0 |>.comp lim))).add
      (tendsto_const_nhds.mul (tendsto_const_nhds.add (lim.const_mul r))))
  filter_upwards [lim.eventually (gt_mem_nhds hη), eventually_gt_atTop 0] with n hd hn
  have pos : 0 < d n := div_pos (sub_pos.mpr ab) (by positivity)
  let G (t : ℝ) := H t - (∫ s in a..t, F s) - K t (d n) - t * (ε + r*d n)
  suffices G b ≤ G a by
    simp only [G, integral_same] at this
    dsimp
    linarith only [this]
  suffices ∀ (m : ℕ) (t : ℝ), t - a = m * d n → t ≤ b → G t ≤ G a by
    exact this n b (mul_div_cancel₀ _ (by positivity)).symm le_rfl
  intro m
  induction m with
  | zero =>
    intro t h _
    rw [show t = a by simpa [sub_eq_zero] using h]
  | succ m ih =>
    intro t h tb
    rw [Nat.cast_succ] at h
    have hm : t - d n - a = m * d n := by linarith only [h]
    have lo := sub_nonneg.mp (hm.ge.trans' (by positivity))
    have le := sub_le_self t pos.le
    refine le_trans ?_ (ih _ hm (le.trans tb))
    have int : (∫ _ in (t-d n)..t, F t - ε) ≤ ∫ s in (t-d n)..t, F s := by
      refine integral_mono_on le intervalIntegrable_const (c.intervalIntegrable ..) ?_
      rintro s ⟨sl,st⟩
      have dst : dist t s < η := by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr st)]
        exact (sub_le_comm.mp sl).trans_lt hd
      exact sub_le_comm.mp ((le_abs_self _).trans (u
        t ⟨lo.trans le,tb⟩ s ⟨lo.trans sl,st.trans tb⟩ dst).le)
    rw [intervalIntegral.integral_const, smul_eq_mul] at int
    unfold G
    linarith only [step _ _ pos lo tb, int, integral_add_adjacent_intervals
      (c.intervalIntegrable a (t-d n)) (c.intervalIntegrable _ t) (μ := volume)]

lemma mesh_simple (ab : a ≤ b) (c : Continuous F)
    (step : ∀ t d : ℝ, 0 < d → a ≤ t - d → t ≤ b →
      H t - H (t-d) ≤ d * F t) :
    H b - H a ≤ ∫ t in a..b, F t := by
  simpa using mesh (H := H) ab c (fun _ _ => 0) (fun _ => continuous_const) 0
    (by simpa using step)

lemma mesh_parts {G : ℝ → ℝ} (ab : a ≤ b) (c : Continuous F) (g : Continuous G)
    (r u s : ℝ) (step : ∀ t d : ℝ, 0 < d → a ≤ t - d → t ≤ b →
      H t - H (t-d) ≤ d * (F t + r*d + s*G t) + (u+s*t)*(G (t+d) - G t)) :
    H b - H a ≤ (∫ t in a..b, F t) + ((u+s*b)*G b - (u+s*a)*G a) := by
  simpa only [add_zero] using mesh (H := H) ab c (fun t d => (u+s*t)*G (t+d))
    (fun _ => continuous_const.mul (g.comp (continuous_const.add continuous_id'))) r
    (fun t d p l h => by
      rw [sub_add_cancel]
      linarith only [step t d p l h])

/-- Finite calls with exact right asymptote.
Convexity is not needed in these estimates. -/
structure Call (r : ℝ) where
  A : ℝ → ℝ
  total : ℝ
  continuous : Continuous A
  mono : Monotone A
  nonneg (t) : 0 ≤ A t
  put_anti : Antitone (fun t => A t - (total + t*r))
  put_lim : Tendsto (fun t => A t - (total + t*r)) atTop (𝓝 0)

namespace Call

variable {r : ℝ} (C : Call r)

def L (t : ℝ) := C.A t - (C.total + t*r)

def N (t : ℝ) := ∫ s in -t..(0:ℝ), C.A s

def P (t : ℝ) := ∫ s in (0:ℝ)..t, C.L s

def density (t : ℝ) := C.A (-t) + C.L t

def energy : ℝ≥0∞ :=
  2 * ∫⁻ t in Set.Ici (0 : ℝ), ENNReal.ofReal (C.density t)

lemma L_cont : Continuous C.L :=
  C.continuous.sub (continuous_const.add (continuous_id.mul continuous_const))

lemma L_anti : Antitone C.L := C.put_anti

lemma L_lim : Tendsto C.L atTop (𝓝 0) := C.put_lim

lemma L_nonneg (t : ℝ) : 0 ≤ C.L t :=
  le_of_tendsto C.L_lim ((eventually_ge_atTop t).mono fun _ h => C.L_anti h)

lemma density_cont : Continuous C.density :=
  (C.continuous.comp continuous_neg).add C.L_cont

lemma density_nonneg t : 0 ≤ C.density t := add_nonneg (C.nonneg _) (C.L_nonneg _)

lemma P_slice (u v) : C.P v - C.P u = ∫ s in u..v, C.L s :=
  sub_eq_iff_eq_add'.mpr
    (integral_add_adjacent_intervals (C.L_cont.intervalIntegrable ..)
      (C.L_cont.intervalIntegrable ..)).symm

lemma P_fence {u v} (h : u ≤ v) :
    (v-u)*C.L v ≤ C.P v - C.P u := by
  rw [P_slice]
  simpa only [intervalIntegral.integral_const,smul_eq_mul] using
    integral_mono_on (μ := volume) h intervalIntegrable_const (C.L_cont.intervalIntegrable ..)
      (fun s m => C.L_anti m.2)

lemma P_mono : Monotone C.P :=
  fun _ _ h => sub_nonneg.mp <| (mul_nonneg (sub_nonneg.mpr h) (C.L_nonneg _)).trans (C.P_fence h)

lemma N_mono : Monotone C.N := by
  intro u v h
  have := integral_add_adjacent_intervals (μ := volume)
    (C.continuous.intervalIntegrable (-v) (-u)) (C.continuous.intervalIntegrable _ 0)
  exact this.le.trans' (le_add_of_nonneg_left
    (intervalIntegral.integral_nonneg (neg_le_neg h) fun _ _ => C.nonneg _))

@[simp] lemma P0 : C.P 0 = 0 := by simp [P]
@[simp] lemma N0 : C.N 0 = 0 := by simp [N]

lemma N_density t : C.N t = ∫ s in (0:ℝ)..t, C.A (-s) := by
  rw [integral_comp_neg, neg_zero]; rfl

lemma cap t : C.N t + C.P t = ∫ s in (0:ℝ)..t, C.density s := by
  rw [N_density]
  exact (intervalIntegral.integral_add
    ((C.continuous.comp continuous_neg).intervalIntegrable ..)
    (C.L_cont.intervalIntegrable ..)).symm

private lemma cap' (t : ℝ) (ht : 0 ≤ t) :
    ENNReal.ofReal (2*(C.N t + C.P t)) =
    2 * ∫⁻ s in Set.Icc 0 t, ENNReal.ofReal (C.density s) := by
  rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat, cap, integral_of_le ht,
    ← integral_Icc_eq_integral_Ioc,
    ofReal_integral_eq_lintegral_ofReal C.density_cont.integrableOn_Icc
      (Eventually.of_forall C.density_nonneg)]

lemma energy_le {B : ℝ≥0∞}
    (h : ∀ t : ℝ, 0 ≤ t → ENNReal.ofReal (2*(C.N t + C.P t)) ≤ B) :
    C.energy ≤ B := by
  have e : Set.Ici (0:ℝ) = ⋃ n : ℕ, Set.Icc (0:ℝ) n := by
    refine Set.Subset.antisymm (fun t ht => ?_) (Set.iUnion_subset (fun _ => Set.Icc_subset_Ici_self))
    obtain ⟨n,hn⟩ := exists_nat_ge t
    exact Set.mem_iUnion.mpr ⟨n,ht,hn⟩
  have mon : Monotone (fun n : ℕ => Set.Icc (0:ℝ) n) :=
    fun _ _ hn => Set.Icc_subset_Icc le_rfl (Nat.cast_le.mpr hn)
  rw [energy,e,setLIntegral_iUnion_of_directed _ mon.directed_le,ENNReal.mul_iSup]
  exact iSup_le fun _ => by rw [← cap' _ _ (by positivity)]; exact h _ (by positivity)

def E := C.energy.toReal

def Finite := C.energy ≠ ∞

lemma of_bound {B : ℝ} (h : ∀ t : ℝ, 0 ≤ t → 2*(C.N t + C.P t) ≤ B) :
    C.Finite ∧ C.E ≤ B := by
  have e := C.energy_le (fun t ht => ENNReal.ofReal_le_ofReal (h t ht))
  have pos : 0 ≤ B := by simpa using h 0 le_rfl
  exact ⟨(lt_of_le_of_lt e ENNReal.ofReal_lt_top).ne,
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top e).trans_eq (ENNReal.toReal_ofReal pos)⟩

lemma E_nonneg : 0 ≤ C.E := ENNReal.toReal_nonneg

variable {C}

lemma Finite.sum (h : C.Finite) (t s) : C.N t + C.P s ≤ C.E / 2 := by
  let u := max 0 (max t s)
  refine le_trans (add_le_add
    (C.N_mono (show t ≤ u by exact le_sup_of_le_right le_sup_left))
    (C.P_mono (show s ≤ u from le_sup_of_le_right le_sup_right))) ?_
  rw [le_div_iff₀' (by norm_num)]
  apply (ENNReal.ofReal_le_iff_le_toReal h).mp
  rw [cap' _ u le_sup_left]
  exact mul_le_mul' le_rfl (lintegral_mono_set Set.Icc_subset_Ici_self)

lemma Finite.N (h : C.Finite) (t) : C.N t ≤ C.E / 2 := by simpa using h.sum t 0
lemma Finite.P (h : C.Finite) (t) : C.P t ≤ C.E / 2 := by simpa using h.sum 0 t

lemma Finite.tail (h : C.Finite) {t} (ht : 0 ≤ t) : t*C.L t ≤ C.E / 2 :=
  le_trans (by simpa using C.P_fence ht) (h.P t)

lemma Finite.limit (h : C.Finite) : ∃ p ≤ C.E / 2, Tendsto C.P atTop (𝓝 p) := by
  have lim := tendsto_atTop_ciSup C.P_mono ⟨C.E/2, Set.forall_mem_range.mpr h.P⟩
  exact ⟨_,le_of_tendsto' lim h.P,lim⟩

lemma Finite.tail_lim (h : C.Finite) : Tendsto (fun t => t*C.L t) atTop (𝓝 0) := by
  obtain ⟨p,-,lim⟩ := h.limit
  have half : Tendsto (fun t : ℝ => t/2) atTop atTop :=
    tendsto_id.atTop_div_const (by norm_num)
  have dif := (lim.sub (lim.comp half)).const_mul 2
  rw [sub_self,mul_zero] at dif
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds dif ?_ ?_
  · filter_upwards [eventually_ge_atTop 0] with t ht
    exact mul_nonneg ht (C.L_nonneg _)
  · filter_upwards [eventually_ge_atTop 0] with t ht
    dsimp
    linarith only [C.P_fence (half_le_self ht)]

lemma Finite.zero (h : C.Finite) : Tendsto C.A atBot (𝓝 0) := by
  rw [← tendsto_comp_neg_atTop_iff]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_const_nhds (x := C.E/2) |>.div_atTop tendsto_id)
    (Eventually.of_forall (fun t => C.nonneg _)) ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  apply (le_div_iff₀' ht).mpr
  refine le_trans ?_ (h.N t)
  simpa [Call.N] using integral_mono_on (μ := volume) (neg_nonpos.mpr ht.le)
    intervalIntegrable_const (C.continuous.intervalIntegrable ..)
    (fun _ hs => C.mono hs.1)

end Call
end OAI.NumberTheory.Langlands.BlochKato.Joint

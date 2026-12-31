module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.LatticeAngleMesh
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ZRead.Builtin
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.WaveTrig

/-!
# Angular mesh calculations

Reflecting synthesis. We collect elementary facts including width bounds,
admissibility of ports, liftability; also facts about the step of rotation.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Angle

set_option autoImplicit false

public section
noncomputable section

open scoped ZoomCalc.ZRead
open ZoomCalc

section
variable [Zoom]

theorem grid_zero {n : K} (hn : IntK n) (hp : 0 < n) :
    0 ∈ (gridBoxZ 0 (n - 1)).set :=
  mem_gridBoxZ_set_k.mpr ⟨.zero, le_rfl, le_sub_iff_add_le.mpr (IntK.zero.add_one_le hn hp)⟩

theorem intK_num (n : ℕ) [n.AtLeastTwo] : IntK (OfNat.ofNat n) :=
  .natCast n

theorem floor_err (a : K) : Price 0 (a - a.floor) := by
  zprice +sign [sub_nonneg.mpr (K.floor_le a), sub_lt_iff_lt_add'.mpr (K.lt_floor_add_one a)]

theorem floor_exact {p : ℝ} {a : K} (h : ExactPrice p a) (hp : p < 0) :
    ExactPrice p a.floor := by
  zprice [h, hp, floor_err a]

end

section
variable [Request] [Design] [Block]

theorem turnSeed_int : IntK turnSeed := .floor _

theorem turnSeed_exact : ExactPrice (-Jj/200) turnSeed :=
  floor_exact (.mon _) (by price [])

theorem turnSeed_nonneg : 0 ≤ turnSeed :=
  IntK.zero.le_floor_iff.mpr (mon_pos _).le

theorem turnPeriod_int : IntK turnPeriod :=
  .add (.mul (intK_num _) turnSeed_int) .one

theorem turnPeriod_exact : ExactPrice (-Jj/200) turnPeriod := by
  unfold turnPeriod
  zprice [turnSeed_exact]

theorem turnPeriod_pos : 0 < turnPeriod := by
  unfold turnPeriod
  have := turnSeed_nonneg
  positivity

theorem pitchCount_int : IntK pitchCount := .floor _

theorem pitchCount_exact : ExactPrice (-256) pitchCount :=
  floor_exact (.mon _) (by norm_num)

theorem pitchCount_pos : 0 < pitchCount :=
  lt_of_le_of_ne' (IntK.zero.le_floor_iff.mpr (mon_pos _).le) pitchCount_exact.ne_zero

variable {k i : K}

theorem mem_pitchZ : k ∈ pitchZ.set ↔ IntK k ∧ 0 ≤ k ∧ k ≤ pitchCount - 1 :=
  mem_gridBoxZ_set_k

theorem mem_spinZ : i ∈ spinZ.set ↔ IntK i ∧ 0 ≤ i ∧ i ≤ turnPeriod - 1 :=
  mem_gridBoxZ_set_k

theorem zero_pitchZ : 0 ∈ pitchZ.set :=
  grid_zero pitchCount_int pitchCount_pos

theorem zero_spinZ : 0 ∈ spinZ.set :=
  grid_zero turnPeriod_int turnPeriod_pos

theorem pitch_lb (h : k ∈ pitchZ.set) : mon 5 ≤ pitch k := by
  have h₁ : 0 ≤ 1 - mon 5 := by zprice +sign []
  exact le_add_of_nonneg_right <| mul_nonneg h₁ <| div_nonneg
    (add_nonneg (mem_pitchZ.mp h).2.1 (by norm_num)) pitchCount_pos.le

theorem pitch_edge (h : k ∈ pitchZ.set) : mon 257 ≤ 1 - pitch k := by
  have hp := pitchCount_pos
  calc
    _ ≤ (1 - mon 5) * (1/2 / pitchCount) := by zprice +sign [hp, pitchCount_exact]
    _ ≤ (1 - mon 5) * (1 - (k + 1/2) / pitchCount) := by
      gcongr
      · zprice +sign []
      · rw [one_sub_div hp.ne']
        gcongr
        linarith only [(mem_pitchZ.mp h).2.2]
    _ = _ := by unfold pitch; ring

theorem pitch_lt (h : k ∈ pitchZ.set) : pitch k < 1 :=
  sub_pos.mp ((mon_pos _).trans_le (pitch_edge h))

theorem pitch_close (h : k ∈ pitchZ.set) : Price 5 (pitch k - k / pitchCount) := by
  obtain ⟨_, h0, h1⟩ := mem_pitchZ.mp h
  have h2 : k ≤ pitchCount := h1.trans (sub_le_self _ zero_le_one)
  have : Price (-256) k := by zprice +sign [h0, h2, pitchCount_exact]
  rw [show pitch k - k / pitchCount =
    mon 5 * (1 - k / pitchCount) + (1 - mon 5) * (1/2 / pitchCount) by unfold pitch; ring]
  zprice [this, pitchCount_exact]

theorem vert_pitch (h : k ∈ pitchZ.set) :
    (vert k = 1 ∧ pitch k ∈ Set.Icc (1/2) 1) ∨
    (vert k = 0 ∧ pitch k ∈ Set.Icc (mon 5) (57/100)) := by
  have hclose : |pitch k - k / pitchCount| < 1/100 := by zprice +sign [pitch_close h]
  unfold vert
  split_ifs with hi
  · have h' : k / pitchCount ≤ 14/25 :=
      (div_le_iff₀ pitchCount_pos).mpr (by linarith only [hi])
    exact .inr ⟨rfl, pitch_lb h, by linarith only [h', (abs_lt.mp hclose).2]⟩
  · have h' : 14/25 ≤ k / pitchCount :=
      (le_div_iff₀ pitchCount_pos).mpr (by linarith only [hi])
    exact .inl ⟨rfl, by linarith only [h', (abs_lt.mp hclose).1], (pitch_lt h).le⟩

/-! ## Widths -/

variable {e e' : ℝ} {m : K}

theorem last_int (e : ℝ) : IntK (last e) := .floor _

theorem log_two_pos : 0 < K.log 2 := by
  have := K.log_lt_log zero_lt_one (show (1 : K) < 2 by norm_num)
  rwa [K.log_one] at this

theorem last_nonneg (he : 0 ≤ e) : 0 ≤ last e :=
  IntK.zero.le_floor_iff.mpr <| div_nonneg
    (mul_nonneg K.logSize_pos.le (by simpa using K.real_strictMono.monotone he)) log_two_pos.le

theorem last_mono : Monotone last := by
  intro e e' he
  apply (last_int e).le_floor_iff.mpr
  exact (K.floor_le _).trans <| div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (K.real_strictMono.monotone he) K.logSize_pos.le) log_two_pos.le

theorem mem_chanZ : m ∈ (chanZ e).set ↔ IntK m ∧ 0 ≤ m ∧ m ≤ last e :=
  mem_gridBoxZ_set_k

theorem zero_chanZ (he : 0 ≤ e) : 0 ∈ (chanZ e).set :=
  mem_chanZ.mpr ⟨.zero, le_rfl, last_nonneg he⟩

theorem chanZ_mono (h : e ≤ e') : (chanZ e).set ⊆ (chanZ e').set := by
  intro m hm
  obtain ⟨hi, hp, hl⟩ := mem_chanZ.mp hm
  exact mem_chanZ.mpr ⟨hi, hp, hl.trans (last_mono h)⟩

theorem last_price (e : ℝ) : Price 0 (last e) := by
  have h : ExactPrice 0 (K.log 2) := by
    rw [← map_ofNat K.real 2, K.log_real]
    exact ExactPrice.real (Real.log_pos (by norm_num)).ne'
  unfold last
  zprice [floor_err (K.logSize * K.real e / K.log 2), h, ExactPrice.logSize]

theorem last_add_one_exact (he : 0 ≤ e) : ExactPrice 0 (last e + 1) := by
  zprice +sign [last_price e, last_nonneg he]

private theorem negmon_log (e : ℝ) :
    (mon (-e)).log = K.logSize * K.real e := by
  rw [K.log_mon, map_neg, neg_neg, mul_comm]

theorem last_log_le (e : ℝ) : last e * K.log 2 ≤ (mon (-e)).log :=
  negmon_log e ▸ (le_div_iff₀ log_two_pos).mp (K.floor_le _)

theorem last_log_lt (e : ℝ) : (mon (-e)).log < (last e + 1) * K.log 2 :=
  negmon_log e ▸ (div_lt_iff₀ log_two_pos).mp (K.lt_floor_add_one _)

theorem dy_OK_of_le (h : m ≤ last e) : ExpOK (m * K.log 2) :=
  (ExpOK.log _).of_le ((mul_le_mul_of_nonneg_right h log_two_pos.le).trans (last_log_le _))

theorem dy_last_le (e : ℝ) : dy (last e) ≤ mon (-e) :=
  (K.exp_le_iff (dy_OK_of_le le_rfl) (mon_pos _)).mpr (last_log_le e)

theorem lt_dy_last (e : ℝ) : mon (-e) < dy (last e) * 2 := by
  have ok := dy_OK_of_le (le_refl (last e))
  have h2 : 0 < (2 : K) := by norm_num
  have h := mt (K.exp_le_iff (ok.add (.log 2)) (mon_pos (-e))).mp
  rw [K.exp_add ok (.log _), K.exp_log h2] at h
  apply not_le.mp ∘ h
  rw [← add_one_mul]
  exact (last_log_lt e).not_ge

theorem dy_last_exact (e : ℝ) : ExactPrice (-e) (dy (last e)) := by
  zprice +sign [lt_dy_last e, dy_last_le e]

theorem dy_OK (h : m ∈ (chanZ e).set) : ExpOK (m * K.log 2) :=
  dy_OK_of_le (mem_chanZ.mp h).2.2

theorem dy_mono (ok : ExpOK (m * K.log 2)) (h : i ≤ m) : dy i ≤ dy m :=
  K.exp_le_exp ok (mul_le_mul_of_nonneg_right h log_two_pos.le)

@[simp] theorem dy_zero : dy 0 = 1 := by
  simp [dy]

theorem one_le_dy (h : m ∈ (chanZ e).set) : 1 ≤ dy m :=
  dy_zero ▸ dy_mono (dy_OK h) (mem_chanZ.mp h).2.1

theorem dy_pos (h : m ∈ (chanZ e).set) : 0 < dy m :=
  zero_lt_one.trans_le (one_le_dy h)

theorem dy_low (h : m ∈ (chanZ e).set) : Low 0 (dy m) := by
  zprice +sign [one_le_dy h]

theorem dy_le (h : m ∈ (chanZ e).set) : dy m ≤ mon (-e) :=
  (dy_mono (dy_OK_of_le le_rfl) (mem_chanZ.mp h).2.2).trans (dy_last_le _)

theorem dy_price (h : m ∈ (chanZ e).set) : Price (-e) (dy m) := by
  zprice +sign [dy_pos h, dy_le h]

theorem dy_log (h : m ∈ (chanZ e).set) : (dy m).log = m * K.log 2 :=
  K.log_exp (dy_OK h) (dy_pos h)

theorem width_pos (h : m ∈ (chanZ e).set) : 0 < width m :=
  div_pos (mon_pos _) (dy_pos h)

theorem width_low (h : m ∈ (chanZ e).set) : Low (1+e) (width m) := by
  unfold width
  zprice [dy_price h, dy_pos h]

theorem width_price (h : m ∈ (chanZ e).set) : Price 1 (width m) := by
  unfold width
  zprice [dy_low h]

@[simp] theorem width_zero : width 0 = mon 1 := by
  simp [width]

/-! ## Admissibility -/

theorem satellite_iff : satellite m = true ↔ last (2*Mem.satGap) < m :=
  decide_eq_true_iff

theorem ordinary_iff : satellite m = false ↔ m ≤ last (2*Mem.satGap) :=
  decide_eq_false_iff_not.trans not_lt

@[simp] theorem ordinary_zero : satellite 0 = false :=
  ordinary_iff.mpr <| last_nonneg (by price [])

theorem mem_ordinary (h : m ∈ (chanZ e).set) (ho : satellite m = false) :
    m ∈ (chanZ (2*Mem.satGap)).set :=
  mem_chanZ.mpr ⟨(mem_chanZ.mp h).1, (mem_chanZ.mp h).2.1, ordinary_iff.mp ho⟩

theorem sat_high (h : m ∈ (chanZ e).set) (hs : satellite m = true) :
    Price (2*Mem.satGap) (dy m)⁻¹ := by
  have h0 := dy_mono (dy_OK h) (satellite_iff.mp hs).le
  zprice +sign [h0, lt_dy_last (2*Mem.satGap)]

theorem pitch_valid (hk : k ∈ pitchZ.set) :
    (vert k = 1 ∧ pitch k ∈ Set.Icc (1/2) 1) ∨
    (vert k = 0 ∧ pitch k ∈ Set.Icc (mon 5) (7/10)) := by
  apply (vert_pitch hk).imp_right
  exact fun ⟨h, hl, hu⟩ => ⟨h, hl, hu.trans (by norm_num)⟩

theorem port_foundation (h : m ∈ (chanZ (a₁/8)).set) (hk : k ∈ pitchZ.set) :
    (port false m k).Admits where
  ell_pos := width_pos h
  ell_price := width_price h
  ell_inv := show Price _ (width m)⁻¹ by zprice [width_low h]
  ell_int := by
    change IntK (K.log (mon 1 / (mon 1 / dy m)) / _)
    rw [div_div_cancel₀ (mon_pos _).ne', dy_log h, mul_div_cancel_right₀ _ log_two_pos.ne']
    exact (mem_chanZ.mp h).1
  sat_ell hn := (hn rfl).elim
  ts_nonneg := le_rfl
  ts_price := Price.zero
  ts_inv := show Price _ (0 : K)⁻¹ by rw [inv_zero]; exact Price.zero
  ts_int hn := (hn rfl).elim
  pitch := pitch_valid hk

theorem port_sat (h : m ∈ (chanZ a₁).set) (hs : satellite m = true)
    (hk : k ∈ pitchZ.set) : (port true m k).Admits where
  ell_pos := mon_pos _
  ell_price := Price.mon _
  ell_inv := show Price _ (mon 1)⁻¹ by zprice []
  ell_int := by
    change IntK (K.log (mon 1 / mon 1) / _)
    rw [div_self (mon_pos _).ne', K.log_one, zero_div]
    exact .zero
  sat_ell _ := rfl
  ts_nonneg := (inv_pos_of_pos (dy_pos h)).le
  ts_price := show Price _ (dy m)⁻¹ by zprice [sat_high h hs]
  ts_inv := (inv_inv (dy m)).symm ▸ dy_price h
  ts_int _ := by
    change IntK (K.log (dy m)⁻¹ / _)
    rw [K.log_inv, dy_log h, neg_div, mul_div_cancel_right₀ _ log_two_pos.ne']
    exact .neg (mem_chanZ.mp h).1
  pitch := pitch_valid hk

theorem port_repair (h : m ∈ (chanZ a₁).set) (hk : k ∈ pitchZ.set) :
    (port (satellite m) m k).Admits := by
  cases hs : satellite m with
  | true => exact port_sat h hs hk
  | false => exact port_foundation (chanZ_mono (by price []) (mem_ordinary h hs)) hk

/-- Regardless of the channel used in a correction, its host has broad width.
Any narrow radiation in an active satellite slot is a variation.
-/
theorem slot_ell (h : m ∈ (chanZ e).set) :
    Low (1+2*Mem.satGap) (port (satellite m) m k).ell := by
  cases hs : satellite m with
  | true =>
    change Low _ (mon 1)
    zprice []
  | false => exact width_low (mem_ordinary h hs)

theorem sat_width : (port true m k).ts * (port true m k).ell = width m :=
  (div_eq_inv_mul (mon 1) (dy m)).symm

theorem sat_ts_pos (h : m ∈ (chanZ e).set) : 0 < (port true m k).ts :=
  inv_pos_of_pos (dy_pos h)

end

/-! ## Patchwise liftability

To lift mesh operations defined by cases, it's useful to recognize when
the cases as well as their complements are detectable on representative inputs.
-/

section

variable {A R B S : Type} [Reps A R] [Reps B S] {U V : Set A} {P Q : A → Prop}

/-- A detectable condition with detectable complement. -/
@[expose] def Patch (U : Set A) (P : A → Prop) : Prop :=
  DetectOn U P ∧ DetectOn U (fun a => ¬ P a)

namespace Patch

theorem const (p : Prop) : Patch U (fun _ => p) :=
  ⟨.const _, .const _⟩

theorem mono (h : Patch U P) (hs : V ⊆ U) : Patch V P :=
  ⟨h.1.mono hs, h.2.mono hs⟩

theorem congr (h : Patch U P) (e : ∀ a ∈ U, P a ↔ Q a) : Patch U Q :=
  ⟨h.1.congr e, h.2.congr (fun _ ha => not_congr (e _ ha))⟩

theorem comp {t : B → A} {W : Set B} (h : Patch U P) (ht : LiftsOn t W)
    (ht' : Set.MapsTo t W U) : Patch W (fun b => P (t b)) :=
  ⟨h.1.comp ht ht', h.2.comp ht ht'⟩

theorem not (h : Patch U P) : Patch U (fun a => ¬ P a) :=
  ⟨h.2, h.1.congr (fun _ _ => not_not.symm)⟩

theorem and_then (h : Patch U P) (k : Patch {a ∈ U | P a} Q) :
    Patch U (fun a => P a ∧ Q a) := by
  refine ⟨h.1.and_then k.1, ?_⟩
  apply (h.2.or (h.1.and_then k.2)).congr
  intro a _
  by_cases hp : P a <;> simp [hp]

theorem and (h : Patch U P) (k : Patch U Q) :
    Patch U (fun a => P a ∧ Q a) :=
  h.and_then (k.mono fun _ ha => ha.1)

theorem or (h : Patch U P) (k : Patch U Q) :
    Patch U (fun a => P a ∨ Q a) :=
  ⟨h.1.or k.1, (h.2.and k.2).congr (fun _ _ => not_or.symm)⟩

theorem glue {f : A → B} (h : Patch U P)
    (h₁ : LiftsOn f {a ∈ U | P a}) (h₂ : LiftsOn f {a ∈ U | ¬ P a}) : LiftsOn f U :=
  LiftsOn.glue₂ h.1 h.2 (fun _ _ => em _) h₁ h₂

theorem ite [DecidablePred P] {f g : A → B} (h : Patch U P)
    (hf : LiftsOn f {a ∈ U | P a}) (hg : LiftsOn g {a ∈ U | ¬ P a}) :
    LiftsOn (fun a => if P a then f a else g a) U := by
  apply h.glue
  · exact hf.congr fun _ ha => (ite_eq_left ha.2).symm
  · exact hg.congr fun _ ha => (ite_eq_right ha.2).symm

variable [Zoom] {f g : A → K}

theorem lt (hf : LiftsOn f U) (hg : LiftsOn g U)
    (hi : ∀ a ∈ U, IntK (f a)) (hj : ∀ a ∈ U, IntK (g a)) :
    Patch U (fun a => f a < g a) := by
  refine ⟨.lt hf hg, (DetectOn.lt hg (hf.add (.const 1))).congr ?_⟩
  exact fun a ha => ⟨fun h hn => h.not_ge ((hi a ha).add_one_le (hj a ha) hn),
    fun h => (not_lt.mp h).trans_lt (lt_add_one _)⟩

theorem le (hf : LiftsOn f U) (hg : LiftsOn g U)
    (hi : ∀ a ∈ U, IntK (f a)) (hj : ∀ a ∈ U, IntK (g a)) :
    Patch U (fun a => f a ≤ g a) :=
  (lt hg hf hj hi).not.congr (fun _ _ => not_lt)

theorem eq (hf : LiftsOn f U) (hg : LiftsOn g U)
    (hi : ∀ a ∈ U, IntK (f a)) (hj : ∀ a ∈ U, IntK (g a)) :
    Patch U (fun a => f a = g a) :=
  ((le hf hg hi hj).and (le hg hf hj hi)).congr (fun _ _ => le_antisymm_iff.symm)

theorem le_const (hf : LiftsOn f U) (hi : ∀ a ∈ U, IntK (f a)) (c : K) :
    Patch U (fun a => f a ≤ c) :=
  (le hf (.const c.floor) hi (fun _ _ => .floor _)).congr (fun _ ha => (hi _ ha).le_floor_iff)

theorem const_le (c : K) (hf : LiftsOn f U) (hi : ∀ a ∈ U, IntK (f a)) :
    Patch U (fun a => c ≤ f a) :=
  (le_const (hf.neg) (fun _ ha => (hi _ ha).neg) (-c)).congr (fun _ _ => neg_le_neg_iff)

end Patch

end

/-! ## Lifting mesh data -/

section
variable [Request] [Design] [Block]

theorem lifts_pitch : Lifts pitch := by
  -- View division as multiplication by a constant to need no nonzero condition.
  unfold pitch
  simp only [div_eq_mul_inv]
  zread []

theorem lifts_spin : Lifts spin := by
  unfold spin
  simp only [div_eq_mul_inv]
  zread []

theorem lifts_vert : LiftsOn vert pitchZ.set := by
  have h : Patch pitchZ.set (fun k => 25*k < 14*pitchCount) :=
    .lt (by zread []) (.const _)
      (fun _ hk => .mul (intK_num _) (mem_pitchZ.mp hk).1)
      (fun _ _ => .mul (intK_num _) pitchCount_int)
  exact h.ite (.const _) (.const _)

theorem lifts_dy (e : ℝ) : LiftsOn dy (chanZ e).set :=
  LiftsOn.exp (by zread []) (fun _ hm => dy_OK hm)

theorem lifts_width (e : ℝ) : LiftsOn width (chanZ e).set := by
  unfold width
  zread [lifts_dy e]
  exact fun _ hm => (dy_pos hm).ne'

theorem patch_sat (e : ℝ) : Patch (chanZ e).set (fun m => satellite m = true) :=
  (Patch.le_const .id (fun _ hm => (mem_chanZ.mp hm).1)
    (last (2*Mem.satGap))).not.congr (fun _ _ => not_le.trans satellite_iff.symm)

theorem lifts_port (sat : Bool) (e : ℝ) :
    LiftsOn (fun p => port sat p.1 p.2) ((chanZ e).set ×ˢ pitchZ.set) := by
  cases sat
  · change LiftsOn (fun p : K × K => (width p.1, (0 : K), pitch p.2, vert p.2)) _
    zread [lifts_width e, lifts_pitch, lifts_vert]
    · exact fun _ h => h.1
    · exact fun _ h => h.2
  · change LiftsOn (fun p : K × K => (mon 1, (dy p.1)⁻¹, pitch p.2, vert p.2)) _
    zread [lifts_dy e, lifts_pitch, lifts_vert]
    · exact fun _ h => h.1
    · exact fun _ h => (dy_pos h.1).ne'
    · exact fun _ h => h.2

theorem lifts_repair_port (e : ℝ) :
    LiftsOn (fun p => port (satellite p.1) p.1 p.2) ((chanZ e).set ×ˢ pitchZ.set) := by
  refine ((patch_sat e).comp (.fst .id) (fun _ h => h.1)).glue ?_ ?_
  · refine ((lifts_port true e).mono (fun _ h => h.1)).congr ?_
    intro p hp
    beta_reduce
    rw [hp.2]
  · refine ((lifts_port false e).mono (fun _ h => h.1)).congr ?_
    intro p hp
    beta_reduce
    rw [Bool.eq_false_iff.mpr hp.2]

end

/-! ## Mesh measures -/

open Ultra

private def scaleRule (c : ℝ) (q : Rule ℝ) : Rule ℝ :=
  { q with weight := fun i => c * q.weight i }

private theorem scaleRule_signed (c : ℝ) (q : Rule ℝ) (hq : q.Signed) :
    (scaleRule c q).Signed := by
  rcases le_total 0 c with h | h <;> rcases hq with hq | hq
  · exact .inl fun _ hi => mul_nonneg h (hq _ hi)
  · exact .inr fun _ hi => mul_nonpos_of_nonneg_of_nonpos h (hq _ hi)
  · exact .inr fun _ hi => mul_nonpos_of_nonpos_of_nonneg h (hq _ hi)
  · exact .inl fun _ hi => mul_nonneg_of_nonpos_of_nonpos h (hq _ hi)

section

variable [Zoom]

theorem integral_scaleZ_k (c : K) (μ : MeasureZ K) (f : K → K) :
    integralZ (scaleZ c μ) f = c * integralZ μ f := by
  rw [integralZ_k, integralZ_k]
  rfl

theorem scaleZ_finite (c : K) (μ : MeasureZ K) [μ.Finite] : (scaleZ c μ).Finite := by
  obtain ⟨q, hq⟩ := μ.exists_samples
  obtain ⟨r, hr⟩ := exists_reads c
  refine ⟨μ.compact_set, scaleRule r q, ⟨?_, fun h => hq.valid.nodes h, ?_⟩, ?_⟩
  · exact hq.valid.signed.mono (scaleRule_signed _ _)
  · simpa only [scaleRule, Rule.mass, Finset.mul_sum] using hr.moderate.mul hq.valid.mass
  · intro f g h
    rw [integral_scaleZ_k]
    simpa only [scaleRule, Rule.eval, smul_eq_mul, Finset.mul_sum, mul_assoc] using
      hr.mul (hq.reads_k h)

theorem integral_scaleZ {B : Type} [AddCommGroup B] [Module K B]
    [Prices B] [Arcs B] [Cart B] (c : K) (μ : MeasureZ K) (f : K → B) :
    integralZ (scaleZ c μ) f = c • integralZ μ f := by
  apply Cart.coord.injective
  funext i
  rw [Cart.coord_integralZ, integral_scaleZ_k, map_smul, Pi.smul_apply, Cart.coord_integralZ]
  rfl

theorem floor_eq {n : K} (hn : IntK n) : n.floor = n :=
  le_antisymm (K.floor_le _) (hn.le_floor_iff.mpr le_rfl)

variable [IntegrationTheory]

theorem grid_mass {a b : K} (ha : IntK a) (hb : IntK b) (hle : a ≤ b + 1) :
    (gridBoxZ a b).mass = b + 1 - a := by
  rw [gridBoxZ_mass_k, floor_eq hb, floor_eq ha.neg,
    add_right_comm, ← sub_eq_add_neg, max_eq_right (sub_nonneg.mpr hle)]

theorem grid_mass_zero {n : K} (hn : IntK n) (hp : 0 ≤ n) : (gridBoxZ 0 (n-1)).mass = n := by
  rw [grid_mass .zero (hn.sub .one) (by rwa [sub_add_cancel]), sub_zero, sub_add_cancel]

private theorem scaled_mass {n : K} (hn : IntK n) (hp : 0 < n) :
    (scaleZ n⁻¹ (gridBoxZ 0 (n-1))).mass = 1 := by
  calc
    _ = n⁻¹ * (gridBoxZ 0 (n-1)).mass := integral_scaleZ_k _ _ _
    _ = 1 := by rw [grid_mass_zero hn hp.le, inv_mul_cancel₀ hp.ne']

end

section
variable [Request] [Design] [Block] [IntegrationTheory]

instance : pitchZ.Finite := scaleZ_finite _ (gridBoxZ ..)
instance : spinZ.Finite := scaleZ_finite _ (gridBoxZ ..)

@[simp] theorem pitchZ_mass : pitchZ.mass = 1 := scaled_mass pitchCount_int pitchCount_pos
@[simp] theorem spinZ_mass : spinZ.mass = 1 := scaled_mass turnPeriod_int turnPeriod_pos

theorem chanZ_mass {e : ℝ} (he : 0 ≤ e) : (chanZ e).mass = last e + 1 := by
  rw [chanZ, grid_mass .zero (last_int e) (add_nonneg (last_nonneg he) zero_le_one), sub_zero]

theorem chanZ_mass_exact {e : ℝ} (he : 0 ≤ e) : ExactPrice 0 (chanZ e).mass :=
  chanZ_mass he ▸ last_add_one_exact he

instance [GenericTheory] : pitchZ.Pos := pos_of_mass_nonneg (by simp)
instance [GenericTheory] : spinZ.Pos := pos_of_mass_nonneg (by simp)

end

/-! ## Trigonometric grid sums -/

variable [Zoom] {M k : K}

theorem int_small {x : K} (hi : IntK x) (h : |x| < 1) : x = 0 := by
  have hh {x : K} (hi : IntK x) (hx : x < 1) : x ≤ 0 :=
    not_lt.mp fun h₁ => hx.not_ge (zero_add (1:K) ▸ IntK.zero.add_one_le hi h₁)
  exact le_antisymm (hh hi (lt_of_abs_lt h))
    (neg_nonpos.mp <| hh hi.neg <| (neg_le_abs _).trans_lt h)

theorem step_sin_ne (hn : k ≠ 0) (hlt : |k| < M) : K.sin (K.pi * (k/M)) ≠ 0 := by
  rw [Ne, K.sin_eq_zero_iff_intK,
    mul_div_cancel_left₀ _ K.pi_pos.ne']
  intro hi
  have hp := lt_of_le_of_lt (abs_nonneg _) hlt
  refine div_ne_zero hn hp.ne' (int_small hi ?_)
  rwa [abs_div, abs_of_pos hp, div_lt_one hp]

variable [IntegrationTheory]

theorem grid_sin (hM : IntK M) (hk : IntK k) (hn : k ≠ 0) (hlt : |k| < M) (b : K) :
    (∫ᶻ x, K.sin (2*K.pi*k/M*x + b) ∂gridBoxZ 0 (M-1)) = 0 := by
  let u := 2*K.pi*k/M
  let θ := K.pi * (k/M)
  have hu : u = θ + θ := by unfold u θ; ring
  let f (x : K) := K.cos (u*x + b - θ)
  have hf (x) : f (x+1) - f x = (-2 * K.sin θ) * K.sin (u*x + b) := by
    have hs : u*(x+1) + b - θ = u*x + b + θ := by rw [hu]; ring
    unfold f
    rw [hs, K.cos_add, K.cos_sub]
    ring
  have hp := lt_of_le_of_lt (abs_nonneg _) hlt
  have eq := gridBoxZ_telescope (f := f) .zero hM hp.le (by unfold f; zread [])
  simp only [hf, integralZ_const_mul] at eq
  apply (mul_eq_zero.mp (eq.trans ?_)).resolve_left (mul_ne_zero (by norm_num) (step_sin_ne hn hlt))
  unfold f
  have : u*M = 2*K.pi*k := div_mul_cancel₀ _ hp.ne'
  rw [mul_zero, zero_add, this, add_sub_assoc, add_comm, mul_comm (2*K.pi),
    K.cos_add_int_mul_two_pi _ hk, sub_self]

theorem grid_cos (hM : IntK M) (hk : IntK k) (hn : k ≠ 0) (hlt : |k| < M) (b : K) :
    (∫ᶻ x, K.cos (2*K.pi*k/M*x + b) ∂gridBoxZ 0 (M-1)) = 0 := by
  simpa only [← add_assoc, K.sin_add_pi_div_two] using grid_sin hM hk hn hlt (b + K.pi/2)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Angle

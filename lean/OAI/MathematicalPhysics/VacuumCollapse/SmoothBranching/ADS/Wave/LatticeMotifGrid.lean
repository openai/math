module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.SiteSum
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.LatticeMotifScript
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Angle.Meshwork
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice

/-!
# The motif and slot grids

Reflecting synthesis. Geometry, rotations, folded radiation and intra-motif
averaging. We use these grids both to build a base layout and to assemble
corrections.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc

/-- Remove the constant harmonic. -/
def Motif.nc [Zoom] (f : KS2 → K) (x : KS2) : K :=
  f x - integralZ kProb2 f

variable [Request] [Design] [Block]

/-- A pitch patch for donating axis corrections. -/
def Angle.donor (k : K) : Bool :=
  decide (K.floor (0.61 * pitchCount) ≤ k ∧ k ≤ K.floor (0.63 * pitchCount))

namespace Motif
open Angle Script

theorem homePort_admits : homePort.Admits :=
  port_foundation (zero_chanZ (by price [])) zero_pitchZ

section
variable [Loom]

def copyMean (r : K) (f : Site → K) : K :=
  (∫ᶻ j, f (cell r j) ∂intraZ) / (2 * half)

def intraAvg (f : Site → KS2 → K) (r : K) (x : KS2) : K :=
  copyMean r (fun i => f i x)

/-- Intra-motif average, nonconstant part only. -/
def intraAvgNC (f : Site → KS2 → K) (r : K) (x : KS2) : K :=
  copyMean r (fun i => nc (f i) x)

/-! ## Sizes -/

theorem half_int : IntK half := Loom.N_div

theorem half_pos : 0 < half :=
  div_pos Loom.N_pos (mul_pos (by norm_num) Loom.R_pos)

theorem half_exact : ExactPrice (-Jj + c 65) half := by
  unfold half
  zprice [Loom.N_price, Loom.R_price]

theorem half_mul : 2 * half * Loom.R = Loom.N := by
  rw [mul_comm 2, mul_assoc]
  exact div_mul_cancel₀ _ (mul_pos (by norm_num) Loom.R_pos).ne'

theorem intra_int : IntK (2 * half) := .mul (intK_num _) half_int

theorem intra_pos : 0 < 2 * half := mul_pos (by norm_num) half_pos

theorem leg_int : IntK leg := .mul turnPeriod_int (.floor _)

theorem leg_exact : ExactPrice (-Jj + c 65 + c 62) leg := by
  have h : ExactPrice (-Jj + c 65 + c 62 + Jj/200) (mon (c 62) * half / turnPeriod) := by
    zprice [half_exact, turnPeriod_exact]
  unfold leg
  zprice [floor_exact h (by price []), turnPeriod_exact]

theorem leg_pos : 0 < leg := by
  refine lt_of_le_of_ne' (mul_nonneg turnPeriod_pos.le ?_) leg_exact.ne_zero
  exact IntK.zero.le_floor_iff.mpr (div_pos (mul_pos (mon_pos _) half_pos) turnPeriod_pos).le

theorem runLength_int : IntK (10 * leg) := .mul (intK_num _) leg_int

theorem runLength_pos : 0 < 10 * leg := mul_pos (by norm_num) leg_pos

section

variable {r j h : K}

theorem mem_copyZ : r ∈ copyZ.set ↔ IntK r ∧ 0 ≤ r ∧ r ≤ Loom.R - 1 :=
  mem_gridBoxZ_set_k

theorem mem_intraZ : j ∈ intraZ.set ↔ IntK j ∧ 0 ≤ j ∧ j ≤ 2 * half - 1 :=
  mem_gridBoxZ_set_k

theorem mem_runZ : h ∈ runZ.set ↔ IntK h ∧ 0 ≤ h ∧ h ≤ 10 * leg - 1 :=
  mem_gridBoxZ_set_k

theorem zero_copyZ : 0 ∈ copyZ.set := grid_zero Loom.R_int Loom.R_pos

theorem zero_intraZ : 0 ∈ intraZ.set := grid_zero intra_int intra_pos

theorem zero_runZ : 0 ∈ runZ.set := grid_zero runLength_int runLength_pos

variable [IntegrationTheory]

theorem copyZ_mass : copyZ.mass = Loom.R :=
  grid_mass_zero Loom.R_int Loom.R_pos.le

theorem intraZ_mass : intraZ.mass = 2 * half :=
  grid_mass_zero intra_int intra_pos.le

theorem runZ_mass : runZ.mass = 10 * leg :=
  grid_mass_zero runLength_int runLength_pos.le

end

/-! ## Marks -/

/-- Marked for use with channels at most `last e`. -/
def Selected [Script] (e : ℝ) (c : Room) (i : Site) : Prop :=
  room i = some c ∧ chan i ≤ last e

section

variable [Script] [ScriptOK]

namespace Selected

variable {e : ℝ} {c : Room} {i : Site}

theorem ne_zero (h : Selected e c i) : i ≠ 0 := by
  intro he
  simpa [he, ScriptOK.room_zero] using h.1

theorem copy_mem (h : Selected e c i) : copy i ∈ copyZ.set :=
  (ScriptOK.of_room _ _ h.1).1

theorem channel (h : Selected e c i) : chan i ∈ (chanZ e).set := by
  obtain ⟨h₁, h₂, -⟩ := mem_chanZ.mp (ScriptOK.of_room _ _ h.1).2.1
  exact mem_chanZ.mpr ⟨h₁, h₂, h.2⟩

theorem node_mem (h : Selected e c i) : node i ∈ pitchZ.set :=
  (ScriptOK.of_room _ _ h.1).2.2.1

theorem run_mem (h : Selected e c i) : run i ∈ runZ.set :=
  (ScriptOK.of_room _ _ h.1).2.2.2.1

private theorem data (h : Selected e c i) :
    hi i = lo i + 10 * leg - 1 ∧ scale i = leg ∧
    Script.port i = Angle.port (satellite (chan i)) (chan i) (node i) := by
  obtain ⟨hr, hm, hk, hu, hu'⟩ := ScriptOK.of_room _ _ h.1
  have hs := ScriptOK.slot c _ _ _ _ hr hm hk hu
  rw [hu'] at hs
  exact ⟨hs.2.1, hs.2.2.1, hs.2.2.2.1⟩

theorem hi_eq (h : Selected e c i) : hi i = lo i + 10 * leg - 1 := h.data.1

theorem scale_eq (h : Selected e c i) : scale i = leg := h.data.2.1

theorem port_eq (h : Selected e c i) :
    Script.port i = Angle.port (satellite (chan i)) (chan i) (node i) :=
  h.data.2.2

theorem inset_eq (h : Selected e c i) :
    inset i = min (run i) (10 * leg - 1 - run i) := by
  unfold inset
  rw [h.hi_eq]
  exact congrArg _ (by unfold run; ring)

end Selected

theorem slot_selected {e : ℝ} (he : e ≤ a₁) (c : Room) {r m k u : K}
    (hr : r ∈ copyZ.set) (hm : m ∈ (chanZ e).set)
    (hk : k ∈ pitchZ.set) (hu : u ∈ runZ.set) : Selected e c (slotSite c r m k u) := by
  obtain ⟨-, -, -, -, hc, hchan, -⟩ :=
    ScriptOK.slot c _ _ _ _ hr (chanZ_mono he hm) hk hu
  exact ⟨hc, hchan.trans_le (mem_chanZ.mp hm).2.2⟩

theorem selected_of_room {c : Room} {i : Site} (h : room i = some c) : Selected a₁ c i :=
  ⟨h, (mem_chanZ.mp (ScriptOK.of_room _ _ h).2.1).2.2⟩

end

omit [Loom] in
theorem roomCode_int (r : Option Room) : IntK (roomCode r) := by
  rcases r with _ | ⟨⟨⟩⟩
  · exact .neg .one
  · exact .zero
  · exact .one
  · exact intK_num _
  · exact intK_num _

omit [Loom] in
theorem roomCode_injective : Function.Injective roomCode := by
  let code : Option Room → ℤ
    | none => -1
    | some .first => 0
    | some .second => 1
    | some .round => 2
    | some .pay => 3
  have h (r) : roomCode r = (code r : K) := by
    rcases r with _ | ⟨⟨⟩⟩ <;> simp [code, roomCode]
  intro r r'
  rw [h, h, Int.cast_inj]
  rcases r with _ | ⟨⟨⟩⟩ <;> rcases r' with _ | ⟨⟨⟩⟩ <;> decide

theorem patch_room [Script] [ScriptOK] (r : Option Room) :
    Patch Set.univ (fun i => room i = r) :=
  (Patch.eq ScriptOK.lifts_room (.const (roomCode r)) (fun _ _ => roomCode_int _)
    (fun _ _ => roomCode_int _)).congr (fun _ _ => roomCode_injective.eq_iff)

theorem patch_selected [Script] [ScriptOK] (e : ℝ) (c : Room) :
    Patch Set.univ (Selected e c) :=
  (patch_room (some c)).and_then
    (Patch.le_const (ScriptOK.lifts_chan.mono (Set.subset_univ _))
      (fun i h => (mem_chanZ.mp (ScriptOK.of_room i _ h.2).2.1).1) (last e))

theorem run_intK [Script] [ScriptOK] (i : Site) : IntK (run i) :=
  i.int.sub (ScriptOK.lo_int _)

theorem lifts_run [Script] [ScriptOK] : Lifts run :=
  Site.lifts_val.sub ScriptOK.lifts_lo

theorem lifts_inset [Script] [ScriptOK] : Lifts inset :=
  lifts_run.min (ScriptOK.lifts_hi.sub Site.lifts_val)

/-! ## Grid facts -/

/-- Coordinate within a motif (ordinary sites). -/
def localCoord (i : Site) : K := i - (2*half*copy i + 1)

/-- Grid identities. The script-dependent laws use only `ScriptOK`, so the
grid can also be used to build or study the script. -/
class GridLaw : Prop where
  -- Coordinates
  cell_val {r j : K} : r ∈ copyZ.set → j ∈ intraZ.set →
    (cell r j : K) = 2*half*r + 1 + j
  cell_ne {r j : K} : r ∈ copyZ.set → j ∈ intraZ.set → cell r j ≠ 0
  copy_cell {r j : K} : r ∈ copyZ.set → j ∈ intraZ.set → copy (cell r j) = r
  local_cell {r j : K} : r ∈ copyZ.set → j ∈ intraZ.set → localCoord (cell r j) = j
  copy_mem {i : Site} : i ≠ 0 → copy i ∈ copyZ.set
  local_mem {i : Site} : i ≠ 0 → localCoord i ∈ intraZ.set
  cell_local {i : Site} : i ≠ 0 → cell (copy i) (localCoord i) = i
  slot_intra (c : Room) {m k u : K} :
    m ∈ (chanZ a₁).set → k ∈ pitchZ.set → u ∈ runZ.set →
    slotLeft m k c + u ∈ intraZ.set
  lifts_copy : Lifts copy
  lifts_cell : LiftsOn (fun p => cell p.1 p.2) (copyZ.set ×ˢ intraZ.set)
  lifts_slot (c : Room) : LiftsOn (fun p => slotSite c p.1 p.2.1 p.2.2.1 p.2.2.2)
    (copyZ.set ×ˢ (chanZ a₁).set ×ˢ pitchZ.set ×ˢ runZ.set)
  -- Sums
  site_sum {f : Site → K} : Lifts f →
    integralZ siteZ f = f 0 + ∫ᶻ r, (∫ᶻ j, f (cell r j) ∂intraZ) ∂copyZ
  slot_sum [Script] [ScriptOK] {e : ℝ} (c : Room) {r : K} {f : Site → K} :
    e ≤ a₁ → r ∈ copyZ.set → LiftsOn (fun j => f (cell r j)) intraZ.set →
    (∀ j ∈ intraZ.set, ¬ Selected e c (cell r j) → f (cell r j) = 0) →
    (∫ᶻ j, f (cell r j) ∂intraZ) =
      pitchCount * ∫ᶻ m, (∫ᶻ k, (∫ᶻ u, f (slotSite c r m k u) ∂runZ) ∂pitchZ) ∂chanZ e

  -- Donations and spins
  donor_node {k : K} : k ∈ pitchZ.set → donor k = true →
    vert k = 1 ∧ pitch k ∈ Set.Icc 0.59 0.65
  donor_patch : Patch pitchZ.set (fun k => donor k = true)
  donor_mass : (0.01 : K) ≤ ∫ᶻ k, (if donor k then 1 else 0) ∂pitchZ
  az_mem {n : K} : IntK n → azIndex n ∈ spinZ.set
  lifts_az : LiftsOn azIndex {n | IntK n}
  spin_az {n : K} : IntK n → ∃ z : K, IntK z ∧ spin (azIndex n) =
    turnStep * n + (2*K.pi)*z
  spin_sin : (∫ᶻ a, K.sin (spin a) ∂spinZ) = 0
  spin_cos : (∫ᶻ a, K.cos (spin a) ∂spinZ) = 0
  spin_sin_sq : (∫ᶻ a, (K.sin (spin a))^2 ∂spinZ) = 1/2
  spin_cos_sq : (∫ᶻ a, (K.cos (spin a))^2 ∂spinZ) = 1/2
  spin_sin_cos : (∫ᶻ a, K.sin (spin a) * K.cos (spin a) ∂spinZ) = 0
  /-- Each azimuthal index appears equally often on any integral number
  of legs of a slot. -/
  spin_sum (c : Room) {r m k a b : K} {f : K → K} :
    r ∈ copyZ.set → m ∈ (chanZ a₁).set → k ∈ pitchZ.set →
    IntK a → IntK b → 0 ≤ a → a ≤ b → b ≤ 10 →
    LiftsOn f spinZ.set →
    (∫ᶻ u, (if a*leg ≤ u ∧ u < b*leg then f (azIndex (slotSite c r m k u)) else 0) ∂runZ) =
      ((b-a)*leg) * integralZ spinZ f

  -- Taper
  relative {a s : K} {p : ℝ} : High 0 s → Price p s →
    ∃ w : K, Price p w ∧
      K.smoothTransition (a+s) = K.smoothTransition a * (1+w)
  taper_level {p : ℝ} : 0 < p →
    ∃ x : K, x ∈ Set.Icc 0 1 ∧ ExactPrice p (K.smoothTransition x)
  active_far [Script] [ScriptOK] {i : Site} : t i ≠ 0 →
    mon (-Jj + c 69) ≤ (i : K) ∧ mon (-Jj + c 69) ≤ Loom.N - i
  rise [Script] [ScriptOK] {i : Site} {e : ℝ} {c : Room} :
    Selected e c i → run i ≤ 4*leg →
    t i = K.smoothTransition (run i / leg - 1)
  plateau [Script] [ScriptOK] {i : Site} {e : ℝ} {c : Room} :
    Selected e c i → 2*leg ≤ run i → run i < 8*leg → t i = 1
  /-- The route parameter plays, and is stable even in relative terms. -/
  plays_t [Script] [ScriptOK] (i : Site) :
    ∃ g, Arc g ∧ PlaySamples (0.94 * Jj) (fun n => t (i.offset n)) g ∧
    (∀ x, g x ∈ Set.Icc 0 1) ∧
    ∀ x ∈ delta, ∃ w : K, Price (0.009 * Jj) w ∧ g x = t i * (1+w)

  -- Folding
  lifts_fold {f : KS2 → K} : Lifts f → Lifts (fold f)
  price_fold {f : KS2 → K} {p : ℝ} : Lifts f → Price p f → Price p (fold f)
  unfold_axial {f : KS2 → K} : KS2.Axial f → fold f = f
  fold_spin {f : KS2 → K} {a : K} : Lifts f → IntK a →
    fold (fun x => f (KS2.rotate (KS3.az (spin a))⁻¹ x)) = fold f
  fold_turn {f : KS2 → K} {n : K} : Lifts f → IntK n →
    fold (fun x => f (KS2.rotate (KS3.az (turnStep*n))⁻¹ x)) = fold f
  fold_nc {f : KS2 → K} : Lifts f → fold (nc f) = nc (fold f)

  -- Intra-motif averages
  lifts_intra {f : Site → KS2 → K} : Lifts (fun p : Site × KS2 => f p.1 p.2) →
    LiftsOn (fun p => intraAvg f p.1 p.2) (copyZ.set ×ˢ Set.univ)
  fold_intra {f : Site → KS2 → K} {r : K} :
    Lifts (fun p : Site × KS2 => f p.1 p.2) → r ∈ copyZ.set →
    fold (intraAvg f r) = intraAvg (fun i => fold (f i)) r
  nc_intra {f : Site → KS2 → K} {r : K} :
    Lifts (fun p : Site × KS2 => f p.1 p.2) → r ∈ copyZ.set →
    nc (intraAvg f r) = intraAvgNC f r
  price_nc {f g : KS2 → K} {p : ℝ} :
    Lifts f → Lifts g →
    (∃ b : K, ∀ x, Price p (f x - g x - b)) →
    Price p (nc f - nc g)

variable [GridLaw]

theorem slot_site_val (c : Room) {r m k u : K}
    (hr : r ∈ copyZ.set) (hm : m ∈ (chanZ a₁).set)
    (hk : k ∈ pitchZ.set) (hu : u ∈ runZ.set) :
    (slotSite c r m k u : K) = 2*half*r + 1 + (slotLeft m k c + u) :=
  GridLaw.cell_val hr (GridLaw.slot_intra c hm hk hu)

theorem lifts_local : Lifts localCoord :=
  Site.lifts_val.sub (((LiftsOn.const _).mul GridLaw.lifts_copy).add (.const _))

theorem exists_donor : ∃ k ∈ pitchZ.set, donor k = true := by
  by_contra! h
  have hm := GridLaw.donor_mass
  have hz : (∫ᶻ k, (if donor k then 1 else (0 : K)) ∂pitchZ) = 0 := by
    calc
      _ = ∫ᶻ _ : K, (0 : K) ∂pitchZ := by
        refine integralZ_congr ?_
        intro k hk
        exact ite_eq_right (h k hk)
      _ = 0 := by simp
  rw [hz] at hm
  norm_num at hm

theorem exists_marker [Script] [ScriptOK] :
    ∃ i : Site, i ≠ 0 ∧ t i = 1 ∧ (Script.port i).c ∈ Set.Icc 0.59 0.65 ∧
      (Script.port i).vert = 1 ∧ (Script.port i).ell = mon 1 ∧ (Script.port i).ts = 0 := by
  obtain ⟨k, hk, hd⟩ := exists_donor
  have hu : 2*leg ∈ runZ.set := by
    have hi : IntK (2*leg) := .mul (intK_num _) leg_int
    refine mem_runZ.mpr ⟨hi, mul_nonneg (by norm_num) leg_pos.le, ?_⟩
    apply le_sub_iff_add_le.mpr
    exact hi.add_one_le runLength_int (mul_lt_mul_of_pos_right (by norm_num) leg_pos)
  obtain ⟨hr, -, -, hp, hc, -⟩ :=
    ScriptOK.slot .first _ _ _ _ zero_copyZ (zero_chanZ (by price [])) hk hu
  have hs := selected_of_room hc
  refine ⟨_, hs.ne_zero, GridLaw.plateau hs hr.ge ?_, ?_⟩
  · exact hr.trans_lt (mul_lt_mul_of_pos_right (by norm_num) leg_pos)
  · rw [hp, ordinary_zero]
    obtain ⟨hv, hp⟩ := GridLaw.donor_node hk hd
    exact ⟨hp, hv, width_zero, rfl⟩

theorem playsAt_t [Script] [ScriptOK] (i : Site) :
    PlaysAt (0.94 * Jj) i t :=
  let ⟨_, ha, hs, _⟩ := GridLaw.plays_t i
  ⟨_, ha, hs⟩

end

theorem fold_add (f g : KS2 → K) : fold (f+g) = fold f + fold g := by
  funext x
  simp only [fold, Pi.add_apply, integralZ_add]

theorem fold_sub (f g : KS2 → K) : fold (f-g) = fold f - fold g := by
  funext x
  simp only [fold, Pi.sub_apply, integralZ_sub]

theorem fold_smul (c : K) (f : KS2 → K) : fold (c • f) = c • fold f := by
  funext x
  simp only [fold, Pi.smul_apply, integralZ_smul]

end Motif

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave

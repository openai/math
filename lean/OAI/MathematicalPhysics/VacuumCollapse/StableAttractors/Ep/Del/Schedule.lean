module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthSensePlannerSpec
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthDrives
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Del.Long
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdPacketBurstIndex
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCv
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdPacketBurstRosterDefs
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthClockAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthStd
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEvRW
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstPi
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstCLM
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price

/-!
# Scheduling P deliveries

Births are indexed by early launch epoch and origin key.
All keys in a narrow band can share the same aiming parameters.
Each band uses the early beam pair for one double and dedicated
pairs of late spots for the actuator dictionary. All keys in the band
will be superposed before printing.

We allocate pairs of drives (by band and planning column) to the late
spots. The two spots of each such pair get the same real coefficient.
`act` programs these on the drives, from samples and a frame estimate.
The sign for cancellation will be in the songs, not in the drives.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Del

set_option autoImplicit false

open scoped EvRW
open Fifth Packet

/-! ## Schedule -/

section
open scoped Price
variable [Epoch]

@[expose] public section

/-- One correction column per frame entry and one per sample coordinate. -/
abbrev Column := FIndex ⊕ Sense.Cell

/-- Which launch. -/
inductive Ply
  | early
  | late (j : Column)
deriving DecidableEq, Fintype

def Ply.tint : Ply → Tint
  | .early => .P
  | .late _ => .act

/-- Launch epoch corresponding to an early epoch. -/
def Ply.emit [Cur] : Ply → ℤ → ℤ
  | .early, i => i
  | .late _, i => i + 3*B

def Ply.pre [Cur] : Ply → ℤ → ℤ
  | .early, i => i
  | .late _, i => i - 3*B

@[simp] theorem Ply.pre_emit [Cur] (m : Ply) (i : ℤ) :
    m.pre (m.emit i) = i := by cases m <;> simp [emit, pre]

@[simp] theorem Ply.emit_pre [Cur] (m : Ply) (i : ℤ) :
    m.emit (m.pre i) = i := by cases m <;> simp [emit, pre]

/-- Absolute launch slice given an early epoch. -/
def Ply.launch [Cur] (p : Ply) (i : ℤ) : ℝ :=
  atSlice p.tint (p.emit i)

/-- Bands for the origins, to give aim pitch within factor 1.01. -/
abbrev Reel := Fin (⌊100 * Real.exp (κ * Δ)⌋₊ + 1)

/-- Used bands have normalized frequencies in `[ratio, ratio+.01]`. -/
def ratio (r : Reel) : ℝ := max 1 (r.val / 100 : ℝ)

def assign (f : ℝ) : Reel :=
  let n := ⌊100 * f⌋₊
  if h : n < _ then ⟨n, h⟩ else 0

variable [Cur]

/-- Band assigned to origin. -/
def reel (n : ℕ) : Reel :=
  assign ((birth (0, n)).L (birth (0, n)).early / K.val ^ Ep.p)

def lag (m : Ply) : ℝ := m.launch 0 - earlyTime 0

def pitch (r : Reel) (m : Ply) : ℝ :=
  K.val ^ p * Real.exp (-κ * lag m) * ratio r

end

def alloc (r : Reel) (j : Column) : ℕ := Encodable.encode (r, j)

/-- All bands can reuse the first early beam pair; late looms are dedicated. -/
public def loom (r : Reel) (m : Ply) (k : Fin 3) : Loom :=
  match m with
  | .early => .early 0
  | .late j => .late (alloc r j, k != 0)

def times : (Reel × Ply × Fin 3) ↪ Set.Ioo (-0.4 : ℝ) (-0.2) := by
  have : Infinite (Set.Ioo (-0.4 : ℝ) (-0.2)) := (Set.Ioo_infinite (by norm_num)).to_subtype
  exact (nonempty_embedding_nat _).some.trans (Infinite.natEmbedding _)

/-- Spot times in an allowed interval, all distinct. -/
public def timing (r : Reel) (m : Ply) (k : Fin 3) : ℝ := times (r, m, k)

@[expose] public section

variable [Cur]

/-- Aim shared within band; axial, with band pitch at launch. -/
def aim (r : Reel) (m : Ply) : Aim where
  tint := m.tint
  trip := false
  z := 0
  ξ := X.cons (-pitch r m) 0
  loom := loom r m
  u := timing r m
  uv := 0

/-- Aim assigned to a packet. -/
def target (n : ℕ) (m : Ply) : Aim := aim (reel n) m

end

theorem timing_time (r : Reel) (m : Ply) (k : Fin 3) :
    m.tint.ValidTime (timing r m k) := by
  suffices timing r m k ∈ Set.Ioo (-0.4) (-0.2) by cases m <;> exact this
  exact (times _).property

public theorem timing_ne {r r' : Reel} {m m' : Ply} {k k' : Fin 3}
    (h : (r, m, k) ≠ (r', m', k')) :
    timing r m k ≠ timing r' m' k' :=
  fun e => h (times.injective (Subtype.ext e))

public theorem loom_unique {r r' : Reel} {m m' : Ply} {k k' : Fin 3}
    (h : (loom r m k).sender = true) (he : loom r m k = loom r' m' k') :
    r = r' ∧ m = m' := by
  cases m with
  | early => cases h
  | late j =>
    cases m' with
    | early => cases he
    | late j' =>
      have e : alloc r j = alloc r' j' :=
        congrArg Prod.fst (Loom.late.inj he)
      obtain ⟨e₁, e₂⟩ := Prod.mk.inj (Encodable.encode_injective e)
      exact ⟨e₁, congrArg Ply.late e₂⟩

theorem ratio_pos (r : Reel) : 0 < ratio r :=
  zero_lt_one.trans_le (le_max_left ..)

section
variable [Cur]

public theorem launch_eq (m : Ply) (i : ℤ) :
    m.launch i = earlyTime i + lag m := by
  cases m <;>
    simp only [Ply.launch, atSlice, Ply.emit, mark_add, earlyTime, lag, zero_add, mark_zero] <;>
    abel

theorem pitch_pos (r : Reel) (m : Ply) : 0 < pitch r m :=
  mul_pos (mul_pos (Real.rpow_pos_of_pos K.pos _) (Real.exp_pos _)) (ratio_pos _)

theorem aim_L (r : Reel) (m : Ply) : (aim r m).L = pitch r m := neg_neg _

theorem aim_w (r : Reel) (m : Ply) : (aim r m).w = X.cons (-1) 0 := by
  change (- -pitch r m)⁻¹ • X.cons (-pitch r m) 0 = _
  apply X.ext_tail <;> simp [(pitch_pos r m).ne']

public theorem target_w (n : ℕ) (m : Ply) : (target n m).w = X.cons (-1) 0 :=
  aim_w ..

end

theorem assign_mem {f : ℝ} (h : f ∈ Set.Icc 1 (Real.exp (κ*Δ))) :
    f / ratio (assign f) ∈ Set.Icc (1 : ℝ) 1.01 := by
  have hr : ratio (assign f) = max 1 ((⌊100*f⌋₊ : ℝ) / 100) := by
    have he := Nat.lt_succ_of_le (Nat.floor_mono (mul_le_mul_of_nonneg_left h.2
      (by norm_num : (0 : ℝ) ≤ 100)))
    simp only [assign, dite_eq_left he, ratio]
  have hlo : 0 ≤ 100*f := by price only [h.1]
  rw [Set.mem_Icc, le_div_iff₀ (ratio_pos _), div_le_iff₀ (ratio_pos _), hr]
  constructor <;> price only [h.1, Nat.floor_le hlo, Nat.lt_floor_add_one (100*f)]

theorem mem_drives_alloc :
    Ev (∀ (r : Reel) (j : Column) (b : Bool), (alloc r j, b) ∈ drives) := by
  simp only [Ev.forall_finite, mem_drives]
  exact fun _ _ _ => spools_mem _

/-- Assumptions used to verify the schedule. -/
public class Schedule : Prop where
  list : Roster
  rate_eq : rates.κ = κ
  window : Ev (∀ b, printTime b ∈ Set.Ioo 0 (Δ-1))

namespace Schedule
variable [Schedule]

/-- Late delay divided by log K tends to the nominal delay. -/
public theorem lag_cv (j : Column) :
    Cv (lag (.late j) / Real.log K.val) (3*DB) := by
  have hc (b : Bool) : Cv (printTime b / Real.log K.val) 0 :=
    (cv_stdPart (window.mono fun h => Set.Ioo_subset_Icc_self (h b))).div_atTop K.log_tendsto
  have h := ((hc true).add ((cv_const (a := (3 : ℝ))).mul cv_delay_B)).sub (hc false)
  rw [zero_add, sub_zero] at h
  apply Cv.congr_ev h
  apply Ev.all
  intro _
  change _ + 3 * (mark B / _) - _ =
    (printTime true + mark (0 + 3*B) - (printTime false + mark 0)) / _
  rw [mark_zero, zero_add, mark_batch]
  push_cast
  unfold T
  ring

theorem pitch_mag (r : ℋ Reel) (m : Ply) : K.Mag m.tint.x (pitch r m) := by
  obtain ⟨r', hr⟩ := Ev.exists_const r
  evrw [hr]
  have hb := K.const_mag (ratio_pos r').ne'
  cases m with
  | early =>
    have h := (K.pow_mag p).mul hb
    rw [add_zero] at h
    refine h.congr (Ev.all ?_)
    intro _
    have : lag .early = 0 := sub_self _
    rw [pitch, this, mul_zero, Real.exp_zero, mul_one]
  | late j =>
    have hc : K.Mag (-κ * (3*DB)) (Real.exp (-κ * lag (.late j))) := by
      rw [K.mag_exp_cv_iff]
      apply Cv.congr_ev ((cv_const (a := -κ)).mul (lag_cv j))
      exact Ev.all (mul_div_assoc ..).symm
    have h := ((K.pow_mag p).mul hc).mul hb
    rwa [show p + -κ * (3 * DB) + 0 = p - 3*κ*DB by ring] at h

public theorem valid (r : ℋ Reel) (m : Ply) : Aim.Valid (aim r m) m.tint where
  tint := Ev.all rfl
  trip := Ev.all (fun e => Bool.noConfusion e)
  loom := by
    evt [mem_drives_alloc] with h
    intro k
    cases m with
    | early => exact ⟨early_mem_looms _, rfl⟩
    | late j => exact ⟨late_mem_looms.mpr (h _ _ _), rfl⟩
  pos := by evt []; rw [aim_L]; exact pitch_pos ..
  mag := (pitch_mag r m).congr (Ev.all (aim_L ..).symm)
  where_ := fun _ => Scale.Bd.zero
  dir := by
    simp only [aim_w]
    exact ⟨Ev.all (neg_lt_zero.mpr one_pos), K.const_mag (neg_ne_zero.mpr one_ne_zero),
      fun i => by simp only [X.cons_succ, Pi.zero_apply]; exact Scale.Bd.zero⟩
  time := Ev.all (fun k _ => timing_time ..)
  sep k k' _ _ hk := by
    obtain ⟨r', hr⟩ := Ev.exists_const r
    have h : timing r' m k - timing r' m k' ≠ 0 :=
      sub_ne_zero.mpr (timing_ne fun h => hk (congrArg (·.2.2) h))
    evrw [hr]
    exact (K.const_mag h).2
  distinct h := by
    cases m with
    | early => cases h
    | late j => exact Ev.all (fun e => Bool.noConfusion (congrArg Prod.snd (Loom.late.inj e)))
  box := Ev.all (fun _ _ => (norm_zero (E := X 2)).le.trans zero_le_one)

public theorem target_valid (n : ℋ ℕ) (m : Ply) :
    Aim.Valid (target n m) m.tint := valid (reel n) m

/-- Aim pitch tuned within factor 1.01 to the packet scale at launch. -/
public theorem freq {i : ℋ BID} (hi : Born i) (m : Ply) :
    Ev ((birth i).L (m.launch i.1) / (target i.2 m).L ∈ Set.Icc (1 : ℝ) 1.01) := by
  evt [hi, list.early, list.echo, (list.proper hi).freq] with hi he hshift h
  have h0 : birth (0, i.2) = (birth i).shift (mark (-i.1)) := by
    simpa only [BID.shift, add_neg_cancel] using hshift i hi (-i.1)
  have e (b : Birth) (t : ℝ) :
      (b.shift t).L (b.shift t).early = b.L b.early := by
    simp [Birth.L, Birth.shift, Birth.d, Wedge.depth]
  rw [target, aim_L, reel, h0, e, pitch,
    ← (birth i).L_mul_exp (birth i).early (m.launch i.1),
    launch_eq, ← he i hi, add_sub_cancel_left, rate_eq]
  rw [rate_eq] at h
  rw [← div_div, mul_div_mul_right _ _ (Real.exp_pos _).ne']
  exact assign_mem h

end Schedule

end

/-! ## Actuator program -/

variable [Epoch]

local notation "Signals" => (Sense.Pack × FVec)

/-- Play coefficient per column. -/
@[expose] public def amount [Cur] (j : Column) : Signals →L[ℝ] ℝ :=
  match j with
  | .inl k => (ContinuousLinearMap.proj k).comp (.snd ..)
  | .inr k => ((ContinuousLinearMap.proj k).comp planRead).comp (.fst ..)

def which [Cur] (k : Spout) : Option Column :=
  if k ∈ drives then (Encodable.decode (α := Reel × Column) k.1).map Prod.snd else none

/-- Column play or zero. -/
def play [Cur] : Option Column → Signals →L[ℝ] ℂ
  | some j => Complex.ofRealCLM.comp (amount j)
  | none => 0

/-- Actuator command matrix. For use at late launch,
on sample pair and estimated frame difference for the early launch epoch. -/
public def act [Cur] (k : Spout) : Signals →L[ℝ] ℂ := play (which k)

public theorem act_valid : Ev (∀ k ∉ drives, act k = 0) := by
  evt []
  intro k hk
  rw [act, which, ite_eq_right hk]
  rfl

public theorem act_bd [SamplePlan] (k : ℋ Spout) : K.Bd 1e5 (act k) := by
  apply Scale.Bd.of_clm
  intro x hx
  obtain ⟨j, hj⟩ := Ev.exists_const (which k)
  unfold act
  evrw [hj]
  cases j with
  | none => exact .zero
  | some j =>
    have h : K.Bd 1 (amount j x) := by
      cases j with
      | inl i => exact (hx.snd.coord i).mono zero_le_one
      | inr i => exact ((SamplePlan.read_bd.clm_apply hx.fst).coord i).mono (by norm_num)
    exact ((K.const_bd Complex.ofRealCLM).clm_apply h).mono (by norm_num)

/-- Each used drive gets the play for that column. -/
public theorem act_used (n : ℋ ℕ) (j : Column) (k : ℋ Spout)
    (hk : Ev (∃ s ∈ (target n (.late j)).slots, (target n (.late j)).loom s = .late k)) :
    Ev (k ∈ drives ∧ ∀ x, act k x = Complex.ofReal (amount j x)) := by
  evt [hk, mem_drives_alloc] with hk h
  obtain ⟨s, _, hs⟩ := hk
  have e : (alloc (reel n) j, s != 0) = k := Loom.late.inj hs
  rw [← e]
  refine ⟨h .., fun x => ?_⟩
  rw [act, which, ite_eq_left (h ..)]
  simp only [alloc, Encodable.encodek]
  rfl

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Del

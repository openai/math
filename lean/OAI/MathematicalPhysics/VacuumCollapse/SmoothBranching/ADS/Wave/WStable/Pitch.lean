module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable.Music

/-!
# Testing the amplitude by coefficients

We can reason about the real Tune space of high dimension via the zoom
oscillator, with no dimension factor in energy estimates. The Fock
criterion for rendering also works for the *cutoff* Tune space: to show
a raw vector `v` represents a desired oscillator it suffices to test all
coefficients at the retained frequencies, as long as the others vanish
for that oscillator.

Here:
* exact tests and pairing identities;
* rendering families into the real Tune space.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable

set_option autoImplicit false

@[expose] public section
noncomputable section

section

open scoped InnerProductSpace ComplexConjugate
open scoped FastInstances FastInstances.Normed FastInstances.Euclidean

variable [Request] [Design]

namespace Tune

variable [Moment]

def pitch (v : Tune) (j : GMode) : ℂ :=
  if h : (j.freq : ℝ) ≤ mid then v ⟨(.neg, j), h⟩ else 0

/-- Finite-band mode set, suppressing sign. -/
def keysHere : Finset GMode :=
  Finset.univ.image (fun i : Cal => i.tone.2)

theorem mem_keysHere (j : GMode) :
    j ∈ keysHere ↔ (j.freq : ℝ) ≤ mid := by
  rw [keysHere, Finset.mem_image]
  refine ⟨?_, fun h => ⟨⟨(.neg, j), h⟩, Finset.mem_univ _, rfl⟩⟩
  rintro ⟨i, -, rfl⟩
  exact i.le

def half (x y : Tune) : ℝ :=
  2⁻¹ * (⟪x, y⟫_ℂ).re

theorem half_comm (x y : Tune) : half x y = half y x := by
  unfold half
  rw [← inner_conj_symm x y, Complex.conj_re]

theorem data_pitch (v : Tune) :
    (data v).1 = ∑ j ∈ keysHere, pitch v j • j.fock := by
  induction v using induction with
  | zero =>
    rw [map_zero, Prod.fst_zero]
    simp [pitch]
  | add x y hx hy =>
    rw [map_add, Prod.fst_add, hx, hy, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    simp only [pitch, dite_eq_left ((mem_keysHere _).mp hj), ← add_smul]
    rfl
  | smul z x hx =>
    rw [map_smul, Prod.smul_fst, hx, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    simp only [pitch, dite_eq_left ((mem_keysHere _).mp hj), smul_smul]
    rfl
  | one i =>
    rcases i with ⟨⟨s, i⟩, hi⟩
    change (i.freq : ℝ) ≤ mid at hi
    rw [data_one, Finset.sum_eq_single_of_mem i ((mem_keysHere _).mpr hi),
      pitch, dite_eq_left hi, one_apply]
    · cases s <;> simp [Tone.data, Cal.ext_iff]
    · intro j hj h
      rw [pitch, dite_eq_left ((mem_keysHere _).mp hj), one_apply,
        ite_eq_right (fun e => h (congrArg (fun c : Cal => c.tone.2) e)), zero_smul]

theorem pitch_cut (q : ℝ) (v : Tune) (j : GMode) :
    pitch (cut q v) j = if (j.freq : ℝ) ≤ q then pitch v j else 0 := by
  by_cases h : (j.freq : ℝ) ≤ mid
  · rw [pitch, dite_eq_left h, cut_apply, pitch, dite_eq_left h]; rfl
  · rw [pitch, dite_eq_right h, pitch, dite_eq_right h, ite_self]

/-- Make real amplitudes from an unrestricted forward-mode sequence. -/
def play (f : GMode → ℂ) : Tune :=
  WithLp.toLp 2 fun i => match i.tone with
    | (.neg, j) => f j
    | (.pos, j) => conj (f j)

theorem real_play (f : GMode → ℂ) : real (play f) := by
  unfold real
  ext ⟨⟨s,j⟩,_⟩
  cases s
  · rfl
  · exact starRingEnd_self_apply _

theorem pitch_play (f : GMode → ℂ) (j : GMode) :
    pitch (play f) j = if (j.freq : ℝ) ≤ mid then f j else 0 := by
  unfold pitch
  split <;> rfl

def drum (j : GMode) (z : ℂ) : Tune :=
  if h : (j.freq : ℝ) ≤ mid then
    z • one ⟨(.neg, j), h⟩ + conj z • one ⟨(.pos, j), h⟩
  else 0

theorem real_drum (j : GMode) (z : ℂ) : real (drum j z) := by
  rw [real, drum]; split
  · rw [map_add, rev_smul, rev_smul, rev_one, rev_one, starRingEnd_self_apply, add_comm]
    rfl
  · exact map_zero _

theorem data_drum {j : GMode} (h : (j.freq : ℝ) ≤ mid) (z : ℂ) :
    (data (drum j z)).1 = z • j.fock := by
  simp [drum, h, data_one, Tone.data]

theorem tight_inner {v : Tune} (hv : real v) (j : GMode) (z : ℂ) :
    (⟪drum j z, v⟫_ℂ).re = 2 * (conj z * pitch v j).re := by
  rw [drum, pitch]; split
  · rename_i h
    have e : v ⟨(.pos, j), h⟩ = conj (v ⟨(.neg, j), h⟩) :=
      congrArg (fun x : Tune => x ⟨(.pos, j), h⟩) hv.symm
    rw [inner_add_left, inner_smul_left, inner_smul_left, inner_one_left, inner_one_left,
      e, ← map_mul, Complex.add_re, Complex.conj_re, two_mul]
  · rw [inner_zero_left, mul_zero, Complex.zero_re, mul_zero]

end Tune

open Ultra ZoomCalc Pack Tune

variable [Block]
variable {x : WallOsc} {v : BTune} {k : KMode} {j : Hy GMode}

def Keeps (R : Hy ℝ) (x : WallOsc) : Prop :=
  ∀ ⦃k : KMode⦄ ⦃j : Hy GMode⦄, Reads k j → KMode.coeff x k ≠ 0 → Ev ((j.freq : ℝ) ≤ R)

section

variable [OscAPI] [ModeTheory]

theorem keeps_of_band {R : Hy ℝ} {p : ℝ} (hx : Band p x) (hp : 0 ≤ p)
    {r : K} (hR : Reads r R) (hr : 0 < r) (hr' : ¬ Price (-2*p) r) : Keeps R x :=
  fun _k _j hj hc =>
    ((KMode.reads_freq hj).ev_lt hR (lt_of_not_ge fun g =>
      hr' (((KMode.seqBand_coeff hp hx).support _ hc).of_le hr.le g))).mono le_of_lt

theorem Keeps.step {p : ℝ} (hx : Band p x) (hp : 0 ≤ p) (q : ℝ) (h : -q < -2*p) :
    Keeps (stepR (-q)) x :=
  keeps_of_band hx hp (.mon _) (mon_pos _) (mt price_mon_iff.mp h.not_ge)

end

theorem mid_step [UIdx] : mid = stepR (-height) := by
  rw [mid, M, ← Real.rpow_mul d_pos.le, mul_neg, stepR_eq]; rfl

theorem reads_mid : Reads (mon (-height)) mid := by
  simp only [mid_step]
  exact Reads.mon _

theorem reads_low : Reads (mon (-(c 175 : ℝ))) low := by
  have h [UIdx] : low = stepR (-(c 175 : ℝ)) := by rw [low, stepR_eq]; rfl
  simp only [h]
  exact Reads.mon _

theorem reads_of_finite_key (hj : Ev ((j.freq : ℝ) ≤ mid)) :
    ∃ k : KMode, Reads k j :=
  KMode.exists_reads_iff.mpr <|
    reads_mid.moderate.of_bound (.of_le (.of_forall (Nat.cast_nonneg _)) hj)

/-- Read the frequencies that are actually retained. -/
def ReadsPitch (x : WallOsc) (v : BTune) : Prop :=
  ∀ ⦃k : KMode⦄ ⦃j : Hy GMode⦄, Reads k j → Ev ((j.freq : ℝ) ≤ mid) →
    Reads (KMode.coeff x k) (pitch v j)

variable [OscAPI] [ModeTheory] [FockTheory]

namespace Sings

theorem of_pitch (hp : Pos x) (keep : Keeps mid x)
    (hr : Ev (Tune.real v)) (h : ReadsPitch x v) : Sings x v where
  real := hr
  lift := by
    obtain ⟨_,hc⟩ := KMode.exists_seqBand_coeff hp.1
    rw [← KMode.synth_coeff hp]
    simp only [data_pitch]
    refine KMode.rapLift_synth hc (fun k j hj hn => ?_) (fun j hj => ?_) (fun k j hj hmem => ?_)
    · exact (keep hj hn).mono (mem_keysHere _).mpr
    · exact KMode.exists_reads_iff.mp <| reads_of_finite_key (hj.mono (mem_keysHere _).mp)
    · exact h hj (hmem.mono (mem_keysHere _).mp)

variable [SchAPI] [BridgeTheory]

omit [FockTheory] in
theorem reads_pitch (hx : Sings x v) (hj : Reads k j) :
    Reads (KMode.coeff x k) (pitch v j) :=
  (KMode.reads_coeff hx.soft hx.lift hj).congr (.of_forall (data_coeff _ _))

omit [FockTheory] in
theorem keeps_mid (hx : Sings x v) : Keeps mid x := by
  intro k j hj hne
  by_contra h
  apply hne
  exact (hx.reads_pitch hj).eq Reads.zero ((ev_not.mpr h).mono fun e => dite_eq_right e)

theorem cut {R : Hy ℝ} (hx : Sings x v) (hk : Keeps R x) :
    Sings x (Tune.cut R v) := by
  refine of_pitch hx.pos hx.keeps_mid (hx.real.mono fun h => h.cut _) ?_
  intro k j hj _
  by_cases h : Ev ((j.freq : ℝ) ≤ R)
  · refine (hx.reads_pitch hj).congr ?_
    filter_upwards [h] with _ h
    rw [pitch_cut, ite_eq_left h]
  · rw [not_not.mp (mt (hk hj) h)]
    refine Reads.zero.congr ?_
    filter_upwards [ev_not.mpr h] with _ h
    rw [pitch_cut, ite_eq_right h]

end Sings

/-- Play a whole family in the retained modes. -/
theorem play_lift {α R : Type} [Reps α R] {U : Set α} {f : α → WallOsc} {p : ℝ}
    (hl : LiftsOn (Function.uncurry f) (U ×ˢ Set.univ))
    (hp : ∀ a ∈ U, Pos (f a))
    (hb : ∀ a ∈ U, Band p (f a))
    (hk : ∀ a ∈ U, Keeps mid (f a)) :
    ∃ F : Family (R → Tune), (∀ [UIdx] (t : R), Tune.real (F t)) ∧
      ∀ ⦃a⦄, a ∈ U → ∀ ⦃t : Hy R⦄, Reads a t → Sings (f a) (F t) := by
  obtain ⟨b,hb⟩ := KMode.liftsOn_coeff hl hb
  refine ⟨fun t => play (fun j => b (t,j)), fun _ => real_play _, ?_⟩
  intro a ha t ht
  refine .of_pitch (hp _ ha) (hk _ ha) (.of_forall (real_play _)) ?_
  intro k j hj h
  refine (hb ⟨ha,Set.mem_univ _⟩ (ht.pair hj)).congr ?_
  filter_upwards [h] with _ h
  rw [pitch_play, ite_eq_left h]

omit [FockTheory] in
theorem sings_drum {z : KC} {Z : Hy ℂ} (hz : Reads z Z)
    (hj : Reads k j) (h : Ev ((j.freq : ℝ) ≤ mid)) :
    Sings (z • k.fock) (drum j Z) where
  real := .of_forall (real_drum _ _)
  lift := by
    refine ((KMode.rapLift_fock hj).smul hz).congr ?_
    filter_upwards [h] with _ h
    rw [data_drum h]

theorem Sings.of_pair (hp : Pos x) (keep : Keeps mid x) (hr : Ev (Tune.real v))
    (h : ∀ ⦃k : KMode⦄ ⦃j : Hy GMode⦄, Reads k j → Ev ((j.freq : ℝ) ≤ mid) →
      Reads (kip2 ((1 : KC) • k.fock) x).re (half (drum j 1) v) ∧
      Reads (kip2 (KC.I • k.fock) x).re (half (drum j Complex.I) v)) :
    Sings x v := by
  refine .of_pitch hp keep hr ?_
  intro k j hj h'
  obtain ⟨a,b⟩ := h hj h'
  rw [one_smul] at a
  refine ⟨a.congr ?_, ?_⟩
  · filter_upwards [hr] with _ hr
    rw [half, tight_inner hr, map_one, one_mul, inv_mul_cancel_left₀ two_ne_zero]
  · simp [kip2_smul_left] at b
    refine b.congr ?_
    filter_upwards [hr] with _ hr
    simp [half, tight_inner hr]

omit [ModeTheory] [FockTheory] in
theorem Sings.half [SchAPI] [BridgeTheory] {y : WallOsc} {u : BTune}
    (hx : Sings x v) (hy : Sings y u) :
    Reads (kip2 x y).re (Tune.half v u) := by
  have r := ((Reads.ofNat 2).inv two_ne_zero).mul (hx.ip hy)
  rwa [inv_mul_cancel_left₀ two_ne_zero] at r

end

open Ultra ZoomCalc Pack Tune
variable [Request] [Design] [Block] {x : WallOsc} {v : BTune}
variable [SchAPI] [OscAPI] [BridgeTheory] [RotateTheory]

private theorem Sings.invertAux (hx : Sings x v) :
    Sings (kRotate (phaseRot (-(K.pi/2))) x) (inv v) where
  real := hx.real.mono Tune.real.inv
  lift := by
    rw [hx.soft.kRotate_eq_fourierZ]
    simp only [strike_inv]
    exact BridgeTheory.rapLift_sft hx.lift hx.soft

theorem Sings.invert (hx : Sings x v) :
    Sings (winvert x) (inv v) := by
  let y := kRotate (phaseRot (-(K.pi/2))) x
  have hy : Sings y (inv v) := hx.invertAux
  have e : kRotate (phaseRot (-(K.pi/2))) y = x :=
    (by simpa only [Tune.inv_inv] using hy.invertAux : Sings _ v).uniq hx
  rw [winvert, kJump_eq, twRot_eq_phaseRot, ← e, ← hy.soft.kRotate_phaseRot_add,
    add_neg_cancel, show phaseRot 0 = (id : Zond → Zond) from funext phaseRot_zero,
    hy.soft.kRotate_id]
  exact hy

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable

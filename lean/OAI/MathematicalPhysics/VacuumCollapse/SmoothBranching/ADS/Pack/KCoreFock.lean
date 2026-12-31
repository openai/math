module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WavePackKCoreJump
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.KCoreMode

/-!
# Fock basis of the wall oscillator

In ADS, the positive-frequency wall oscillator has charge condition
`chiral`. In a circular frame, charge is diagonal, so only a sublattice
of the oscillator modes is required, with index type `KMode`.

* `KMode.coeff`, `KMode.synth`: transform between positive-frequency
  packets and sequences on these labels.
* `KMode.SeqBand`: liftable sequence with the appropriate support.
* `KMode.fock` vs `GMode.fock`: As usual, statements in K are exact,
  but the compatibility on representatives allows transfer in both
  directions.
* `FockTheory` is the contract for this charge-specific part and
  interaction with representatives, as opposed to the generic
  `ModeTheory`.

In particular we can render a packet with honest finite-mode raw
representatives using the support information on its coefficients.
We do not need limits of arbitrary frequency cutoffs or interchanges
with infinite series for such packets.

We also include the `RawTheory` contract for the raw phase-space
compatibility, e.g., for Wigner transforms and oscillator rotations.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped FastAdd ComplexConjugate

section
open Ultra ZoomCalc Matrix

variable [Zoom]

/-- Charge in circular frame: left degree minus right degree. -/
def kCharge (m : Sp) : K := m 0 + m 1 - m 2 - m 3

/-- Circular-frame mode. -/
def kCircular (m : Sp) : WallOsc := kMode Grav.fockBasis m

/-- Mode index for the charge-4 oscillator. -/
@[ext]
structure KMode where
  occupation : Sp
  index : ModeIndex occupation
  charge : kCharge occupation = 4

def KMode.freq (k : KMode) : K := k.occupation 2 + k.occupation 3 + 3

def KMode.fock (k : KMode) : WallOsc := kCircular k.occupation

theorem ModeReads.charge {m : Sp} {j : Hy (Fin 4 → ℕ)} (h : ModeReads m j) :
    Reads (kCharge m) (↑(Grav.charge j)) := by
  simp only [Grav.charge, Int.cast_sub, Int.cast_add, Int.cast_natCast]
  exact (((h 0).add (h 1)).sub (h 2)).sub (h 3)

theorem ModeReads.charge_iff {m : Sp} {j : Hy (Fin 4 → ℕ)} (h : ModeReads m j) :
    kCharge m = 4 ↔ Ev (Grav.charge j = 4) :=
  h.charge.eq_int_iff (by rw [Int.cast_ofNat]; exact .ofNat 4)

namespace KMode

theorem deg_occupation (k : KMode) : kDeg k.occupation = 2*k.freq - 2 := by
  have h := k.charge
  unfold kCharge at h
  rw [kDeg, Fin.sum_univ_four, freq]
  linear_combination h

theorem freq_eq (k : KMode) : k.freq = kDeg k.occupation / 2 + 1 := by
  rw [deg_occupation]
  ring

theorem three_le_freq (k : KMode) : 3 ≤ k.freq :=
  le_add_of_nonneg_left (add_nonneg (k.index.nonneg 2) (k.index.nonneg 3))

theorem int_freq (k : KMode) : IntK k.freq :=
  ((k.index.int 2).add (k.index.int 3)).add (.natCast 3)

theorem price_freq_iff (k : KMode) {p : ℝ} : Price p k.freq ↔ Price p k.occupation := by
  have h := k.three_le_freq
  rw [← k.index.price_deg_iff]
  constructor
  · intro hp
    refine (hp.add hp).of_le k.index.deg_nonneg ?_
    rw [deg_occupation, two_mul]
    exact sub_le_self _ zero_le_two
  · intro hp
    apply hp.of_le (le_trans (by norm_num) h)
    rw [deg_occupation]
    linarith

def ofGMode (j : GMode) : KMode where
  occupation i := j.occupation i
  index := .nat _
  charge := (ModeReads.nat j.occupation).charge_iff.mpr (.of_forall j.charge_occupation)

/-! ## Representatives -/

instance : Reps KMode GMode where
  Reads k j := ModeReads k.occupation j.occupation
  exists_reads k := by
    obtain ⟨i,hi⟩ := k.index.exists_modeReads
    obtain ⟨j,hj⟩ := ev_exists.mp
      ((hi.charge_iff.mp k.charge).mono GMode.exists_occupation)
    exact ⟨j,hi.congr (hj.mono Eq.symm)⟩
  unique h g := KMode.ext (h.uniq g)
  congr h e := h.congr (e.mono (congrArg GMode.occupation))

theorem reads_ofGMode (j : GMode) : Reads (ofGMode j) j :=
  ModeReads.nat j.occupation

theorem reads_occupation {k : KMode} {j : Hy GMode} (h : Reads k j) :
    ModeReads k.occupation j.occupation := h

theorem reads_freq {k : KMode} {j : Hy GMode} (h : Reads k j) : Reads k.freq (↑j.freq) := by
  rw [freq_eq]
  refine (((reads_occupation h).deg.div (.ofNat 2) two_ne_zero).add .one).congr ?_
  apply Filter.Eventually.of_forall
  intro _
  rw [GMode.deg_occupation, GMode.freq]
  push_cast
  ring

theorem eq_iff {k l : KMode} {i j : Hy GMode} (h : Reads k i) (g : Reads l j) :
    k = l ↔ Ev (i = j) := by
  rw [KMode.ext_iff, (reads_occupation h).eq_iff (reads_occupation g)]
  simp only [GMode.injective_occupation.eq_iff]

theorem exists_reads_iff {j : Hy GMode} :
    (∃ k : KMode, Reads k j) ↔ Moderate ↑j.freq := by
  refine ⟨fun ⟨_, h⟩ => (reads_freq h).moderate, fun h => ?_⟩
  have h' : Moderate ↑(Osc.deg j.occupation) :=
    ((h.add h).sub (.const 2)).congr (.of_forall (by
      intro _
      rw [GMode.deg_occupation, GMode.freq]
      push_cast
      ring))
  obtain ⟨m, hm⟩ := exists_modeReads_iff.mpr h'
  exact ⟨⟨m, hm.index, hm.charge_iff.mpr (.of_forall j.charge_occupation)⟩, hm⟩

theorem lifts_occupation : Lifts occupation :=
  ⟨fun j i => j.occupation i, fun _ _ _ h => reads_occupation h⟩

theorem lifts_freq : Lifts freq :=
  ⟨fun j => j.freq, fun _ _ _ h => reads_freq h⟩

/-! ## Sequence space -/

structure SeqBand (p : ℝ) (c : KMode → KC) : Prop where
  lifts : Lifts c
  support (k) : c k ≠ 0 → Price (-2*p) k.freq

open Classical in
def extend (c : KMode → KC) (m : Sp) : KC :=
  if h : ModeIndex m ∧ kCharge m = 4 then c ⟨m,h.1,h.2⟩ else 0

@[simp] theorem extend_occupation (c : KMode → KC) (k : KMode) :
    extend c k.occupation = c k :=
  dite_eq_left ⟨k.index, k.charge⟩

theorem valid_extend {c : KMode → KC} {m} (h : extend c m ≠ 0) :
    ModeIndex m ∧ kCharge m = 4 := by
  by_contra g
  exact h (dite_eq_right g)

def extendRaw (c : GMode → ℂ) (i : Fin 4 → ℕ) : ℂ :=
  if h : Grav.charge i = 4 then c (GMode.exists_occupation h).choose else 0

omit [Zoom] in
@[simp] theorem extendRaw_occupation (c : GMode → ℂ) (j : GMode) :
    extendRaw c j.occupation = c j := by
  rw [extendRaw, dite_eq_left j.charge_occupation,
    GMode.injective_occupation (GMode.exists_occupation j.charge_occupation).choose_spec]

theorem reads_extend {c : KMode → KC} {d : Hy (GMode → ℂ)}
    (hc : ModelsOn c d Set.univ)
    {m} {i : Hy (Fin 4 → ℕ)} (hi : ModeReads m i) :
    Reads (extend c m) (extendRaw d i) := by
  by_cases h : kCharge m = 4
  · let k : KMode := ⟨m, hi.index, h⟩
    obtain ⟨j,hj⟩ := exists_reads k
    rw [show m = k.occupation from rfl, extend_occupation]
    exact (hc (Set.mem_univ _) hj).congr (((hi.eq_iff (reads_occupation hj)).mp rfl).mono
      fun e => by rw [e, extendRaw_occupation])
  · rw [extend, dite_eq_right (fun g => h g.2)]
    exact Reads.zero.congr ((ev_not.mpr (mt hi.charge_iff.mpr h)).mono
      fun g => by rw [extendRaw, dite_eq_right g])

theorem liftsOn_extend {α R : Type} [Reps α R] {s : Set α} {c : α → KMode → KC}
    (hc : LiftsOn (Function.uncurry c) (s ×ˢ Set.univ)) :
    LiftsOn (Function.uncurry (fun t ↦ extend (c t))) (s ×ˢ gridZ.set) := by
  obtain ⟨d, hd⟩ := hc
  refine liftsOn_grid_of_mode (g := fun y => extendRaw (fun j => d (y,j))) ?_ ?_
  · intro a ha y hy m i hi
    exact reads_extend (fun _ hk _ hj => hd ⟨ha,hk⟩ (hy.pair hj)) hi
  · intro a _ m _ h
    exact dite_eq_right (fun g => h g.1)

theorem lifts_extend {c} (hc : Lifts c) : LiftsOn (extend c) gridZ.set := by
  have h : LiftsOn (Function.uncurry (fun _ : K => c)) (Set.univ ×ˢ Set.univ) :=
    hc.comp (.snd .id) (fun _ h => h.2)
  exact (liftsOn_extend h).comp ((LiftsOn.const 0).pair .id) (fun _ h => ⟨Set.mem_univ _,h⟩)

theorem SeqBand.modeBand {p c} (hc : SeqBand p c) :
    ModeBand p (extend c) where
  lifts := lifts_extend hc.lifts
  valid _ h := (valid_extend h).1
  support m h :=
    let k : KMode := ⟨m, (valid_extend h).1, (valid_extend h).2⟩
    k.price_freq_iff.mp (hc.support k (by rw [← extend_occupation c k]; exact h))

theorem seqBand_restrict {p c} (hc : ModeBand p c) :
    SeqBand p (fun k => c k.occupation) where
  lifts := hc.lifts.comp lifts_occupation (fun k _ => k.index.cartInt)
  support k h := k.price_freq_iff.mpr (hc.support _ h)

/-! ## Transform -/

def coeff (x : WallOsc) (k : KMode) : KC := kip2 k.fock x

def synth (c : KMode → KC) : WallOsc := kSynth Grav.fockBasis (extend c)

theorem coeff_eq (x : WallOsc) (k : KMode) :
    coeff x k = kCoeff Grav.fockBasis x k.occupation := rfl

end KMode

end

section
open Ultra ZoomCalc

/-! ## Charge condition -/

/-- Charge-specific part of the mode correspondence. -/
class FockTheory : Prop where
  kCircular_phase : ∀ [Zoom] m θ z, kCircular m (KSpin.phase θ z) =
    KC.phase (-(kCharge m) * θ) * kCircular m z

  chiral_iff : ∀ [Zoom] {x : WallOsc}, SoftZ x →
    (chiral x ↔ ∀ m, kCoeff Grav.fockBasis x m ≠ 0 → kCharge m = 4)

  rapLift_proj : ∀ [Zoom] {x : WallOsc} {g : Hy GravOsc}, Pos x → RapLift x g →
    RapLift x (Grav.proj g)

  pos_of_state : ∀ [Zoom] {x : WallOsc} {g : Hy GravOsc}, SoftZ x → RapLift x g →
    Ev (Grav.State g) → Pos x

  rapLift_iff_coeff : ∀ [Zoom] {x : WallOsc} {g : Hy GravOsc}, Pos x →
    TameRap g → Ev (Grav.State g) →
    (RapLift x g ↔ ModelsOn (KMode.coeff x) (GMode.coeff g) Set.univ)

export FockTheory (kCircular_phase chiral_iff rapLift_proj pos_of_state rapLift_iff_coeff)

namespace KMode

variable [Zoom]
variable {p : ℝ} {x y : WallOsc} {c : KMode → KC}

theorem chiral_fock [FockTheory] (k : KMode) : chiral k.fock := by
  intro θ z
  rw [fock, kCircular_phase, k.charge]

theorem extend_coeff [FockTheory] (hx : Pos x) : extend (coeff x) = kCoeff Grav.fockBasis x := by
  funext m
  unfold extend
  split
  · rfl
  · rename_i hm
    exact (by_contra fun h =>
      hm ⟨valid_kCoeff _ _ _ h, (chiral_iff hx.1).mp hx.2 m h⟩).symm

variable [ModeTheory] [OscAPI]
open Grav (unitary_fockBasis)

theorem lifts_fock : Lifts (Function.uncurry fock) :=
  (liftsOn_kMode unitary_fockBasis).comp
    ((lifts_occupation.comp (.fst .id) (fun _ _ => Set.mem_univ _)).pair (.snd .id))
    (fun k _ => ⟨k.1.index.cartInt, Set.mem_univ _⟩)

theorem band_fock (k : KMode) (hp : 0 ≤ p) :
    Band p k.fock ↔ Price (-2*p) k.freq :=
  (band_kMode_iff unitary_fockBasis k.index hp).trans k.price_freq_iff.symm

theorem softZ_fock (k : KMode) : SoftZ k.fock :=
  softZ_kMode unitary_fockBasis _

theorem pos_fock [FockTheory] (k : KMode) : Pos k.fock :=
  ⟨k.softZ_fock, k.chiral_fock⟩

theorem knorm2_fock (k : KMode) : knorm2 k.fock = 1 :=
  knorm2_kMode unitary_fockBasis k.index

theorem kip2_fock [DecidableEq KMode] (k l : KMode) :
    kip2 k.fock l.fock = if k = l then 1 else 0 := by
  rw [fock, fock, kCircular, kCircular, kip2_kMode unitary_fockBasis k.index]
  simp only [KMode.ext_iff]

theorem rapLift_fock {k : KMode} {j : Hy GMode} (hj : Reads k j) : RapLift k.fock j.fock :=
  (rapLift_kMode unitary_fockBasis (reads_occupation hj)).congr (.of_forall j.fock_eq.symm)

theorem wEnergy_fock (k : KMode) : wEnergy k.fock = k.freq • k.fock := by
  rw [wEnergy_eq, fock, kCircular, kNumber_kMode unitary_fockBasis,
    smul_smul, one_div, inv_mul_eq_div, freq_eq, add_smul, one_smul]

section
variable [RotateTheory]

theorem wtime_fock (k : KMode) (t : K) :
    wtime t k.fock = KC.phase (t*k.freq) • k.fock := by
  rw [wtime_eq, fock, kCircular, kRotate_kMode unitary_fockBasis, smul_smul,
    ← KC.phase_add, freq_eq, mul_add, mul_one, div_mul_eq_mul_div, ← mul_div_assoc, add_comm]

theorem coeff_wtime (hx : SoftZ x) (t : K) (k : KMode) :
    coeff (wtime t x) k = KC.phase (t*k.freq) * coeff x k := by
  have h := k.softZ_fock.kip2_wtime hx t
  rw [wtime_fock, kip2_smul_left, KC.conj_phase] at h
  rw [coeff, coeff, ← h, ← mul_assoc, ← KC.phase_add, add_neg_cancel, KC.phase_zero, one_mul]

theorem coeff_wEnergy (hx : SoftZ x) (k : KMode) :
    coeff (wEnergy x) k = k.freq • coeff x k := by
  rw [coeff, coeff, ← k.softZ_fock.kip2_wEnergy hx, wEnergy_fock, kip2_real_left]

end

theorem seqBand_coeff (hp : 0 ≤ p) (hx : Band p x) : SeqBand p (coeff x) :=
  seqBand_restrict (modeBand_kCoeff unitary_fockBasis hp hx)

theorem exists_seqBand_coeff (hx : SoftZ x) : ∃ p, SeqBand p (coeff x) :=
  let ⟨_,h⟩ := exists_modeBand_kCoeff unitary_fockBasis hx
  ⟨_, seqBand_restrict h⟩

theorem band_synth (hp : 0 ≤ p) (hc : SeqBand p c) : Band p (synth c) :=
  band_kSynth unitary_fockBasis hp hc.modeBand

theorem softZ_synth (hc : SeqBand p c) : SoftZ (synth c) :=
  softZ_kSynth unitary_fockBasis hc.modeBand

theorem coeff_synth (hc : SeqBand p c) : coeff (synth c) = c := by
  funext k
  rw [coeff_eq, synth, kCoeff_kSynth unitary_fockBasis hc.modeBand, extend_occupation]

section
variable [FockTheory]

theorem pos_synth (hc : SeqBand p c) : Pos (synth c) := by
  have hs := softZ_synth hc
  refine ⟨hs, (chiral_iff hs).mpr fun m h => ?_⟩
  rw [synth, kCoeff_kSynth unitary_fockBasis hc.modeBand] at h
  exact (valid_extend h).2

theorem synth_coeff (hx : Pos x) : synth (coeff x) = x := by
  rw [synth, extend_coeff hx, kSynth_kCoeff unitary_fockBasis hx.1]

theorem coeff_ext (hx : Pos x) (hy : Pos y) (h : ∀ k, coeff x k = coeff y k) : x = y := by
  rw [← synth_coeff hx, funext h, synth_coeff hy]

theorem parseval (hx : Pos x) (hy : Pos y) :
    kip2 x y = ∫ᶻ m, conj (extend (coeff x) m) * extend (coeff y) m ∂gridZ := by
  rw [extend_coeff hx, extend_coeff hy]
  exact parseval_kCoeff unitary_fockBasis hx.1 hy.1

theorem band_iff_coeff (hx : Pos x) (hp : 0 ≤ p) :
    Band p x ↔ ∀ k, coeff x k ≠ 0 → Price (-2*p) k.freq := by
  refine ⟨fun h => (seqBand_coeff hp h).support, fun h => ?_⟩
  obtain ⟨_, ha⟩ := exists_seqBand_coeff hx.1
  rw [← synth_coeff hx]
  exact band_synth hp ⟨ha.lifts,h⟩

end

section
variable {α R : Type} [Reps α R] {s : Set α}

theorem liftsOn_coeff {x : α → WallOsc}
    (hl : LiftsOn (Function.uncurry x) (s ×ˢ Set.univ)) (hx : ∀ t ∈ s, Band p (x t)) :
    LiftsOn (Function.uncurry (fun t ↦ coeff (x t))) (s ×ˢ Set.univ) :=
  (liftsOn_kCoeff unitary_fockBasis hl hx).comp
    ((LiftsOn.fst .id).pair (lifts_occupation.comp (.snd .id) (fun _ _ => Set.mem_univ _)))
    (fun z h => ⟨h.1,z.2.index.cartInt⟩)

theorem liftsOn_synth {c : α → KMode → KC}
    (hl : LiftsOn (Function.uncurry c) (s ×ˢ Set.univ)) (hc : ∀ t ∈ s, SeqBand p (c t)) :
    LiftsOn (Function.uncurry (fun t ↦ synth (c t))) (s ×ˢ Set.univ) :=
  liftsOn_kSynth unitary_fockBasis (liftsOn_extend hl) (fun t ht => (hc t ht).modeBand)

end

theorem arc_coeff {x : K → WallOsc} (ha : Arc x) (hx : ∀ t ∈ delta, SoftZ (x t)) :
    Arc (fun t ↦ coeff (x t)) :=
  fun k => ((arc_iff_kCoeff unitary_fockBasis hx).mp ha).apply k.occupation

omit [ModeTheory] [OscAPI] in
theorem arc_extend {c : K → KMode → KC} (ha : Arc c) :
    Arc (fun t ↦ extend (c t)) := by
  intro m
  by_cases h : ModeIndex m ∧ kCharge m = 4
  · exact (ha.apply ⟨m,h.1,h.2⟩).congr (fun t _ => by symm; exact dite_eq_left h)
  · exact (Arc.const 0).congr (fun t _ => by symm; exact dite_eq_right h)

theorem arc_synth {c : K → KMode → KC} (ha : Arc c) (hc : ∀ t ∈ delta, SeqBand p (c t)) :
    Arc (fun t ↦ synth (c t)) :=
  arc_kSynth unitary_fockBasis (arc_extend ha) (fun t ht => (hc t ht).modeBand)

theorem arc_iff_coeff [FockTheory] {x : K → WallOsc} (hx : ∀ t ∈ delta, Pos (x t)) :
    Arc x ↔ Arc (fun t ↦ coeff (x t)) :=
  have hs := fun t ht => (hx t ht).1
  ⟨fun ha => arc_coeff ha hs, fun ha =>
    (arc_iff_kCoeff unitary_fockBasis hs).mpr
      ((arc_extend ha).congr fun t ht => extend_coeff (hx t ht))⟩

/-! ### Finite-mode rendering -/

theorem reads_coeff {g : Hy GravOsc} (hx : SoftZ x) (hg : RapLift x g)
    {k : KMode} {j : Hy GMode} (hj : Reads k j) :
    Reads (coeff x k) (GMode.coeff g j) :=
  (reads_kCoeff unitary_fockBasis hx hg (reads_occupation hj)).congr
    (.of_forall (by intro _; rw [GMode.coeff_apply, j.fock_eq]; rfl))

/-- A raw coefficient file, accurate on the modes retained. The cutoff must
be at moderate frequency and must retain all nonzero K coefficients.
No condition on entries for discarded modes. -/
theorem rapLift_synth {d : Hy (GMode → ℂ)} {s : Hy (Finset GMode)}
    (hc : SeqBand p c)
    (hs : ∀ k (j : Hy GMode), Reads k j → c k ≠ 0 → Ev (j ∈ s))
    (hb : ∀ j : Hy GMode, Ev (j ∈ s) → Moderate ↑j.freq)
    (hd : ∀ k (j : Hy GMode), Reads k j → Ev (j ∈ s) → Reads (c k) (d j)) :
    RapLift (synth c) (∑ j ∈ s, d j • j.fock) := by
  refine (rapLift_kSynth unitary_fockBasis (b := extendRaw d)
    (s := s.image GMode.occupation) hc.modeBand ?_ ?_ ?_).congr ?_
  · intro m i hi h
    let k : KMode := ⟨m,(valid_extend h).1,(valid_extend h).2⟩
    have hk : c k ≠ 0 := by rw [← extend_occupation c k]; exact h
    obtain ⟨j,hj⟩ := exists_reads k
    have he := ((reads_occupation hj).eq_iff hi).mp rfl
    exact ((hs k j hj hk).and he).mono fun w => Finset.mem_image.mpr ⟨j, w⟩
  · intro i hi
    obtain ⟨j,h⟩ := ev_exists.mp (hi.mono Finset.mem_image.mp)
    obtain ⟨k,hk⟩ := exists_reads_iff.mpr (hb j (h.mono And.left))
    exact ((reads_occupation hk).congr (h.mono And.right)).deg.moderate
  · intro m i hi him
    obtain ⟨j,h⟩ := ev_exists.mp (him.mono Finset.mem_image.mp)
    have he := h.mono And.right
    have hjs := h.mono And.left
    obtain ⟨k,hk⟩ := exists_reads_iff.mpr (hb j hjs)
    rw [← ((reads_occupation hk).eq_iff hi).mpr he, extend_occupation]
    exact (hd k j hk hjs).congr (he.mono fun e => by rw [← e, extendRaw_occupation])
  · apply Filter.Eventually.of_forall
    intro _
    rw [Finset.sum_image GMode.injective_occupation.injOn]
    exact Finset.sum_congr rfl fun j _ => by rw [extendRaw_occupation, j.fock_eq]; rfl

/-- Rendering a positive oscillator from coefficients via frequency
cutoff. Any raw frequency cutoff whose reading exceeds the band is enough. -/
theorem rapLift_cutoff [FockTheory]
    (hp : 0 ≤ p) (hx : Band p x) (hx' : chiral x)
    {d : Hy (GMode → ℂ)} (hd : ModelsOn (coeff x) d Set.univ)
    {R : Hy ℝ} {r : K} (hR : Reads r R) (hr : 0 < r) (hl : ¬ Price (-2*p) r)
    {s : Hy (Finset GMode)} (hs : Ev (∀ j : GMode, j ∈ s ↔ (j.freq : ℝ) ≤ R)) :
    RapLift x (∑ j ∈ s, d j • j.fock) := by
  have hc := seqBand_coeff hp hx
  rw [← synth_coeff ⟨hx.softZ,hx'⟩]
  refine rapLift_synth hc ?_ ?_ (fun _ _ hj _ => hd (Set.mem_univ _) hj)
  · intro k j hj h
    have hlt : k.freq < r :=
      lt_of_not_ge fun g => hl ((hc.support k h).of_le hr.le g)
    exact (hs.and ((reads_freq hj).ev_lt hR hlt)).mono fun ⟨e,h⟩ => (e j).mpr h.le
  · intro j hj
    exact hR.moderate.of_bound (.of_le (.of_forall (Nat.cast_nonneg _))
      ((hs.and hj).mono fun ⟨e,h⟩ => (e j).mp h))

end KMode
end

/-!
## Phase-space compatibility with raw representatives

For example, `RapLift.kwig` takes the real Wigner transform of the two
representatives as the representative of the Wigner transform in K.
Likewise we can apply unitary oscillatory jumps when the defining
phase rotations are lifts of a family of real rotations.
-/

open Ultra ZoomCalc MeasureTheory

local macro "∀space " A:ident R:ident ", " t:term : term =>
  `(∀ [Zoom] {$A $R : Type} [AddCommGroup $A] [Module K $A] [Prices $A] [Arcs $A] [Cart $A]
      [NormedAddCommGroup $R] [NormedSpace ℝ $R] [Reps $A $R] [RepsCart $A $R]
      [MeasureSpace $R] [BorelSpace $R] [Cartesian $R] [CartesianVol $R] [AlignedCart $A $R], $t)

class RawTheory : Prop where
  rapLift_kVac : ∀space A R,
    RapLift (kVac : A → KC) (fun [UIdx] => (oscVac : R → ℂ))

  kUnitary_of_models : ∀space A R,
    ∀ {M : A × A → A × A} {N : Hy (R × R → R × R)},
      ModelsOn M N Set.univ → Ev (PhaseRotation N) → KUnitary M

  weylShift : ∀space A R, ∀ {x : A → KC} {g : Hy (R → ℂ)} {v} {Z : Hy (R × R)},
    RapLift x g → Reads v Z → RapLift (weylShift v x) (disp Z g)

  kwin : ∀space A R, ∀ {x y : A → KC} {g h : Hy (R → ℂ)},
    RapLift x g → RapLift y h → SoftZ x → SoftZ y →
      RapLift (kwin x y) (stft g h)

  kwig : ∀space A R, ∀ {x y : A → KC} {g h : Hy (R → ℂ)},
    RapLift x g → RapLift y h → SoftZ x → SoftZ y →
      RapLift (kwig x y) (wigner g h)

  kRotate : ∀space A R,
    ∀ {x : A → KC} {g : Hy (R → ℂ)} {M} {N : Hy (R × R → R × R)},
    RapLift x g → SoftZ x → ModelsOn M N Set.univ → Ev (PhaseRotation N) →
      RapLift (kRotate M x) (mpCompact N g)

  kNumber : ∀ [Zoom] {ι : Type} [Fintype ι] [DecidableEq ι]
    {x : (ι → K) → KC} {g : Hy ((ι → ℝ) → ℂ)},
    RapLift x g → RapLift (kNumber x) (Osc.number g)

  wEnergy : ∀ [Zoom] {x : WallOsc} {g : Hy GravOsc},
    RapLift x g → RapLift (wEnergy x) (Grav.energy g)

export RawTheory (rapLift_kVac kUnitary_of_models)

theorem rapLift_ground [RawTheory] [Zoom] : RapLift ground oscVac := by
  rw [ground_eq]
  exact rapLift_kVac

namespace RapLift

export RawTheory (weylShift kwin kwig kRotate kNumber wEnergy)

variable [RawTheory] [Zoom]
variable {x : WallOsc} {g : Hy GravOsc} {M : Zond → Zond}
variable {N : Hy (V 4 × V 4 → V 4 × V 4)}

theorem kJump (hg : RapLift x g) (hx : SoftZ x)
    (hm : ModelsOn M N Set.univ) (hn : Ev (PhaseRotation N)) :
    RapLift (kJump M x) (mpCompact N g) := by
  rw [kJump_eq]
  exact hg.kRotate hx hm hn

theorem wtime (hg : RapLift x g) (hx : SoftZ x)
    {t : K} {r : Hy ℝ} (hr : Reads t r)
    (hm : ModelsOn (twRot t) N Set.univ) (hn : Ev (PhaseRotation N)) :
    RapLift (wtime t x) (Complex.exp ((r:ℂ) * Complex.I) • mpCompact N g) :=
  (hg.kJump hx hm hn).smul hr.phase

end RapLift

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack

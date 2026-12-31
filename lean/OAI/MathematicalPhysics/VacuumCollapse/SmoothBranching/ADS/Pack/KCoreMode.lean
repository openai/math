module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WavePackKCoreOscillator
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WavePackKCoreBridge
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WaveWBaseOscAPI

/-!
# Oscillator modes over K

Oscillator frequency decompositions and cutoffs (as used in ADS).
A lattice of Fock states, in any fixed unitary frame. The oscillator
Fourier coefficients give an isomorphism from packets of band `p`
to sequences exactly supported on degree ≤ scale^(-2p-o(1)).
This also works in families and for arcs.

Here and throughout KCore these are exact statements in K. We transport
the real Hermite system by the Schwartz bridge, and identify the
effective cutoff via phase space localization.

* `ModeIndex`: nonnegative lattice multi-index.
* `kMode U m`: oscillator mode if a mode index, else 0.
* `kCoeff`, `kSynth`: mutual inverses (synthesis via `gridZ`).
* `ModeBand`: liftable sequence with prescribed support.
* `kCreate`, `kAnnih`: ladders.
* `kSymbolOp`: mode multiplier.
* `kProj`: degree cutoff.

`ModeTheory` here is the contract. For the chiral specialization,
see also the Fock file.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped FastAdd ComplexConjugate

section
open Ultra ZoomCalc Matrix

variable [Zoom]
variable {ι : Type} [Fintype ι]

/-- Valid mode index. -/
structure ModeIndex (m : ι → K) : Prop where
  int (i : ι) : IntK (m i)
  nonneg (i : ι) : 0 ≤ m i

def kDeg (m : ι → K) : K := ∑ i, m i

variable {m n : ι → K}

namespace ModeIndex

section
omit [Fintype ι]

theorem zero : ModeIndex (0 : ι → K) := ⟨fun _ => .zero, fun _ => le_rfl⟩

theorem nat (j : ι → ℕ) : ModeIndex (fun i ↦ (j i : K)) :=
  ⟨fun _ => .natCast _, fun _ => Nat.cast_nonneg _⟩

theorem add (hm : ModeIndex m) (hn : ModeIndex n) : ModeIndex (m+n) :=
  ⟨fun i => (hm.int i).add (hn.int i), fun i => add_nonneg (hm.nonneg i) (hn.nonneg i)⟩

theorem sub (hm : ModeIndex m) (hn : ModeIndex n) (h : n ≤ m) : ModeIndex (m-n) :=
  ⟨fun i => (hm.int i).sub (hn.int i), fun i => sub_nonneg.mpr (h i)⟩

variable [DecidableEq ι]

theorem single (i : ι) : ModeIndex (Pi.single i 1) := by
  constructor
  · intro j
    rw [Pi.single_apply]
    split
    · exact .one
    · exact .zero
  · intro j
    rw [Pi.single_apply]
    split
    · exact zero_le_one
    · exact le_rfl

theorem up (hm : ModeIndex m) (i : ι) : ModeIndex (m + Pi.single i 1) :=
  hm.add (.single _)

theorem down (hm : ModeIndex m) {i} (h : m i ≠ 0) : ModeIndex (m - Pi.single i 1) := by
  refine hm.sub (.single _) fun j => ?_
  rw [Pi.single_apply]
  split
  · subst j
    simpa only [zero_add] using IntK.zero.add_one_le (hm.int i) ((hm.nonneg i).lt_of_ne h.symm)
  · exact hm.nonneg _

end

theorem cartInt (hm : ModeIndex m) : CartInt m :=
  cartInt_pi.mpr fun i => cartInt_k.mpr (hm.int i)

theorem deg_nonneg (hm : ModeIndex m) : 0 ≤ kDeg m :=
  Finset.sum_nonneg fun _ _ => hm.nonneg _

theorem le_deg (hm : ModeIndex m) (i : ι) : m i ≤ kDeg m :=
  Finset.single_le_sum (f:=m) (fun _ _ => hm.nonneg _) (Finset.mem_univ i)

theorem price_deg_iff (hm : ModeIndex m) {p : ℝ} : Price p (kDeg m) ↔ Price p m :=
  ⟨fun h i => h.of_le (hm.nonneg i) (hm.le_deg i), fun h => .sum fun i _ => h i⟩

end ModeIndex

theorem int_kDeg (hm : CartInt m) : IntK (kDeg m) :=
  Finset.sum_induction _ _ (fun _ _ => IntK.add) IntK.zero
    (fun i _ => cartInt_k.mp (cartInt_pi.mp hm i))

theorem kDeg_add (m n : ι → K) : kDeg (m+n) = kDeg m + kDeg n :=
  Finset.sum_add_distrib

theorem kDeg_sub (m n : ι → K) : kDeg (m-n) = kDeg m - kDeg n :=
  Finset.sum_sub_distrib m n

theorem kDeg_single [DecidableEq ι] (i : ι) (a : K) : kDeg (Pi.single i a) = a := by
  simp [kDeg, Pi.single_apply]

theorem lifts_kDeg : Lifts (kDeg (ι:=ι)) :=
  .sum fun i _ => LiftsOn.id.apply i

theorem reads_kDeg {x : Hy (ι → ℝ)} (h : Reads m x) : Reads (kDeg m) (∑ i, x i) :=
  Reads.sum fun i _ => h i

/-! ## Reading indices -/

/-- Reading a mode index. -/
def ModeReads (m : ι → K) (j : Hy (ι → ℕ)) : Prop :=
  ∀ i, Reads (m i) (↑(j i))

omit [Fintype ι] in
theorem ModeIndex.exists_modeReads (hm : ModeIndex m) : ∃ j, ModeReads m j := by
  choose z hz using hm.int
  refine ⟨fun i => (z i).toNat, fun i => (hz i).congr ?_⟩
  have h : Reads (0 : K) (↑(0 : ℤ)) := by rw [Int.cast_zero]; exact .zero
  exact ((h.le_int_iff (hz i)).mp (hm.nonneg i)).mono fun e => by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg e]

namespace ModeReads
variable {j k : Hy (ι → ℕ)}

section
omit [Fintype ι]

theorem nat (j : ι → ℕ) : ModeReads (fun i ↦ (j i : K)) j :=
  fun _ => .natCast _

theorem intCast (h : ModeReads m j) (i : ι) : Reads (m i) (↑((j i:ℕ):ℤ)) := by
  simpa only [Int.cast_natCast] using h i

theorem index (h : ModeReads m j) : ModeIndex m where
  int i := ⟨_, h.intCast i⟩
  nonneg i := Reads.zero.le (h i) (.of_forall (Nat.cast_nonneg _))

theorem uniq (h : ModeReads m j) (h' : ModeReads n j) : m = n :=
  funext fun i => (h i).uniq (h' i)

theorem congr (h : ModeReads m j) (e : Ev (j = k)) : ModeReads m k :=
  fun i => (h i).congr (e.mono fun e => congrArg _ (congrFun e i))

end

theorem eq_iff (h : ModeReads m j) (h' : ModeReads n k) :
    m = n ↔ Ev (j = k) := by
  rw [funext_iff]
  simp only [funext_iff, (h.intCast _).eq_int_iff (h'.intCast _), Int.ofNat_inj]
  exact Filter.eventually_all.symm

theorem deg (h : ModeReads m j) : Reads (kDeg m) (↑(Osc.deg j)) := by
  simp only [Osc.deg, Nat.cast_sum]
  exact reads_kDeg h

end ModeReads

theorem exists_modeReads_iff {j : Hy (ι → ℕ)} :
    (∃ m, ModeReads m j) ↔ Moderate ↑(Osc.deg j) := by
  refine ⟨fun ⟨_, h⟩ => h.deg.moderate, fun h => ?_⟩
  have hr (i : ι) : Moderate ↑(j i) := h.of_bound (.of_le
    (.of_forall (Nat.cast_nonneg _)) (.of_forall (Nat.cast_le.mpr
      (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)))))
  choose m hm using fun i => (hr i).exists_value
  exact ⟨m, hm⟩

/-! Rounding on the grid -/

omit [Fintype ι] in
theorem reads_round {a : K} (ha : IntK a) {x : Hy ℝ} (hx : Reads a x) :
    Reads a (↑(round x)) := by
  obtain ⟨z,hz⟩ := ha
  have hc : Reads (1/2 : K) (1/2) := Reads.one.div (.ofNat 2) two_ne_zero
  have hp : (0 : K) < 1/2 := by positivity
  refine hz.congr ?_
  filter_upwards [(hz.sub hc).ev_lt hx (sub_lt_self _ hp),
    hx.ev_lt (hz.add hc) (lt_add_of_pos_right _ hp)] with i l r
  exact congrArg _ (round_eq_iff.mpr ⟨l.le,r⟩).symm

def modeRound (x : ι → ℝ) : ι → ℕ :=
  fun i => (round (x i)).toNat

variable {x : Hy (ι → ℝ)}

theorem modeIndex_iff (hm : CartInt m) (hx : Reads m x) :
    ModeIndex m ↔ Ev (∀ i, 0 ≤ round (x i)) := by
  have hi (i) : IntK (m i) := cartInt_k.mp (cartInt_pi.mp hm i)
  have h : Reads (0 : K) (↑(0 : ℤ)) := by rw [Int.cast_zero]; exact .zero
  have hz (i) := h.le_int_iff (reads_round (hi i) (hx i))
  refine (show ModeIndex m ↔ ∀ i, 0 ≤ m i from ⟨ModeIndex.nonneg, ModeIndex.mk hi⟩).trans ?_
  simp only [hz]
  exact Filter.eventually_all.symm

theorem ModeIndex.modeRound (hm : ModeIndex m) (hx : Reads m x) :
    ModeReads m (modeRound x) := fun i =>
  (reads_round (hm.int i) (hx i)).congr (((modeIndex_iff hm.cartInt hx).mp hm).mono fun h => by
    change (_ : ℝ) = ↑(Pack.modeRound x i)
    rw [Pack.modeRound, ← Int.cast_natCast, Int.toNat_of_nonneg (h i)])

/-- Lift a function on the mode grid, extended by zero to the rest of the
integer grid. With parameters. -/
theorem liftsOn_grid_of_mode {α R : Type} [Reps α R]
    {s : Set α} {f : α → (ι → K) → KC} {g : Hy (R → (ι → ℕ) → ℂ)}
    (h : ∀ a ∈ s, ∀ (y : Hy R), Reads a y →
      ∀ m (j : Hy (ι → ℕ)), ModeReads m j → Reads (f a m) (g y j))
    (h0 : ∀ a ∈ s, ∀ m, CartInt m → ¬ ModeIndex m → f a m = 0) :
    LiftsOn (Function.uncurry f) (s ×ˢ gridZ.set) := by
  refine ⟨fun z => if ∀ i, 0 ≤ round (z.2 i) then g z.1 (modeRound z.2) else 0, ?_⟩
  rintro ⟨a,m⟩ ⟨ha,hm⟩ z hz
  change Reads (f a m) (if ∀ i, 0 ≤ round (z.2 i) then g z.1 (modeRound z.2) else 0)
  have hmem := modeIndex_iff hm hz.2
  by_cases hi : ModeIndex m
  · exact (h a ha _ hz.1 m _ (hi.modeRound hz.2)).congr
      ((hmem.mp hi).mono fun h => (ite_eq_left h).symm)
  · rw [h0 a ha m hm hi]
    exact Reads.zero.congr ((ev_not.mpr (mt hmem.mpr hi)).mono fun h => (ite_eq_right h).symm)

end

section
open Ultra ZoomCalc Matrix

variable [Zoom]
variable {ι : Type} [Fintype ι]

/-! ## The transform -/

open Classical in
/-- The normalized Hermite state in frame `U`, taken to be zero if not
a valid mode index. -/
def kMode (U : Matrix ι ι ℂ) (m : ι → K) : (ι → K) → KC :=
  if h : ModeIndex m then
    shadowZ (ι → K) KC (Osc.hn U h.exists_modeReads.choose)
  else 0

abbrev kHermite [DecidableEq ι] : (ι → K) → (ι → K) → KC := kMode 1

def kCoeff (U : Matrix ι ι ℂ) (x : (ι → K) → KC) (m : ι → K) : KC :=
  kip2 (kMode U m) x

def kSynth (U : Matrix ι ι ℂ) (c : (ι → K) → KC) : (ι → K) → KC :=
  fun z => ∫ᶻ m, c m * kMode U m z ∂gridZ

/-- Coefficient space of bandwidth p. Zero off valid indices. -/
structure ModeBand (p : ℝ) (c : (ι → K) → KC) : Prop where
  lifts : LiftsOn c gridZ.set
  valid (m) : c m ≠ 0 → ModeIndex m
  support (m) : c m ≠ 0 → Price (-2*p) m

section
variable (U : Matrix ι ι ℂ)

theorem kMode_of_not {m} (hm : ¬ ModeIndex m) : kMode U m = 0 :=
  dite_eq_right hm

theorem kCoeff_of_not {m} (hm : ¬ ModeIndex m) (x) : kCoeff U x m = 0 := by
  rw [kCoeff, kMode_of_not U hm, kip2_zero_left]

theorem valid_kCoeff (x) (m) : kCoeff U x m ≠ 0 → ModeIndex m :=
  not_imp_comm.mp (fun hm => kCoeff_of_not U hm x)

theorem kCoeff_zero : kCoeff U 0 = 0 :=
  funext fun _ => kip2_zero_right _

theorem kCoeff_add (x y) : kCoeff U (x+y) = kCoeff U x + kCoeff U y :=
  funext fun _ => kip2_add_right ..

theorem kCoeff_sub (x y) : kCoeff U (x-y) = kCoeff U x - kCoeff U y :=
  funext fun _ => kip2_sub_right ..

theorem kCoeff_smul (c : KC) (x) : kCoeff U (c • x) = c • kCoeff U x :=
  funext fun _ => kip2_smul_right ..

theorem kCoeff_real (c : K) (x) : kCoeff U (c • x) = c • kCoeff U x :=
  funext fun _ => kip2_real_right ..

theorem kSynth_zero : kSynth U 0 = 0 := by
  funext z
  simp only [kSynth, Pi.zero_apply, zero_mul, integralZ_zero]

theorem kSynth_add (a b) : kSynth U (a+b) = kSynth U a + kSynth U b := by
  funext z
  simp only [kSynth, Pi.add_apply, add_mul, integralZ_add]

theorem kSynth_sub (a b) : kSynth U (a-b) = kSynth U a - kSynth U b := by
  funext z
  simp only [kSynth, Pi.sub_apply, sub_mul, integralZ_sub]

theorem kSynth_smul (c : KC) (a) : kSynth U (c • a) = c • kSynth U a := by
  funext z
  simp only [kSynth, Pi.smul_apply, smul_eq_mul, mul_assoc, integralZ_const_mul_c]

theorem kSynth_congr {a b : (ι → K) → KC} (h : ∀ m, ModeIndex m → a m = b m) :
    kSynth U a = kSynth U b := by
  funext z
  refine integralZ_congr fun m _ => ?_
  by_cases hm : ModeIndex m
  · rw [h m hm]
  · rw [kMode_of_not U hm, Pi.zero_apply, mul_zero, mul_zero]

end

namespace ModeBand
variable {p q : ℝ} {a b : (ι → K) → KC}

theorem mono (ha : ModeBand p a) (hp : p ≤ q) : ModeBand q a where
  lifts := ha.lifts
  valid := ha.valid
  support m h := (ha.support m h).mono
    (mul_le_mul_of_nonpos_left hp (neg_nonpos.mpr zero_le_two))

theorem zero : ModeBand p (0 : (ι → K) → KC) :=
  ⟨.const _, fun _ h => (h rfl).elim, fun _ h => (h rfl).elim⟩

theorem add (ha : ModeBand p a) (hb : ModeBand p b) : ModeBand p (a+b) := by
  have h (m) (hm : (a+b) m ≠ 0) : a m ≠ 0 ∨ b m ≠ 0 :=
    or_iff_not_imp_left.mpr fun e e' =>
      hm (by rw [Pi.add_apply, not_not.mp e, e', add_zero])
  exact ⟨ha.lifts.add hb.lifts,
    fun m hm => (h m hm).elim (ha.valid m) (hb.valid m),
    fun m hm => (h m hm).elim (ha.support m) (hb.support m)⟩

theorem of_support (ha : ModeBand p a) (hl : LiftsOn b gridZ.set)
    (h : ∀ m, a m = 0 → b m = 0) : ModeBand p b :=
  ⟨hl, fun m hm => ha.valid m (mt (h m) hm), fun m hm => ha.support m (mt (h m) hm)⟩

theorem neg (ha : ModeBand p a) : ModeBand p (-a) :=
  ha.of_support ha.lifts.neg fun _ h => by rw [Pi.neg_apply, h, neg_zero]

theorem sub (ha : ModeBand p a) (hb : ModeBand p b) : ModeBand p (a-b) := by
  rw [sub_eq_add_neg]
  exact ha.add hb.neg

theorem mul_left (ha : ModeBand p a) (hb : LiftsOn b gridZ.set) :
    ModeBand p (b * a) :=
  ha.of_support (hb.mul ha.lifts) fun _ h => by rw [Pi.mul_apply, h, mul_zero]

theorem const_smul (ha : ModeBand p a) (c : KC) : ModeBand p (c • a) :=
  ha.mul_left (.const c)

theorem integrableZ [IntegrationTheory] (ha : ModeBand p a) : IntegrableZ a gridZ :=
  integrableZ_gridZ.mpr ⟨ha.lifts, _, fun m _ => ha.support m⟩

end ModeBand

/-! ## Operators -/

variable [DecidableEq ι]

def kCreate (U : Matrix ι ι ℂ) (i : ι) (x : (ι → K) → KC) (z : ι → K) : KC :=
  ∑ j, KC.complex (U j i) * (z j • x z - difZ x z (Pi.single j 1)) / (K.sqrt 2 : KC)

def kAnnih (U : Matrix ι ι ℂ) (i : ι) (x : (ι → K) → KC) (z : ι → K) : KC :=
  ∑ j, conj (KC.complex (U j i)) * (z j • x z + difZ x z (Pi.single j 1)) / (K.sqrt 2 : KC)

theorem kCreate_one (i : ι) (x : (ι → K) → KC) (z : ι → K) :
    kCreate 1 i x z = (z i • x z - difZ x z (Pi.single i 1)) / (K.sqrt 2 : KC) := by
  simp [kCreate, Matrix.one_apply, ← Finset.sum_div]

theorem kAnnih_one (i : ι) (x : (ι → K) → KC) (z : ι → K) :
    kAnnih 1 i x z = (z i • x z + difZ x z (Pi.single i 1)) / (K.sqrt 2 : KC) := by
  simp [kAnnih, Matrix.one_apply, ← Finset.sum_div]

/-- Mode multiplier. -/
def kSymbolOp (U : Matrix ι ι ℂ) (s x : (ι → K) → KC) : (ι → K) → KC :=
  kSynth U (s * kCoeff U x)

/-- Degree cutoff. -/
def kProj (r : K) : ((ι → K) → KC) → (ι → K) → KC :=
  kSymbolOp 1 (fun m => if kDeg m ≤ r then 1 else 0)

omit [Zoom] in
theorem unitary_one : (1 : Matrix ι ι ℂ)ᴴ * 1 = 1 := by rw [conjTranspose_one, mul_one]

omit [DecidableEq ι] in
theorem liftsOn_deg_cut (r : K) :
    LiftsOn (fun m : ι → K ↦ if kDeg m ≤ r then (1 : KC) else 0) gridZ.set := by
  obtain ⟨z,hz⟩ := IntK.floor r
  refine ⟨fun x => if round (∑ i, x i) ≤ z then 1 else 0, ?_⟩
  intro m hm x hx
  have h : kDeg m ≤ r ↔ Ev (round (∑ i, x i) ≤ z) :=
    (int_kDeg hm).le_floor_iff.symm.trans
      ((reads_round (int_kDeg hm) (reads_kDeg hx)).le_int_iff hz)
  change Reads (if kDeg m ≤ r then (1 : KC) else 0)
    (if round (∑ i, x i) ≤ z then 1 else 0)
  split
  · rename_i hr
    exact Reads.one.congr ((h.mp hr).mono fun hr => (ite_eq_left hr).symm)
  · rename_i hr
    exact Reads.zero.congr ((ev_not.mpr (mt h.mpr hr)).mono fun hr => (ite_eq_right hr).symm)

end

section
open Ultra ZoomCalc Matrix

/-! ## Calculus API -/

local macro "∀ι " i:ident ", " t:term : term =>
  `(∀ [Zoom] {$i : Type} [Fintype $i] [DecidableEq $i], $t)
local macro "∀u " i:ident u:ident ", " t:term : term =>
  `(∀ι $i, ∀ {$u : Matrix $i $i ℂ}, ($u)ᴴ * $u = 1 → $t)

class ModeTheory : Prop where
  -- Individual modes
  softZ_kMode : ∀u ι U, ∀ m, SoftZ (kMode U m)

  band_kMode : ∀u ι U, ∀ {p : ℝ} {m}, 0 ≤ p → Price (-2*p) m → Band p (kMode U m)

  shell_kMode : ∀u ι U, ∀ {m v}, kwin kVac (kMode U m) v ≠ 0 →
    Price 0 (K.sqrt (1 + pairZ v v / 2) - K.sqrt (1 + kDeg m))

  rapLift_kMode : ∀u ι U, ∀ {m} {j : Hy (ι → ℕ)}, ModeReads m j →
    RapLift (kMode U m) (Osc.hn U j)

  kip2_kMode : ∀u ι U, ∀ {m n}, ModeIndex m →
    kip2 (kMode U m) (kMode U n) = if m = n then 1 else 0

  kMode_zero : ∀u ι U, kMode U 0 = kVac

  kNumber_kMode : ∀u ι U, ∀ m, kNumber (kMode U m) = kDeg m • kMode U m

  conj_kHermite : ∀ι ι, ∀ (m z : ι → K), conj (kHermite m z) = kHermite m z

  -- Transform
  modeBand_kCoeff : ∀u ι U, ∀ {x} {p : ℝ}, 0 ≤ p → Band p x → ModeBand p (kCoeff U x)

  band_kSynth : ∀u ι U, ∀ {a} {p : ℝ}, 0 ≤ p → ModeBand p a → Band p (kSynth U a)

  kSynth_kCoeff : ∀u ι U, ∀ {x}, SoftZ x → kSynth U (kCoeff U x) = x

  kCoeff_kSynth : ∀u ι U, ∀ {a} {p : ℝ}, ModeBand p a → kCoeff U (kSynth U a) = a

  parseval_kCoeff : ∀u ι U, ∀ {x y}, SoftZ x → SoftZ y →
    kip2 x y = ∫ᶻ m, conj (kCoeff U x m) * kCoeff U y m ∂gridZ

  -- Families
  liftsOn_kMode : ∀u ι U,
    LiftsOn (Function.uncurry (kMode U)) (gridZ.set ×ˢ Set.univ)

  liftsOn_kCoeff : ∀u ι U, ∀ {α R : Type} [Reps α R] {s : Set α}
    {x : α → (ι → K) → KC} {p : ℝ},
    LiftsOn (Function.uncurry x) (s ×ˢ Set.univ) →
    (∀ t ∈ s, Band p (x t)) →
    LiftsOn (Function.uncurry (fun t ↦ kCoeff U (x t))) (s ×ˢ gridZ.set)

  liftsOn_kSynth : ∀u ι U, ∀ {α R : Type} [Reps α R] {s : Set α}
    {a : α → (ι → K) → KC} {p : ℝ},
    LiftsOn (Function.uncurry a) (s ×ˢ gridZ.set) →
    (∀ t ∈ s, ModeBand p (a t)) →
    LiftsOn (Function.uncurry (fun t ↦ kSynth U (a t))) (s ×ˢ Set.univ)

  arc_iff_kCoeff : ∀u ι U, ∀ {x : K → (ι → K) → KC}, (∀ t ∈ delta, SoftZ (x t)) →
    (Arc x ↔ Arc (fun t ↦ kCoeff U (x t)))

  -- Dimension-free here in the sense of arbitrary finite index set;
  -- the rendering criterion tests one hyper-index at a time.
  rapLift_iff_kCoeff : ∀u ι U, ∀ {x} {g : Hy ((ι → ℝ) → ℂ)}, SoftZ x → TameRap g →
    (RapLift x g ↔ ∀ m (j : Hy (ι → ℕ)), ModeReads m j →
      Reads (kCoeff U x m) (ip2 (Osc.hn U j) g))

  rapLift_kSynth : ∀u ι U, ∀ {p : ℝ} {a} {b : Hy ((ι → ℕ) → ℂ)} {s : Hy (Finset (ι → ℕ))},
    ModeBand p a →
    (∀ m (j : Hy (ι → ℕ)), ModeReads m j → a m ≠ 0 → Ev (j ∈ s)) →
    (∀ j : Hy (ι → ℕ), Ev (j ∈ s) → Moderate ↑(Osc.deg j)) →
    (∀ m (j : Hy (ι → ℕ)), ModeReads m j → Ev (j ∈ s) → Reads (a m) (b j)) →
    RapLift (kSynth U a) (∑ j ∈ s, b j • Osc.hn U j)

  -- Ladders
  kCreate_kMode : ∀u ι U, ∀ i m, kCreate U i (kMode U m) =
    K.sqrt (m i + 1) • kMode U (m + Pi.single i 1)
  kAnnih_kMode : ∀u ι U, ∀ i m, kAnnih U i (kMode U m) =
    K.sqrt (m i) • kMode U (m - Pi.single i 1)

  kip2_kCreate : ∀ι ι, ∀ (U : Matrix ι ι ℂ) (i : ι) {x y}, SoftZ x → SoftZ y →
    kip2 (kCreate U i x) y = kip2 x (kAnnih U i y)

  kAnnih_kCreate : ∀u ι U, ∀ i j {x}, SoftZ x →
    kAnnih U i (kCreate U j x) = kCreate U j (kAnnih U i x) + if i = j then x else 0

  kNumber_eq_sum : ∀u ι U, ∀ {x}, SoftZ x →
    kNumber x = ∑ i, kCreate U i (kAnnih U i x)

  rapLift_kCreate : ∀ι ι, ∀ (U : Matrix ι ι ℂ) (i : ι) {x} {g : Hy ((ι → ℝ) → ℂ)},
    RapLift x g → RapLift (kCreate U i x) (Osc.create U i g)

  phaseBand_kCreate : ∀ι ι, ∀ (U : Matrix ι ι ℂ) (i : ι) {x} {p q : ℝ},
    PhaseBand p q x → PhaseBand p q (kCreate U i x)

  liftsOn_kCreate : ∀ι ι, ∀ (U : Matrix ι ι ℂ) (i : ι) {α R : Type} [Reps α R] {s : Set α}
    {x : α → (ι → K) → KC} {p : ℝ},
    LiftsOn (Function.uncurry x) (s ×ˢ Set.univ) →
    (∀ t ∈ s, Band p (x t)) →
    LiftsOn (Function.uncurry (fun t ↦ kCreate U i (x t))) (s ×ˢ Set.univ)

  rapLift_kAnnih : ∀ι ι, ∀ (U : Matrix ι ι ℂ) (i : ι) {x} {g : Hy ((ι → ℝ) → ℂ)},
    RapLift x g → RapLift (kAnnih U i x) (Osc.annih U i g)

  phaseBand_kAnnih : ∀ι ι, ∀ (U : Matrix ι ι ℂ) (i : ι) {x} {p q : ℝ},
    PhaseBand p q x → PhaseBand p q (kAnnih U i x)

  liftsOn_kAnnih : ∀ι ι, ∀ (U : Matrix ι ι ℂ) (i : ι) {α R : Type} [Reps α R] {s : Set α}
    {x : α → (ι → K) → KC} {p : ℝ},
    LiftsOn (Function.uncurry x) (s ×ˢ Set.univ) →
    (∀ t ∈ s, Band p (x t)) →
    LiftsOn (Function.uncurry (fun t ↦ kAnnih U i (x t))) (s ×ˢ Set.univ)

export ModeTheory (softZ_kMode band_kMode shell_kMode rapLift_kMode kip2_kMode
  kMode_zero kNumber_kMode conj_kHermite
  modeBand_kCoeff band_kSynth kSynth_kCoeff kCoeff_kSynth parseval_kCoeff
  liftsOn_kMode liftsOn_kCoeff liftsOn_kSynth arc_iff_kCoeff
  rapLift_iff_kCoeff rapLift_kSynth
  kCreate_kMode kAnnih_kMode kip2_kCreate kAnnih_kCreate kNumber_eq_sum
  rapLift_kCreate phaseBand_kCreate liftsOn_kCreate
  rapLift_kAnnih phaseBand_kAnnih liftsOn_kAnnih)

end

/-! ## Corollaries -/

open Ultra ZoomCalc Matrix

variable [Zoom] {ι : Type} [Fintype ι] [DecidableEq ι]
variable [ModeTheory]
variable {U : Matrix ι ι ℂ} {p : ℝ} {x y a : (ι → K) → KC}
variable (hU : Uᴴ * U = 1)

section
include hU

theorem softZ_kSynth (ha : ModeBand p a) : SoftZ (kSynth U a) :=
  (band_kSynth hU (le_max_right ..) (ha.mono (le_max_left p 0))).softZ

theorem exists_modeBand_kCoeff (hx : SoftZ x) : ∃ p, ModeBand p (kCoeff U x) :=
  let ⟨_,hp,h⟩ := ((Filter.eventually_ge_atTop 0).and hx.bands).exists
  ⟨_,modeBand_kCoeff hU hp h⟩

theorem band_iff_kCoeff (hx : SoftZ x) (hp : 0 ≤ p) :
    Band p x ↔ ∀ m, kCoeff U x m ≠ 0 → Price (-2*p) m := by
  obtain ⟨_,ha⟩ := exists_modeBand_kCoeff hU hx
  exact ⟨fun h => (modeBand_kCoeff hU hp h).support, fun h =>
    kSynth_kCoeff hU hx ▸ band_kSynth hU hp ⟨ha.lifts, ha.valid, h⟩⟩

theorem kCoeff_ext (hx : SoftZ x) (hy : SoftZ y)
    (h : ∀ m, ModeIndex m → kCoeff U x m = kCoeff U y m) : x = y :=
  (kSynth_kCoeff hU hx).symm.trans ((kSynth_congr U h).trans (kSynth_kCoeff hU hy))

theorem knorm2_kMode {m} (hm : ModeIndex m) : knorm2 (kMode U m) = 1 := by
  rw [knorm2, ← kip2_re, kip2_kMode hU hm, ite_eq_left rfl]
  simp

theorem band_kMode_iff {m} (hm : ModeIndex m) (hp : 0 ≤ p) :
    Band p (kMode U m) ↔ Price (-2*p) m := by
  refine ⟨fun h => (modeBand_kCoeff hU hp h).support m ?_, band_kMode hU hp⟩
  rw [kCoeff, kip2_kMode hU hm, ite_eq_left rfl]
  exact one_ne_zero

theorem arc_kSynth {a : K → (ι → K) → KC} (ha : Arc a)
    (hm : ∀ t ∈ delta, ModeBand p (a t)) :
    Arc (fun t ↦ kSynth U (a t)) :=
  (arc_iff_kCoeff hU (fun t ht => softZ_kSynth hU (hm t ht))).mpr
    (ha.congr fun t ht => (kCoeff_kSynth hU (hm t ht)).symm)

theorem reads_kCoeff {g : Hy ((ι → ℝ) → ℂ)} (hx : SoftZ x) (hg : RapLift x g)
    {m} {j : Hy (ι → ℕ)} (hj : ModeReads m j) :
    Reads (kCoeff U x m) (ip2 (Osc.hn U j) g) :=
  (rapLift_iff_kCoeff hU hx hg.toTameRap).mp hg _ _ hj

theorem kip2_kSynth (hx : SoftZ x) (ha : ModeBand p a) :
    kip2 x (kSynth U a) = ∫ᶻ m, conj (kCoeff U x m) * a m ∂gridZ := by
  rw [parseval_kCoeff hU hx (softZ_kSynth hU ha), kCoeff_kSynth hU ha]

variable [IntegrationTheory] [KIPTheory]

theorem kCoeff_abs_le (hx : SoftZ x) (m) : (kCoeff U x m).abs ≤ knorm2 x := by
  by_cases hm : ModeIndex m
  · exact ((softZ_kMode hU m).integrableZ.kip2_abs_le hx.integrableZ).trans_eq (by
      rw [knorm2_kMode hU hm, one_mul])
  · rw [kCoeff_of_not U hm, KC.abs_zero]
    exact knorm2_nonneg x

theorem price_kCoeff (hx : SoftZ x) (h : Price p (knorm2 x)) : Price p (kCoeff U x) :=
  fun m => price_norm_iff.mp (h.of_le (KC.abs_nonneg _) (kCoeff_abs_le hU hx m))

theorem knorm2_parseval (hx : SoftZ x) :
    knorm2 x ^ 2 = ∫ᶻ m, (kCoeff U x m).abs ^ 2 ∂gridZ := by
  apply KC.ofK_injective
  rw [← hx.integrableZ.kip2_self, parseval_kCoeff hU hx hx, coe_integralZ]
  exact integralZ_congr fun m _ => by rw [KC.sq_abs, mul_comm, KC.mul_conj]

end

omit [DecidableEq ι] [ModeTheory] in
theorem ModeBand.integrableZ_abs_sq [IntegrationTheory] (ha : ModeBand p a) :
    IntegrableZ (fun m => (a m).abs ^ 2) gridZ := by
  refine integrableZ_gridZ.mpr ⟨ha.lifts.norm.pow 2, -2*p, fun m _ h => ha.support m ?_⟩
  exact fun h' => h (by rw [h', KC.abs_zero, sq, zero_mul])

include hU in
theorem knorm2_le_of_kCoeff [IntegrationTheory] [GenericTheory] [KIPTheory]
    (hx : SoftZ x) (hy : SoftZ y)
    (h : ∀ m, ModeIndex m → (kCoeff U x m).abs ≤ (kCoeff U y m).abs) :
    knorm2 x ≤ knorm2 y := by
  obtain ⟨_,ha⟩ := exists_modeBand_kCoeff hU hx
  obtain ⟨_,hb⟩ := exists_modeBand_kCoeff hU hy
  rw [← sq_le_sq₀ (knorm2_nonneg _) (knorm2_nonneg _),
    knorm2_parseval hU hx, knorm2_parseval hU hy]
  refine integralZ_mono ha.integrableZ_abs_sq hb.integrableZ_abs_sq (fun m _ => ?_)
  by_cases hm : ModeIndex m
  · exact pow_le_pow_left₀ (KC.abs_nonneg _) (h m hm) _
  · rw [kCoeff_of_not U hm, kCoeff_of_not U hm]

/-! ### Number and ladders -/

section
include hU
variable [RotateTheory]

theorem kRotate_kMode (t : K) (m) :
    kRotate (phaseRot t) (kMode U m) = KC.phase (t*kDeg m) • kMode U m :=
  (softZ_kMode hU m).kRotate_eigen (kNumber_kMode hU m) t

theorem fourierZ_kMode (m) :
    fourierZ (kMode U m) = KC.phase (-(K.pi/2)*kDeg m) • kMode U m := by
  rw [← (softZ_kMode hU m).kRotate_eq_fourierZ, kRotate_kMode hU]

theorem kCoeff_kNumber (hx : SoftZ x) (m) :
    kCoeff U (kNumber x) m = kDeg m • kCoeff U x m := by
  rw [kCoeff, kCoeff, ← (softZ_kMode hU m).kip2_kNumber hx, kNumber_kMode hU, kip2_real_left]

theorem kCoeff_kRotate (hx : SoftZ x) (t : K) (m) :
    kCoeff U (kRotate (phaseRot t) x) m = KC.phase (t*kDeg m) * kCoeff U x m := by
  have h := (softZ_kMode hU m).kip2_kRotate hx (kUnitary_phaseRot t)
  rw [kRotate_kMode hU, kip2_smul_left, KC.conj_phase] at h
  rw [kCoeff, kCoeff, ← h, ← mul_assoc, ← KC.phase_add, add_neg_cancel, KC.phase_zero, one_mul]

theorem eq_deg_of_eigen (hx : SoftZ x) {r : K} (he : kNumber x = r • x)
    {m} (hm : kCoeff U x m ≠ 0) : kDeg m = r := by
  have h := (kCoeff_kNumber hU hx m).symm
  rw [he, kCoeff_real, Pi.smul_apply] at h
  exact smul_left_injective K hm h

end

section
variable (U)

theorem kip2_kAnnih (i) (hx : SoftZ x) (hy : SoftZ y) :
    kip2 (kAnnih U i x) y = kip2 x (kCreate U i y) := by
  rw [← kip2_conj_symm, ← kip2_kCreate U i hy hx, kip2_conj_symm]

theorem softZ_kCreate (i) (hx : SoftZ x) : SoftZ (kCreate U i x) :=
  let ⟨_, h⟩ := hx
  (phaseBand_kCreate U i h).softZ

theorem softZ_kAnnih (i) (hx : SoftZ x) : SoftZ (kAnnih U i x) :=
  let ⟨_, h⟩ := hx
  (phaseBand_kAnnih U i h).softZ

theorem packetOp_kCreate (i) : PacketOp (kCreate U i) :=
  ⟨softZ_kCreate U i, fun hy =>
    ⟨_, softZ_kAnnih U i hy, fun hx => (kip2_kAnnih U i hy hx).symm⟩⟩

theorem packetOp_kAnnih (i) : PacketOp (kAnnih U i) :=
  ⟨softZ_kAnnih U i, fun hy =>
    ⟨_, softZ_kCreate U i hy, fun hx => (kip2_kCreate U i hy hx).symm⟩⟩

end

section
include hU

theorem kCoeff_kCreate (i) (hx : SoftZ x) (m) :
    kCoeff U (kCreate U i x) m = K.sqrt (m i) • kCoeff U x (m - Pi.single i 1) := by
  rw [kCoeff, kCoeff, ← kip2_kAnnih U i (softZ_kMode hU m) hx, kAnnih_kMode hU, kip2_real_left]

theorem kCoeff_kAnnih (i) (hx : SoftZ x) (m) :
    kCoeff U (kAnnih U i x) m = K.sqrt (m i + 1) • kCoeff U x (m + Pi.single i 1) := by
  rw [kCoeff, kCoeff, ← kip2_kCreate U i (softZ_kMode hU m) hx, kCreate_kMode hU, kip2_real_left]

end

/-! ### Multipliers -/

variable {s : (ι → K) → KC}

section
include hU

theorem band_kSymbolOp (hs : LiftsOn s gridZ.set) (hp : 0 ≤ p) (hx : Band p x) :
    Band p (kSymbolOp U s x) :=
  band_kSynth hU hp ((modeBand_kCoeff hU hp hx).mul_left hs)

theorem softZ_kSymbolOp (hs : LiftsOn s gridZ.set) (hx : SoftZ x) :
    SoftZ (kSymbolOp U s x) :=
  let ⟨_,ha⟩ := exists_modeBand_kCoeff hU hx
  softZ_kSynth hU (ha.mul_left hs)

theorem kCoeff_kSymbolOp (hs : LiftsOn s gridZ.set) (hx : SoftZ x) (m) :
    kCoeff U (kSymbolOp U s x) m = s m * kCoeff U x m :=
  let ⟨_,ha⟩ := exists_modeBand_kCoeff hU hx
  congrFun (kCoeff_kSynth hU (ha.mul_left hs)) m

theorem kip2_kSymbolOp (hs : LiftsOn s gridZ.set) (hx : SoftZ x) (hy : SoftZ y) :
    kip2 x (kSymbolOp U s y) = kip2 (kSymbolOp U (fun m ↦ conj (s m)) x) y := by
  rw [parseval_kCoeff hU hx (softZ_kSymbolOp hU hs hy),
    parseval_kCoeff hU (softZ_kSymbolOp hU hs.conj hx) hy]
  exact integralZ_congr fun m _ => by
    rw [kCoeff_kSymbolOp hU hs hy, kCoeff_kSymbolOp hU hs.conj hx,
      map_mul, starRingEnd_self_apply, ← mul_assoc, mul_comm _ (s m)]

theorem packetOp_kSymbolOp (hs : LiftsOn s gridZ.set) : PacketOp (kSymbolOp U s) :=
  ⟨softZ_kSymbolOp hU hs, fun hy =>
    ⟨_, softZ_kSymbolOp hU hs.conj hy, fun hx => kip2_kSymbolOp hU hs hy hx⟩⟩

theorem liftsOn_kSymbolOp {α R : Type} [Reps α R] {S : Set α}
    {s x : α → (ι → K) → KC}
    (hs : LiftsOn (Function.uncurry s) (S ×ˢ gridZ.set))
    (hl : LiftsOn (Function.uncurry x) (S ×ˢ Set.univ))
    (hx : ∀ t ∈ S, Band p (x t)) :
    LiftsOn (Function.uncurry (fun t ↦ kSymbolOp U (s t) (x t))) (S ×ˢ Set.univ) := by
  refine liftsOn_kSynth hU (a := fun t => s t * kCoeff U (x t)) (hs.mul (liftsOn_kCoeff hU hl hx))
    (p:=max p 0) (fun t ht => ?_)
  have ht' : Band (max p 0) (x t) := (hx t ht).mono (le_max_left ..) (le_max_left ..)
  exact (modeBand_kCoeff hU (le_max_right ..) ht').mul_left
    (hs.comp ((LiftsOn.const t).pair .id) (fun _ h => ⟨ht,h⟩))

theorem arc_kSymbolOp {s x : K → (ι → K) → KC} (hs : Arc s) (ha : Arc x)
    (hl : ∀ t ∈ delta, LiftsOn (s t) gridZ.set) (hx : ∀ t ∈ delta, SoftZ (x t)) :
    Arc (fun t ↦ kSymbolOp U (s t) (x t)) := by
  apply (arc_iff_kCoeff hU (fun t ht => softZ_kSymbolOp hU (hl t ht) (hx t ht))).mpr
  exact fun m => ((hs.apply m).mul (((arc_iff_kCoeff hU hx).mp ha).apply m)).congr
    fun t ht => (kCoeff_kSymbolOp hU (hl t ht) (hx t ht) m).symm

theorem kSymbolOp_eq_of_support (hs : LiftsOn s gridZ.set) (hx : SoftZ x) (c : KC)
    (h : ∀ m, kCoeff U x m ≠ 0 → s m = c) :
    kSymbolOp U s x = c • x := by
  refine kCoeff_ext hU (softZ_kSymbolOp hU hs hx) (hx.const_smul c) (fun m _ => ?_)
  rw [kCoeff_kSymbolOp hU hs hx, kCoeff_smul, Pi.smul_apply, smul_eq_mul]
  by_cases hm : kCoeff U x m = 0
  · rw [hm, mul_zero, mul_zero]
  · rw [h m hm]

variable [RotateTheory]

theorem kSymbolOp_eq_of_eigen (hs : LiftsOn s gridZ.set) (hx : SoftZ x)
    {r : K} (he : kNumber x = r • x) (c : KC) (h : ∀ m, ModeIndex m → kDeg m = r → s m = c) :
    kSymbolOp U s x = c • x :=
  kSymbolOp_eq_of_support hU hs hx c fun m hm =>
    h m (valid_kCoeff U x m hm) (eq_deg_of_eigen hU hx he hm)

/-- For a function of number one may test against eigenstates from *any* frame. -/
theorem kip2_kSymbolOp_of_eigen (hs : LiftsOn s gridZ.set) (hx : SoftZ x) (hy : SoftZ y)
    {r : K} (he : kNumber x = r • x) (c : KC) (h : ∀ m, ModeIndex m → kDeg m = r → s m = c) :
    kip2 x (kSymbolOp U s y) = c * kip2 x y := by
  rw [kip2_kSymbolOp hU hs hx hy,
    kSymbolOp_eq_of_eigen hU hs.conj hx he (conj c)
      (fun m hm hr => congrArg _ (h m hm hr)),
    kip2_smul_left, starRingEnd_self_apply]

theorem kCoeff_kSymbolOp_degree {V : Matrix ι ι ℂ} (hV : Vᴴ * V = 1)
    {S : K → KC} (hs : LiftsOn (fun m : ι → K ↦ S (kDeg m)) gridZ.set)
    (hx : SoftZ x) (m) :
    kCoeff U (kSymbolOp V (fun m ↦ S (kDeg m)) x) m = S (kDeg m) * kCoeff U x m :=
  kip2_kSymbolOp_of_eigen hV hs (softZ_kMode hU m) hx (kNumber_kMode hU m) _
    (fun _ _ hr => congrArg _ hr)

theorem kCoeff_kProj (r : K) (hx : SoftZ x) (m) :
    kCoeff U (kProj r x) m = if kDeg m ≤ r then kCoeff U x m else 0 := by
  rw [kProj, kCoeff_kSymbolOp_degree hU unitary_one
    (S := fun t => if t ≤ r then 1 else 0) (liftsOn_deg_cut r) hx]
  simp only [ite_mul, one_mul, zero_mul]

end

theorem band_kProj (r : K) (hp : 0 ≤ p) (hx : Band p x) : Band p (kProj r x) :=
  band_kSymbolOp unitary_one (liftsOn_deg_cut r) hp hx

theorem softZ_kProj (r : K) (hx : SoftZ x) : SoftZ (kProj r x) :=
  softZ_kSymbolOp unitary_one (liftsOn_deg_cut r) hx

theorem kip2_kProj (r : K) (hx : SoftZ x) (hy : SoftZ y) :
    kip2 x (kProj r y) = kip2 (kProj r x) y := by
  have e : ∀ m : ι → K, conj (if kDeg m ≤ r then (1 : KC) else 0) = (if kDeg m ≤ r then 1 else 0)
    := fun _ => by split <;> simp
  rw [kProj, kip2_kSymbolOp unitary_one (liftsOn_deg_cut r) hx hy, funext e]

theorem packetOp_kProj (r : K) : PacketOp (kProj (ι:=ι) r) :=
  packetOp_kSymbolOp unitary_one (liftsOn_deg_cut r)

variable [RotateTheory]

include hU in
theorem kProj_eq_self_iff (r : K) (hx : SoftZ x) :
    kProj r x = x ↔ ∀ m, kCoeff U x m ≠ 0 → kDeg m ≤ r := by
  constructor
  · intro he m hm
    by_contra h
    exact hm (by rw [← he, kCoeff_kProj hU r hx, ite_eq_right h])
  intro h
  refine kCoeff_ext hU (softZ_kProj r hx) hx fun m _ => ?_
  rw [kCoeff_kProj hU r hx]
  by_cases hm : kCoeff U x m = 0
  · rw [hm, ite_self]
  · rw [ite_eq_left (h m hm)]

theorem knorm2_kProj_le [IntegrationTheory] [GenericTheory] [KIPTheory] (r : K) (hx : SoftZ x) :
    knorm2 (kProj r x) ≤ knorm2 x := by
  refine knorm2_le_of_kCoeff unitary_one (softZ_kProj r hx) hx (fun m _ => ?_)
  rw [kCoeff_kProj unitary_one r hx]
  split
  · exact le_rfl
  · rw [KC.abs_zero]
    exact KC.abs_nonneg _

theorem band_kProj_of_price (hx : SoftZ x) {r : K} (hp : 0 ≤ p) (hr : Price (-2*p) r) :
    Band p (kProj r x) := by
  refine (band_iff_kCoeff unitary_one (softZ_kProj r hx) hp).mpr fun m hm => ?_
  have hi := valid_kCoeff _ _ _ hm
  refine hi.price_deg_iff.mp (hr.of_le hi.deg_nonneg ?_)
  by_contra h
  exact hm ((kCoeff_kProj unitary_one r hx m).trans (ite_eq_right h))

theorem kProj_idem (r : K) (hx : SoftZ x) : kProj r (kProj r x) = kProj r x := by
  refine (kProj_eq_self_iff unitary_one r (softZ_kProj r hx)).mpr fun m hm => ?_
  by_contra h
  exact hm ((kCoeff_kProj unitary_one r hx m).trans (ite_eq_right h))

include hU

theorem kCreate_kProj (i) (r : K) (hx : SoftZ x) :
    kCreate U i (kProj r x) = kProj (r+1) (kCreate U i x) := by
  refine kCoeff_ext hU (softZ_kCreate U i (softZ_kProj r hx))
    (softZ_kProj _ (softZ_kCreate U i hx)) fun m _ => ?_
  rw [kCoeff_kProj hU _ (softZ_kCreate U i hx),
    kCoeff_kCreate hU i (softZ_kProj r hx), kCoeff_kCreate hU i hx, kCoeff_kProj hU r hx]
  simp only [kDeg_sub, kDeg_single, sub_le_iff_le_add, smul_ite, smul_zero]

theorem kAnnih_kProj (i) (r : K) (hx : SoftZ x) :
    kAnnih U i (kProj r x) = kProj (r-1) (kAnnih U i x) := by
  refine kCoeff_ext hU (softZ_kAnnih U i (softZ_kProj r hx))
    (softZ_kProj _ (softZ_kAnnih U i hx)) fun m _ => ?_
  rw [kCoeff_kProj hU _ (softZ_kAnnih U i hx),
    kCoeff_kAnnih hU i (softZ_kProj r hx), kCoeff_kAnnih hU i hx, kCoeff_kProj hU r hx]
  simp only [kDeg_add, kDeg_single, le_sub_iff_add_le, smul_ite, smul_zero]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack

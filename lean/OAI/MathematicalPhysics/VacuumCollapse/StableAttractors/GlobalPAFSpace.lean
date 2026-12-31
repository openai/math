module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GlobalPAFDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobIntLocal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.RDom

/-!
# Weighted spaces on the model end

Use `AFWeight.space mode j δ E`. Mode `l2` uses the ℓ² sum across
dyadic scales: `Has`, `size` are respectively `WMem`, `WNorm`.
Mode `sup` takes a supremum.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

open scoped Accelerate FastAdditive

section
namespace AFWeight

inductive Mode
  | l2 | sup

variable {m : Mode}

/-- Elementary bound for nonnegative sequences, in the given mode.
The ℓ² condition uses finite sums. -/
structure SeqLe (m : Mode) (p : ℕ → ℝ) (r : ℝ) : Prop where
  nn : ∀ i, 0 ≤ p i
  le : ∀ i, p i ≤ r
  sum (h : m = .l2) (s : Finset ℕ) : ∑ i ∈ s, p i ^ 2 ≤ r ^ 2

namespace SeqLe

variable {p q : ℕ → ℝ} {r t : ℝ}

theorem nonneg (hp : SeqLe m p r) : 0 ≤ r :=
  (hp.nn 0).trans (hp.le 0)

theorem sup (hn : ∀ i, 0 ≤ p i) (hle : ∀ i, p i ≤ r) :
    SeqLe .sup p r :=
  ⟨hn, hle, fun h => nomatch h⟩

theorem l2 (hn : ∀ i, 0 ≤ p i) (hr : 0 ≤ r)
    (hs : ∀ s : Finset ℕ, ∑ i ∈ s, p i ^ 2 ≤ r ^ 2) :
    SeqLe .l2 p r :=
  ⟨hn, fun i => le_of_sq_le_sq (by simpa using hs {i}) hr, fun _ => hs⟩

theorem mono (hp : SeqLe m p r) (h : r ≤ t) : SeqLe m p t :=
  ⟨hp.nn, fun i => (hp.le i).trans h,
    fun e s => (hp.sum e s).trans (pow_le_pow_left₀ hp.nonneg h _)⟩

theorem minor (hp : SeqLe m p r) (hn : ∀ i, 0 ≤ q i) (hle : ∀ i, q i ≤ p i) :
    SeqLe m q r :=
  ⟨hn, fun i => (hle i).trans (hp.le i),
    fun e s => le_trans (Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (hn i) (hle i) _)
      (hp.sum e s)⟩

theorem zero : SeqLe m (fun _ => 0) 0 :=
  ⟨fun _ => le_rfl, fun _ => le_rfl, fun _ _ => by simp⟩

theorem mul (hp : SeqLe m p r) {c : ℝ} (hc : 0 ≤ c) :
    SeqLe m (fun i => c * p i) (c * r) := by
  refine ⟨fun i => mul_nonneg hc (hp.nn i),
    fun i => mul_le_mul_of_nonneg_left (hp.le i) hc, fun e s => ?_⟩
  simp only [mul_pow, ← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (hp.sum e s) (sq_nonneg _)

theorem add (hp : SeqLe m p r) (hq : SeqLe m q t) :
    SeqLe m (fun i => p i + q i) (r + t) := by
  refine ⟨fun i => add_nonneg (hp.nn i) (hq.nn i), fun i => add_le_add (hp.le i) (hq.le i),
    fun e s => ?_⟩
  simp only [add_sq, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
  refine add_le_add (add_le_add (hp.sum e s) (mul_le_mul_of_nonneg_left ?_ (by norm_num)))
    (hq.sum e s)
  exact (Real.sum_mul_le_sqrt_mul_sqrt ..).trans
    (mul_le_mul (Real.sqrt_le_iff.mpr ⟨hp.nonneg, hp.sum e s⟩)
      (Real.sqrt_le_iff.mpr ⟨hq.nonneg, hq.sum e s⟩) (Real.sqrt_nonneg _) hp.nonneg)

theorem summable (hp : SeqLe .l2 p r) : Summable fun i => p i ^ 2 :=
  summable_of_sum_le (fun _ => sq_nonneg _) (hp.sum rfl)

theorem norm_le (hp : SeqLe .l2 p r) : Real.sqrt (∑' i, p i ^ 2) ≤ r :=
  Real.sqrt_le_iff.mpr ⟨hp.nonneg, hp.summable.tsum_le_of_sum_le (hp.sum rfl)⟩

theorem of_summable (hn : ∀ i, 0 ≤ p i) (hs : Summable fun i => p i ^ 2) :
    SeqLe .l2 p (Real.sqrt (∑' i, p i ^ 2)) :=
  l2 hn (Real.sqrt_nonneg _) fun s =>
    (hs.sum_le_tsum s (fun _ _ => sq_nonneg _)).trans (Real.sqrt_le_iff.mp le_rfl).2

end SeqLe

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {j : ℕ} {δ r : ℝ} {f g : X 3 → E}

theorem pieceNorm_nonneg (j : ℕ) (δ : ℝ) (f : X 3 → E) (i : ℕ) :
    0 ≤ pieceNorm j δ f i :=
  hNorm_nonneg ..

namespace Mode

def mem (m : Mode) (j : ℕ) (δ : ℝ) (f : X 3 → E) : Prop :=
  match m with
  | .l2 => WMem j δ f
  | .sup => (∀ i, HOn j (piece δ f i) (zone i)) ∧ BddAbove (Set.range (pieceNorm j δ f))

def size (m : Mode) (j : ℕ) (δ : ℝ) (f : X 3 → E) : ℝ :=
  match m with
  | .l2 => WNorm j δ f
  | .sup => ⨆ i, pieceNorm j δ f i

private theorem zonal (h : m.mem j δ f) (i : ℕ) : HOn j (piece δ f i) (zone i) :=
  match m with
  | .l2 => h.1 i
  | .sup => h.1 i

theorem seq (h : m.mem j δ f) : SeqLe m (pieceNorm j δ f) (m.size j δ f) := by
  cases m with
  | l2 => exact SeqLe.of_summable (pieceNorm_nonneg _ _ _) h.2
  | sup => exact SeqLe.sup (pieceNorm_nonneg _ _ _) (le_ciSup h.2)

open RawSpace
variable [FiniteDimensional ℝ E]

private theorem of_seq {p : ℕ → ℝ} (hs : SeqLe m p r)
    (hz : ∀ i, (hOnSpace j (zone i) E).Bd (p i) (piece δ f i)) :
    m.mem j δ f ∧ m.size j δ f ≤ r := by
  have h := hs.minor (pieceNorm_nonneg j δ f) (fun i => (hz i).le)
  cases m with
  | l2 => exact ⟨⟨fun i => (hz i).has, h.summable⟩, h.norm_le⟩
  | sup =>
    exact ⟨⟨fun i => (hz i).has, ⟨r, Set.forall_mem_range.mpr h.le⟩⟩, ciSup_le h.le⟩

private theorem pbd (h : m.mem j δ f) (i : ℕ) :
    (hOnSpace j (zone i) E).Bd (pieceNorm j δ f i) (piece δ f i) :=
  ⟨zonal h i, le_rfl⟩

theorem zero :
    m.mem j δ (0 : X 3 → E) ∧ m.size j δ (0 : X 3 → E) ≤ 0 := by
  apply of_seq SeqLe.zero
  intro i
  have : piece δ (0 : X 3 → E) i = 0 := funext fun _ => smul_zero _
  rw [this]
  exact bd_zero _

theorem add (hf : m.mem j δ f) (hg : m.mem j δ g) :
    m.mem j δ (f + g) ∧ m.size j δ (f + g) ≤ m.size j δ f + m.size j δ g := by
  apply of_seq ((seq hf).add (seq hg))
  intro i
  have : piece δ (f + g) i = piece δ f i + piece δ g i := funext fun _ => smul_add ..
  rw [this]
  exact (pbd hf i).add (pbd hg i)

theorem smul (hf : m.mem j δ f) (c : ℝ) :
    m.mem j δ (c • f) ∧ m.size j δ (c • f) ≤ |c| * m.size j δ f := by
  apply of_seq ((seq hf).mul (abs_nonneg c))
  intro i
  have : piece δ (c • f) i = c • piece δ f i := funext fun _ => smul_comm _ c _
  rw [this]
  exact (pbd hf i).smul c

theorem smul_eq (hf : m.mem j δ f) (c : ℝ) :
    m.size j δ (c • f) = |c| * m.size j δ f := by
  refine le_antisymm (smul hf c).2 ?_
  by_cases hc : c = 0
  · simpa only [hc, abs_zero, zero_mul] using (seq (smul hf c).1).nonneg
  have h := (smul (smul hf c).1 c⁻¹).2
  rwa [inv_smul_smul₀ hc, abs_inv, le_inv_mul_iff₀ (abs_pos.mpr hc)] at h

end Mode

/-- Weighted space in the given dyadic summability mode. -/
def space (m : Mode) (j : ℕ) (δ : ℝ) (F : Type)
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] :
    RawSpace (X 3 → F) where
  Has := m.mem j δ
  size := m.size j δ
  zero := Mode.zero.1
  add hf hg := (Mode.add hf hg).1
  smul c _ hf := (Mode.smul hf c).1
  nonneg hf := (Mode.seq hf).nonneg
  add_le hf hg := (Mode.add hf hg).2
  size_smul c _ hf := Mode.smul_eq hf c

variable [FiniteDimensional ℝ E]

theorem space_zonal (h : (space m j δ E).Has f) (i : ℕ) :
    HOn j (piece δ f i) (zone i) :=
  Mode.zonal h i

theorem bd_seq (h : (space m j δ E).Bd r f) : SeqLe m (pieceNorm j δ f) r :=
  (Mode.seq h.has).mono h.le

theorem bd_zonal (h : (space m j δ E).Bd r f) (i : ℕ) :
    (hOnSpace j (zone i) E).Bd r (piece δ f i) :=
  ⟨space_zonal h.has i, (bd_seq h).le i⟩

theorem bd_of_seq {p : ℕ → ℝ} (hs : SeqLe m p r)
    (hz : ∀ i, (hOnSpace j (zone i) E).Bd (p i) (piece δ f i)) :
    (space m j δ E).Bd r f :=
  ⟨(Mode.of_seq hs hz).1, (Mode.of_seq hs hz).2⟩

theorem bd_sup_iff : (space .sup j δ E).Bd r f ↔
    ∀ i, (hOnSpace j (zone i) E).Bd r (piece δ f i) :=
  ⟨bd_zonal, fun hz =>
    bd_of_seq (p := fun _ => r) (SeqLe.sup (fun i => (hz i).nonneg) (fun _ => le_rfl)) hz⟩

end AFWeight
end

open AFWeight

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Sequence bound in the weighted space. -/
abbrev WDom (m : Mode) (j : ℕ) (δ : ℝ) (f : ℋ (X 3 → E)) (r : ℋ ℝ) : Prop :=
  RDom (space m j δ E) f r

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

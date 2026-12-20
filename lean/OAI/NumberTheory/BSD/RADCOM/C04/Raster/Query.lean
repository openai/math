module
public import OAI.NumberTheory.BSD.RADCOM.C04.Raster.Frame

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C04.Raster

open QMat

variable {g : ℕ} {P P' : Type}

/-- Active axes, and labels (we include labels even on inactive axes). -/
@[ext] structure Mask (g : ℕ) (P : Type) where
  active : Finset (Fin g)
  label : Fin g → P

namespace Mask

def All (good : P → Prop) (m : Mask g P) : Prop := ∀ i, good (m.label i)

def map (f : P → P') (m : Mask g P) : Mask g P' := ⟨m.active, f ∘ m.label⟩

@[simp] lemma active_map (f : P → P') (m : Mask g P) :
    (m.map f).active = m.active := rfl
@[simp] lemma label_map (f : P → P') (m : Mask g P) (i) :
    (m.map f).label i = f (m.label i) := rfl

lemma All.map {m : Mask g P} {good : P → Prop} {good' : P' → Prop} {f : P → P'}
    (h : m.All good) (hf : ∀ x, good x → good' (f x)) :
    (m.map f).All good' :=
  fun i => hf _ (h i)

lemma map_congr {f₁ f₂ : P → P'} {m : Mask g P} (h : m.All (fun x => f₁ x = f₂ x)) :
    m.map f₁ = m.map f₂ :=
  Mask.ext rfl (funext fun i => h i)

/-- Scoring function for ages, ignoring the labels. -/
def score (m : Mask g P) (y : Fin g → ℝ) : ℝ := ∑ i ∈ m.active, y i

@[simp] lemma score_map (f : P → P') (m : Mask g P) (y) :
    (m.map f).score y = m.score y := rfl

variable [Zero P] [Zero P']

def empty : Mask g P := ⟨∅, fun _ => 0⟩

def single (i : Fin g) (p : P) : Mask g P :=
  ⟨{i}, fun j => if j = i then p else 0⟩

def pair (i j : Fin g) (p q : P) : Mask g P :=
  ⟨{i, j}, fun k => if k = i then p else if k = j then q else 0⟩

@[simp] lemma active_empty : (empty : Mask g P).active = ∅ := rfl
@[simp] lemma label_empty (i : Fin g) : (empty : Mask g P).label i = 0 := rfl

@[simp] lemma active_single (i : Fin g) (p : P) : (single i p).active = {i} := rfl
lemma label_single (i : Fin g) (p : P) (k : Fin g) :
    (single i p).label k = if k = i then p else 0 := rfl

@[simp] lemma active_pair (i j : Fin g) (p q : P) : (pair i j p q).active = {i, j} := rfl
lemma label_pair (i j : Fin g) (p q : P) (k : Fin g) :
    (pair i j p q).label k = if k = i then p else if k = j then q else 0 := rfl

@[simp] lemma label_single_self (i : Fin g) (p : P) : (single i p).label i = p := by
  simp [label_single]

@[simp] lemma label_pair_left (i j : Fin g) (p q : P) : (pair i j p q).label i = p := by
  simp [label_pair]

lemma label_pair_right {i j : Fin g} (h : i ≠ j) (p q : P) : (pair i j p q).label j = q := by
  simp [label_pair, h.symm]

@[simp] lemma score_empty (y) : (empty : Mask g P).score y = 0 := by simp [score]

@[simp] lemma score_single (i : Fin g) (p : P) (y) : (single i p).score y = y i := by
  simp [score]

lemma score_pair {i j : Fin g} (h : i ≠ j) (p q : P) (y) :
    (pair i j p q).score y = y i + y j := by simp [score, h]

lemma map_empty {f : P → P'} (hf : f 0 = 0) : (empty : Mask g P).map f = empty :=
  Mask.ext rfl (funext fun _ => hf)

lemma map_single {f : P → P'} (hf : f 0 = 0) (i : Fin g) (p) :
    (single i p).map f = single i (f p) := by
  refine Mask.ext rfl (funext fun k => ?_)
  simp [label_single, apply_ite f, hf]

lemma map_pair {f : P → P'} (hf : f 0 = 0) (i j : Fin g) (p q) :
    (pair i j p q).map f = pair i j (f p) (f q) := by
  refine Mask.ext rfl (funext fun k => ?_)
  simp [label_pair, apply_ite f, hf]

variable {good : P → Prop}

lemma all_empty (h : good 0) : (empty : Mask g P).All good := fun _ => h

lemma all_single (h : good 0) {p} (hp : good p) (i : Fin g) :
    (single i p).All good := by
  intro k
  rw [label_single]
  split <;> assumption

lemma all_pair (h : good 0) {p q} (hp : good p) (hq : good q) (i j : Fin g) :
    (pair i j p q).All good := by
  intro k
  rw [label_pair]
  split
  · exact hp
  split <;> assumption

end Mask

/-- Address. -/
inductive Query (g : ℕ) (P : Type)
  | axis (m : Mask g P)
  | ray (v : QRow ℕ) (p : P)

namespace Query

def Valid : Query g P → Prop
  | axis _ => True
  | ray v _ => Ray g v

def All (good : P → Prop) : Query g P → Prop
  | axis m => m.All good
  | ray _ p => good p

/-- Frame match condition. Only need axis-case when diagonal, except
for bare boxes. -/
def Match [Zero P] (r : Frame g) (q : Query g P) (m : Mask g P) : Prop :=
  match q with
  | axis m' => m = m' ∧ (m'.active = ∅ ∨ r.φ = 1)
  | ray v p => ∃ i, r.row i = v ∧ m = Mask.single i p

def map (f : P → P') : Query g P → Query g P'
  | axis m => axis (m.map f)
  | ray v p => ray v (f p)

@[simp] lemma map_axis (f : P → P') (m : Mask g P) :
    (axis m).map f = axis (m.map f) := rfl
@[simp] lemma map_ray (f : P → P') (v) (p) :
    (ray v p : Query g P).map f = ray v (f p) := rfl

variable {q : Query g P}

lemma Valid.map (h : q.Valid) (f : P → P') : (q.map f).Valid := by
  cases q <;> exact h

lemma All.map {good : P → Prop} {good' : P' → Prop} {f : P → P'}
    (h : q.All good) (hf : ∀ x, good x → good' (f x)) : (q.map f).All good' := by
  cases q with
  | axis m => exact Mask.All.map h hf
  | ray v p => exact hf p h

lemma map_congr {f₁ f₂ : P → P'} (h : q.All (fun x => f₁ x = f₂ x)) :
    q.map f₁ = q.map f₂ := by
  cases q with
  | axis m => exact congrArg axis (Mask.map_congr h)
  | ray v p => exact congrArg (ray v) h

lemma All.mono {good good' : P → Prop} (h : q.All good) (hg : ∀ x, good x → good' x) :
    q.All good' := by
  cases q with
  | axis m => exact fun i => hg _ (h i)
  | ray v p => exact hg p h

variable [Zero P] [Zero P'] {r : Frame g} {m : Mask g P}

lemma Match.map {f : P → P'} (h : q.Match r m) (hf : f 0 = 0) :
    (q.map f).Match r (m.map f) := by
  cases q with
  | axis m' =>
    obtain ⟨rfl, he⟩ := h
    exact ⟨rfl, he⟩
  | ray v p =>
    obtain ⟨i, hi, rfl⟩ := h
    exact ⟨i, hi, Mask.map_single hf i p⟩

lemma Match.all {good : P → Prop} (h : q.Match r m) (hq : q.All good)
    (hz : good 0) : m.All good := by
  cases q with
  | axis m' =>
    obtain ⟨rfl, _⟩ := h
    exact hq
  | ray v p =>
    obtain ⟨i, _, rfl⟩ := h
    exact Mask.all_single hz hq i

end Query

/-! ## Through-weight -/

variable [AddCommGroup P]

/-- Does a wall pass through the address? Used for spread factor `L` and
anchor labels `b` killed by `L`. Only queried on valid wall rows. -/
def Hit (L : ℕ) (b : QRow ℕ × ℤ → P) (q : Query g P) (l : QRow ℕ × ℤ) : Prop :=
  match q with
  | .axis m => ∃ z : Fin g → ℤ, (∀ i, z i ≠ 0 → i ∈ m.active) ∧
      prj g l.1 = ∑ i, z i • unitRow i ∧
      L • (∑ i, z i • m.label i) = b l
  | .ray v p => v = l.1 ∧ L • p = b l

open scoped Classical

/-- Total through-weight; divide by `L^2` to get the offset in the sandwich formula. -/
def through (L : ℕ) (b : QRow ℕ × ℤ → P) (q : Query g P) : WI →ₗ[ℝ] ℝ :=
  Finsupp.linearCombination ℝ fun l => if Hit L b q l then 1 else 0

/-- Total scalar wall-weight, a crude bound. -/
def total (w : WI) : ℝ := ∑ l ∈ w.support, w l

variable {L : ℕ} {b : QRow ℕ × ℤ → P} {q : Query g P} {w : WI}

lemma through_eq : through L b q w =
    ∑ l ∈ w.support, if Hit L b q l then w l else 0 := by
  simp [through, Finsupp.linearCombination_apply, Finsupp.sum, mul_ite]

lemma through_nonneg (hw : 0 ≤ w) : 0 ≤ through L b q w := by
  rw [through_eq]
  exact Finset.sum_nonneg fun l _ => by split <;> [exact hw l; exact le_rfl]

lemma through_le_total (hw : 0 ≤ w) : through L b q w ≤ total w := by
  rw [through_eq]
  exact Finset.sum_le_sum fun l _ => by split <;> [exact le_rfl; exact hw l]

lemma Hit.through_single {l} (h : Hit L b q l) (t : ℝ) :
    through L b q (Finsupp.single l t) = t := by simp [through, h]

lemma Hit.axis_unit {m : Mask g P} {i} (hi : i ∈ m.active) {n}
    (h : L • m.label i = b (unitRow i.val, n)) :
    Hit L b (.axis m) (unitRow i.val, n) := by
  refine ⟨fun k => if k = i then 1 else 0, ?_, ?_, ?_⟩
  · intro k
    by_cases hk : k = i
    · subst k; exact fun _ => hi
    · simp [hk]
  · simp [ite_smul]
  · simpa [ite_smul]

lemma Hit.axis_add {m : Mask g P} {i j} (hi : i ∈ m.active) (hj : j ∈ m.active)
    {n} (h : L • (m.label i + m.label j) = b (unitRow i.val + unitRow j.val, n)) :
    Hit L b (.axis m) (unitRow i.val + unitRow j.val, n) := by
  refine ⟨fun k => (if k = i then 1 else 0) + (if k = j then 1 else 0), ?_, ?_, ?_⟩
  · intro k
    by_cases hk : k = i
    · subst k; exact fun _ => hi
    by_cases hk' : k = j
    · subst k; exact fun _ => hj
    simp [hk, hk']
  · simp [add_smul, ite_smul, Finset.sum_add_distrib]
  · simpa [add_smul, ite_smul, Finset.sum_add_distrib] using h

/-- Offset exactness for single-ray loci: only the selected wall label
can contribute, assuming eventual anchor separation on the support. -/
lemma through_ray {v : QRow ℕ} {j} {p : P} (hp : L • p = b (v, j))
    (sep : ∀ k, (v, k) ∈ w.support → b (v, j) = b (v, k) → j = k) :
    through L b (.ray v p : Query g P) w = w (v, j) := by
  rw [through_eq, Finset.sum_eq_single (v, j)]
  · rw [ite_eq_left]
    exact ⟨rfl, hp⟩
  · rintro ⟨v', k⟩ hl ne
    rw [ite_eq_right]
    rintro ⟨hv, hb⟩
    change v = v' at hv
    subst v'
    exact ne (by rw [sep k hl (hp.symm.trans hb)])
  · intro hz
    simp [Finsupp.notMem_support_iff.mp hz]

end OAI.NumberTheory.BSD.RADCOM.C04.Raster

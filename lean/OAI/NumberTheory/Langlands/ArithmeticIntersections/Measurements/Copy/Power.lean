module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Window
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Pi

/-!
# Independent replicas amplify gap
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Copy

open Filter MeasureTheory
open scoped ENNReal Topology RealInnerProductSpace

section

variable {D : ProbeData} {L : Type} [Finite L]

def reps (n : ℕ) (s : State D L) : State D (Fin n → L) :=
  ⨆ i, s.pull (fun l => l i)

private def backdrop (n : ℕ) (x : Probe D L) : Probe D (Fin n → L) :=
  ∏ i, x.pull (fun l => l i)

private lemma priced (n : ℕ) (s : State D L) (x : Probe D L) :
    ((reps n s).val * backdrop n x).price = n • (s.val * x).price := by
  simp only [reps,State.val_iSup_prod,State.val_pull,backdrop,
    ← Finset.prod_mul_distrib,← Probe.pull_mul,Probe.price_pi]
  simp

private lemma cancel {n : ℕ} (hn : n ≠ 0) {x y : EReal} (h : n • x ≤ n • y) : x ≤ y := by
  simp only [EReal.nsmul_eq_mul, ← EReal.coe_natCast] at h
  have g := mul_le_mul_of_nonneg_left h
    (show (0 : EReal) ≤ ↑((n : ℝ)⁻¹) by positivity)
  rwa [← mul_assoc,← mul_assoc,← EReal.coe_mul,inv_mul_cancel₀ (by positivity),
    EReal.coe_one,one_mul,one_mul] at g

lemma power_gap (n : ℕ) (s u : State D L) :
    n * s.gap u ≤ (reps n s).gap (reps n u) := by
  by_cases hn : n = 0
  · simp [hn]
  have hp : (n : ℝ≥0∞) ≠ 0 := by positivity
  set d := (reps n s).gap (reps n u)
  by_cases hd : d = ∞
  · simp [hd]
  let c := d / n
  have he : n * c = d := ENNReal.mul_div_cancel hp (by simp)
  refine le_trans ?_ he.le
  refine mul_le_mul' le_rfl (State.gap_le (Probe.le_iff_price.mpr fun x => cancel hn ?_))
  rw [Probe.shift_mul,Probe.price_shift,nsmul_add,← priced,← priced,
    ← EReal.coe_ennreal_nsmul,nsmul_eq_mul,he,← Probe.price_shift,← Probe.shift_mul]
  exact Probe.price_mono (mul_le_mul' (Probe.gap_bound hd) le_rfl)

end

variable {p : ℕ} [Fact p.Prime]
variable {N L : Type} [Finite L] {w : Window p N} {s : w.State L}
variable {X : Type} [Finite X]
variable {z : Book N}

def replica (n : ℕ) (s : w.State L) : w.State (Fin n → L) :=
  ⨆ i, w.pull (fun l => l i) s

def times (n : ℕ) (x : L → X) (l : Fin n → L) (i) := x (l i)

lemma record_pi {I : Type} [Finite I] {Y : I → Type} [∀ i, Finite (Y i)]
    (x : ∀ i, L → Y i) :
    w.record z (fun l i => x i l) = ⨆ i, w.record z (x i) := by
  funext; rw [iSup_apply]; exact Scene.record_pi ..

lemma held_pi {I : Type} [Finite I] {Y : I → Type} [∀ i, Finite (Y i)]
    (x : ∀ i, L → Y i) :
    w.Held s z (fun l i => x i l) ↔ ∀ i, w.Held s z (x i) := by
  simp only [w.held_iff, record_pi, w.free_iSup]

lemma replica_record (n) (x : L → X) :
    w.record z (times n x) = replica n (w.record z x) := by
  unfold times
  rw [record_pi (fun i (l : Fin n → L) => x (l i))]
  simp only [replica,w.pull_record]; rfl

lemma replica_proj (s : w.State L) {n} (i : Fin n) :
    w.Free (replica n s) (w.pull (fun l => l i) s) :=
  State.Free.of_le (le_iSup (fun j => w.pull (fun l : Fin n → L => l j) s) i)

lemma replica_held {x : L → X} (hx : w.Held s z x) (n) :
    w.Held (replica n s) z (times n x) :=
  (held_pi _).mpr fun i => (hx.pull _).mono (replica_proj _ i)

lemma replica_gap (n : ℕ) (s u : w.State L) :
    n * w.gap s u ≤ w.gap (replica n s) (replica n u) := by
  rw [← nsmul_eq_mul]
  refine le_of_tendsto_of_tendsto'
    ((State.tendsto_gap ..).const_smul n) (State.tendsto_gap ..) fun j => ?_
  simp only [replica,iSup_apply,nsmul_eq_mul]
  exact power_gap ..

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Copy

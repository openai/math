module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates.AmplifiedTestsProof
import all OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates.TuningProof
import all OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates.ChromaticProof
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates.FourierRealizationProof
public import OAI.AlgebraicGeometry.ZilberPink.Nonstandard.BoundedCost

/-!
# Absolute sonic detection

Adapt ChromaticProof, TuningProof and SonicProof of FourierGates,
with mesh in place of compactness.

-/

@[expose] public noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Lengths
open OAI.NumberTheory.Transcendence
open PeriodBounds HodgeBounds FourierGates
open OAI.NumberTheory.Transcendence.Schanuel Presentation ShiftedLattice VolumeComparison Set Filter

namespace Screen
open Nonstandard

def fuzz (L ε : ℝ) : ℝ := min ε (min ε (ε ^ 2) / (6*L+1))

def net (L d : ℝ) : Finset ℝ :=
  (Finset.range (⌊(L+L)/d⌋₊+1)).image fun i : ℕ => -L + i*d

variable {L ε d : ℝ}

private lemma net_cover (hd : 0 < d) (t : ℝ) (ht : t ∈ Icc (-L) L) :
    ∃ x ∈ net L d, dist (-t) x < d := by
  let i := ⌊(L-t)/d⌋₊
  have hi : i ≤ ⌊(L+L)/d⌋₊ := Nat.floor_mono
    (div_le_div_of_nonneg_right (by linarith only [ht.1]) hd.le)
  refine ⟨_, Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr (Nat.lt_succ_of_le hi), rfl⟩, ?_⟩
  rw [Real.dist_eq, abs_lt]
  have hi' : i*d ≤ L-t := (le_div_iff₀ hd).mp (Nat.floor_le
    (div_nonneg (sub_nonneg.mpr ht.2) hd.le))
  have hi'' : L-t < (i+1:ℝ)*d := (div_lt_iff₀ hd).mp (Nat.lt_floor_add_one _)
  constructor <;> linarith

private lemma net_bound (hL : 0 ≤ L) (hd : 0 < d) (x : ℝ) (hx : x ∈ net L d) :
    |x| ≤ L := by
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
  have hi' := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  have hi'' := (le_div_iff₀ hd).mp ((Nat.le_floor_iff (by positivity)).mp hi')
  rw [abs_le]
  constructor
  · exact le_add_of_nonneg_right (by positivity)
  · linarith

private lemma fuzz_pos (hL : 0 ≤ L) (he : 0 < ε) : 0 < fuzz L ε := by
  unfold fuzz
  positivity

private lemma compare (hL : 0 ≤ L) (he : 0 < ε) (u v : Color)
    (hu : Color.Fixed L u) (hv : Color.Fixed L v)
    (points : ∀ x ∈ net L (fuzz L ε / 3), |u.C (-x) - v.C (-x)| ≤ fuzz L ε / 3) :
    Color.Close L ε u v := by
    let δ := fuzz L ε
    have hd : 0 < δ := fuzz_pos hL he
    have td : 0 < δ/3 := by positivity
    have close t (ht : t ∈ Icc (-L) L) : |u.C t - v.C t| ≤ δ := by
      obtain ⟨x,hx,d⟩ := net_cover td t ht
      have p : _ ≤ δ/3 := points x hx
      rw [← neg_neg x, dist_neg_neg] at d
      have a := hu.lip.dist_le_mul t (-x)
      have b := hv.lip.dist_le_mul (-x) t
      rw [dist_comm _ t] at b
      simp only [NNReal.coe_one, one_mul] at a b
      rw [← Real.dist_eq] at p ⊢
      exact (dist_triangle4 _ _ _ _).trans
        ((add_le_add (add_le_add (a.trans d.le) p) (b.trans d.le)).trans_eq (by ring))
    have sm : 6*L*δ ≤ min ε (ε^2) :=
      calc
        _ ≤ δ*(6*L+1) := by linarith only [hd]
        _ ≤ _ := (le_div_iff₀ (by positivity)).mp (min_le_right ..)
    have b := (moment_bound hL hu hv close).trans sm
    refine ⟨fun t ht => (close t ht).trans (min_le_left ..), b.trans (min_le_left ..), ?_⟩
    refine le_of_sq_le_sq ?_ he.le
    refine le_trans ?_ (b.trans (min_le_right ..))
    rw [sq_sub_sq, abs_mul, sq]
    gcongr 1
    refine (abs_sub u.d v.d).trans ?_
    rw [abs_of_nonneg hu.nonneg, abs_of_nonneg hv.nonneg]
    exact le_abs_self _

private lemma tune (M : ℝ) (hM : 0 ≤ M) (he : 0 < ε) :
    Sufficient M ε (net (2*M) (fuzz (2*M) ε / 3)) (fuzz (2*M) ε / 3) := by
    have g := compare (by positivity : 0 ≤ 2*M) he
    intro _ K ι _ a w X F F' o p R hR ol pl ofc pfc same
    have u : Strip o.I o.ref (2*M*R) := ofc.strip.mono (by linarith only [ol])
    have v : Strip p.I p.ref (2*M*R) := pfc.strip.mono (by linarith only [pl])
    have close : Color.Close (2*M) ε (o.color R) (p.color R) := by
      refine g _ _ (chromatic.fixed o _ _ hR ol ofc) (chromatic.fixed p _ _ hR pl pfc) ?_
      intro x hx
      simp only [Optic.color, neg_mul, rescale hR]
      have hp : (0:ℝ) < w.P := Nat.cast_pos.mpr (NeZero.pos _)
      have k := (rescale hp).mp (same x hx)
      rwa [mul_assoc, div_mul_cancel₀ _ hp.ne'] at k
    have inside t (ht : t ∈ Icc (-(2*M*R)) (2*M*R)) :
        |call o.I o.ref t - call p.I p.ref t| ≤ ε * R := by
      have h := close.calls (t/R) ⟨(le_div_iff₀ hR).mpr (by rw [neg_mul]; exact ht.1),
        (div_le_iff₀ hR).mpr ht.2⟩
      rwa [show t = (t/R)*R from (div_mul_cancel₀ _ hR.ne').symm, ← rescale hR]
    have all t : |call o.I o.ref t - call p.I p.ref t| ≤ ε * R := by
      rcases le_total (2*M*R) t with hi | hi
      · rw [(strip_iff.mp (u.mono hi)).2, (strip_iff.mp (v.mono hi)).2, sub_self, abs_zero]
        positivity
      rcases le_total (-(2*M*R)) t with lo | lo
      · exact inside t ⟨lo,hi⟩
      rw [left_of u lo, left_of v lo, sub_sub_sub_cancel_right, sub_sub_sub_cancel_right]
      exact inside _ ⟨le_rfl,neg_le_self (by positivity)⟩
    exact ⟨(rescale hR).mp close.gauge,all⟩

def shifts (M : ℕ) (ε : ℝ) := net (2*M) (fuzz (2*M) ε / 3)
def allowed (M : ℕ) (ε : ℝ) := (fuzz (2*M) ε / 3) / (4 * HodgeEstimate.rows M)
def ticks (M : ℕ) (ε : ℝ) := (shifts M ε).card

@[fun_prop] theorem allowed_ok : Budgeted fun p : ℕ × ℝ => allowed p.1 p.2 := by
  fun_prop (disch := positivity) [allowed, fuzz, HodgeEstimate.rows]

@[fun_prop] theorem ticks_ok : Budgeted fun p : ℕ × ℝ => ticks p.1 p.2 := by
  refine Budgeted.nat_le (f := fun p =>
    ⌈(2*p.1 + 2*p.1) / (fuzz (2*p.1) p.2 / 3)⌉₊ + 1) ?_ (fun p => ?_)
  · fun_prop (disch := positivity) [fuzz]
  · refine Finset.card_image_le.trans ?_
    rw [Finset.card_range]
    exact Nat.add_le_add_right (Nat.floor_le_ceil _) _

theorem allowed_pos (M : ℕ) (he : 0 < ε) : 0 < allowed M ε :=
  div_pos (div_pos (fuzz_pos (by positivity) he) (by norm_num)) (by unfold HodgeEstimate.rows; positivity)

theorem shifts_bound (M : ℕ) (he : 0 < ε) (x : ℝ) (hx : x ∈ shifts M ε) : |x| ≤ (↑(2 * M) : ℝ) := by
  push_cast
  exact net_bound (by positivity) (div_pos (fuzz_pos (by positivity) he) (by norm_num)) _ hx

theorem detects (M w : ℕ) (hw : w ≤ M) (he : 0 < ε) :
    Detects M w ε (shifts M ε) (allowed M ε) := by
  let := zoom
  intro _ _ _ _ _ c e e' hm hw' h
  have p : 0 < (4 * HodgeEstimate.rows M : ℝ) := by unfold HodgeEstimate.rows; positivity
  exact tune M (by positivity) he _ _ _ c.pos (e.width M (hw'.trans hw)) (e'.width M (hw'.trans hw))
    e.report.toFacts e'.report.toFacts
    (fun _ => HodgeEstimate.read_le h hm (le_of_eq (mul_div_cancel₀ _ p.ne')))

end Screen
end OAI.AlgebraicGeometry.ZilberPink.Lengths

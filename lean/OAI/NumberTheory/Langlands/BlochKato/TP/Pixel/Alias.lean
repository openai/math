module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Pixel.LiftObs
public import OAI.NumberTheory.Langlands.BlochKato.TP.Pixel.Tower
public import OAI.NumberTheory.Langlands.MotionPeriod

/-!
# Pixel: aliases at good primes

P9 TP.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Pixel

set_option linter.unusedSectionVars false

open Real TimeGroup Set Filter _root_.Topology
open scoped NNReal

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]

lemma pier_fin (v : FinPlace ℚ) : pier v.p = v.toPlace := by
  change pier (FinPlace.ratEquiv v) = _
  rw [pier, Equiv.symm_apply_apply]

variable {x y : TimeGroup K} {q : Nat.Primes} {l : LieQuotient K}

lemma Alias.jump (h : Alias (pier q) x y) :
    y.1.toAdd - x.1.toAdd ∈ grid (logPrime q) := by
  obtain ⟨a,r,d⟩ := alias_iff.mp h
  have g : (x⁻¹ * y).1.toAdd ∈ grid a.rational.period :=
    a.hasPeriod.mem_grid ⟨_,d⟩
  have e : a.rational.period = logPrime q := by simp [r,pier,logPrime]
  rw [show y.1.toAdd - x.1.toAdd = (x⁻¹ * y).1.toAdd by simp; ring, ← e]
  exact g

lemma Alias.near (h : Alias (pier q) x y)
    (d : |x.1.toAdd - y.1.toAdd| < logPrime q) :
    x.1 = y.1 := by
  rw [abs_sub_comm] at d
  by_contra ne
  exact d.not_ge (grid_dist ((abs_nonneg _).trans_lt d) h.jump
    (sub_ne_zero.mpr (fun e => ne (by simpa using e.symm))))

lemma Alias.color (h : Alias (pier q) x y) (g : Good l q) (e : x.1 = y.1) :
    TimeGroup.map l.proj x = TimeGroup.map l.proj y := by
  obtain ⟨a,r,d⟩ := alias_iff.mp h
  rw [show x⁻¹ * y = (1,x.2⁻¹ * y.2) from Prod.ext (by simp [e]) rfl] at d
  have := g.unram a r _ d
  rw [map_mul,map_inv,inv_mul_eq_one] at this
  exact Prod.ext e this

def InPort (q : Nat.Primes) (c : ℝ) (x : TimeGroup K) : Prop :=
  |x.1.toAdd - c| ≤ logPrime q / 2 + 1/5

lemma Alias.phase (h : Alias (pier q) x y) (tall : 4 < logPrime q)
    {c d : ℝ} (a : InPort q c x) (b : InPort q d y)
    (aligned : ∃ w : ℤ, d = c + w * logPrime q) :
    x.1.toAdd - c = y.1.toAdd - d ∨
      (cuff (x.1.toAdd - c) = 0 ∧ cuff (y.1.toAdd - d) = 0) := by
  classical
  refine or_iff_not_imp_left.mpr fun ne => ?_
  have pos : 0 < logPrime q := by linarith
  have in_grid : x.1.toAdd - c - (y.1.toAdd - d) ∈ grid (logPrime q) := by
    have j := h.jump
    rw [grid_pos pos] at j ⊢
    obtain ⟨k,hk⟩ := j
    obtain ⟨w,e⟩ := aligned
    exact ⟨w-k, by push_cast; linarith⟩
  have e := (grid_dist pos in_grid (sub_ne_zero.mpr ne)).trans (abs_sub ..)
  unfold InPort at a b
  constructor <;> refine le_antisymm ?_ (cuff_nonneg _)
  all_goals rw [← not_lt, cuff_pos]; linarith

lemma Alias.cuffed_eq (h : Alias (pier q) x y) (g : Good l q)
    {c} (a : InPort q c x) (b : InPort q c y) {α} (r : Letter l α) :
    cuffed c α x = cuffed c α y := by
  rcases h.phase g.tall a b ⟨0, by simp⟩ with e|⟨i,j⟩
  · have d : x.1 = y.1 := by simpa using e
    rw [cuffed,cuffed,r.fiber (h.color g d),e]
  · simp [cuffed,i,j]

end OAI.NumberTheory.Langlands.BlochKato.TP.Pixel

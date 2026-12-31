module

public import OAI.NumberTheory.Langlands.BlochKato.HS.Layer
public import OAI.NumberTheory.Langlands.BlochKato.HS.Canopy.Formula.Regular
public import OAI.NumberTheory.Langlands.Degree.GridEnergy
import Mathlib.Tactic.FinCases

/-!
# Regular-cut Hölder continuity

Glue the common-enlargement lemma to layer energy bounds.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.HS

open scoped ENNReal

variable {L : Type} [CompleteLattice L]

namespace Canopy

private def triple {x z : L} (h : x ≤ z) : FlagChain L 3 where
  cut i := match i with
    | 0 => ⊥
    | 1 => x
    | 2 => z
    | 3 => ⊤
  mono := by
    rw [Fin.monotone_iff_le_succ]
    intro i
    fin_cases i
    · exact bot_le
    · exact h
    · exact le_top
  cut_zero := rfl
  cut_last := rfl

variable [Ranked L] [CutOK L] {D : Degree L} {x y : L} (h : Formula.{0})
include h

private lemma split_two {B : ℝ} (hb : 0 ≤ B)
    (hx : D.gridEnergy (.two x) ≤ ENNReal.ofReal B) :
    ∃ fx : D x ≠ ⊥, Cap (D.low fx) B ∧ Cap (D.high fx) B := by
  rw [Degree.gridEnergy, Fin.sum_univ_two] at hx
  have l : D.sliceEnergy (bot_le (a := x)) ≤ ENNReal.ofReal B :=
    le_self_add.trans hx
  have r : D.sliceEnergy (le_top (a := x)) ≤ ENNReal.ofReal B :=
    le_add_self.trans hx
  have fx := ((D.sliceEnergy_lt_top _).mp (r.trans_lt ENNReal.ofReal_lt_top)).1
  exact ⟨fx, (h.slice hb ..).mpr l, (h.slice hb ..).mpr r⟩

private lemma bound_triple {B : ℝ} (hb : 0 ≤ B) (hxy : x ≤ y)
    {fx : D x ≠ ⊥} {fy : D y ≠ ⊥}
    (lx : Cap (D.low fx) B) (my : Cap (D.slice hxy fx fy) (2*B)) (uy : Cap (D.high fy) (6*B)) :
    D.gridEnergy (triple hxy) ≤ ENNReal.ofReal (9*B) := by
  rw [Degree.gridEnergy, Fin.sum_univ_three,
    show 9*B = B+2*B+6*B by ring, ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_add hb (by positivity)]
  apply add_le_add
  · exact add_le_add ((h.slice hb ..).mp lx) ((h.slice (by positivity) ..).mp my)
  · exact (h.slice (by positivity) ..).mp uy

end Canopy

variable [Ranked L] [CutOK L] {H : Type} [NormedAddCommGroup H]

omit [CutOK L] in
lemma path_diff_sq (d : L → H) {n} (C : FlagChain L n) (i) :
    dist (d (C.hi i)) (d (C.lo i)) ^ 2 ≤ pathEnergy d C * C.mass i := by
  rcases (C.le i).eq_or_lt with e | e
  · simp [FlagChain.mass,e]
  rw [dist_eq_norm, ← div_le_iff₀ (C.mass_pos.mpr e)]
  exact Finset.single_le_sum (f := fun i => ‖d (C.hi i)-d (C.lo i)‖ ^ 2 / C.mass i)
    (fun j _ => div_nonneg (sq_nonneg _) (C.mass_nonneg j)) (Finset.mem_univ i)

/-- All flags with all-sample squared slope budget ≤ B admit layer bounds
if path energy has a uniform bound for grid budget up to 9B. -/
lemma layerBound_of_energy
    (h : Canopy.Formula.{0})
    {D : Degree L} {S : Set (Score2 L)} {d : L → H}
    (hd : d ⊥ = 0)
    {B E : ℝ} (hb : 0 < B) (he : 0 ≤ E)
    (hs : ∀ x ∈ S, ∀ ⦃n⦄ (C : FlagChain L n), (∀ i, C.cut i ∈ cuts x) →
      D.gridEnergy C ≤ ENNReal.ofReal B)
    (hp : ∀ ⦃n⦄ (C : FlagChain L n), D.gridEnergy C ≤ ENNReal.ofReal (9*B) →
      pathEnergy d C ≤ E) :
    LayerBound d S (2 * √(7*E)) where
  bot := hd
  nonneg := by positivity
  holder := by
    intro x y a b hx hy ha hb'
    by_cases e : a = b
    · simp [e]
    have small {x} (hx : x ∈ S) {a} (ha : a ∈ cuts x) :=
      Canopy.split_two h hb.le (hs _ hx (.two a) (by
        intro i; fin_cases i
        · exact bot_mem_cuts _
        · exact ha
        · exact top_mem_cuts _))
    obtain ⟨fa,la,ua⟩ := small hx ha
    obtain ⟨fb,lb,ub⟩ := small hy hb'
    obtain ⟨c,ac,bc,fc,ra,rb,ma,mb,uc⟩ := Canopy.common fa fb e hb ua la ub lb
    have step {z} (zc : z ≤ c) (rz : rk c - rk z ≤ 7 * rdist a b)
        (g : D.gridEnergy (Canopy.triple zc) ≤ ENNReal.ofReal (9*B)) :
        dist (d c) (d z) ≤ √(7*E) * √(rdist a b) := by
      apply le_of_sq_le_sq _ (by positivity)
      refine (path_diff_sq d (Canopy.triple zc) 1).trans ?_
      refine (mul_le_mul (hp _ g) rz ((Canopy.triple zc).mass_nonneg 1) he).trans ?_
      rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (rdist_nonneg ..)]
      exact le_of_eq (by ring)
    refine (dist_triangle _ (d c) _).trans ?_
    rw [dist_comm _ (d c), mul_assoc, two_mul]
    exact add_le_add (step ac ra (Canopy.bound_triple h hb.le ac la ma uc))
      (step bc rb (Canopy.bound_triple h hb.le bc lb mb uc))
  energy := by
    intro x hx n C hc
    refine (hp C ((hs _ hx C (fun i => hc ⟨i,rfl⟩)).trans
      (ENNReal.ofReal_le_ofReal (by linarith)))).trans ?_
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    linarith

end OAI.NumberTheory.Langlands.BlochKato.HS

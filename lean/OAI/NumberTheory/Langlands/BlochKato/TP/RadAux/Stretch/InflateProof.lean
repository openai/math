module

public import OAI.NumberTheory.Langlands.BlochKato.TP.RadAux.Stretch.LoftSlice
import OAI.NumberTheory.Langlands.BlochKato.TP.Shape.SoundOps
import Mathlib.Tactic.Linarith

/-!
# Integer shape inflation: assembling the loft proof
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

namespace RadAux.Stretch

variable {R U : Type} [CommRing R] [AddCommGroup U] [Lattice U] [Module ℝ U]
variable {B : Budget R U} {E : Point} [Module E.R R]
variable {A : Shape B ℕ} {D : Band → U → ℝ → ℝ} (h : A.Integral E D)
variable {I J : Band} {p q : U} {s t : ℝ} {x y : R}
variable [B.toSpectrum.Resonates E] [B.FiniteLength E] [IsReduced R]
variable [IsOrderedAddMonoid U]

theorem pole (hi : I.Pos) (hp : p ≤ q) :
    loft h hi p t ≤ loft h hi q t := by
  intro x hx
  rw [test] at hx ⊢
  intro n hn k hk
  exact h.mono (hi.stretch ..) le_rfl (nsmul_le_nsmul_right hp _) le_rfl (hx n hn k hk)

variable [PosSMulMono ℝ U]

theorem closed (hi : I.Pos) {d : U} (hd : 0 ≤ d) {e : ℝ} (he : 0 ≤ e)
    (hx : ∀ ε : ℝ, 0 < ε → x ∈ loft h hi (p + ε • d) (t - ε • e)) :
    x ∈ loft h hi p t := by
  refine (mem h hi).mpr ⟨2, fun n hn => ?_⟩
  apply h.closed (hi.stretch ..) (nsmul_nonneg hd n)
  intro ε hε
  let u := (n:ℝ) * e + 1
  have u0 : 0 < u := by unfold u; positivity
  let b := min ε (1/u)
  have b0 : 0 < b := lt_min hε (by positivity)
  rw [← smul_comm n ε, ← smul_add]
  have g := pole h hi (add_le_add le_rfl (smul_le_smul_of_nonneg_right
    (min_le_left ε (1/u)) hd)) (hx b b0)
  apply (test h hi).mp g n hn
  have c : b * u ≤ 1 := (le_div_iff₀ u0).mp (min_le_right ..)
  refine (Nat.cast_le.mpr (Nat.ceil_mono ?_)).trans (ceil_minus
    (nsmul_nonneg (posPart_nonneg _) _))
  refine le_trans ?_ (sub_le_sub_right (nsmul_le_nsmul_right (le_posPart (t - b • e)) _) _)
  unfold u at c
  rw [nsmul_eq_mul, nsmul_eq_mul, smul_eq_mul]
  norm_num
  linarith

def firstFloor (A : Shape B ℕ) : Shape B ℝ where
  level I p t := AddSubgroup.closure
    {x | ∀ (n : ℕ) (hn : 0 < n) (k : ℕ), (k : ℝ) ≤ n • t⁺ →
      x ^ n ∈ A.level (I.stretch n hn) (n • p) k}

omit [IsOrderedAddMonoid U] [PosSMulMono ℝ U] in
theorem level (hi : I.Pos) (p : U) (t : ℝ) :
    (firstFloor A).level I p t = loft h hi p t := by
  refine le_antisymm ((AddSubgroup.closure_le _).mpr fun _ hx => (test h hi).mpr hx) ?_
  exact fun _ hx => AddSubgroup.subset_closure ((test h hi).mp hx)

variable (hr : B.Radial E)
include h hr

theorem onPos : (firstFloor A).OnPos where
  zero hi p := by rw [level h hi, nonpos h hi p le_rfl]
  pos hi p t := by rw [level h hi, level h hi, pos]
  mono hi hp st := by
    rw [level h hi, level h hi]
    exact (pole h hi hp).trans (lower h hi st)
  slice_mem hi hj := by
    rw [level h hi, level h hj]
    exact slice h hr hi hj
  closed hi hd he := by
    simp_rw [level h hi]
    exact closed h hi hd he
  mul hi hj := by
    rw [level h hi, level h hj, level h (add_pos' hi _)]
    exact mul h hi hj
  mul_wire hi := by
    rw [level h hi, level h (add_pos' hi _)]
    exact mul_wire h hi

theorem agreement (hi : I.Pos) (p : U) (t : ℝ) :
    A.inflate.level I p t = loft h hi p t :=
  ((onPos h hr).fill_level hi p t).trans (level h hi _ _)

theorem inflation : A.Inflated E D where
  sound := by
    refine (onPos h hr).fill_sound hr.closed ?_ ?_
    · intro I hi p t
      rw [level h hi]
      exact (tidy ..).compact
    · intro I hi p t n hn
      rw [level h hi, level h (hi.stretch ..)]
      exact calibrated h hr hi p t n hn
  level hi p k := (agreement h hr hi p k).trans (integer h hi p k)
  dime hi p _ ht := by rw [agreement h hr hi]; exact dime h hr hi p ht

end RadAux.Stretch
end OAI.NumberTheory.Langlands.BlochKato.TP

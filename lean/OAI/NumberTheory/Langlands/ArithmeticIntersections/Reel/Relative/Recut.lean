module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta.ChamberBasic
public import OAI.NumberTheory.Langlands.Study.StudyLine
import OAI.NumberTheory.Langlands.BLine.HarmBasic

/-!
# Chamber estimate: recut interpretation

Recutting a physical tag: compose with `z ↦ z^(p^n)`. Contact with the corresponding
(actual) recut tag scales with this power. Physical analytic coefficients remain
analytic, harmonic shifts / lengths remain harmonic. Thus this option is available
in describing the inputs to our relative estimate: the hypotheses of that estimate
are checked on the original chamber, after any such recut.
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel

namespace Relative.Recut

open Beta BLine Filter

variable {p : ℕ} [Fact p.Prime] (n : ℕ)

lemma eq_pow (z : C p) : F p n z = z ^ p ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.cast_succ, F_succ, ih, ← pow_mul, pow_succ]

lemma fleck (s : Stone p) (k : ℤ) : F p n (s.fleck k) = s.fleck (n + k) :=
  F_add p _ _ _

open AG in
lemma hit {k : ℤ} {d : ℚ} {z : C p} (h : Hit p k d z) :
    Hit p (n + k) (p ^ n * d) (F p n z) := by
  obtain ⟨hz, h⟩ := h
  let z₀ : unitBall (C p) := ⟨z, hz⟩
  let z₁ := pfrobPow _ p n z₀
  rw [← show (z₁ : C p) = F p n z from map_pfrobPow p n (unitBall _).subtype z₀]
  refine ⟨z₁.2, ?_⟩
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  push_cast
  rw [zpow_add₀ hp, zpow_natCast, mul_div_mul_left _ _ (pow_ne_zero _ hp)]
  have eq :
      Ainf.thetaIterate p (Cp p) (-(n + k)) (tag p z₁) =
      Ainf.thetaIterate p (Cp p) (-k) (tag p z₀) := by
    have aux : pfrobPow _ p (-(n + k)) z₁ = pfrobPow _ p (-k) z₀ := by
      calc
        _ = pfrobPow _ p (-(n + k) + n) z₀ := by rw [pfrobPow_add]; rfl
        _ = _ := by rw [show -(n + k) + n = -k by abel]
    simp only [tag, map_sub, map_natCast, Ainf.thetaIterate_teichmuller]
    exact congrArg (fun x => (p : unitBall (Cp p)) - Tilt.sharpInt x) aux
  exact (congrArg Norm.norm eq).le.trans h

private lemma distort (z a : C p) :
    dist (F p n z) a = dist z (F p (-n) a) ^ p ^ n := by
  have h := dist_F p n z (F p (-n) a)
  rwa [F_add, add_neg_cancel, F_zero, zpow_natCast, ← Nat.cast_pow, Real.rpow_natCast] at h

private lemma distort' (a b : C p) :
    dist a b = dist (F p (-n) a) (F p (-n) b) ^ p ^ n := by
  rw [← distort, F_add, add_neg_cancel, F_zero]

private lemma raise {a b c : ℝ} (ha : 0 ≤ a) (h : a ≤ max b c) :
    a ^ n ≤ max (b ^ n) (c ^ n) := by
  rw [le_max_iff] at *
  exact h.imp (fun e => pow_le_pow_left₀ ha e n) (fun e => pow_le_pow_left₀ ha e n)

def move (x : BLine (C p)) : BLine (C p) where
  toFun a := x (F p (-n) a) ^ p ^ n
  nonneg _ := pow_nonneg (x.nonneg _) _
  le_max a b := by
    rw [distort' n b a]
    exact raise _ (x.nonneg _) (x.le_max _ _)
  dist_le a b := by
    rw [distort' n a b]
    exact raise _ dist_nonneg (x.dist_le ..)

lemma move_pt (z : C p) : move n (pt z) = pt (F p n z) := by
  ext a; exact (distort n z a).symm

lemma continuous_move : Continuous (move (p := p) n) := by
  rw [BLine.continuous_iff]
  exact fun a => (continuous_eval (F p (-n) a)).pow (p ^ n)

private lemma link (x : BLine (C p)) : Tendsto (F p n) x.cn (move n x).cn := by
  apply tendsto_comap_iff.mpr
  rw [show pt ∘ (F p n) = (move n) ∘ pt by ext z; simp only [Function.comp_apply, move_pt]]
  exact ((continuous_move n).tendsto x).comp (tendsto_pt_cn x)

lemma harm {U : Set (BLine (C p))} {f} (h : HarmOn U f) :
    HarmOn (move n ⁻¹' U) (fun z => f (F p n z)) := by
  intro x hx
  obtain ⟨s, m, c, pos, ev⟩ := h (move n x) hx
  have germ (a) (ha : a ∈ s) :
      HarmAt x (fun z => m a * Real.log (dist (F p n z) a)) := by
    have hne : x (F p (-n) a) ≠ 0 := fun e =>
      (pos a ha).ne' (by
        change _ ^ p ^ n = (0 : ℝ)
        rw [e, zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)])
    simp only [distort, Real.log_pow]
    exact ((harmAt_log_dist ((x.nonneg _).lt_of_ne hne.symm)).const_mul _).const_mul _
  apply ((harmAt_const c).add (HarmAt.sum germ)).congr
  filter_upwards [(link n x).eventually ev] with z hz
  exact hz.symm

open Study Polynomial

private lemma poly_comp {f : C p → C p} (hf : f ∈ poly (C p)) :
    (fun z => f (F p n z)) ∈ poly (C p) := by
  obtain ⟨P, rfl⟩ := mem_poly.mp hf
  refine mem_poly.mpr ⟨P.comp (X ^ p ^ n), funext fun z => ?_⟩
  rw [eval_comp, eval_pow, eval_X, eq_pow]

lemma reg [IsAlgClosed (C p)] {U : Set (BLine (C p))} {f}
    (h : (line (C p)).RegOn U f) :
    (line (C p)).RegOn (move n ⁻¹' U) (fun z => f (F p n z)) := by
  intro x hx
  rw [mem_line_germ]
  obtain ⟨D, hD, approx⟩ := mem_line_germ.mp (h (move n x) hx)
  refine ⟨_, (link n x) hD, fun ε hε => ?_⟩
  obtain ⟨g, ⟨m, _, a, _, b, c, hc, eq⟩, small⟩ := approx ε hε
  exact ⟨fun z => g (F p n z),
    ⟨m, _, poly_comp n a, _, poly_comp n b, c, hc, fun _ hz => eq _ hz⟩, fun _ hz => small _ hz⟩

end Relative.Recut

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel

module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSatBounds
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.Tame.FourthTameDefs
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance

/-!
# Saturation with magnitude parameters

For an internal family, we may know estimates whose exponents depend
on the *actual magnitude exponent* of an input (say its frequency).
In a fixed moderate non-negligible range, using that exponent preserves
closedness of a specification for the purpose of saturation.

We use the clipped exponent and its compositions with affine functions.
We give `sati` rules through an auxiliary predicate `Test` for such
compositions. Activate `satBd`, `satTame` **locally** for saturation
of estimates with those exponents.
See `Recur` and `Seam`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Run.Scaling

set_option autoImplicit false

public section
noncomputable section

open scoped Sat.Tactic

variable {Z : ℋ (Type*)}

/-- Affine test on a continuous parameter. -/
@[expose] def Test (a b y : ℝ) : Prop := a ≤ b * y

section
variable {f g : (ℋ Z) → ℝ}

@[sat_rule]
lemma testAdd (hf : ∀ a b, Sat fun z : ℋ Z => Test a b (f z))
    (hg : ∀ a b, Sat fun z : ℋ Z => Test a b (g z)) (a b : ℝ) :
    Sat fun z : ℋ Z => Test a b (f z + g z) := by
  refine (Sat.all fun q : ℚ => (hf q b).or (hg (a-q) b)).iff fun z => ?_
  unfold Test
  rw [mul_add]
  constructor
  · intro h
    by_contra! hl
    obtain ⟨q, h₁, h₂⟩ := exists_rat_btwn (lt_sub_iff_add_lt.mpr hl)
    exact (h q).elim h₁.not_ge (lt_sub_comm.mp h₂).not_ge
  · exact fun h q => (le_or_gt _ _).imp_right fun hq =>
      sub_le_iff_le_add'.mpr (h.trans (add_le_add_left hq.le _))

variable (hf : ∀ a b, Sat fun z : ℋ Z => Test a b (f z))
include hf

@[sat_rule]
lemma testNeg (a b : ℝ) : Sat fun z : ℋ Z => Test a b (-f z) := by
  simpa only [Test, neg_mul, mul_neg] using hf a (-b)

@[sat_rule]
lemma testSub (hg : ∀ a b, Sat fun z : ℋ Z => Test a b (g z)) (a b : ℝ) :
    Sat fun z : ℋ Z => Test a b (f z - g z) := by
  simp_rw [sub_eq_add_neg]
  exact testAdd (g := fun z => -g z) hf (testNeg hg) a b

@[sat_rule]
lemma testMul (c a b : ℝ) : Sat fun z : ℋ Z => Test a b (c * f z) := by
  simpa only [Test, mul_assoc] using hf a (b*c)

@[sat_rule]
lemma testMul' (c a b : ℝ) : Sat fun z : ℋ Z => Test a b (f z * c) := by
  simpa only [mul_comm c] using testMul hf c a b

@[sat_rule]
lemma testDiv (c a b : ℝ) : Sat fun z : ℋ Z => Test a b (f z / c) := by
  simp_rw [div_eq_mul_inv]
  exact testMul' hf _ a b

end

section Clip
open scoped Dominance

variable (K : Scale) (l u : ℝ)

@[expose] def clamped [Cur] (y : ℝ) : ℝ :=
  max (K.val ^ l) (min (K.val ^ u) |y|)

def clipped (y : ℋ ℝ) : ℝ := Classical.epsilon fun m => K.Mag m (clamped K l u y)

lemma mag (y : ℋ ℝ) : K.Mag (clipped K l u y) (clamped K l u y) := by
  rw [clipped]
  apply Classical.epsilon_spec (p := fun m => K.Mag m (clamped K l u y))
  have hl : K.Lo l (clamped K l u y) := by unfold clamped; dominance
  have hu : K.Bd (max l u) (clamped K l u y) := by unfold clamped; dominance
  exact hu.modt.mag hl.not_negl

lemma clipped_eq {y : ℋ ℝ} {m : ℝ} (hm : m ∈ Set.Icc l u) (hy : K.Mag m y) :
    clipped K l u y = m := by
  apply (mag K l u y).unique
  unfold clamped
  dominance only [hm.left, hm.right, hy]

@[sat_rule]
lemma testClip {f : (ℋ Z) → ℋ ℝ} (h : Ptwise f) (a b : ℝ) :
    Sat fun z : ℋ Z => Test a b (clipped K l u (f z)) := by
  rcases lt_trichotomy b 0 with h₁ | rfl | h₂
  · have : Sat fun z : ℋ Z => K.Bd (a/b) (clamped K l u (f z)) := by sati
    refine this.iff fun z => ?_
    rw [Test, ← le_div_iff_of_neg' h₁]
    exact ⟨fun g => (mag K l u _).lo.le g, fun g => (mag K l u _).bd.mono g⟩
  · simp_rw [Test, zero_mul]
    exact Sat.const _
  · have : Sat fun z : ℋ Z => K.Lo (a/b) (clamped K l u (f z)) := by sati
    refine this.iff fun z => ?_
    rw [Test, ← div_le_iff₀' h₂]
    exact ⟨fun g => g.le (mag K l u _).bd, fun g => (mag K l u _).lo.mono g⟩

end Clip

variable {K : Scale} {E F ι : Type}

lemma satBd {a : (ℋ Z) → ℝ} {u : (ℋ Z) → ℋ E} [Norm E]
    (ha : ∀ b c, Sat fun z : ℋ Z => Test b c (a z))
    (hu : Ptwise u) :
    Sat fun z : ℋ Z => K.Bd (a z) (u z) := by
  refine (Sat.all fun q : ℚ => (ha q 1).or
    (show Sat (fun z : ℋ Z => K.Bd q (u z)) from by sati)).iff fun z => ?_
  simp only [Test, one_mul]
  constructor
  · intro h b hb
    obtain ⟨q, h₁, h₂⟩ := exists_rat_btwn hb
    exact ((h q).resolve_left h₁.not_ge) b h₂
  · exact fun h q => (le_total (q : ℝ) (a z)).imp_right h.mono

variable [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

lemma tame_rule (x : ℋ E) (σ c : ℝ) (u : ℋ (E → F)) :
    (Ev (CAt ⊤ u x) ∧ UCAt ⊤ u x ∧ ∀ w : List ι,
       K.Bd (c + σ * w.length) (pds w u x)) ↔ K.Tame x σ c u := by
  have h (w : List ι) :
      K.Bd (c + σ * w.length) (pds w u x) ↔
        K.g.Dom (pds w u x)
          (K.val ^ c * (w.map fun _ => K.val ^ σ).prod) := by
    have key [Cur] : K.val ^ (c + σ * w.length) = K.val ^ c * (K.val ^ σ) ^ w.length := by
      rw [Real.rpow_add K.pos, Real.rpow_mul_natCast K.pos.le]
    simp only [Scale.bd_iff_dom, key, List.map_const', List.prod_replicate]
  exact ⟨fun ⟨s, t, b⟩ => ⟨s, t, fun w _ _ => (h w).mp (b w)⟩,
    fun ⟨s, t, b⟩ => ⟨s, t, fun w => (h w).mpr (b w le_top True.intro)⟩⟩

attribute [local sat_rule] satBd

lemma satTame [Countable ι] {x : (ℋ Z) → ℋ E} {σ c : (ℋ Z) → ℝ}
    {u : (ℋ Z) → ℋ (E → F)} (hx : Ptwise x)
    (hσ : ∀ a b, Sat fun z : ℋ Z => Test a b (σ z))
    (hc : ∀ a b, Sat fun z : ℋ Z => Test a b (c z))
    (hu : Ptwise u) :
    Sat fun z : ℋ Z => K.Tame (x z) (σ z) (c z) (u z) := by
  simp_rw [← tame_rule]
  sati

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Run.Scaling

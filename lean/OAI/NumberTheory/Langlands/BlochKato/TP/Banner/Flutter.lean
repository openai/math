module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Banner.Homogenize
public import OAI.NumberTheory.Langlands.BlochKato.TP.Sum
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Growth bounds through stages

Control in families, polynomial on dyadic depth; the marker
homogenizations yield streams within prescribed superpolynomial weights.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Banner

open Filter
open scoped NNReal ENNReal

variable {E : Point} {X : Type} [AddCommGroup X] [Module E.R X]

/-- To show an equivariant operation preserves tame vectors it is enough
to test on each ball. -/
lemma tame_from_ball {Y : Type} [AddCommGroup Y] [Module E.R Y]
    (A : ACloud E X) (B : ACloud E Y) (g : A.tame →ₗ[E.R] Y)
    (h : ∀ (r : ℝ≥0) (x : A.tame), x.val ∈ A.ball r → g x ∈ B.tame)
    (w : A.tame) : g w ∈ B.tame := by
  intro c hc
  have d := ENNReal.half_pos hc.ne'
  obtain ⟨r,v⟩ := w.property _ d
  obtain e | ⟨x,hx⟩ := A.compact r
  · simpa [e] using A.zero r
  have m : x ∈ A.ball r := hx ▸ MulAction.mem_orbit_self _
  let x' : A.tame := ⟨_, A.bounded m⟩
  obtain ⟨s,u⟩ := h _ x' m _ d
  refine ⟨s, le_trans ?_ (ENNReal.add_halves c).le⟩
  unfold ACloud.fee at v ⊢
  refine E.payBind v (fun a ha => ?_)
  rw [← hx] at ha
  obtain ⟨b,hb⟩ := ha
  have eq : a • w = b • x' := Subtype.ext hb.symm
  simp only [mul_smul, ← E.equivar_linearMap g a w, eq, E.equivar_linearMap g b x']
  exact (B.fee_smul ..).trans u

variable {Y : ℕ → Type} [∀ k, AddCommGroup (Y k)] [∀ k, Module E.R (Y k)]
variable (A : ACloud E X) (B : ∀ k, ACloud E (Y k))
variable (f : ∀ k : ℕ, ℕ → X →ₗ[E.R] Y k)

def Flutter : Prop :=
  ∃ C : ℕ, ∀ (k : ℕ) (H : ℝ), 2 ≤ H →
    Control A (B k) (f k) (((2^k * H)^C).toNNReal) (.ofReal (1/H))

def song (k : ℕ) : A.tame →ₗ[E.R] (B k).tame :=
  homogenize A (B k) (f k)

def songline : A.tame →ₗ[E.R] (∀ k, Y k) :=
  LinearMap.pi fun k => (B k).tame.subtype ∘ₗ song A B f k

/-- Stage weights strictly superpolynomial. -/
def Whirl (w : ℕ → ℝ≥0) : Prop :=
  ∀ C : ℕ, ∀ᶠ k in atTop, (2^k)^C ≤ w k

variable {A B f}

lemma Flutter.often (h : Flutter A B f) (k) : Often A (B k) (f k) := by
  rintro c hc
  obtain ⟨C,g⟩ := h
  rcases eq_or_ne c ∞ with rfl | hfin
  · exact ⟨_, (g k 2 le_rfl).weaken le_top⟩
  have d := ENNReal.toReal_pos hc.ne' hfin
  let H := max 2 (1/c.toReal)
  have hH : 2 ≤ H := le_max_left ..
  refine ⟨_, (g k H hH).weaken ?_⟩
  rw [← ENNReal.ofReal_toReal hfin]
  apply ENNReal.ofReal_le_ofReal
  exact (div_le_iff₀ (by linarith)).mpr ((div_le_iff₀' d).mp (le_max_right ..))

lemma Flutter.tame (h : Flutter A B f) {w : ℕ → ℝ≥0}
    (hw : Whirl w) (hpos : ∀ k, 0 < w k) (x : A.tame) :
    songline A B f x ∈ (ACloud.pi fun k => (B k).reweight _ (hpos k)).tame := by
  have ho := h.often
  obtain ⟨C,g⟩ := h
  refine tame_from_ball _ _ _ (fun r z hz => ?_) x
  refine ACloud.pi_tame_tail _ _ (fun k => ?_) (r := r) (fun k => 2⁻¹^k) ?_ ?_
  · rw [ACloud.reweight_tame]
    exact (song A B f k z).property
  · rw [ENNReal.tsum_geometric]
    exact ENNReal.inv_ne_top.mpr
      (tsub_pos_of_lt (ENNReal.inv_lt_one.mpr ENNReal.one_lt_two)).ne'
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [hw (2*C), eventually_ge_atTop 1] with k wk hk
  have p : (2:ℝ) ≤ 2^k := le_self_pow₀ (by norm_num) (by omega)
  have le := (homogenize_tracks (ho k) z _ _ (g k _ p) r).1
  rw [A.fee_free hz, zero_add, one_div, ← inv_pow, ENNReal.ofReal_pow (by positivity),
    ENNReal.ofReal_inv_of_pos (by positivity), ← sq, ← pow_mul] at le
  norm_num at le
  change (B k).fee _ (w k * r) ≤ _
  refine le_trans ((B k).fee_anti _ ?_) le
  gcongr
  rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (by positivity)]
  exact_mod_cast wk

end OAI.NumberTheory.Langlands.BlochKato.TP.Banner

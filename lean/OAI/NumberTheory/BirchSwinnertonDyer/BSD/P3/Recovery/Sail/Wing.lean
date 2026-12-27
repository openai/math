module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Recovery.Sail.Lunge
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Seam.Switch

/-!
# Remote test pair

Envelope times translated bump; plus its transpose; plus center.
Uses norm and power estimates for the test pair.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Recovery.Sail

open Stars P2 P4 Real Set Filter
open scoped NNReal Topology

variable {F : Level} {γ : F.G} {p q : Window} {v : Place ℚ}


def germ := hill (-0.006) (-0.004) 0.003
def size (T : ℝ) : ℝ≥0 := ⟨ceiling (-T), (exp_pos _).le⟩
def wing (T : ℝ) := size T • early germ T

variable {T : ℝ}

lemma wing_band {t : ℝ} (h : 0 < wing T t) : t ∈ Icc (-T-0.01) (-T) := by
  rw [wing,Window.smul_apply,early_apply] at h
  obtain ⟨l,r⟩ := hill_band (by norm_num) (pos_of_mul_pos_right h (size T).prop)
  exact ⟨by linarith,by linarith⟩

lemma wing_current (T : ℝ) : Current (-T-0.01) (wing T) where
  band t h := ⟨(wing_band h).1,(wing_band h).2.trans (by linarith)⟩
  under t := by
    rw [wing,Window.smul_apply,early_apply]
    refine (mul_le_mul_of_nonneg_left (hill_under ..) (size T).prop).trans_eq ?_
    change ceiling (-T) * ceiling (t+T) = _
    rw [← ceiling_add]; congr 1; ring

lemma mass_wing (T : ℝ) : (wing T).mass = ceiling (-T) * germ.mass := by
  rw [wing,Window.mass_smul,mass_early]; rfl

lemma high : Tendsto (fun T => (wing T).mass) atTop atTop := by
  simp only [mass_wing]
  apply (tendsto_ceiling.comp tendsto_neg_atTop_atBot).atTop_mul_const
  apply Window.mass_pos
  have h : 0 < germ (-0.005) := by
    rw [germ, hill_top (by norm_num) (by constructor <;> norm_num)]
    exact exp_pos _
  intro e
  rw [e] at h
  exact lt_irrefl 0 h

/-- The symmetric profile still decays at rate 3/8 uniformly. -/
lemma wing_norm (hT : 0 ≤ T) (γ : F.G) (k : ℕ) :
    (ink γ (wing T)).decayNorm (3/8) k ≤
      (ink γ germ).decayNorm (3/8) k := by
  have d (p : Window) : (ink γ p).HasDecay (3/8) := Spoke.decay ..
  rw [wing, ink_smul]
  refine ((d _).norm_smul _ _).trans ?_
  rw [early,ink_shift,Seam.toProfile_right,abs_of_nonneg (NNReal.coe_nonneg _)]
  refine (mul_le_mul_of_nonneg_left ((d germ).norm_right _ _) (size T).prop).trans ?_
  rw [← mul_assoc, ← mul_assoc]
  apply mul_le_of_le_one_left ((ink γ germ).decayNorm_nonneg ..)
  dsimp; rw [show (size T : ℝ) = exp (- -T / 8) from rfl]
  rw [abs_neg,abs_of_nonneg hT, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 3/8),
    ← exp_add, ← exp_add, exp_le_one_iff]
  linarith

def twin (T : ℝ) (w : Window) : Window :=
  wing T + (wing T).transpose + w

lemma twin_norm (γ : F.G) (w : Window) (k : ℕ) :
    ∃ C, ∀ T : ℝ, 0 ≤ T → (ink γ (twin T w)).decayNorm (3/8) k ≤ C := by
  let D (γ : F.G) (p : Window) := (ink γ p).decayNorm (3/8) k
  have d (γ : F.G) (p : Window) : (ink γ p).HasDecay (3/8) := Spoke.decay ..
  have plus (p q : Window) : D γ (p+q) ≤ D γ p + D γ q := by
    unfold D; rw [ink_add]; exact (d _ _).norm_add (d _ _) k
  have rev (p : Window) : D γ p.transpose ≤ D γ⁻¹ p := by
    simpa only [← Seam.toProfile_transpose,transpose_ink,inv_inv] using (d γ⁻¹ p).norm_transpose k
  refine ⟨D γ germ + D γ⁻¹ germ + D γ w, fun T h => ?_⟩
  exact (plus _ _).trans <| add_le_add
    ((plus _ _).trans <| add_le_add (wing_norm h γ k) ((rev _).trans (wing_norm h γ⁻¹ k))) le_rfl

lemma powerful_twin (F : Level) (w : Window) (b : ℝ) :
    ∀ᶠ T in atTop, ∀ γ : F.G, Powerful b (ink γ (twin T w)) := by
  refine eventually_all.mpr fun γ => ?_
  obtain ⟨k,M,hM,ha⟩ := Seam.exists_allowance_le F
  obtain ⟨C,bound⟩ := twin_norm γ w k
  filter_upwards [eventually_ge_atTop 0,
    high.eventually (eventually_ge_atTop ((b + M*C)*Nat.card F.G))] with T hT fee
  obtain ⟨x,y,a,hx,hy⟩ := ha (ink γ (twin T w)) ink_atLevel
  have d : (ink γ (twin T w)).HasDecay (3/8) := Spoke.decay ..
  have ok : b + M * (ink γ (twin T w)).decayNorm (1/4) k ≤ (wing T).mass / Nat.card F.G := by
    rw [le_div_iff₀ (by rw [Nat.card_eq_fintype_card]; positivity)]
    refine le_trans ?_ fee
    change _ ≤ (b + M*C)*_
    gcongr
    exact (d.norm_mono (by norm_num) k).trans (bound T hT)
  refine ⟨x,y,a,(add_le_add le_rfl hx).trans (ok.trans ?_), (add_le_add le_rfl hy).trans (ok.trans ?_)⟩
  · rw [mu_ink]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    exact Window.mass_mono ((le_add_of_nonneg_right (Window.zero_le _)).trans
      (le_add_of_nonneg_right w.zero_le))
  · rw [nu_ink,twin,Window.transpose_add, Window.transpose_add, Window.transpose_transpose]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    exact Window.mass_mono ((le_add_of_nonneg_left (Window.zero_le _)).trans
      (le_add_of_nonneg_right w.transpose.zero_le))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Recovery.Sail

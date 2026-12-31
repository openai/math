module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Studio.Light
import OAI.NumberTheory.Langlands.PlacesBasic

/-!
# Fixed scalar logs
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Torch

namespace Studio

open Filter MPoly

variable {u : Ultrafilter ℕ} {F : GField}

lemma exists_flake (a : K) : ∃ p : Pin, ∀ x : PinPoint, p x = Real.log (x.abv a) := by
  obtain ⟨F,hF⟩ := (over_eventually a).exists
  obtain ⟨b,rfl⟩ := LField.mem_subfield.mp hF
  have hw : ∀ᶠ v : Place F in cofinite, Real.log (v.abv b) = 0 := by
    by_cases hb : b = 0
    · simp [hb]
    · exact (Place.eventually_abv_eq_one hb).mono fun _ h => by rw [h,Real.log_one]
  let p : Place F →₀ ℝ := .ofSupportFinite _ hw
  refine ⟨Pin.up F p, fun x => ?_⟩
  rw [Pin.up_apply, ← PinPoint.abv_place]
  rfl

def flake (a : K) : Pin := (exists_flake a).choose
lemma flake_eq (a : K) (x : PinPoint) : flake a x = Real.log (x.abv a) :=
  (exists_flake a).choose_spec x
lemma flake_exp {a : K} (ha : a ≠ 0) (x : PinPoint) : Real.exp (flake a x) = x.abv a := by
  rw [flake_eq, Real.exp_log (x.abv.pos_iff.mpr ha)]

lemma abv_le_flake (a : K) (x : PinPoint) : x.abv a ≤ Real.exp (flake a x) := by
  by_cases ha : a = 0
  · rw [ha,map_zero]; exact (Real.exp_pos _).le
  · rw [flake_exp ha]

lemma light_const (hu : (u : Filter ℕ) ≤ atTop) {a : K} (ha : a ∈ F.subfield) :
    Light u F 0 (fun _ => a) := by
  refine ⟨Eventually.of_forall fun _ => ha, fun ε he => ?_⟩
  obtain ⟨C,_,h⟩ := speck_bdd (flake a)
  filter_upwards [((fac_grows.mono_left hu).atTop_mul_const he).eventually
    (eventually_ge_atTop C)] with n hn x
  apply (abv_le_flake a x).trans
  rw [cap, Real.exp_le_exp, Voice.zero_apply, zero_add, ← mul_assoc]
  exact (le_trans (le_abs_self _) (h x)).trans (mul_le_mul_of_nonneg_right hn (speck_pos x).le)

end Studio
end OAI.NumberTheory.Langlands.BlochKato.TP.Torch

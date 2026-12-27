module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.RibbonPrice
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.GuardDefs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.GuardBasic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.GuardControl
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pole.Pins
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Below

/-!
# Guards at the quoted prices

Includes combining guards for a batch of places: contact with the
leaf pin over one place only contributes to root guards over that place.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD

open P2 P2.Rx

namespace P2

lemma Seam.guards_price {p : Seam} {b : ℝ}
    (hp : 0 ≤ p) (hb : ∀ z, p z ≠ 0 → z.t ≤ b) (v : Place ℚ) {s : ℝ} (hs : 0 ≤ s) :
    Guards (ofSeam p) (ofX (s • Pole.atBase v)) (p.price b v s • Pole.atBase v) := by
  obtain ⟨F,hF⟩ := p.toProfile.level
  exact (guard_pin hp hF (Real.exp_pos b).le (fun x hx =>
    Real.exp_le_exp.mpr (hb x hx.ne')) p.skin_nonneg
    (fun x => le_of_abs_le (p.abs_le_skin x)) p.skin_lip hs v).guards


open Guard
variable {F : Level}

lemma cost_ofX_congr (w : Place F) (P : Rx) {x y : Pole}
    (e : ∀ g : F.G, x.down F (g • w) = y.down F (g • w)) :
    cost F w P (ofX x) = cost F w P (ofX y) := by
  have d (g : F.G) : depth (g • w) (ofX x) = depth (g • w) (ofX y) := by
    funext z
    cases z <;> simp [depth,e]
  cases w with
  | finite w =>
    have f (g : F.G) : weight w (g • Place.finite w) (P + ofX x) =
        weight w (g • Place.finite w) (P + ofX y) := by
      funext z
      cases z <;> simp [weight,e]
    simp only [cost, finiteCost, finiteSum, d, f]
  | infinite w =>
    simp only [cost, archCost, archEval, ray, d, x_add, x_ofX, Pole.down_add, e, seam_add, seam_ofX]


lemma cost_pin_uniform (w : Place F) (P : Rx) (a : Place ℚ →₀ ℝ) :
    cost F w P (ofX (Pole.uniform a)) =
      cost F w P (ofX (a (w.below ℚ) • Pole.atBase (w.below ℚ))) := by
  classical
  rw [← Pole.uniform_single]
  apply cost_ofX_congr
  intro g
  rw [Pole.down_uniform, Pole.down_uniform, Place.below_smul, Finsupp.single_eq_same]

open Filter

/-- Batch with durations and guards supported on the same places.
Pins outside the input support need no check. -/
lemma Guards.pin_uniform {P : Rx} {a b : Place ℚ →₀ ℝ} (hb : 0 ≤ b)
    (h : ∀ v, a v ≠ 0 →
      Guards P (ofX (a v • Pole.atBase v)) (b v • Pole.atBase v)) :
    Guards P (ofX (Pole.uniform a)) (Pole.uniform b) := by
  classical
  have e : ∀ᶠ F in atTop, ∀ v ∈ a.support,
      GuardsAt F P (ofX (a v • Pole.atBase v)) (b v • Pole.atBase v) :=
    (eventually_all_finset _).mpr fun v hv => (h v (Finsupp.mem_support_iff.mp hv)).eventually
  obtain ⟨F,h₁,h₂⟩ := (e.and (Guards.zero P).eventually).exists
  refine ⟨F, ?_, Pole.isPin_uniform b, h₂.left,
    ⟨Profile.AtLevel.zero, Pole.atLevel_uniform .., Pole.AtLevel.zero _⟩,
    Pole.atLevel_uniform .., ?_⟩
  · rw [← Pole.uniform_zero]
    exact Pole.uniform_le.mpr hb
  intro w
  rw [cost_pin_uniform]


  by_cases hz : a (w.below ℚ) = 0
  · simp [hz]
  · have hw := (h₁ _ (Finsupp.mem_support_iff.mpr hz)).bound w
    rw [← Pole.uniform_single (r := b _), Pole.down_uniform, Finsupp.single_eq_same] at hw
    rwa [Pole.down_uniform]

end P2

namespace P4.Spoke

variable (w : Spoke) (v : Place ℚ) {s : ℝ}

lemma guards_price (hs : 0 ≤ s) :
    Guards (ofSeam w.seam) (ofX (s • Pole.atBase v))
      (w.price v s • Pole.atBase v) :=
  Seam.guards_price w.seam_nonneg (fun _ h => (seam_mem h).2) _ hs

lemma guards_toll (hs : 0 ≤ s) :
    Guards (ofSeam w.seam) (ofX (s • Pole.atBase v))
      (w.toll v s • Pole.atBase v) := by
  by_cases h : s = 0
  · simp [h]
  rw [toll,_root_.ite_eq_right h,abs_of_nonneg hs]
  exact w.guards_price v hs

lemma guards_revPrice (hs : 0 ≤ s) :
    Guards (ofSeam w.seam.transpose) (ofX (s • Pole.atBase v))
      (w.revPrice v s • Pole.atBase v) := by
  apply Seam.guards_price _ _ _ hs
  · intro z
    simp only [Seam.toProfile_transpose, Profile.transpose_apply]
    exact mul_nonneg (inv_nonneg.mpr (Real.exp_pos _).le) (w.seam_nonneg _)
  intro z hz
  have : w.seam z⁻¹ ≠ 0 := fun h => hz (by
    rw [Seam.toProfile_transpose, Profile.transpose_apply, h, mul_zero])
  simpa using neg_le_neg (seam_mem this).1

end P4.Spoke
end OAI.NumberTheory.BirchSwinnertonDyer.BSD

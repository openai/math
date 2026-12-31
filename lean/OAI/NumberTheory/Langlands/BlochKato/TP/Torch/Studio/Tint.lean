module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Studio.Light
public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Studio.Mirror

/-!
# Galois action on literals; preservation of place budgets
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Torch

namespace Studio

open Filter MPoly MvPolynomial

variable {μ : Type}

def tintP (σ : AbsGal ℚ) : Poly μ →+* Poly μ := MvPolynomial.map σ.toAlgHom.toRingHom

lemma coeff_tintP (σ) (f : Poly μ) (e) :
    (tintP σ f).coeff e = σ (f.coeff e) := coeff_map ..

def tint (u : Ultrafilter ℕ) (σ : AbsGal ℚ) : Raw μ u →+* Raw μ u where
  toFun f := f.map (tintP σ)
  map_zero' := Germ.coe_eq.mpr <| Eventually.of_forall fun _ => map_zero (tintP σ)
  map_one' := Germ.coe_eq.mpr <| Eventually.of_forall fun _ => map_one (tintP σ)
  map_add' f g := by
    refine Germ.inductionOn₂ f g fun f g => ?_
    exact Germ.coe_eq.mpr (Eventually.of_forall fun n => map_add (tintP σ) (f n) (g n))
  map_mul' f g := by
    refine Germ.inductionOn₂ f g fun f g => ?_
    exact Germ.coe_eq.mpr (Eventually.of_forall fun n => map_mul (tintP σ) (f n) (g n))

variable {u : Ultrafilter ℕ} {F : GField} {σ : AbsGal ℚ} {p : Pin}

lemma tint_coe (f : ℕ → Poly μ) : tint (μ := μ) u σ ↑f = ↑(fun n => tintP σ (f n)) := rfl

lemma Still.tint_eq (h : Still F σ) {z : Raw μ u} (hz : z ∈ over u F) :
    tint u σ z = z := by
  induction z using Germ.inductionOn
  rw [tint_coe, Germ.coe_eq]
  filter_upwards [mem_over.mp hz] with _ hn
  ext e
  rw [coeff_tintP]
  exact h (hn e)

lemma tint_rect {z : Raw μ u} {l h : μ → ℝ} (hz : z ∈ rect u l h) :
    tint u σ z ∈ rect u l h := by
  induction z using Germ.inductionOn
  rw [tint_coe, mem_rect]
  filter_upwards [mem_rect.mp hz] with n hn e he
  rw [mem_support_iff, coeff_tintP, map_ne_zero] at he
  exact hn e (mem_support_iff.mpr he)

lemma Still.tint_jet (h : Still F σ) {z : Raw μ u} {i x t} (hx : x ∈ F.subfield)
    (hz : z ∈ jet u i x t) : tint u σ z ∈ jet u i x t := by
  induction z using Germ.inductionOn
  rw [tint_coe, mem_jet]
  filter_upwards [mem_jet.mp hz] with n hn
  have hr : tintP σ (X i - C x) = X i - C x := by
    rw [tintP, map_sub, map_X, map_C]
    change X i - C (σ x) = _
    rw [h hx]
  unfold jetAt
  simpa only [map_pow,hr] using map_dvd (tintP σ) hn

lemma Still.tint_sprig (h : Still F σ) {z : Raw μ u} {a i x t}
    (hx : (Dial.site i x).Over F) (hz : z ∈ sprig u a i x t) :
    tint u σ z ∈ sprig u a i x t := by
  cases x
  · exact tint_rect hz
  · exact h.tint_jet (hx _ rfl) hz

lemma Still.tint_bound (h : Still F σ) {z : Raw μ u} (hp : p.Through F)
    (hz : z ∈ bound u p) : tint u σ z ∈ bound u p := by
  induction z using Germ.inductionOn
  rw [tint_coe, mem_bound']
  intro hu ε he
  filter_upwards [mem_bound'.mp hz hu ε he] with n hn x e
  have eq : p (σ⁻¹ • x) = p x := hp (Place.ext fun a => by
    rw [PinPoint.abv_place, PinPoint.abv_smul, inv_inv,
      h (F.emb_mem_subfield a), PinPoint.abv_place])
  rw [coeff_tintP]
  have hy := hn (σ⁻¹ • x) e
  rw [PinPoint.abv_smul, inv_inv, cap, eq] at hy
  exact hy

end Studio
end OAI.NumberTheory.Langlands.BlochKato.TP.Torch

module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Stage.Headset

/-!
# Gap detected by columns at flat spellings
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Aero
open LatticeModifications Pair
open scoped Ac

variable {C : TriCat.{0}} {I : Type} [Finite I]
variable {W : C.ac} {J : I → C.ac}
variable {E : Type*}

/-- The two awarded columns. Spellings `f` may be annual endomorphisms
on the unit in a full stock, `speak` rendering them on the active seed. -/
def Award (speak : E → Mor W W) (u : ∀ i, Mor W (J i))
    (P : Price C) (χ : C → ℂ) (a e : ℝ) : Prop :=
  let col (f : I → E) : Mor W (bipro J) :=
    bipro.lift (fun i => speak (f i) ≫ₐ u i)
  ∃ f g, Gap P (col f) e ∧ Gap P (col g) e ∧
    a ≤ ‖χ (low P (col f)) - χ (low P (col g))‖

/-- Passage from normalized payroll to measured tariff,
preserving target relative error. -/
theorem Award.resize {speak : E → Mor W W} {u : ∀ i, Mor W (J i)}
    {P χ a δ} {g : ℝ} (hg : 0 ≤ g) (h : g ≤ 2)
    (hit : Award speak u P (g • χ) a (δ/2 * a)) :
    Award speak u P χ (a/2) (δ * (a/2)) := by
  rw [show δ * (a/2) = δ/2 * a by ring]
  obtain ⟨f,r,left,right,hits⟩ := hit
  rw [Pi.smul_apply, Pi.smul_apply, ← smul_sub, norm_smul, Real.norm_of_nonneg hg] at hits
  refine ⟨f,r,left,right,(div_le_iff₀' (by norm_num)).mpr ?_⟩
  exact hits.trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))

section
open Pocket
universe v
variable {S T : Ac.{0}} [Tensor S] {F : AF S T} {A : Active F}
    {B : Store.{0}} {d : Stored B A} {r : B.Region}
    {L : Type v}

theorem award_of_rings (x : Pair.Stage d r C L)
    {speak : E → Mor x.seed x.seed} {u : ∀ i, Mor x.seed (J i)}
    {P χ a e} (h : x.Rings u P χ a e)
    (spell : ∀ f : Mor (unit d r) _, ∃ p, speak p = x.cast.map f) :
    Award speak u P χ a e := by
  choose repr show_repr using spell
  obtain ⟨f,g,h⟩ := h
  refine ⟨repr ∘ f, repr ∘ g, ?_⟩
  simp only [Function.comp_apply, show_repr]
  exact h

end
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Aero

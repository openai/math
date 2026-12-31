module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart.Strike
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Kite

/-!
# Forge a stamp
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart
open LatticeModifications PIT Supply Filter

variable {I : Type} {M : Machine I} {s : Station I}
variable (m : I → Marker) (q : I → ℝ)
variable (x : ∀ i, Smith (M.R i))

def hallmark : Stamp M := ⟨m, fun i => (x i).aux (q i)⁻¹⟩

lemma hallmark_final {a : Stamp M} (h : a.Final s)
    (v : ∀ᶠ i in s.U.f, (x i).Valued) (r : ∀ᶠ i in s.U.f, q i = s.unit a.mark i) :
    (hallmark a.mark q x).Final s := by
  refine ⟨⟨h.1.allowed, h.1.mark, h.1.spare, ?_⟩, h.2⟩
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [v,r] with i vi ri
  change (1 : ℝ) = s.unit a.mark i * (M.bench i).rank ((x i).aux (q i)⁻¹)
  have p : 0 < s.unit a.mark i := (s.s i).unit_pos _
  rw [ri, vi _ (inv_nonneg.mpr p.le), mul_inv_cancel₀ p.ne']

lemma scaled_one {a : Stamp M} (h : a.Final s) : a.Scaled s 1 :=
  ⟨⟨h.1.allowed, h.1.mark, h.1.spare, h.1.factor.isBoundedUnder_le⟩, h.1.factor⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart

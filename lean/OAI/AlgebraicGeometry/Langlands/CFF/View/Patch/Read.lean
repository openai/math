module

public import OAI.AlgebraicGeometry.Langlands.CFF.View.Patch
import OAI.AlgebraicGeometry.Langlands.CFF.Sites

/-! # Reading the parameter on an off-center branch -/

@[expose] public section

noncomputable section
open Topology Set Filter

namespace OAI.AlgebraicGeometry.Langlands.CFF

variable {k : Type} [Field k]
  {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] [Algebra k K]
  {A : Type} [NormedCommRing A] [NormedAlgebra K A] [IsUltrametricDist A] [CompleteSpace A]
    [Affinoid K A]
  {F : Type} [Field F] [Algebra k F] [Curve k F] [IsAlgClosed k]
  {S : Finset (Place k F)} {R : Place k F → ℝ}

open NumberTheory.Langlands.BLine

namespace View.Patch

variable {Γ : Frame K S A} {V : View Γ R} {w : Place k F} {U : Set K}
  (h : V.Patch w U)

include h

local notation "O" => affine (S : Set (Place k F))

omit [IsUltrametricDist A] [CompleteSpace A] [Affinoid K A] in
theorem E_param {x} (hx : x ∈ U) :
    V.E w.param x = V.D.t w x := by
  obtain rfl := h.w_eq hx
  rw [E, Branch.eval_coe, ← Branch.coord, V.D.coord_branch, h.dir hx]

theorem read_ratio {f} (hf : w ∈ S ∨ f ∈ w.ring) :
    ∃ (a b : O) (c : ℝ), 0 < c ∧ ∀ x ∈ U,
      V.E f x * V.point x (Γ.eval b) = V.point x (Γ.eval a) ∧
      c ≤ ‖V.point x (Γ.eval b)‖ := by
  have hs : (S : Set (Place k F)).Nonempty := V.m.nonempty
  by_cases hw : w ∈ S
  · have := fraction_affine hs
    obtain ⟨a, b, hb, eq⟩ := IsFractionRing.div_surjective O f
    have hb' : (b : F) ≠ 0 :=
      fun he => nonZeroDivisors.ne_zero hb (Subtype.ext he)
    have he : (a : F) = f * b := (div_eq_iff hb').mp eq
    obtain ⟨c, hc, hl⟩ := h.lower_E hb' (.inl hw)
    refine ⟨a, b, c, hc, fun x hx => ?_⟩
    rw [V.eval_point b (h.box _ hx), V.eval_point a (h.box _ hx), he]
    refine ⟨?_, hl x hx⟩
    unfold View.E
    simp only [← Branch.evalField_apply _ (h.branch_pos hw hx), map_mul]
  · have hf' := hf.resolve_left hw
    obtain ⟨b, hb, ha⟩ := fraction_regular hs hw hf'
    obtain ⟨hb', ho⟩ := (not_mem_ideal hw b).mp hb
    obtain ⟨c, hc, hl⟩ := h.lower_E hb' (.inr ho)
    refine ⟨⟨_, ha⟩, b, c, hc, fun x hx => ?_⟩
    rw [V.eval_point b (h.box _ hx), V.eval_point _ (h.box _ hx)]
    refine ⟨?_, hl x hx⟩
    obtain rfl := h.w_eq hx
    let bf : (V.D.branch V.m.rep x).w.ring := ⟨b, affine_le hw b.2⟩
    let ff : (V.D.branch V.m.rep x).w.ring := ⟨_, hf'⟩
    change V.E ff x * V.E bf x = V.E ↑(ff * bf) x
    unfold View.E
    rw [Branch.eval_coe, Branch.eval_coe, Branch.eval_coe, map_mul]

theorem read :
    ∃ (a b : A) (c : ℝ), 0 < c ∧ ∀ x ∈ U,
      x * V.point x b = V.point x a ∧ c ≤ ‖V.point x b‖ := by
  by_cases hw : w = V.D.pole
  · have hs : w ∈ S := hw ▸ V.pole
    obtain ⟨a, b, c, hc, he⟩ := h.read_ratio (f := (w.param : F)⁻¹) (.inl hs)
    refine ⟨Γ.eval a, _, _, hc, fun x hx => ⟨?_, (he x hx).2⟩⟩
    have eq : V.E (w.param : F)⁻¹ x = x := by
      have hp := h.branch_pos hs hx
      rw [E, ← Branch.evalField_apply _ hp, map_inv₀, Branch.evalField_apply,
        ← View.E, h.E_param hx, Fan.t, ite_eq_left hw, inv_inv]
    simpa only [eq] using (he x hx).1
  · obtain ⟨a, b, c, hc, he⟩ := h.read_ratio (.inr w.param.2)
    refine ⟨Γ.eval a + V.D.c w • Γ.eval b, Γ.eval b, _, hc,
      fun x hx => ⟨?_, (he x hx).2⟩⟩
    rw [map_add, map_smul, smul_eq_mul, ← (he x hx).1, ← add_mul,
      h.E_param hx, Fan.t, ite_eq_right hw, sub_add_cancel]

end View.Patch

end OAI.AlgebraicGeometry.Langlands.CFF

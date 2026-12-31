module

public import OAI.NumberTheory.Langlands.BlochKato.GCC.Weave.Mint

/-!
# Recovering missing generators
-/

set_option autoImplicit false

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.GCC.Weave

open Function
open scoped RealInnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {s : Set H} {c : H → H} {g : Type} [LieRing g] [LieAlgebra ℂ g]
variable {V : Type} [AddCommGroup V] [Module ℂ V]

private theorem recover_aux (E F : Module.End ℂ V) (v : V) (m : ℝ) (pos : 0 < m)
    (rel : ∀ n : ℕ, F (E ((E^n) v)) =
      E (F ((E^n) v)) - ((m:ℂ) + 2*n) • ((E^n) v))
    (W : Submodule ℂ V) (e : ∀ x ∈ W, E x ∈ W) (f : ∀ x ∈ W, F x ∈ W)
    (nil : ∃ n : ℕ, (E^n) v = 0) (low : F v ∈ W) : v ∈ W := by
  by_contra missing
  obtain ⟨k,h⟩ := nil
  obtain ⟨n,nz,z⟩ := last_power (P := fun i => (E^i) v ∉ W) (by simpa)
    ⟨k, by simp [h]⟩
  rw [not_not,pow_succ'] at z
  have h := string_end E F v m rel W e f low n (nz n le_rfl) z
  have : m = -(n:ℝ) := by exact_mod_cast h
  simp [this] at pos
  linarith

namespace Ladder
variable {L : Ladder s c V} [FiniteDimensional ℂ V] {x m : H} {v : V}
  {W : Submodule ℂ V}

theorem Stable.recover_up (st : L.Stable W) (hx : Strict s x)
    (hv : L.Weight m v) (a : s) (two : ⟪(a:H),c a⟫ = 2)
    (pos : 0 < ⟪m,c a⟫) (low : L.dn a v ∈ W) : v ∈ W := by
  refine recover_aux _ _ v _ pos ?_ W (fun _ => st.up _) (fun _ => st.dn _)
    (hv.kill_up hx a) low
  intro n
  rw [L.diag,hv.up_pow,inner_add_left,real_inner_smul_left,two,mul_comm _ (2:ℝ)]
  push_cast
  rw [add_sub_cancel_right]

theorem Stable.recover_dn (st : L.Stable W) (hx : Strict s x)
    (hv : L.Weight m v) (a : s) (two : ⟪(a:H),c a⟫ = 2)
    (neg : ⟪m,c a⟫ < 0) (high : L.up a v ∈ W) : v ∈ W := by
  refine recover_aux _ _ v _ (neg_pos.mpr neg) ?_ W (fun _ => st.dn _) (fun _ => st.up _)
    (hv.kill_dn hx a) high
  intro n
  rw [L.diag,hv.dn_pow,inner_sub_left,real_inner_smul_left,two,mul_comm _ (2:ℝ)]
  push_cast
  rw [sub_smul,add_smul,neg_smul]
  abel

end Ladder
end OAI.NumberTheory.Langlands.BlochKato.GCC.Weave

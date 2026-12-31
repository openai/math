module

public import OAI.NumberTheory.Langlands.BlochKato.GCC.Weave.Duet.Harmony
public import OAI.NumberTheory.Langlands.BlochKato.GCC.Weave.Harp.Pitch
public import OAI.NumberTheory.Langlands.BlochKato.GCC.Weave.Scale
public import OAI.NumberTheory.Langlands.BlochKato.GCC.Weave.Tuning

/-!
# Simple-root correspondence
-/

set_option autoImplicit false

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.GCC.Weave

open LieTheory.Langlands

open Function
open scoped RealInnerProductSpace

variable {G P : Type} [Group G] [TopologicalSpace G] [IsCompactLie G]
  [Group P] [TopologicalSpace P] [IsCompactLie P]
  {T : SubTor G} {S : SubTor P} {r : G → P → Prop}

variable [HWTheory.{0}] [ConnectedSpace G] [ConnectedSpace P]
  {D : Duet T S r} {A : T.Chamber} {B : S.Chamber}

omit [ConnectedSpace G] in
private theorem bright (x : T.h) (h : ∀ a : strings A, 1 ≤ ⟪a.val,x⟫)
    (y : T.h) (hy : y ∈ AddSubmonoid.closure (A.pos : Set T.h)) :
    y = 0 ∨ (1 ≤ ⟪y,x⟫ ∧ (⟪y,x⟫ = 1 → y ∈ A.simple)) := by
  rw [← A.closure_simple] at hy
  induction hy using AddSubmonoid.closure_induction with
  | mem y hy => exact Or.inr ⟨h ⟨y,hy⟩,fun _ => hy⟩
  | zero => exact Or.inl rfl
  | add a b _ _ u v =>
    rcases u with rfl|u
    · rwa [zero_add]
    rcases v with rfl|v
    · rw [add_zero]; exact Or.inr u
    rw [inner_add_left]
    have lt : 1 < ⟪a,x⟫ + ⟪b,x⟫ := by linarith [u.1,v.1]
    exact Or.inr ⟨lt.le, fun k => (lt.ne' k).elim⟩

namespace Duet.Harmony

theorem interval (h : D.Harmony A B) (a : strings A) :
    D.k a.val ∈ AddSubmonoid.closure (B.pos : Set S.h) := by
  obtain ⟨p⟩ := Harp.nonempty D.max A
  obtain ⟨X,hx⟩ := p.gap a
  obtain ⟨Y,m⟩ := D.echo.lr X
  have k := B.rootLE_highest D.max' Y (D.weight m hx)
  rw [map_sub,h.high m,SubTor.Chamber.RootLE,sub_sub_cancel] at k
  exact k

theorem simple (h : D.Harmony A B) (a : strings A) : D.k a.val ∈ B.simple := by
  obtain ⟨x,hx⟩ := dual_notes D.max (fun _ : strings A => 1)
  have hb (b : strings B) : 1 ≤ ⟪b.val,D.d x⟫ := by
    rw [← D.k.apply_symm_apply b.val,D.inner]
    have nz : D.k.symm b.val ≠ 0 := by simpa using note_nonzero b
    exact ((bright x (fun a => (hx a).ge) _ (h.symm.interval b)).resolve_left nz).1
  have nz : D.k a.val ≠ 0 := by simpa using note_nonzero a
  apply ((bright _ hb _ (h.interval a)).resolve_left nz).2
  rw [D.inner,hx]

def stringsEquiv (h : D.Harmony A B) : strings A ≃ strings B where
  toFun a := ⟨_,h.simple a⟩
  invFun b := ⟨_,h.symm.simple b⟩
  left_inv _ := Subtype.ext (D.k.symm_apply_apply _)
  right_inv _ := Subtype.ext (D.k.apply_symm_apply _)

end Duet.Harmony

namespace Duet

omit [HWTheory.{0}] [ConnectedSpace P] [IsCompactLie P] in
private theorem reflect (v : S.h ≃ₗᵢ[ℝ] S.h) (b c) (hc : ⟪b,c⟫ = 2)
    (h : ∀ x, v x = x - ⟪b,x⟫ • c) (nz : b ≠ 0) : c = S.coroot b := by
  have eq : v b = -b := by
    apply ext_inner_right ℝ
    intro x
    obtain ⟨x,rfl⟩ := v.surjective x
    rw [v.inner_map_map, h, inner_neg_left,inner_sub_right,real_inner_smul_right,hc]
    ring
  apply smul_right_injective _ (real_inner_self_pos.mpr nz).ne'
  calc
    ⟪b,b⟫ • c = b - v b := by rw [h, sub_sub_cancel]
    _ = ⟪b,b⟫ • S.coroot b := by
      have nz' := (real_inner_self_pos.mpr nz).ne'
      rw [eq, sub_neg_eq_add, SubTor.coroot, smul_smul,
        mul_div_cancel₀ _ nz', two_smul ℝ]

omit [ConnectedSpace G] [ConnectedSpace P] in
theorem coroot (D : Duet T S r) {a} (ha : a ∈ T.roots) :
    D.d (T.coroot a) = S.coroot (D.k a) := by
  obtain ⟨v,hv⟩ := D.weyl ⟨_,D.max.refl_mem_W ha⟩
  have nz := (T.mem_roots.mp ha).1
  apply reflect v.val _ _ _ _ (by simpa)
  · rw [D.inner,SubTor.coroot,real_inner_smul_right,
      div_mul_cancel₀ _ (real_inner_self_pos.mpr nz).ne']
  intro y
  obtain ⟨x,rfl⟩ := D.d.surjective y
  rw [← hv,D.inner]
  change D.d (T.refl a x) = _
  rw [← map_smul,← map_sub,T.refl_apply,SubTor.coroot,
    real_inner_smul_left,smul_smul,mul_comm]

end Duet
end OAI.NumberTheory.Langlands.BlochKato.GCC.Weave

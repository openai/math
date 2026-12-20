module
public import OAI.NumberTheory.BSD.RADCOM.C11.Sec.Code.Tests
public import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Hom

/-! Generator arguments and lifting. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C11.SectCode
open Sheet

variable {C : Sheet} {T : Type} {V : C.Ob} (s : SectCode V T)
open Ob Hom

def raw (ρ : T → V.End) (t : T) : s.obj.Hom V :=
  (ρ t).inv ⊚ₜ s.eval t

variable {s} {X : C.Ob}

variable {K W : Type} [Field K] [C.Linear K]
  {B : (W → K) →ₐ[K] V.End}
  {ρ : T → V.End}
  {D : W → Submodule K (T → K)}

namespace IsModel

variable (h : s.IsModel B ρ D)
include h

theorem iso (t : T) : (ρ t).arr.Iso := (isUnit_iff_iso _).mp (h.unit t)

theorem eval_eq (t : T) : s.eval t = ρ t ⊚ₜ s.raw ρ t := by
  rw [raw, ← comp_assoc, comp_inv (h.iso t), one_comp]

theorem raw_gen {u} {g} (hg : s.Gen B ρ u g) (t) :
    s.raw ρ t ⊚ₜ g = B (fun w ↦ u w t) := by
  rw [raw, comp_assoc, hg t, mul_def, ← comp_assoc, inv_comp (h.iso t), one_comp]

theorem gen_of_raw {u : W → T → K} {g}
    (hg : ∀ t, s.raw ρ t ⊚ₜ g = B (fun w ↦ u w t)) :
    s.Gen B ρ u g := by
  intro t
  rw [h.eval_eq t, comp_assoc, hg, mul_def]

theorem eval_ext {a b : X.Hom s.obj}
    (he : ∀ t, s.eval t ⊚ₜ a = s.eval t ⊚ₜ b) : a = b :=
  Hom.ext (h.detects.arrow_ext a.on b.on fun t _ ↦ congrArg arr (he t))

theorem raw_ext {a b : X.Hom s.obj}
    (he : ∀ t, s.raw ρ t ⊚ₜ a = s.raw ρ t ⊚ₜ b) : a = b := by
  apply h.eval_ext
  intro t
  rw [h.eval_eq t, comp_assoc, comp_assoc, he]

theorem gen_ext {a b : s.obj.Hom X}
    (he : ∀ u, (∀ w, u w ∈ D w) → ∀ g, s.Gen B ρ u g → a ⊚ₜ g = b ⊚ₜ g) :
    a = b := by
  obtain ⟨J, _, u, g, r, hu, hg, eq⟩ := h.span
  rw [← comp_one a, ← comp_one b, ← eq, comp_finset_sum, comp_finset_sum]
  refine Finset.sum_congr rfl (fun j _ ↦ ?_)
  rw [← comp_assoc, ← comp_assoc, he _ (hu j) _ (hg j)]

theorem full_le {Z : C.Cut}
    (hz : ∀ u, (∀ w, u w ∈ D w) → ∀ g, s.Gen B ρ u g → g.arr.im ≤ Z) :
    s.obj.full ≤ Z := by
  obtain ⟨J, _, u, g, r, hu, hg, eq⟩ := h.span
  intro x hx
  rw [← id_apply hx, ← arr_one, ← eq, arr_sumAll, sumAll_apply (fun j ↦ (g j ⊚ₜ r j).on)]
  apply Z.sum_mem
  intro j _
  rw [arr_comp, Arr.comp_apply]
  exact hz _ (hu j) _ (hg j) ((g j).arr.apply_mem_im _)

theorem im_le (a : s.obj.Hom X) {Z : C.Cut}
    (hz : ∀ u, (∀ w, u w ∈ D w) → ∀ g, s.Gen B ρ u g → (a ⊚ₜ g).arr.im ≤ Z) :
    a.arr.im ≤ Z := by
  change a.arr.map a.arr.src.full ≤ Z
  rw [Arr.map_le_iff_le_comap le_rfl, src_arr]
  apply h.full_le
  intro u hu g hg
  have hb := hz u hu g hg
  rw [arr_comp, Arr.im_comp, Arr.map_le_iff_le_comap (by simpa using g.arr.im_le_full)] at hb
  exact hb

/-- To solve any family of postcomposition equations from s, solve on generators. -/
theorem lift {ι : Type*} {X : C.Ob} {Y : ι → C.Ob} (e : ∀ i, X.Hom (Y i))
    (f : ∀ i, s.obj.Hom (Y i))
    (he : ∀ u, (∀ w, u w ∈ D w) → ∀ g, s.Gen B ρ u g →
      ∃ b, ∀ i, e i ⊚ₜ b = f i ⊚ₜ g) :
    ∃ a, ∀ i, e i ⊚ₜ a = f i := by
  obtain ⟨J, _, u, g, r, hu, hg, eq⟩ := h.span
  choose b hb using fun j ↦ he _ (hu j) _ (hg j)
  refine ⟨∑ j, b j ⊚ₜ r j, fun i ↦ ?_⟩
  rw [← comp_one (f i), ← eq, comp_finset_sum, comp_finset_sum]
  refine Finset.sum_congr rfl (fun j _ ↦ ?_)
  rw [← comp_assoc, hb, comp_assoc]

end IsModel
end OAI.NumberTheory.BSD.RADCOM.C11.SectCode

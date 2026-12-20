module
public import OAI.NumberTheory.BSD.RADCOM.Hub.Sat.Defs
public import OAI.NumberTheory.BSD.RADCOM.C03.Strong.Linear

/-!
# Linear returns

The intermediate structure can be made linear. Roundtrip
linearity can be requested in the near-identity filter.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Coh
open Filter

theorem near_linear (W : Coh) [W.Strict] (K : Type*) [Field K] [Small.{0} K]
    [W.Linear K] :
    ∀ᶠ G in W.near, G.Linear K := by
  filter_upwards [W.near_forall (fun a : K => W.near_c_arr ((1 : W.C.Ob).sca a))]
    with G h
  exact G.linear_of_c (G.c.linear_iff_unit_strict.mpr h)

variable {W V D : Coh} [W.Core] [V.Core] [D.Core] [D.Dense] [D.Trimmed]
variable {F : W.Strong V} (r : Return F D)
variable (K : Type*) [Field K] [W.Linear K] [V.Linear K] [F.Linear K]

theorem Return.exists_linear [r.roundtrip.Linear K] :
    ∃ _ : D.Linear K, r.up.Linear K ∧ r.via.Linear K ∧ r.back.Linear K := by
  obtain ⟨l, h⟩ := r.up.exists_linear K
  refine ⟨l, h, (r.via.linear_comp_iff_left r.up).mp ?_,
    (r.back.linear_comp_iff_left r.up).mp ?_⟩
  · rw [show r.via.comp r.up = F from Strong.ext r.out.c_arr r.out.g_arr]
    infer_instance
  · rw [show r.back.comp r.up = r.roundtrip from
      Strong.ext r.roundtrip_eq.c_arr r.roundtrip_eq.g_arr]
    infer_instance

/-- Pull existence of scalar extensions back along a return. -/
theorem Returns.exists_extension [Small.{0} K] (h : Returns F)
    {L : Type*} [Field L] [Algebra K L]
    [V.Linear L] [V.Tower K L] :
    ∃ _ : W.Linear L, W.Tower K L := by
  obtain ⟨D, c, d, t, r, h⟩ := h (W.near_linear K)
  obtain ⟨k, _, _, _⟩ := r.exists_linear K
  obtain ⟨l, _⟩ := r.via.exists_pullLinear L
  obtain ⟨l', _⟩ := r.back.exists_linear L
  refine ⟨l', r.back.tower_iff.mp (r.via.tower_iff.mpr inferInstance)⟩

end OAI.NumberTheory.BSD.RADCOM.Coh

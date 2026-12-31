module

public import OAI.NumberTheory.Langlands.BlochKato.GCC.Paired
import OAI.NumberTheory.Langlands.PeterWeylDual
import Mathlib.Topology.Algebra.ClopenNhdofOne

/-! Pairings identify relative conjugacy orbits. -/

set_option autoImplicit false
open Topology TopologicalSpace Filter

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.GCC

variable {Γ : Type} [Group Γ] [TopologicalSpace Γ]

variable [IsTopologicalGroup Γ] [CompactSpace Γ] [T2Space Γ] [TotallyDisconnectedSpace Γ]
variable {G P : Roof Γ} {r : G → P → Prop}

/-- The open-base character data detect relative conjugacy. -/
public lemma Roof.relative {x y : P} (e : P.π x = P.π y)
    (char : ∀ U : Subgroup Γ, IsOpen (U : Set Γ) → ∀ hx hy, ∀ X : URep (P.tab U),
      X.char ⟨x, hx⟩ = X.char ⟨y, hy⟩) :
    ∃ c : P, P.π c = 1 ∧ y = c * x * c⁻¹ := by
  let S : Set P := {c | y = c * x * c⁻¹}
  have closed : IsClosed (P.π '' S) :=
    ((isClosed_eq continuous_const ((continuous_id.mul continuous_const).mul
      continuous_inv)).isCompact.image P.continuous).isClosed
  suffices (1 : Γ) ∈ P.π '' S by
    obtain ⟨c, hc, ec⟩ := this
    exact ⟨c, ec, hc⟩
  by_contra h
  obtain ⟨N, hn⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    closed.isOpen_compl h
  let U : Subgroup Γ := N ⊔ Subgroup.zpowers (P.π x)
  have hu : IsOpen (U : Set Γ) := Subgroup.isOpen_mono le_sup_left N.isOpen
  have hx : x ∈ P.tab U := P.mem_tab.mpr (Subgroup.mem_sup_right (Subgroup.mem_zpowers _))
  have hy : y ∈ P.tab U := by rw [P.mem_tab, ← e]; exact hx
  have := P.compact_tab hu
  obtain ⟨c, hc⟩ := isConj_iff.mp (isConj_of_char_eq (G := P.tab U) ⟨x, hx⟩ ⟨y, hy⟩
    fun X => char U hu _ _ X.urep)
  have eq : c.val * x * c.val⁻¹ = y := congrArg Subtype.val hc
  obtain ⟨d, hd, _, ⟨n, rfl⟩, ec⟩ := Subgroup.mem_sup_of_normal_left.mp (P.mem_tab.mp c.2)
  refine hn hd ⟨c.val * (x ^ n)⁻¹, ?_, ?_⟩
  · change y = _
    rw [← eq]
    group
  · rw [map_mul, map_inv, map_zpow, ← ec, mul_inv_cancel_right]

namespace Paired

private lemma orbit_closure (h : Paired G P r) {g p p'} (a : r g p)
    (b : (g, p') ∈ closure {x : G × P | r x.1 x.2}) :
    ∃ c : P, P.π c = 1 ∧ p' = c * p * c⁻¹ := by
  have eq : G.π g = P.π p' :=
    closure_minimal (fun _ he => h.π_eq he) (isClosed_eq (G.continuous.comp continuous_fst)
      (P.continuous.comp continuous_snd)) b
  apply Roof.relative ((h.π_eq a).symm.trans eq)
  intro U hu hp hp' X
  obtain ⟨Y, m⟩ := h.transportRL hu X
  have hg := (h.mem_iff a).mpr hp
  rw [← m _ _ a hg]
  have op := (G.isOpen_tab hu).isOpenMap_subtype_val.prodMap
    (P.isOpen_tab hu).isOpenMap_subtype_val
  have bt := (op.preimage_closure_subset_closure_preimage
    (s := {x | r x.1 x.2}) (a := (⟨g, hg⟩, ⟨p', hp'⟩))) b
  exact closure_minimal (fun x he => m _ _ he _ _) (isClosed_eq
    (Y.continuous_char.comp continuous_fst) (X.continuous_char.comp continuous_snd)) bt

public section
variable (h : Paired G P r)
include h

lemma orbit_left {g p p'} (a : r g p) (b : r g p') :
    ∃ c : P, P.π c = 1 ∧ p' = c * p * c⁻¹ :=
  h.orbit_closure a (subset_closure b)

omit [IsTopologicalGroup Γ] [CompactSpace Γ] [T2Space Γ] [TotallyDisconnectedSpace Γ] in
lemma conj_right {g p} (a : r g p) {c : P} (e : P.π c = 1) :
    r g (c * p * c⁻¹) := by
  simpa using h.conj a ((map_one G.π).trans e.symm)

lemma closed : IsClosed {x : G × P | r x.1 x.2} := by
  apply isClosed_of_closure_subset
  rintro ⟨g, p'⟩ b
  obtain ⟨p, a⟩ := h.left g
  obtain ⟨c, e, rfl⟩ := h.orbit_closure a b
  exact h.conj_right a e

lemma one_iff (g p) (e : r g p) : g = 1 ↔ p = 1 := by
  constructor
  · rintro rfl
    obtain ⟨c, -, eq⟩ := h.orbit_left h.one e
    simpa using eq
  · rintro rfl
    obtain ⟨c, -, eq⟩ := h.symm.orbit_left h.one e
    simpa using eq

lemma aligned_iff : Aligned G P r ↔ ∃ e : G ≃ₜ* P, ∀ g, r g (e g) := by
  constructor
  · rintro ⟨e, -, he⟩
    refine ⟨e, fun g => ?_⟩
    obtain ⟨p, a⟩ := h.left g
    obtain ⟨c, hc, rfl⟩ := he _ _ a
    convert h.conj_right a (c := c⁻¹) (by rw [map_inv, hc, inv_one]) using 2
    group
  · rintro ⟨e, he⟩
    exact ⟨e, fun g => (h.π_eq (he g)).symm, fun _ _ => h.orbit_left (he _)⟩

end
end Paired

end OAI.NumberTheory.Langlands.BlochKato.GCC

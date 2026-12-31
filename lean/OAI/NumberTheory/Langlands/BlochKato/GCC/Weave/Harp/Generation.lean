module

public import OAI.NumberTheory.Langlands.BlochKato.GCC.Weave.Tonality
public import OAI.NumberTheory.Langlands.BlochKato.GCC.Weave.Recover
public import OAI.LinearAlgebra.Langlands.Complexif.Linear

/-!
# Generation by pinning
-/

set_option autoImplicit false

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.GCC.Weave

open LieTheory.Langlands

open Function
open scoped RealInnerProductSpace
open Complex (I)
open LinearAlgebra.Langlands.Complexif

variable {G : Type} [Group G] [TopologicalSpace G] [IsCompactLie G]
  {T : SubTor G} {C : T.Chamber}

namespace Harp
variable (p : Harp C)

omit [IsCompactLie G] in
theorem adj_weight (m v) :
    p.toPin.adjoint.Weight m v ↔ v ∈ T.rootSpace m := by
  rw [mem_via_tone]
  change (∀ x, ⁅p.h x,v⁆ = _) ↔ _
  simp only [p.h_eq]

variable [RootGeometry.{0}]

private theorem zero_le {S : LieSubalgebra ℂ (Alg G)} (hh : ∀ x, p.h x ∈ S) :
    T.rootSpace 0 ≤ S.toSubmodule := by
  have h (x) (hx : x ∈ T.h) : incl x ∈ S := by
    have h := S.smul_mem I (hh ⟨x,hx⟩)
    simpa [p.h_eq,tone,smul_smul] using h
  intro v hv
  obtain ⟨a,b⟩ := p.max.mem_rootSpace_zero.mp hv
  have : v = incl v.re + I • incl v.im := by ext <;> simp
  rw [this]
  exact add_mem (h _ a) (S.smul_mem _ (h _ b))

theorem generates : p.toPin.Generates := by
  intro S hh he hf
  have st : p.toPin.adjoint.Stable S.toSubmodule :=
    ⟨fun x _ => S.lie_mem (hh x),fun a _ => S.lie_mem (he a),fun a _ => S.lie_mem (hf a)⟩
  suffices h : ∀ b, T.rootSpace b ≤ S.toSubmodule by
    refine top_unique ?_
    change ⊤ ≤ S.toSubmodule
    rw [← T.iSup_rootSpace]
    exact iSup_le h
  obtain ⟨x,hx⟩ := C.exists_strict
  have sx : Ladder.Strict (strings C) x := fun a => hx _ (note_pos a)
  by_contra! g
  have bad {b} (k : ¬ T.rootSpace b ≤ S.toSubmodule) : b ∈ T.roots :=
    T.mem_roots.mpr ⟨by rintro rfl; exact k (p.zero_le hh),fun h => k (h ▸ bot_le)⟩
  have fin : Set.Finite {b | ¬ T.rootSpace b ≤ S.toSubmodule} :=
    T.roots.finite_toSet.subset fun _ => bad
  obtain ⟨b,hb,min⟩ := Set.exists_min_image _ (fun b => |⟪b,x⟫|) fin g
  apply hb
  intro v hv
  replace hv := (p.adj_weight ..).mpr hv
  rcases C.pos_or_neg (bad hb) with pos | neg
  · obtain ⟨a,h⟩ := pos_note p.max pos
    have sub : T.rootSpace (b-a.val) ≤ S.toSubmodule := by
      by_contra k
      have lt := min _ k
      rw [abs_of_pos (hx _ pos), abs_of_pos (hx _ (sub_note pos a (bad k))),
        inner_sub_left] at lt
      linarith [sx a]
    exact st.recover_up sx hv a (note_two a) h (sub ((p.adj_weight ..).mp (hv.dn a)))
  · obtain ⟨a,h⟩ := pos_note p.max neg
    have sub : T.rootSpace (b+a.val) ≤ S.toSubmodule := by
      by_contra k
      have neg' : -(b+a.val) ∈ C.pos := by
        have e : -(b+a.val) = -b-a.val := by abel
        rw [e]
        exact sub_note neg a (e ▸ T.neg_mem_roots.mpr (bad k))
      have ng {d} (hd : -d ∈ C.pos) : ⟪d,x⟫ < 0 := by simpa using hx _ hd
      have lt := min _ k
      rw [abs_of_neg (ng neg),abs_of_neg (ng neg'),inner_add_left] at lt
      linarith [sx a]
    exact st.recover_dn sx hv a (note_two a) (by simpa using h)
      (sub ((p.adj_weight ..).mp (hv.up a)))

end Harp
end OAI.NumberTheory.Langlands.BlochKato.GCC.Weave

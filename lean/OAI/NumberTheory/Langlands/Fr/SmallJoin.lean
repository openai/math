module

public import OAI.NumberTheory.Langlands.Fr.Height
public import OAI.NumberTheory.Langlands.Fr.Span
import OAI.NumberTheory.Langlands.Fr.Valuation

/-!
Joining two frames at the residue level via a maximum-volume column basis.
-/

public section
namespace OAI.NumberTheory.Langlands.Fr

open Matrix Set Filter Topology

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]
local notation "A" => AinfC p
local notation "R" => FrameC p

private def Bases (s : Set (ι → R)) : Set (Fr p ι) :=
  {x | ∀ i, x.val.col i ∈ s}

private lemma finite_bases {s : Set (ι → R)} (h : s.Finite) : (Bases s).Finite := by
  have hi : Function.Injective (fun x : Fr p ι => x.val.col) := by
    intro x y e
    exact Units.ext (Matrix.ext fun i j => congrFun (congrFun e j) i)
  exact (Finite.pi' (fun _ : ι => h)).preimage hi.injOn

attribute [local instance] degreeAPI

private lemma best {s : Set (ι → R)} {x y : Fr p ι}
    (hx : x ∈ Bases s) (h : ∀ w ∈ Bases s, deg x ≤ deg w) (hy : y ∈ Bases s) :
    ∀ᶠ d in 𝓝 (0 : ℝ), SubAt d y x := by
  let m := (x⁻¹ * y).val
  change ∀ᶠ d in _, ∀ i j, IsInt d (m i j)
  refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
  suffices 0 ≤ ord (m i j) by
    obtain ⟨d, hd, he⟩ := (isInt_some _).mpr this
    filter_upwards [ge_mem_nhds hd] with t ht
    exact he.mono ht
  let c := updateCol 1 i (m.col j)
  have e : c.det = m i j := by
    unfold c
    rw [← cramer_apply, cramer_one]
    rfl
  rw [← e]
  by_cases hc : IsUnit c.det
  · let u : Fr p ι := ((isUnit_iff_isUnit_det c).mpr hc).unit
    have hw : x * u ∈ Bases s := by
      have hm : x.val *ᵥ (m.col j) = y.val.col j := by
        change (x * (x⁻¹ * y)).val.col j = _
        rw [mul_inv_cancel_left]
      intro k
      change (x.val * updateCol 1 i (m.col j)).col k ∈ _
      rw [mul_updateCol, Matrix.mul_one, hm]
      change (fun l => Function.update (x.val l) i (y.val l j) k) ∈ s
      by_cases e : k = i
      · subst k; simp; exact hy j
      · simp [e]; exact hx k
    have h' := h _ hw
    rw [deg_mul] at h'
    exact nonneg_of_le_add_right h'
  · exact (ord_of_nonunit hc).ge

lemma col_mem (x : Fr p ι) (i : ι) (d : ℝ) : x.val.col i ∈ span d x :=
  (le_sup_left : LinearMap.range (cols x.val) ≤ span d x) ⟨_, cols_single _ i⟩

lemma span_le_of_col {x : Fr p ι} {d : ℝ} {V : Submodule A (ι → R)}
    (h : deep p ι d ≤ V) (hc : ∀ i, x.val.col i ∈ V) : span d x ≤ V := by
  refine sup_le ?_ h
  rintro _ ⟨a, rfl⟩
  rw [← (Pi.basisFun A ι).sum_repr a, map_sum]
  apply Submodule.sum_mem
  intro i _
  rw [map_smul, Pi.basisFun_apply, cols_single]
  exact V.smul_mem _ (hc i)

@[expose] def Agree (x y : Fr p ι) : Prop :=
  ∃ d > 0, SubAt d x y ∧ SubAt d y x

structure SmallJoin (x y z : Fr p ι) : Prop where
  lower d : span d z ≤ span d x ⊔ span d y
  upper : ∃ d > 0, SubAt d x z ∧ SubAt d y z
  eq : deg z = deg x → deg z = deg y → Agree x y

theorem exists_smallJoin (x y : Fr p ι) : ∃ z, SmallJoin x y z := by
  let s := range x.val.col ∪ range y.val.col
  have hx : x ∈ Bases s := fun i => .inl ⟨_, rfl⟩
  have hy : y ∈ Bases s := fun i => .inr ⟨_, rfl⟩
  have h := finite_bases (s := s) ((finite_range _).union (finite_range _))
  obtain ⟨z, hz, hm⟩ := h.toFinset.exists_min_image deg (by exact ⟨x, h.mem_toFinset.mpr hx⟩)
  simp only [Finite.mem_toFinset] at hz hm
  have pos : ∀ᶠ d in 𝓝[>] (0 : ℝ), 0 < d := self_mem_nhdsWithin
  refine ⟨z, ?_, ?_, ?_⟩
  · intro d
    refine span_le_of_col (le_trans deep_le_span le_sup_left) fun i => ?_
    rcases hz i with (⟨j, hj⟩ | ⟨j, hj⟩)
    · rw [← hj]
      exact Submodule.mem_sup_left (col_mem _ j d)
    · rw [← hj]
      exact Submodule.mem_sup_right (col_mem _ j d)
  · exact (pos.and
      (((best hz hm hx).and (best hz hm hy)).filter_mono
        (nhdsWithin_le_nhds (s := Ioi _)))).exists
  · intro ex ey
    exact (pos.and
      (((best hy (fun a ha => ey ▸ hm a ha) hx).and
        (best hx (fun a ha => ex ▸ hm a ha) hy)).filter_mono
          (nhdsWithin_le_nhds (s := Ioi _)))).exists

end OAI.NumberTheory.Langlands.Fr

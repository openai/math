module

public import OAI.NumberTheory.Langlands.ED.Code.Corridor.Sweep

/-!
# Perfection of the kernel on the descended spaces

Each column belongs to the descended space. They span a Heisenberg-stable
nonzero space; it must be the whole space by the dimension bounds. By
symmetry the kernel gives a perfect duality. In particular given any basis
of one side we obtain a dual basis for the other.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ED.Code

open Torsion
open Matrix

namespace Corridor

open Module

variable [Phases] [Division] [TorsionData] [UnaryLaws] {A D : Arm}

/-- Test a member of the descended space. -/
def test (w : A.Sample) : Dual K0 A.center :=
  read w ∘ₗ A.center.subtype

lemma test_ext {L L' : A.center} (h : ∀ w, test w L = test w L') : L = L' :=
  Subtype.ext (read_ext h)

-- Shortcut for recursive instance inference on submodules of Hom.
scoped instance centerGroup (A : Arm) : AddCommGroup A.center :=
  Submodule.addCommGroup (R := K0) (M := A.Hom) A.center

lemma test_span (A : Arm) :
    Submodule.span K0 (Set.range (test (A := A))) = ⊤ := by
  let W := Submodule.span K0 (Set.range (test (A := A)))
  have hb : W.dualCoannihilator = ⊥ := by
    refine le_bot_iff.mp (fun L hL => test_ext fun w => ?_)
    rw [map_zero]
    exact (Submodule.mem_dualCoannihilator L).mp hL _ (Submodule.subset_span ⟨w,rfl⟩)
  change W = _
  have he := Subspace.dualCoannihilator_dualAnnihilator_eq (K := K0) (V := A.center) (W := W)
  rwa [hb, Submodule.dualAnnihilator_bot, eq_comm] at he

variable [PhaseLaws]

namespace Pair

def raw (h : Pair A D) (z : D.Sample) : A.Hom where
  toFun f := ⟨_, h.kernel_code f z⟩
  map_add' _ _ := Subtype.ext (funext (h.kernel_add z _ _))
  map_smul' _ _ := Subtype.ext (funext (h.kernel_smul z _ _))

lemma read_raw (h : Pair A D) (w z) : read w (h.raw z) = h.kernel w z := rfl

def column (h : Pair A D) (z : D.Sample) : A.center :=
  ⟨h.raw z, by
    rw [Arm.center, mem_descended]
    intro x hx
    refine read_ext fun w => ?_
    rw [h.left.read_action (hx.mulVec _), map_smul, h.read_raw, h.read_raw, h.kernel_deck hx,
      smul_eq_mul]⟩

lemma test_column (h : Pair A D) (w z) : test w (h.column z) = h.kernel w z := rfl

lemma column_span (h : Pair A D) :
    Submodule.span K0 (Set.range h.column) = ⊤ := by
  let W := Submodule.span K0 (Set.range h.raw)
  have hw z : h.raw z ∈ W := Submodule.subset_span ⟨z,rfl⟩
  have he : W = A.center := by
    have hs : W ≤ A.center := Submodule.span_le.mpr (by rintro _ ⟨z,rfl⟩; exact (h.column z).property)
    refine Submodule.eq_of_le_of_finrank_le (K := K0) (V := A.Hom) (S₁ := W) (S₂ := A.center) hs ?_
    have hn : W ≠ ⊥ := by
      intro hb
      obtain ⟨w,z,hn⟩ := h.kernel_ne
      have : h.raw z = 0 := by simpa [hb] using hw z
      exact hn (by rw [← h.read_raw, this, map_zero])
    rw [h.left.center_dim]
    suffices |(-A.B).det| ≤ (finrank K0 W : ℤ) by
      rw [det_neg_mat, abs_of_neg h.left.neg] at this
      omega
    refine h.left.heis.toProjective.lower_pull h.left.sy.neg
      (by rw [det_neg_mat]; exact h.left.neg.ne) h.left.X_det_ne hn ?_
    intro x hx
    change W ≤ W.comap (A.action x)
    rw [Submodule.span_le]
    rintro _ ⟨z,rfl⟩
    obtain ⟨y,hy⟩ : ∃ y, mp D.X *ᵥ y = mp A.X *ᵥ x :=
      ⟨_, mp_unpull h.right.X_det_ne _⟩
    obtain ⟨z,rfl⟩ := h.right.move_surjective (x := y) (by rwa [hy, h.opp]) z
    have hp : Periods (mp A.B *ᵥ mp A.X *ᵥ x) := by simpa [neg_mulVec] using hx.neg
    have he : A.action x (h.raw (D.move y z)) = h.raw z := read_ext fun w => by
      rw [h.left.read_action hp, h.read_raw, h.read_raw, h.kernel_move hy hp]
    exact Submodule.mem_comap.mpr (by rw [he]; exact hw _)
  let U := Submodule.span K0 (Set.range h.column)
  have hm : U.map A.center.subtype = A.center := by
    unfold U; rw [Submodule.map_span, ← Set.range_comp]
    exact he
  refine top_unique (fun L _ => ?_)
  have hm' : L.val ∈ U.map A.center.subtype := hm.symm ▸ L.property
  obtain ⟨x,hx,hx'⟩ := hm'
  exact (Subtype.ext hx' : x = L) ▸ hx

lemma transfer (h : Pair A D) :
    ∃ E : Dual K0 A.center ≃ₗ[K0] D.center, ∀ z l, test z (E l) = l (h.column z) := by
  have hex (l : Dual K0 A.center) : ∃ g : D.center, ∀ z, test z g = l (h.column z) := by
    have hm : l ∈ Submodule.span K0 (Set.range test) := by rw [test_span]; trivial
    induction hm using Submodule.span_induction with
    | mem l hl =>
      obtain ⟨w,rfl⟩ := hl
      exact ⟨h.switch.column w, fun z => h.switch_kernel w z⟩
    | zero => exact ⟨0, fun z => map_zero _⟩
    | add _ _ _ _ ih ih' =>
      obtain ⟨g,hg⟩ := ih
      obtain ⟨g',hg'⟩ := ih'
      exact ⟨g+g', fun z => by rw [map_add, hg, hg']; rfl⟩
    | smul c _ _ ih =>
      obtain ⟨g,hg⟩ := ih
      exact ⟨c • g, fun z => by rw [map_smul, hg]; rfl⟩
  choose f hf using hex
  let E : Dual K0 A.center →ₗ[K0] D.center := {
    toFun := f
    map_add' _ _ := test_ext fun z => by rw [map_add, hf, hf, hf]; rfl
    map_smul' _ _ := test_ext fun z => by rw [map_smul, hf, hf]; rfl }
  refine ⟨LinearEquiv.ofBijective E ?_, fun z l => hf _ _⟩
  have hd : finrank K0 (Dual K0 A.center) = finrank K0 D.center := by
    rw [Subspace.dual_finrank_eq, h.left.center_dim, h.right.center_dim, h.det]
  rw [Function.Bijective, LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd, and_self]
  rw [← LinearMap.range_eq_top, eq_top_iff, ← h.switch.column_span, Submodule.span_le]
  rintro _ ⟨w,rfl⟩
  exact ⟨test w, test_ext fun z => (hf _ _).trans (h.switch_kernel w z).symm⟩

variable {κ : Type} [Fintype κ]

def Matched (h : Pair A D) (a : Basis κ K0 A.center) (b : Basis κ K0 D.center) : Prop :=
  ∀ w z, ∑ j, test w (a j) * test z (b j) = h.kernel w z

lemma exists_right (h : Pair A D) (a : Basis κ K0 A.center) : ∃ b, h.Matched a b := by
  classical
  obtain ⟨E,hE⟩ := h.transfer
  refine ⟨a.dualBasis.map E, fun w z => ?_⟩
  rw [← h.test_column]
  conv_rhs => rw [← a.sum_repr (h.column z), map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Basis.map_apply, hE, map_smul, mul_comm]
  rw [Basis.dualBasis_apply, smul_eq_mul]

lemma exists_left (h : Pair A D) (b : Basis κ K0 D.center) : ∃ a, h.Matched a b := by
  obtain ⟨a,ha⟩ := h.switch.exists_right b
  exact ⟨a, fun w z => by
    rw [← h.switch_kernel w z, ← ha]
    exact Finset.sum_congr rfl fun _ _ => mul_comm ..⟩

end Pair
end Corridor
end OAI.NumberTheory.Langlands.ED.Code

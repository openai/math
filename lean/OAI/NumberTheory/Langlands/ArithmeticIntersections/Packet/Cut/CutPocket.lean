module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CutRect
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CutAxis

/-!
# Tensoring with a subcut of the unit
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

namespace Cut

variable {S : PP Mat} {a : Mat} {X Y : Cut S} {x : Pt S}

theorem mem_tensor_of_le_unit (h : Y ≤ unit) :
    x ∈ X ⊗ᵤ Y ↔ x ∈ X ∧ ∀ k, (Frame.single 0).pack (x k) ∈ Y := by
  have hx : X.In Set.univ := fun _ _ k hk => (hk (Set.mem_univ k)).elim
  have h0 : x.slice Set.univ 0 = x := Pt.ext fun _ => by simp [Pt.slice_apply]
  have h1 (k) : x.slice {0} k = (Frame.single 0).pack (x k) := by
    refine (x.slice_in _ _).ext (Frame.in_single _ _) ?_
    rintro _ rfl
    simp [Pt.slice_apply]
  rw [mem_tensor_iff hx (le_unit.mp h) (.singleton_right ..)]
  open scoped Pointwise in
  have hx : x.In (Set.univ + ({0} : Set Key)) :=
    fun k hk => (hk ⟨k, Set.mem_univ _, 0, rfl, add_zero _⟩).elim
  simp only [hx, true_and, Set.mem_singleton_iff, forall_eq, Set.mem_univ, forall_true_left, h0, h1]

theorem tensor_le_of_le_unit (h : Y ≤ unit) (X : Cut S) : X ⊗ᵤ Y ≤ X :=
  (tensor_mono le_rfl h).trans (tensor_unit X).le

theorem mem_tensor_pocket {q : S.pred Mat.one} :
    x ∈ X ⊗ᵤ place (.single 0) q ↔ x ∈ X ∧ ∀ k, S.model.mem q (x k) := by
  rw [mem_tensor_of_le_unit (le_unit.mpr (in_place_single ..))]
  simp only [pack_mem_place]

theorem tensor_pocket (e : Frame a) (p : S.pred a) (q : S.pred Mat.one) :
    place e p ⊗ᵤ place (.single 0) q =
      place e (p ⊓ Finset.univ.inf fun i : Idx a => S.pre (Mat.pr i) q) := by
  classical
  have H (s : Finset (Idx a)) (u) :
      S.model.mem (s.inf fun i => S.pre (Mat.pr i) q) u ↔
        ∀ i ∈ s, S.model.mem q (e.pack u (e i)) := by
    simp only [Frame.pack_coord, S.model.matVec_apply]
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s _ ih => simp [ih]
  ext x
  rw [mem_tensor_pocket]
  constructor
  · rintro ⟨⟨u,hu,rfl⟩,h⟩
    rw [pack_mem_place, S.model.mem_inf, H]
    exact ⟨hu, fun _ _ => h _⟩
  · rintro ⟨u,hu,rfl⟩
    rw [S.model.mem_inf, H] at hu
    refine ⟨⟨_,hu.1,rfl⟩, fun k => ?_⟩
    by_cases hk : k ∈ e.range
    · obtain ⟨i,rfl⟩ := hk; exact hu.2 i (Finset.mem_univ _)
    · rw [e.pack_in u k hk]
      simp

end Cut
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

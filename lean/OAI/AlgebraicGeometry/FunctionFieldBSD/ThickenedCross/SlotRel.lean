module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.ThickenedCross.WarpRel
public import OAI.AlgebraicGeometry.FunctionFieldBSD.ThickenedCross.SlotDefs

/-! Lifting corner graph relations to Laurent jet space. -/

public section
noncomputable section
namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Panel

open BFlag Surf Detection

variable {k J ι : Type} [Field k] [IsAlgClosed k] [Fintype J] [Fintype ι]
  [DecidableEq ι] {d n q : ℕ} (P : Panel k d) (G : Warp J q)
  (E : J → (P.D n).TB ι) (T : ℕ)
variable {m : ι → ℤ}

/-- Corner graph relation as projected products. -/
lemma slot_rel (hm : ∀ i, 0 ≤ m i) (w : ℕ) :
    G.rel (fun j => P.slot T m w (E j)) =
      (G.span (fun j => P.mer (P.more T (E j)) ⊓ inside m)).map (tip (G.merge m) w) ⊔
      vertSide (G.merge m) w := by
  unfold Warp.rel slot
  simp only [horSide]
  rw [G.bandSpan_map_tip w (fun j => inf_le_right), G.bandSpan_vertSide w hm]

lemma mem_of_tip_mem_rel (hm : ∀ i, 0 ≤ m i) {w : ℕ}
    (hfit : Fits (G.merge m) n w)
    {z} (hz : z ∈ inside (G.merge m))
    (h : tip (G.merge m) w z ∈ G.rel (fun j => P.slot T m w (E j))) :
    z ∈ G.span (fun j => P.mer (P.more T (E j))) ⊔ vertical := by
  let S := G.span fun j => P.mer (P.more T (E j)) ⊓ inside m
  have hi : S ≤ inside (G.merge m) :=
    G.span_le fun _ hx => G.graph_inside (fun j => (hx j).2)
  have sub : S ≤ G.span (fun j => P.mer (P.more T (E j))) :=
    G.span_le fun _ hx => G.mem_span fun j => (hx j).1
  rw [P.slot_rel G E T hm] at h
  obtain ⟨_, ⟨x, hx, rfl⟩, v, hv, e⟩ := Submodule.mem_sup.mp h
  refine Submodule.mem_sup.mpr ⟨x, sub hx, z - x, ?_, add_sub_cancel ..⟩
  rw [← tip_mem_vertSide hfit ((inside _).sub_mem hz (hi hx))]
  rwa [map_sub, ← e, add_sub_cancel_left]

end OAI.AlgebraicGeometry.FunctionFieldBSD.Panel

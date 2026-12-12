module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.FitAddPoint
import OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.FitTheorem
import OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Labels

/-!
# Adding a point: fitting

Apply the fitting argument to add a new point. See `AddPoint` for the statement.
-/

open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror

open Fit Bounds

/-- The fitting step to add a new point. -/
public theorem add_point : AddPoint := by
  intro K _ nf S _ p pd M h
  let plus := Option.map (Subtype.val : S → Plane)
  let D := (Raw.label K plus (Fin 2)).obj
  have Dne : D ≠ 0 := Raw.label_ne _ _ _
  let T := (Raw.edge K none (some tip) (Fin 2)).obj
  have Tne : T ≠ 0 := Raw.edge_ne _ _ _ _
  let L := priced p some
  let U := (L.join (single Dne (wid p S))).join (single Tne M)
  have hc : Consistent L U := by
    rintro _ _ _ _ ⟨x, hx, rfl, rfl⟩ ⟨_, _, _, _,
      ⟨_, _, _, _, ⟨y, hy, rfl, rfl⟩, ⟨a, rfl, rfl⟩, rfl, rfl⟩,
      ⟨b, rfl, rfl⟩, rfl, rfl⟩
    exact h x y hx hy a b
  -- Anchor positive; one page with exact bounds. Target pays for
  -- the one edge of the star not on the page.
  let A := (Raw.edge K 0 tip (Fin 2)).obj
  have a : L (Obj.map some A) (p A) := has_priced (Raw.edge_ne _ _ _ _)
  have pos : 0 < p A := by
    change 0 < p.d _ _
    rw [pd]
    simp
  let page : Page L U (Obj.map some A) (p A) :=
    { space := Plane
      nonempty := inferInstance
      price := p
      site := some
      lower := has_priced
      upper := fun hx => left (left (has_priced hx))
      anchored := ⟨A, rfl, rfl⟩ }
  have tu : U T M := right has_single
  obtain ⟨q, _, ht, pull, tight⟩ := fit_prices nf L U hc a pos tu (some tip) (by
    rintro (_ | x)
    · exact Or.inl rfl
    · exact Or.inr ⟨page, ⟨x, rfl⟩, tip, rfl⟩)
  have eq : q.pull some = p := pull page
  refine ⟨q, eq, ?_, ht⟩
  -- We also get matching widths by sharpness.
  let old := (Raw.label K (Subtype.val : S → Plane) (Fin 2)).obj
  have lo : L (Obj.map some old) (wid p S) := has_priced (Raw.label_ne _ _ _)
  have up : U D (wid p S) := left (right has_single)
  have res : D.Res (Obj.map some old) := by
    unfold old
    rw [← Raw.map_obj, Raw.map_label]
    exact Raw.label_drop _ (by rintro _ ⟨x, rfl⟩; exact ⟨some x, rfl⟩)
  calc
    _ ≤ q.width plus := q.width_mono (by
      rintro _ ⟨⟨x, hx⟩, rfl⟩
      rcases Finset.mem_insert.mp hx with rfl | hx2
      · exact ⟨none, rfl⟩
      · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx2
        exact ⟨some ⟨y, hy⟩, rfl⟩)
    _ = (q.pull some) old := tight lo up res
    _ = _ := by rw [eq]; rfl

end OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror

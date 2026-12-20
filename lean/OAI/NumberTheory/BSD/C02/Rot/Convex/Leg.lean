module
public import Mathlib.SetTheory.Cardinal.Finite
public import OAI.NumberTheory.Transcendence.Tensor.Layout.Basic

/-! # Leg cardinalities -/

public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Layout

variable {I J X Y : Type} (L : Layout I X)


theorem leg_card_eq (i : I) {f : X → Y} (hf : Function.Surjective f)
    (hr : ∀ x x', f x = f x' ↔ L.rel i x x') :
    Nat.card (L.Leg i) = Nat.card Y := by
  have h : L.At i f := fun x y => (hr x y).mpr
  refine Nat.card_congr (Equiv.ofBijective h.lift ⟨?_, ?_⟩)
  · intro x y
    obtain ⟨x, rfl⟩ := L.coord_surjective i x
    obtain ⟨y, rfl⟩ := L.coord_surjective i y
    simp only [h.lift_coord, hr, coord_eq_iff]
    exact id
  · intro y; obtain ⟨x, rfl⟩ := hf y; exact ⟨L.coord i x, rfl⟩

theorem leg_card_atom (i : I) (Y : Type) :
    Nat.card ((atom i Y).Leg i) = Nat.card Y :=
  leg_card_eq _ _ Function.surjective_id (fun _ _ => ⟨fun h _ => h, fun h => h rfl⟩)

theorem leg_card_of_notMem [Nonempty X] {i : I} (h : i ∉ L.supp) :
    Nat.card (L.Leg i) = 1 := by
  rw [L.leg_card_eq i (f := fun _ => ()) (fun _ => ⟨Classical.ofNonempty, rfl⟩)
    (fun x y => iff_of_true rfl (L.rel_of_notMem h x y))]
  simp

theorem leg_card_map_of_injective (f : I → J) (hf : Function.Injective f) (i : I) :
    Nat.card ((L.map f).Leg (f i)) = Nat.card (L.Leg i) :=
  leg_card_eq _ _ (L.coord_surjective i) (by
    intro x y; rw [rel_map_of_injective L f hf, coord_eq_iff])

theorem leg_card_prod (M : Layout I Y) (i : I) :
    Nat.card ((L.prod M).Leg i) = Nat.card (L.Leg i) * Nat.card (M.Leg i) := by
  rw [← Nat.card_prod]
  apply leg_card_eq _ _ ((L.coord_surjective i).prodMap (M.coord_surjective i))
  rintro ⟨x,y⟩ ⟨a,b⟩
  simp only [Prod.map_apply, Prod.mk.injEq, coord_eq_iff]
  rfl

theorem leg_card_pow (n : ℕ) (i : I) :
    Nat.card ((L.pow n).Leg i) = Nat.card (L.Leg i) ^ n := by
  have e : Nat.card ((L.pow n).Leg i) = Nat.card (Fin n → L.Leg i) := by
    apply leg_card_eq _ _ (Function.Surjective.piMap fun _ => L.coord_surjective i)
    intro x y
    rw [funext_iff]
    simp only [Pi.map_apply, coord_eq_iff]
    rfl
  rw [e, Nat.card_fun, Nat.card_fin]

theorem exists_local_embedding [Finite X] [Finite Y] [Nonempty Y] (M : Layout I Y)
    (h : ∀ i, Nat.card (L.Leg i) ≤ Nat.card (M.Leg i)) :
    ∃ e : X ↪ Y, L.Local M e := by
  have (i : I) : Nonempty (L.Leg i ↪ M.Leg i) := by
    let := Fintype.ofFinite (L.Leg i)
    let := Fintype.ofFinite (M.Leg i)
    exact Function.Embedding.nonempty_of_card_le (by simpa [Nat.card_eq_fintype_card] using h i)
  let f (i : I) := (this i).some
  let g x := M.legEquiv.symm (fun i => f i (L.coord i x))
  have hr i x y : M.rel i (g x) (g y) ↔ L.rel i x y := by
    rw [← M.coord_eq_iff, ← legEquiv_apply, ← legEquiv_apply]
    simp only [g, Equiv.apply_symm_apply, EmbeddingLike.apply_eq_iff_eq, coord_eq_iff]
  refine ⟨⟨g, ?_⟩, fun i x y => (hr i x y).mpr⟩
  intro x y e; exact L.separate fun i => (hr i x y).mp (e ▸ M.refl i _)

end OAI.NumberTheory.Transcendence.Tensor.Layout

module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wrd

/-!
# Partial inverse to redecorating words
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4


namespace WW

variable {I J : Type}

open scoped Classical in
/-- Undo a decoration change. At decorations outside the range,
replace the occurrence by a scalar generator of the same shape. -/
def unmap (f : I → J) (w : WW J) : WW I :=
  ⟨w.ι, ind (motive := fun v => WTree I v.ι) WTree.base
    (fun a l => if h : ∃ i, f i = l then .atom a h.choose else .base _)
    (fun _ _ => .prod) w⟩

variable (f : I → J)

@[simp] theorem unmap_base (s : Shape) : (base s).unmap f = base s := rfl

@[simp] theorem unmap_mul (x y) : unmap f (x*y) = x.unmap f * y.unmap f := rfl

theorem unmap_atom (a : Letter) (l : J) (h : ∃ i, f i = l) :
    (atom a l).unmap f = atom a h.choose := by
  classical
  change mk _ (if h : ∃ i, f i = l then .atom a h.choose else .base _) = _
  rw [_root_.dite_eq_left h]; rfl

theorem map_unmap (x : WW J) (h : x.All (fun _ l => l ∈ Set.range f)) :
    (x.unmap f).map f = x := by
  induction x with
  | base => rfl
  | atom a l =>
    rw [all_atom] at h
    change ∃ i, f i = l at h
    rw [unmap_atom _ _ _ h, map_atom, h.choose_spec]
  | mul x y hx hy =>
    rw [all_mul] at h
    rw [unmap_mul, map_mul, hx h.1, hy h.2]


theorem unmap_map (hf : Function.Injective f) (x : WW I) :
    (x.map f).unmap f = x := by
  induction x with
  | base => rfl
  | atom a i =>
    have h : ∃ i', f i' = f i := ⟨i, rfl⟩
    rw [map_atom, unmap_atom _ _ _ h, hf h.choose_spec]
  | mul x y hx hy => rw [map_mul, unmap_mul, hx, hy]

theorem map_injective (hf : Function.Injective f) : Function.Injective (map f) :=
  Function.LeftInverse.injective (unmap_map f hf)

/-- Undo a reaxis, preserving shape. -/
def unaxis (x : Wrd J) : Wrd I :=
  x.unmap (Prod.map f id)

theorem reaxis_unaxis (x : Wrd J) (h : x.axes ⊆ Set.range f) :
    (x.unaxis f).reaxis f = x := by
  apply map_unmap
  rw [axes_subset] at h
  refine h.imp ?_
  rintro _ ⟨j,c⟩ ⟨i,e⟩
  exact ⟨(i,c), Prod.ext e rfl⟩

@[simp] theorem unaxis_reaxis (k : I ↪ J) (x : Wrd I) :
    (x.reaxis k).unaxis k = x :=
  unmap_map _ (k.injective.prodMap Function.injective_id) x

theorem reaxis_injective (k : I ↪ J) : Function.Injective (reaxis k) :=
  Function.LeftInverse.injective (unaxis_reaxis k)

theorem mem_range_reaxis (x : Wrd J) :
    x ∈ Set.range (reaxis f) ↔ x.axes ⊆ Set.range f :=
  ⟨by rintro ⟨_,rfl⟩; rw [axes_reaxis]; exact Set.image_subset_range ..,
    fun h => ⟨_, reaxis_unaxis _ _ h⟩⟩

end WW
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

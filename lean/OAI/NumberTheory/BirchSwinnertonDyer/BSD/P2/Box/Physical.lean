module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.BoxCore
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Physical

/-!
# Assigning axes to a rectangle

In particular, interpreting a named rectangle physically (and optionally
excluding the zeroth axis from the index type as well).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Box

variable {I J K P : Type*} {r : P} (e : I ↪ J)

def onAxes (D : Box I r) : Box J r where
  pole := Function.extend e D (fun _ => r)
  finite := (D.finite.image e).subset (by
    intro j h
    by_cases hj : j ∈ Set.range e
    · obtain ⟨i, rfl⟩ := hj
      refine ⟨i, fun hh => h ?_, rfl⟩
      exact (e.injective.extend_apply ..).trans hh
    · exact (h (Function.extend_apply' _ _ _ hj)).elim)

@[simp] theorem onAxes_apply (D : Box I r) (i : I) : D.onAxes e (e i) = D i :=
  e.injective.extend_apply D (fun _ => r) i

theorem onAxes_off (D : Box I r) {j : J} (h : j ∉ Set.range e) : D.onAxes e j = r :=
  Function.extend_apply' D (fun _ => r) _ h

@[simp] theorem onAxes_refl (D : Box I r) : D.onAxes (.refl I) = D :=
  ext (onAxes_apply (.refl I) _)

theorem onAxes_trans (u : J ↪ K) (D : Box I r) :
    D.onAxes (e.trans u) = (D.onAxes e).onAxes u := by
  ext k
  by_cases hk : k ∈ Set.range (e.trans u)
  · obtain ⟨i,rfl⟩ := hk
    rw [onAxes_apply, Function.Embedding.trans_apply, onAxes_apply, onAxes_apply]
  rw [onAxes_off _ _ hk]
  by_cases hk' : k ∈ Set.range u
  · obtain ⟨j,rfl⟩ := hk'
    rw [onAxes_apply, onAxes_off]
    rintro ⟨i,rfl⟩
    exact hk ⟨i,rfl⟩
  rw [onAxes_off _ _ hk']

@[simp] theorem live_onAxes (D : Box I r) :
    (D.onAxes e).live = e '' D.live := by
  ext j
  by_cases hj : j ∈ Set.range e
  · obtain ⟨i,rfl⟩ := hj
    rw [e.injective.mem_set_image]
    simp
  · rw [mem_live, onAxes_off _ _ hj]
    simp only [ne_eq, not_true_eq_false, false_iff]
    exact fun h => hj (Set.image_subset_range _ _ h)

@[simp] theorem onAxes_base : onAxes e (base (r := r)) = base := by
  ext j
  by_cases hj : j ∈ Set.range e
  · obtain ⟨i,rfl⟩ := hj
    simp
  exact onAxes_off _ _ hj

theorem onAxes_update (D : Box I r) (i : I) (p : P) :
    (D.update i p).onAxes e = (D.onAxes e).update (e i) p := by
  ext j
  by_cases hj : j ∈ Set.range e
  · obtain ⟨k,rfl⟩ := hj
    classical
    simp [update_apply]
  · rw [update_of_ne _ (show j ≠ e i from fun h => hj ⟨i,h.symm⟩),
        onAxes_off _ _ hj, onAxes_off _ _ hj]

theorem onAxes_injective : Function.Injective (onAxes (r := r) e) := by
  intro D E h
  ext i
  simpa using congrArg (fun b => b (e i)) h

theorem onAxes_mono [Preorder P] : Monotone (onAxes (r := r) e) := by
  intro D E h j
  by_cases hj : j ∈ Set.range e
  · obtain ⟨i,rfl⟩ := hj
    simpa using h i
  simp [onAxes_off _ _ hj]

@[simp] theorem onAxes_le_onAxes [Preorder P] {D E : Box I r} :
    D.onAxes e ≤ E.onAxes e ↔ D ≤ E :=
  ⟨fun h i => by simpa using h (e i), fun h => onAxes_mono e h⟩

theorem onAxes_inf [Lattice P] (D E : Box I r) :
    (D ⊓ E).onAxes e = D.onAxes e ⊓ E.onAxes e := by
  ext j
  by_cases hj : j ∈ Set.range e
  · obtain ⟨i,rfl⟩ := hj
    simp
  simp [onAxes_off _ _ hj]

theorem onAxes_sup [Lattice P] (D E : Box I r) :
    (D ⊔ E).onAxes e = D.onAxes e ⊔ E.onAxes e := by
  ext j
  by_cases hj : j ∈ Set.range e
  · obtain ⟨i,rfl⟩ := hj
    simp
  simp [onAxes_off _ _ hj]

open BSD.P4

variable (D : Box ℝ r)

abbrev phys : Box {x : ℝ // x ≠ 0} r := D.onAxes phy

abbrev physical : Box ℝ r := D.onAxes realAxis

theorem physical_eq_phys :
    D.physical = D.phys.onAxes (.subtype _) :=
  onAxes_trans phy (.subtype _) D

theorem physical_mono [Preorder P] : Monotone (physical (r := r)) :=
  onAxes_mono _

theorem phys_mono [Preorder P] : Monotone (phys (r := r)) :=
  onAxes_mono _

@[simp] theorem physical_zero : D.physical 0 = r :=
  onAxes_off _ _ (by rintro ⟨x,h⟩; exact realAxis_ne x h)

theorem physical_subtype (x : {x : ℝ // x ≠ 0}) :
    D.physical (x : ℝ) = D.phys x := by
  rw [physical_eq_phys]
  exact onAxes_apply (.subtype _) ..

theorem live_physical :
    D.physical.live = BSD.P4.physical D.live := by
  rw [physical_eq_image]
  exact live_onAxes ..

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Box

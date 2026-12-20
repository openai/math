module
public import Mathlib.Data.Finset.Lattice.Fold

/-!
# Finite meets and joins with starting value

Convenient when working in an interval of a lattice that has no top,
e.g. cuts in a sheet. Wrappers around `Finset.fold`.
-/

@[expose] public section

namespace OAI.NumberTheory.BSD.RADCOM

variable {ι κ L M : Type*} [SemilatticeInf L]

/-- Meet of starting value with a family indexed by a finite set. -/
@[to_dual fjoin /-- Join of starting value with a family indexed by a finite set. -/]
def fmeet (x : L) (s : Finset ι) (f : ι → L) : L :=
  s.fold (· ⊓ ·) x f

variable {x y : L} {s t : Finset ι} {f g : ι → L} {i : ι}

@[to_dual (attr := simp) fjoin_le_iff]
theorem le_fmeet_iff : y ≤ fmeet x s f ↔ y ≤ x ∧ ∀ j ∈ s, y ≤ f j :=
  Finset.fold_op_rel_iff_and le_inf_iff

@[to_dual fjoin_le]
theorem le_fmeet (hy : y ≤ x) (h : ∀ j ∈ s, y ≤ f j) : y ≤ fmeet x s f :=
  le_fmeet_iff.mpr ⟨hy,h⟩

@[to_dual (attr := simp) self_le_fjoin]
theorem fmeet_le_self (x : L) (s : Finset ι) (f : ι → L) : fmeet x s f ≤ x :=
  (le_fmeet_iff.mp le_rfl).1

@[to_dual le_fjoin]
theorem fmeet_le (x : L) (f : ι → L) (hi : i ∈ s) : fmeet x s f ≤ f i :=
  (le_fmeet_iff.mp le_rfl).2 i hi

@[to_dual le_fjoin_of_le]
theorem fmeet_le_of_le (hi : i ∈ s) (hy : f i ≤ y) : fmeet x s f ≤ y :=
  (fmeet_le _ _ hi).trans hy

@[to_dual fjoin_mono]
theorem fmeet_mono (hx : x ≤ y) (h : ∀ j ∈ s, f j ≤ g j) :
    fmeet x s f ≤ fmeet y s g :=
  le_fmeet ((fmeet_le_self ..).trans hx) fun j hj => fmeet_le_of_le hj (h j hj)

-- `⊆` unchanged on dualizing output lattice
@[to_dual fjoin_subset]
theorem fmeet_subset (h : s ⊆ t) : fmeet x t f ≤ fmeet x s f :=
  le_fmeet (fmeet_le_self ..) fun _ hj => fmeet_le _ _ (h hj)

@[to_dual fjoin_congr]
theorem fmeet_congr (h : ∀ j ∈ s, f j = g j) : fmeet x s f = fmeet x s g :=
  Finset.fold_congr h

variable (x y s t f g)

@[to_dual (attr := simp) fjoin_empty]
theorem fmeet_empty : fmeet x ∅ f = x := rfl

@[to_dual (attr := simp) fjoin_singleton]
theorem fmeet_singleton (k : ι) : fmeet x {k} f = f k ⊓ x :=
  Finset.fold_singleton

@[to_dual (attr := simp) fjoin_insert]
theorem fmeet_insert [DecidableEq ι] (k : ι) :
    fmeet x (insert k s) f = f k ⊓ fmeet x s f :=
  Finset.fold_insert_idem

@[to_dual fjoin_union]
theorem fmeet_union [DecidableEq ι] :
    fmeet x (s ∪ t) f = fmeet x s f ⊓ fmeet x t f :=
  eq_of_forall_le_iff fun _ => by
    simp only [le_fmeet_iff, le_inf_iff, Finset.mem_union, or_imp, forall_and]
    exact ⟨fun ⟨h,h₁,h₂⟩ => ⟨⟨h,h₁⟩,h,h₂⟩, fun ⟨⟨h,h₁⟩,_,h₂⟩ => ⟨h,h₁,h₂⟩⟩

@[to_dual fjoin_disjUnion]
theorem fmeet_disjUnion (h : Disjoint s t) :
    fmeet x (s.disjUnion t h) f = fmeet x s f ⊓ fmeet x t f := by
  classical
  rw [Finset.disjUnion_eq_union, fmeet_union]

@[to_dual fjoin_image]
theorem fmeet_image [DecidableEq ι] (p : κ → ι) (u : Finset κ) :
    fmeet x (u.image p) f = fmeet x u (fun i => f (p i)) :=
  Finset.fold_image_idem

@[to_dual fjoin_map]
theorem fmeet_map (p : κ ↪ ι) (u : Finset κ) :
    fmeet x (u.map p) f = fmeet x u (fun i => f (p i)) :=
  Finset.fold_map

@[to_dual fjoin_sup_left]
theorem fmeet_inf_left :
    fmeet (x ⊓ y) s f = x ⊓ fmeet y s f :=
  eq_of_forall_le_iff fun _ => by rw [le_fmeet_iff, le_inf_iff, le_inf_iff, le_fmeet_iff, and_assoc]

@[to_dual fjoin_sup_fjoin]
theorem fmeet_inf_fmeet :
    fmeet x s f ⊓ fmeet y s g = fmeet (x ⊓ y) s (fun i => f i ⊓ g i) :=
  eq_of_forall_le_iff fun _ => by
    simp only [le_inf_iff, le_fmeet_iff, forall_and]
    exact ⟨fun ⟨⟨a,b⟩,c,d⟩ => ⟨⟨a,c⟩,b,d⟩, fun ⟨⟨a,c⟩,b,d⟩ => ⟨⟨a,b⟩,c,d⟩⟩

@[to_dual fjoin_eq_sup']
theorem fmeet_eq_inf' {v : Finset ι} (h : v.Nonempty) :
    fmeet x v f = x ⊓ v.inf' h f :=
  eq_of_forall_le_iff fun _ => by rw [le_fmeet_iff, le_inf_iff, Finset.le_inf'_iff]

@[to_dual fjoin_eq_sup]
theorem fmeet_eq_inf [OrderTop L] :
    fmeet x s f = x ⊓ s.inf f :=
  eq_of_forall_le_iff fun _ => by rw [le_fmeet_iff, le_inf_iff, Finset.le_inf_iff]

@[to_dual fjoin_bot]
theorem fmeet_top [OrderTop L] : fmeet ⊤ s f = s.inf f := by
  rw [fmeet_eq_inf, top_inf_eq]

variable {x s f}

@[to_dual fjoin_induction]
theorem fmeet_induction {P : L → Prop} (hx : P x)
    (step : ∀ i ∈ s, ∀ y, P y → P (f i ⊓ y)) : P (fmeet x s f) := by
  classical
  induction s using Finset.induction_on with
  | empty => rwa [fmeet_empty]
  | @insert a s _ ih =>
      rw [fmeet_insert]
      exact step a (Finset.mem_insert_self ..) _
        (ih (fun i hi => step i (Finset.mem_insert_of_mem hi)))

@[to_dual fjoin_mem]
theorem fmeet_mem {P : L → Prop}
    (h : ∀ u v, P u → P v → P (u ⊓ v)) (hx : P x)
    (hf : ∀ i ∈ s, P (f i)) : P (fmeet x s f) :=
  fmeet_induction hx fun i hi y hy => h _ y (hf i hi) hy

@[to_dual map_fjoin_of_mem]
theorem map_fmeet_of_mem [SemilatticeInf M] (F : L → M) {P : L → Prop}
    (hF : ∀ u v, P u → P v → F (u ⊓ v) = F u ⊓ F v)
    (h : ∀ u v, P u → P v → P (u ⊓ v)) (hx : P x)
    (hf : ∀ i ∈ s, P (f i)) :
    F (fmeet x s f) = fmeet (F x) s (fun i => F (f i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [fmeet_empty, fmeet_empty]
  | @insert a s _ ih =>
      have ha := hf a (Finset.mem_insert_self ..)
      have hs : ∀ i ∈ s, P (f i) := fun i hi => hf i (Finset.mem_insert_of_mem hi)
      rw [fmeet_insert, fmeet_insert, hF _ _ ha (fmeet_mem h hx hs), ih hs]

@[to_dual map_fjoin]
theorem map_fmeet [SemilatticeInf M] (F : L → M)
    (hF : ∀ u v, F (u ⊓ v) = F u ⊓ F v) (x : L) (s : Finset ι) (f : ι → L) :
    F (fmeet x s f) = fmeet (F x) s (fun i => F (f i)) :=
  map_fmeet_of_mem (P := fun _ => True) F (fun u v _ _ => hF u v)
    (by simp) trivial (by simp)

end OAI.NumberTheory.BSD.RADCOM

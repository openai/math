module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Patch.Space.Away
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Patch.Space.Completion

/-!
# Laurent window and patch square

For a cut `a`, the Laurent window of a total space `X` is
`(X.compAt a).away a`. This is an algebraic model: denominators are
powers of the shift itself, cleared uniformly over all charts/twists.
If this shift is injective, the square
`X → completion`, `away → Laurent` is Cartesian and co-Cartesian.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD.SharedCat Function
open scoped BSD.SharedCat.Cut

namespace BSD.P3.Patch

universe u v w z
variable {C : Type} [Preorder C]
variable {T : Type} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]

namespace Space

variable {X : Space.{u} C T} {Y : Space.{v} C T} {Z : Space.{w} C T}
variable {d : T}
variable {a b : Cut T}

/-- Laurent window. The integral map to it is `(X.compAt a).toAway a`. -/
abbrev laurent (X : Space C T) (a : Cut T) := (X.compAt a).away a

/-- Map from away to Laurent. -/
def bridge (X : Space C T) (a : Cut T) : Map (X.away a) (X.laurent a) :=
  (X.toComp a).away a

theorem degree_bridge (X : Space C T) (a) : (X.bridge a).Degree 0 :=
  (X.degree_toComp a).away a

@[simp] theorem bridge_toAway (x : X) (a) :
    X.bridge a (X.toAway a x) = (X.compAt a).toAway a (X.toComp a x) := by
  simp [bridge]

theorem injective_toLaurent (hi : Injective (X.shift a)) :
    Injective ((X.compAt a).toAway a) :=
  ((X.compAt a).isAway a).injective (injective_shift_compAt hi)

namespace Map

/-- Map on Laurent windows. -/
def laurent (f : Map X Y) (a : Cut T) : Map (X.laurent a) (Y.laurent a) :=
  (f.compAt a).away a

theorem Degree.laurent {f : Map X Y} (h : f.Degree d) (a) : (f.laurent a).Degree d :=
  (h.compAt a).away a

@[simp] theorem laurent_toAway (f : Map X Y) (a) (x) :
    f.laurent a ((X.compAt a).toAway a x) =
      (Y.compAt a).toAway a (f.compAt a x) := away_toAway ..

theorem laurent_bridge (f : Map X Y) (a) (x) :
    f.laurent a (X.bridge a x) = Y.bridge a (f.away a x) := by
  suffices (f.laurent a).comp (X.bridge a) = (Y.bridge a).comp (f.away a) from congr_fun this x
  apply (X.isAway a).hom_ext ((Y.compAt a).isAway a).unit.1
  intro y
  simp

theorem laurent_comp (g : Map Y Z) (f : Map X Y) (a) :
    (g.comp f).laurent a = (g.laurent a).comp (f.laurent a) := by
  simp only [laurent, compAt_comp, away_comp]

@[simp] theorem laurent_id (X : Space C T) (a) : (Map.id X).laurent a = Map.id _ := by
  simp [laurent]

@[simp] theorem laurent_zero (a) : (0 : Map X Y).laurent a = 0 := by simp [laurent]

theorem laurent_add (f g : Map X Y) (a) : (f + g).laurent a = f.laurent a + g.laurent a := by
  simp only [laurent, compAt_add, away_add]

@[simp] theorem laurent_shift (X : Space C T) (b a) :
    (X.shift b).laurent a = (X.laurent a).shift b := by simp [laurent, Space.laurent]

end Map

/-- The surjectivity ingredient of the pushout calculation. -/
theorem laurent_add (z : X.laurent a) :
    ∃ (u : X.away a) (v : X.compAt a),
      X.bridge a u + (X.compAt a).toAway a v = z := by
  obtain ⟨n, w, hw⟩ := ((X.compAt a).isAway a).clear z
  obtain ⟨x, hx⟩ := X.surjective_π _ (X.ev a n w)
  have hdiv : X.ev a n (w - X.toComp a x) = 0 := by rw [map_sub, ev_toComp, hx, sub_self]
  obtain ⟨v, hv⟩ := ((X.isSlot_ev a n).ker_singleton _).mp hdiv
  obtain ⟨u, hu⟩ := ((X.isAway a).unit_pow n).2 (X.toAway a x)
  refine ⟨u, v, (((X.compAt a).isAway a).unit_pow n).1 ?_⟩
  rw [hw, map_add, ← Map.map_shift, ← Map.map_shift, hv, hu, bridge_toAway, map_sub,
    add_sub_cancel]

/-- Cartesian property. -/
theorem exists_patch (hi : Injective (X.shift a)) (u : X.away a) (v : X.compAt a)
    (he : X.bridge a u = (X.compAt a).toAway a v) :
    ∃ x, X.toAway a x = u ∧ X.toComp a x = v := by
  obtain ⟨n, y, hy⟩ := (X.isAway a).clear u
  have hv : X.toComp a y = (X.compAt a).shift (n • a) v := by
    apply injective_toLaurent hi
    rw [← bridge_toAway, ← hy, Map.map_shift, he, Map.map_shift]
  have hπ : X.π [n • a] y = 0 := by
    rw [← ev_toComp, hv]
    exact (X.isSlot_ev a n).kill (by simp) v
  obtain ⟨x, hx⟩ := (π_singleton_eq_zero _).mp hπ
  exact ⟨x, ((X.isAway a).unit_pow n).1 (by rw [hy, ← Map.map_shift, hx]),
    injective_shift_nsmul (injective_shift_compAt hi) n (by rw [← Map.map_shift, hx, hv])⟩

namespace Map

/-- Lift a map into the patch square. -/
def patch (hi : Injective (Y.shift a)) (u : Map X (Y.away a)) (v : Map X (Y.compAt a))
    (he : ∀ x, Y.bridge a (u x) = (Y.compAt a).toAway a (v x)) : Map X Y :=
  (Y.toAway a).lift ((Y.isAway a).injective hi) u fun x => by
    obtain ⟨y, hy, -⟩ := exists_patch hi _ _ (he x)
    exact ⟨y, hy⟩

@[simp] theorem toAway_patch (hi : Injective (Y.shift a)) (u : Map X (Y.away a))
    (v : Map X (Y.compAt a)) (he) (x) :
    Y.toAway a (patch hi u v he x) = u x := apply_lift ..

@[simp] theorem toComp_patch (hi : Injective (Y.shift a)) (u : Map X (Y.away a))
    (v : Map X (Y.compAt a)) (he) (x) :
    Y.toComp a (patch hi u v he x) = v x := by
  apply injective_toLaurent hi
  rw [← bridge_toAway, toAway_patch, he]

theorem degree_patch (hi : Injective (Y.shift a)) {u : Map X (Y.away a)}
    (hu : u.Degree d) (v : Map X (Y.compAt a)) (he) :
    (patch hi u v he).Degree d :=
  (Y.isAway a).degree.lift _ (by rw [add_zero]; exact hu) _

/-- Glue maps on away and completion. -/
def glue (hi : Injective (Y.shift a)) (u : Map (X.away a) (Y.away a))
    (v : Map (X.compAt a) (Y.compAt a))
    (he : ∀ x, Y.bridge a (u (X.toAway a x)) = (Y.compAt a).toAway a (v (X.toComp a x))) :
    Map X Y :=
  patch hi (u.comp (X.toAway a)) (v.comp (X.toComp a)) he

theorem degree_glue (hi : Injective (Y.shift a)) {u : Map (X.away a) (Y.away a)}
    (hu : u.Degree d) (v : Map (X.compAt a) (Y.compAt a)) (he) :
    (glue hi u v he).Degree d :=
  degree_patch _ (hu.comp_zero (X.isAway a).degree) _ _

@[simp] theorem away_glue (hi : Injective (Y.shift a)) (u : Map (X.away a) (Y.away a))
    (v : Map (X.compAt a) (Y.compAt a)) (he) :
    (glue hi u v he).away a = u := by
  apply (X.isAway a).hom_ext (Y.isAway a).unit.1
  intro x
  simp [glue]

@[simp] theorem compAt_glue (hi : Injective (Y.shift a)) (u : Map (X.away a) (Y.away a))
    (v : Map (X.compAt a) (Y.compAt a)) (he) :
    (glue hi u v he).compAt a = v := by
  apply (Y.complete_compAt a).separated.hom_ext
  intro x
  simp [glue]

theorem injective_of_away {f : Map X Y} (hi : Injective (X.shift a))
    (hf : Injective (f.away a)) : Injective f := by
  intro x y he
  apply (X.isAway a).injective hi
  apply hf
  rw [away_toAway, away_toAway, he]

/-- Surjectivity from away surjectivity and saturation (injectivity on slot). -/
theorem surjective_of_away {f : Map X Y} (hi : Injective (Y.shift a))
    (hf : Surjective (f.away a)) (hs : Injective (f.slot [a])) :
    Surjective f := by
  intro y
  obtain ⟨n, x, hx⟩ := (surjective_away_iff ..).mp hf y
  induction n generalizing x with
  | zero => exact ⟨x, by simpa using hx⟩
  | succ n ih =>
    rw [succ_nsmul', shift_add_apply] at hx
    have hπ : X.π [a] x = 0 := by
      apply hs
      rw [slot_π, hx, π_shift (by simp), map_zero]
    obtain ⟨u, hu⟩ := (π_singleton_eq_zero _).mp hπ
    exact ih u (hi (by rw [← map_shift, hu, hx]))

end Map

end Space
end BSD.P3.Patch

end OAI.NumberTheory.BirchSwinnertonDyer

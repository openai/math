module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Patch.Space.Slot

/-!
# Products of total spaces

Products (`pi`), powers (`arr`), functoriality. Compatibility with slots even for
infinite products (only finitely many cut relations per slot).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD.SharedCat Function

namespace BSD.P3.Patch

universe u v w z
variable {C : Type} [Preorder C]
variable {T : Type} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]

namespace Space

variable {X : Space.{u} C T} {Y : Space.{v} C T} {Z : Space.{w} C T}
variable {d : T}
variable {ι : Type*}

/-- Product total space. -/
def pi (V : ι → Space C T) : Space C T where
  carrier := ∀ i, V i
  shift' a :=
    { toFun := fun x i => (V i).shift a (x i)
      map_zero' := funext fun _ => map_zero _
      map_add' := fun x y => funext fun i => map_add ((V i).shift a) (x i) (y i) }
  peek h t :=
    { toFun := fun x i => (V i).peek h t (x i)
      map_zero' := funext fun _ => map_zero _
      map_add' := fun x y => funext fun i => map_add ((V i).peek h t) (x i) (y i) }
  shift_zero' x := funext fun i => (V i).shift_zero_apply (x i)
  shift_add' a b x := funext fun i => (V i).shift_add_apply a b (x i)
  shift_peek' a _ _ h t x := funext fun i => (V i).shift_peek a h t (x i)

/-- Power. -/
abbrev arr (X : Space C T) (ι : Type*) := pi (fun _ : ι => X)

variable {V : ι → Space.{u} C T} {W : ι → Space.{v} C T}

/-- Product projection. -/
def proj (i : ι) : Map (pi V) (V i) :=
  Map.of ⟨⟨fun x => x i, rfl⟩, fun _ _ => rfl⟩ fun _ _ => rfl

theorem degree_proj (V : ι → Space C T) (i : ι) : (proj (V := V) i).Degree 0 :=
  (Map.degree_zero_iff _).mpr fun _ _ _ _ _ => rfl

theorem pi_ext {x y : pi V} (h : ∀ i, proj i x = proj i y) : x = y := funext h

@[simp] theorem proj_shift (x : pi V) (i : ι) (a) :
    proj i ((pi V).shift a x) = (V i).shift a (proj i x) := rfl

@[simp] theorem proj_peek (x : pi V) (i : ι) {c c' : C} (h : c ≤ c') (t) :
    proj i ((pi V).peek h t x) = (V i).peek h t (proj i x) := rfl

/-- Build an element from components. -/
def piMk (V : ι → Space C T) (x : ∀ i, V i) : pi V := x

@[simp] theorem proj_piMk (x : ∀ i, V i) (i) : proj i (piMk V x) = x i := rfl

/-- Product lift. -/
def piLift (f : ∀ i, Map Z (V i)) : Map Z (pi V) :=
  Map.of
    ⟨⟨fun x => piMk V (fun i => f i x), pi_ext fun i => map_zero (f i)⟩,
     fun x y => pi_ext fun i => map_add (f i) x y⟩
    (fun a x => pi_ext fun i => (f i).map_shift a x)

@[simp] theorem proj_piLift (f : ∀ i, Map Z (V i)) (x) (i) : proj i (piLift f x) = f i x := rfl

theorem degree_piLift {f : ∀ i, Map Z (V i)} (h : ∀ i, (f i).Degree d) :
    (piLift f).Degree d :=
  fun _ _ hle t x => pi_ext fun i => h i hle t x

/-- Product of maps. -/
def piMap (f : ∀ i, Map (V i) (W i)) : Map (pi V) (pi W) :=
  piLift fun i => (f i).comp (proj i)

@[simp] theorem proj_piMap (f : ∀ i, Map (V i) (W i)) (x) (i) :
    proj i (piMap f x) = f i (proj i x) := rfl

theorem degree_piMap {f : ∀ i, Map (V i) (W i)} (h : ∀ i, (f i).Degree d) :
    (piMap f).Degree d :=
  degree_piLift fun i => (h i).comp_zero (degree_proj V i)

theorem injective_piMap {f : ∀ i, Map (V i) (W i)} (h : ∀ i, Injective (f i)) :
    Injective (piMap f) :=
  fun _ _ he => pi_ext fun i => h i (congrArg (proj i) he)

theorem surjective_piMap {f : ∀ i, Map (V i) (W i)} (h : ∀ i, Surjective (f i)) :
    Surjective (piMap f) :=
  fun y => ⟨piMk V (fun i => (h i (proj i y)).choose),
    pi_ext fun i => (h i (proj i y)).choose_spec⟩

theorem bijective_piMap {f : ∀ i, Map (V i) (W i)} (h : ∀ i, Bijective (f i)) :
    Bijective (piMap f) :=
  ⟨injective_piMap fun i => (h i).1, surjective_piMap fun i => (h i).2⟩

theorem injective_shift_pi {a} (h : ∀ i, Injective ((V i).shift a)) :
    Injective ((pi V).shift a) :=
  injective_piMap h

variable {ps : List (Cut T)}

theorem mem_rel_pi (x : pi V) :
    x ∈ (pi V).rel ps ↔ ∀ i, proj i x ∈ (V i).rel ps := by
  refine ⟨fun hx i => (proj i).rel_mem hx, ?_⟩
  induction ps generalizing x with
  | nil =>
    simp only [mem_rel_nil]
    exact fun hx => pi_ext fun i => (hx i).trans (map_zero (proj i)).symm
  | cons a ps ih =>
    simp only [mem_rel_cons]
    intro h
    choose y z hz he using h
    exact ⟨piMk V y, piMk V z, ih _ hz, pi_ext fun i => he i⟩

theorem isSlot_piMap {f : ∀ i, Map (V i) (W i)} (h : ∀ i, IsSlot ps (f i)) :
    IsSlot ps (piMap f) where
  degree := degree_piMap fun i => (h i).degree
  surjective := surjective_piMap fun i => (h i).surjective
  ker x := by
    rw [mem_rel_pi]
    constructor
    · intro hx i
      apply ((h i).ker _).mp
      rw [← proj_piMap, hx, map_zero]
    · intro hx
      apply pi_ext
      intro i
      rw [map_zero, proj_piMap, (h i).ker]
      exact hx i

/-- Slot of product to product of slots. -/
def slotPi (V : ι → Space C T) (ps) : Map ((pi V).slot ps) (pi (fun i => (V i).slot ps)) :=
  ((pi V).isSlot_π ps).compare (isSlot_piMap fun i => (V i).isSlot_π ps)

theorem degree_slotPi (V : ι → Space C T) (ps) : (slotPi V ps).Degree 0 :=
  IsSlot.degree_compare ..

theorem bijective_slotPi (V : ι → Space C T) (ps) : Bijective (slotPi V ps) :=
  IsSlot.bijective_compare ..

theorem slotPi_π (x : pi V) (ps) :
    slotPi V ps ((pi V).π ps x) = piMap (fun i => (V i).π ps) x :=
  IsSlot.compare_apply ..

@[simp] theorem proj_slotPi (x : (pi V).slot ps) (i) :
    proj i (slotPi V ps x) = (proj i).slot ps x := by
  obtain ⟨x, rfl⟩ := (pi V).surjective_π ps x
  rw [slotPi_π, proj_piMap, Map.slot_π]

namespace Map

/-- Power of a map. -/
def arr (f : Map X Y) (ι : Type*) : Map (X.arr ι) (Y.arr ι) :=
  piMap fun _ => f

@[simp] theorem proj_arr (f : Map X Y) (x : X.arr ι) (i) :
    proj i (f.arr ι x) = f (proj i x) := rfl

theorem Degree.arr {f : Map X Y} (h : f.Degree d) (ι : Type*) : (f.arr ι).Degree d :=
  degree_piMap fun _ => h

theorem injective_arr {f : Map X Y} (h : Injective f) (ι : Type*) : Injective (f.arr ι) :=
  injective_piMap fun _ => h

theorem surjective_arr {f : Map X Y} (h : Surjective f) (ι : Type*) : Surjective (f.arr ι) :=
  surjective_piMap fun _ => h

theorem bijective_arr {f : Map X Y} (h : Bijective f) (ι : Type*) : Bijective (f.arr ι) :=
  bijective_piMap fun _ => h

@[simp] theorem arr_id (X : Space C T) (ι : Type*) :
    (Map.id X).arr ι = Map.id _ := rfl

theorem arr_comp (g : Map Y Z) (f : Map X Y) (ι : Type*) :
    (g.comp f).arr ι = (g.arr ι).comp (f.arr ι) := rfl

@[simp] theorem arr_zero (ι : Type*) : (0 : Map X Y).arr ι = 0 := rfl

theorem arr_add (f g : Map X Y) (ι : Type*) :
    (f + g).arr ι = f.arr ι + g.arr ι := rfl

@[simp] theorem arr_shift (X : Space C T) (a) (ι : Type*) :
    (X.shift a).arr ι = (X.arr ι).shift a := rfl

end Map

theorem IsSlot.arr {f : Map X Y} (h : IsSlot ps f) (ι : Type*) : IsSlot ps (f.arr ι) :=
  isSlot_piMap fun _ => h

/-- Ring map to matrix copies. -/
def arrEnd (X : Space C T) (ι : Type*) : Map X X →+* Map (X.arr ι) (X.arr ι) where
  toFun f := f.arr ι
  map_zero' := rfl
  map_add' _ _ := rfl
  map_one' := rfl
  map_mul' _ _ := rfl

@[simp] theorem arrEnd_apply (ι : Type*) (f : Map X X) : X.arrEnd ι f = f.arr ι := rfl

open scoped Classical in
/-- Inclusion of a factor (zero in other factors). -/
def single (V : ι → Space C T) (i : ι) : Map (V i) (pi V) :=
  piLift fun j => if h : j = i then h.symm ▸ (Map.id (V i)) else 0

@[simp] theorem proj_single (i) (x : V i) : proj i (single V i x) = x := by
  simp [single]

@[simp] theorem proj_single_of_ne {i j} (h : j ≠ i) (x : V i) :
    proj j (single V i x) = 0 := by
  simp [single, h]

theorem degree_single (V : ι → Space C T) (i) : (single V i).Degree 0 := by
  apply degree_piLift
  intro j
  split
  · subst j
    exact Map.degree_id _
  · exact Map.degree_zero _

theorem surjective_proj (V : ι → Space C T) (i) : Surjective (proj (V := V) i) :=
  fun x => ⟨_, proj_single i x⟩

theorem piMap_single (f : ∀ i, Map (V i) (W i)) (i) (x) :
    piMap f (single V i x) = single W i (f i x) := by
  apply pi_ext
  intro j
  by_cases h : j = i
  · subst j; simp
  · simp [h]

theorem Map.arr_single (f : Map X Y) (i : ι) (x) :
    f.arr ι (single (fun _ => X) i x) = single (fun _ => Y) i (f x) :=
  piMap_single ..

section Finite

variable [Fintype ι]

theorem sum_single (x : pi V) : ∑ i, single V i (proj i x) = x := by
  apply pi_ext
  intro i
  rw [map_sum, Finset.sum_eq_single i]
  · exact proj_single ..
  · intro j _ h; exact proj_single_of_ne (Ne.symm h) _
  · simp

/-- Coproduct descent. -/
def piDesc (f : ∀ i, Map (V i) Z) : Map (pi V) Z :=
  ∑ i, (f i).comp (proj i)

theorem piDesc_apply (f : ∀ i, Map (V i) Z) (x) :
    piDesc f x = ∑ i, f i (proj i x) := by
  simp [piDesc, Map.sum_apply]

theorem degree_piDesc {f : ∀ i, Map (V i) Z} (h : ∀ i, (f i).Degree d) :
    (piDesc f).Degree d :=
  Map.degree_sum fun i _ => (h i).comp_zero (degree_proj V i)

@[simp] theorem piDesc_single (f : ∀ i, Map (V i) Z) (i) (x) :
    piDesc f (single V i x) = f i x := by
  rw [piDesc_apply, Finset.sum_eq_single i]
  · rw [proj_single]
  · intro j _ h; rw [proj_single_of_ne h, map_zero]
  · simp

theorem pi_hom_ext {f g : Map (pi V) Z} (h : ∀ i x, f (single V i x) = g (single V i x)) :
    f = g := by
  ext x
  rw [← sum_single x, map_sum, map_sum]
  exact Finset.sum_congr rfl fun _ _ => h ..

end Finite

variable {κ : Type*}

/-- Reindex an array (covariant in equivalences). -/
def reindex (X : Space C T) (e : ι ≃ κ) : Map (X.arr ι) (X.arr κ) :=
  piLift fun i => proj (e.symm i)

@[simp] theorem proj_reindex (e : ι ≃ κ) (x : X.arr ι) (i) :
    proj i (X.reindex e x) = proj (e.symm i) x := rfl

theorem degree_reindex (X : Space C T) (e : ι ≃ κ) : (X.reindex e).Degree 0 :=
  degree_piLift fun _ => degree_proj ..

@[simp] theorem reindex_symm (e : ι ≃ κ) (x : X.arr ι) :
    X.reindex e.symm (X.reindex e x) = x :=
  pi_ext fun i => by simp

@[simp] theorem reindex_symm' (e : ι ≃ κ) (x : X.arr κ) :
    X.reindex e (X.reindex e.symm x) = x := reindex_symm e.symm x

theorem bijective_reindex (X : Space C T) (e : ι ≃ κ) : Bijective (X.reindex e) :=
  ⟨(show LeftInverse _ _ from reindex_symm e).injective,
    fun x => ⟨_, reindex_symm' e x⟩⟩

theorem Map.arr_reindex (f : Map X Y) (e : ι ≃ κ) (x : X.arr ι) :
    f.arr κ (X.reindex e x) = Y.reindex e (f.arr ι x) := rfl

/-- Curry a rectangular array. -/
def curry (X : Space C T) (ι κ : Type*) : Map (X.arr (ι × κ)) ((X.arr κ).arr ι) :=
  piLift fun i => piLift fun j => proj (i, j)

/-- Flatten an array of arrays. -/
def uncurry (X : Space C T) (ι κ : Type*) : Map ((X.arr κ).arr ι) (X.arr (ι × κ)) :=
  piLift fun i => (proj (V := fun _ => X) i.2).comp (proj i.1)

@[simp] theorem proj_proj_curry (x : X.arr (ι × κ)) (i : ι) (j : κ) :
    proj j (proj i (X.curry _ _ x)) = proj (i, j) x := rfl

@[simp] theorem proj_uncurry (x : (X.arr κ).arr ι) (i : ι × κ) :
    proj i (X.uncurry _ _ x) = proj i.2 (proj i.1 x) := rfl

@[simp] theorem uncurry_curry (x : X.arr (ι × κ)) : X.uncurry _ _ (X.curry _ _ x) = x := rfl
@[simp] theorem curry_uncurry (x : (X.arr κ).arr ι) :
    X.curry _ _ (X.uncurry _ _ x) = x := rfl

theorem degree_curry (X : Space C T) (ι κ : Type*) : (X.curry ι κ).Degree 0 :=
  (Map.degree_zero_iff _).mpr fun _ _ _ _ _ => rfl

theorem degree_uncurry (X : Space C T) (ι κ : Type*) : (X.uncurry ι κ).Degree 0 :=
  (Map.degree_zero_iff _).mpr fun _ _ _ _ _ => rfl

end Space
end BSD.P3.Patch

end OAI.NumberTheory.BirchSwinnertonDyer

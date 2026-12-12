module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.View.Defs

/-!
# Basic view identities and monotonicity

We often have definitional implications/equalities of the local
relations, but views bundle additional properties. This API lets one
work either at the level of views (e.g. as a semilattice), or at the
level of local data by reducing to `rel`.
-/

@[expose] public section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.View

variable {S S' S'' X Y Z : Type} {A B : Type*} {I : Sort*}

/-! ## Suprema -/

@[simp]
theorem rel_finset_sup {J : Type*} (t : Finset J) (V : J → View S X) (s : S) (x y : X) :
    (t.sup V).rel s x y ↔ ∀ j ∈ t, (V j).rel s x y := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert j t _ ih => simp [ih]

@[simp]
theorem join_le_iff [Finite I] {V : I → View S X} {W : View S X} :
    join V ≤ W ↔ ∀ i, V i ≤ W :=
  ⟨fun h i _ _ _ k => h k i, fun h _ _ _ k i => h i k⟩

theorem le_join [Finite I] (V : I → View S X) (i : I) : V i ≤ join V :=
  fun _ _ _ h => h i

theorem join_le [Finite I] {V : I → View S X} {W : View S X}
    (h : ∀ i, V i ≤ W) : join V ≤ W :=
  join_le_iff.mpr h

@[gcongr]
theorem join_mono [Finite I] {V W : I → View S X} (h : ∀ i, V i ≤ W i) :
    join V ≤ join W :=
  join_le fun i => (h i).trans (le_join _ i)

theorem join_eq_sup {J : Type*} [Fintype J] (V : J → View S X) :
    join V = Finset.univ.sup V := by
  ext; simp

@[simp]
theorem join_const [Finite I] [Nonempty I] (V : View S X) :
    join (fun _ : I => V) = V := by
  ext; simp

theorem join_surjective {J : Sort*} [Finite I] [Finite J] (V : I → View S X)
    (r : J → I) (hr : Function.Surjective r) :
    join (fun j => V (r j)) = join V := by
  ext
  simp only [rel_join, hr.forall]

theorem join_join_comm {J : Sort*} [Finite I] [Finite J] (V : I → J → View S X) :
    (join fun i => join (V i)) = join fun j => join fun i => V i j :=
  ext fun _ _ _ => forall_comm

theorem join_sup [Finite I] (V W : I → View S X) :
    (join fun i => V i ⊔ W i) = join V ⊔ join W :=
  ext fun _ _ _ => forall_and

/-! ## Signals held -/

variable {V W : View S X} {s : S} {f : X → A} {g : X → B}

@[simp]
theorem copy_le_iff :
    copy s f ≤ V ↔ V.Has s f :=
  ⟨fun h _ _ k => h k rfl, fun h _ _ _ k e => h (e ▸ k)⟩

@[simp]
theorem copies_le_iff {t : Finset S} :
    copies t f ≤ V ↔ ∀ s ∈ t, V.Has s f :=
  ⟨fun h _ hs _ _ k => h k hs, fun h _ _ _ k e => h _ e k⟩

@[simp]
theorem has_copy (s : S) (f : X → A) : (copy s f).Has s f :=
  copy_le_iff.mp le_rfl

theorem has_copies {t : Finset S} (hs : s ∈ t) (f : X → A) : (copies t f).Has s f :=
  copies_le_iff.mp le_rfl _ hs

@[simp]
theorem has_atom (s : S) (f : X → A) : (atom s X).Has s f :=
  fun _ _ h => congrArg f (h rfl)

@[simp]
theorem has_const (V : View S X) (s : S) (a : A) : V.Has s (fun _ => a) :=
  fun _ _ _ => rfl

theorem Has.copy_le (h : V.Has s f) : copy s f ≤ V :=
  copy_le_iff.mpr h

theorem Has.mono (h : V.Has s f) (he : V ≤ W) : W.Has s f :=
  fun _ _ k => h (he k)

theorem Has.sup_left (h : V.Has s f) : (V ⊔ W).Has s f :=
  h.mono le_sup_left

theorem Has.sup_right (h : W.Has s f) : (V ⊔ W).Has s f :=
  h.mono le_sup_right

theorem Has.comp (h : V.Has s f) (a : A → B) : V.Has s (fun x => a (f x)) :=
  fun _ _ k => congrArg a (h k)

theorem Has.pair (hf : V.Has s f) (hg : V.Has s g) : V.Has s (fun x => (f x, g x)) :=
  fun _ _ h => Prod.ext (hf h) (hg h)

theorem has_pi {I : Type*} {D : I → Type*} {f : X → ∀ i, D i}
    (h : ∀ i, V.Has s (fun x => f x i)) : V.Has s f :=
  fun _ _ k => funext fun i => h i k

theorem Has.comap (h : V.Has s f) (r : Y → X) : (V.comap r).Has s (fun y => f (r y)) :=
  fun _ _ k => h k

theorem Has.map (h : V.Has s f) (r : S → S') : (V.map r).Has (r s) f :=
  fun _ _ k => h (k s rfl)

@[gcongr]
theorem copies_mono {t u : Finset S} (htu : t ⊆ u) (f : X → A) :
    copies t f ≤ copies u f :=
  fun _ _ _ k hs => k (htu hs)

theorem copies_eq_sup (t : Finset S) (f : X → A) :
    copies t f = t.sup (copy · f) := by
  ext s
  simp only [rel_copies, rel_finset_sup, rel_copy]
  exact ⟨fun h _ hs e => h (e ▸ hs), fun h hs => h s hs rfl⟩

@[simp]
theorem copies_empty (f : X → A) : copies (∅ : Finset S) f = ⊥ := by
  ext; simp

@[simp]
theorem copies_singleton (s : S) (f : X → A) : copies {s} f = copy s f := by
  ext; simp

theorem copies_union [DecidableEq S] (t u : Finset S) (f : X → A) :
    copies (t ∪ u) f = copies t f ⊔ copies u f := by
  simp [copies_eq_sup, Finset.sup_union]

theorem copy_injective (s : S) (f : X → A) (hf : Function.Injective f) :
    copy s f = atom s X := by
  ext; simp [hf.eq_iff]

@[simp]
theorem copy_const (s : S) (a : A) : copy s (fun _ : X => a) = ⊥ := by
  ext; simp

/-! ## Label changes and site changes -/

@[gcongr]
theorem comap_mono (h : V ≤ W) (r : Y → X) : V.comap r ≤ W.comap r :=
  fun _ _ _ k => h k

@[simp]
theorem comap_id (V : View S X) : V.comap id = V := rfl

theorem comap_comap (V : View S X) (r : Y → X) (q : Z → Y) :
    (V.comap r).comap q = V.comap (r ∘ q) := rfl

@[simp]
theorem comap_bot (r : Y → X) : (⊥ : View S X).comap r = ⊥ := rfl

theorem comap_sup (V W : View S X) (r : Y → X) :
    (V ⊔ W).comap r = V.comap r ⊔ W.comap r := rfl

theorem comap_join [Finite I] (V : I → View S X) (r : Y → X) :
    (join V).comap r = join fun i => (V i).comap r := rfl

theorem comap_finset_sup {J : Type*} (t : Finset J) (V : J → View S X) (r : Y → X) :
    (t.sup V).comap r = t.sup fun j => (V j).comap r := by
  ext; simp

theorem comap_copy (s : S) (f : X → A) (r : Y → X) :
    (copy s f).comap r = copy s (f ∘ r) := rfl

theorem comap_copies (t : Finset S) (f : X → A) (r : Y → X) :
    (copies t f).comap r = copies t (f ∘ r) := rfl

theorem comap_atom (s : S) (r : Y → X) : (atom s X).comap r = copy s r := rfl

theorem comap_map (V : View S X) (p : S → S') (r : Y → X) :
    (V.map p).comap r = (V.comap r).map p := rfl

@[gcongr]
theorem map_mono (h : V ≤ W) (p : S → S') : V.map p ≤ W.map p :=
  fun _ _ _ k s e => h (k s e)

@[simp]
theorem map_id (V : View S X) : V.map id = V := by
  ext; simp

theorem map_map (V : View S X) (p : S → S') (q : S' → S'') :
    (V.map p).map q = V.map (q ∘ p) := by
  ext t x y
  exact ⟨fun h s e => h (p s) e s rfl,
         fun h _ e s e' => h s ((congrArg q e').trans e)⟩

@[simp]
theorem map_bot (p : S → S') : (⊥ : View S X).map p = ⊥ := by
  ext; simp

theorem map_sup (V W : View S X) (p : S → S') :
    (V ⊔ W).map p = V.map p ⊔ W.map p := by
  ext; simp [forall_and]

theorem map_join [Finite I] (V : I → View S X) (p : S → S') :
    (join V).map p = join fun i => (V i).map p :=
  ext fun _ _ _ => ⟨fun h i s e => h s e i, fun h s e i => h i s e⟩

theorem map_finset_sup {J : Type*} (t : Finset J) (V : J → View S X) (p : S → S') :
    (t.sup V).map p = t.sup fun j => (V j).map p := by
  ext
  simp only [rel_map, rel_finset_sup]
  exact ⟨fun h _ hj s e => h s e _ hj, fun h s e _ hj => h _ hj s e⟩

theorem map_copy (s : S) (f : X → A) (p : S → S') :
    (copy s f).map p = copy (p s) f :=
  ext fun _ _ _ =>
    ⟨fun h e => h s e.symm rfl,
     fun h _ e es => h (e.symm.trans (congrArg p es))⟩

theorem map_copies [DecidableEq S'] (t : Finset S) (f : X → A) (p : S → S') :
    (copies t f).map p = copies (t.image p) f := by
  simp [copies_eq_sup, map_finset_sup, map_copy, Function.comp_def]

theorem map_atom (s : S) (X : Type) (p : S → S') :
    (atom s X).map p = atom (p s) X :=
  map_copy s _ p

/-! ## Products -/

@[gcongr]
theorem prod_mono (h : V ≤ W) {V' W' : View S Y} (h' : V' ≤ W') :
    V.prod V' ≤ W.prod W' :=
  sup_le_sup (comap_mono h _) (comap_mono h' _)

theorem map_prod (V : View S X) (W : View S Y) (p : S → S') :
    (V.prod W).map p = (V.map p).prod (W.map p) :=
  map_sup _ _ _

theorem comap_prod (V : View S X) (W : View S Y) (r : Z → X × Y) :
    (V.prod W).comap r = V.comap (Prod.fst ∘ r) ⊔ W.comap (Prod.snd ∘ r) := rfl

section
variable {J : Type} [Finite J] {D : J → Type}

@[gcongr]
theorem pi_mono {V W : ∀ j, View S (D j)} (h : ∀ j, V j ≤ W j) :
    pi V ≤ pi W :=
  join_mono fun j => comap_mono (h j) _

theorem map_pi (V : ∀ j, View S (D j)) (p : S → S') :
    (pi V).map p = pi fun j => (V j).map p :=
  map_join _ _

theorem comap_pi (V : ∀ j, View S (D j)) (r : X → ∀ j, D j) :
    (pi V).comap r = join fun j => (V j).comap (fun x => r x j) := rfl

end

@[gcongr]
theorem pow_mono (h : V ≤ W) (n : ℕ) : V.pow n ≤ W.pow n :=
  pi_mono fun _ => h

theorem map_pow (V : View S X) (n : ℕ) (p : S → S') :
    (V.pow n).map p = (V.map p).pow n :=
  map_pi _ _

theorem comap_pow (V : View S X) (n : ℕ) (r : Y → Fin n → X) :
    (V.pow n).comap r = join fun i => V.comap (fun y => r y i) := rfl

/-! ## Centering -/

section
variable [Zero S]

theorem le_center (V : View S X) : V ≤ V.center := le_sup_left

theorem atom_le_center (V : View S X) : atom 0 X ≤ V.center := le_sup_right

@[simp]
theorem has_center_zero (V : View S X) (f : X → A) : V.center.Has 0 f :=
  (has_atom 0 f).mono V.atom_le_center

theorem Has.center (h : V.Has s f) : V.center.Has s f :=
  h.mono V.le_center

@[gcongr]
theorem center_mono (h : V ≤ W) : V.center ≤ W.center :=
  sup_le_sup_right h _

@[simp]
theorem center_bot : (⊥ : View S X).center = atom 0 X :=
  bot_sup_eq _

@[simp]
theorem center_center (V : View S X) : V.center.center = V.center :=
  sup_eq_left.mpr V.atom_le_center

theorem center_sup (V W : View S X) :
    (V ⊔ W).center = V.center ⊔ W.center := by
  simp only [center]
  rw [sup_sup_sup_comm V (atom 0 X) W, sup_idem]

theorem center_sup_left (V W : View S X) :
    (V ⊔ W).center = V.center ⊔ W :=
  sup_right_comm ..

theorem center_sup_right (V W : View S X) :
    (V ⊔ W).center = V ⊔ W.center :=
  sup_assoc ..

theorem comap_center_le (V : View S X) (r : Y → X) :
    V.center.comap r ≤ (V.comap r).center :=
  sup_le_sup le_rfl (has_atom 0 r).copy_le

theorem comap_center (V : View S X) (r : Y → X) (hr : Function.Injective r) :
    V.center.comap r = (V.comap r).center := by
  rw [center, comap_sup, comap_atom, copy_injective _ _ hr]; rfl

@[simp]
theorem center_comap_center (V : View S X) (r : Y → X) :
    (V.center.comap r).center = (V.comap r).center :=
  le_antisymm (sup_le (comap_center_le _ _) (atom_le_center _))
    (center_mono (comap_mono V.le_center r))

theorem map_center [Zero S'] (V : View S X) (p : S → S') (hp : p 0 = 0) :
    V.center.map p = (V.map p).center := by
  simp [center, map_sup, map_atom, hp]

theorem center_prod (V : View S X) (W : View S Y) :
    (V.prod W).center = V.center.prod W.center :=
  ext fun _ _ _ =>
    ⟨fun ⟨⟨l, r⟩, h⟩ =>
      ⟨⟨l, fun e => congrArg Prod.fst (h e)⟩, ⟨r, fun e => congrArg Prod.snd (h e)⟩⟩,
     fun ⟨⟨l, hl⟩, ⟨r, hr⟩⟩ => ⟨⟨l, r⟩, fun e => Prod.ext (hl e) (hr e)⟩⟩

theorem center_pi {J : Type} [Finite J] {D : J → Type}
    (V : ∀ j, View S (D j)) :
    (pi V).center = pi fun j => (V j).center :=
  ext fun _ _ _ =>
    ⟨fun h j => ⟨h.1 j, fun e => congrFun (h.2 e) j⟩,
     fun h => ⟨fun j => (h j).1, fun e => funext fun j => (h j).2 e⟩⟩

theorem center_pow (V : View S X) (n : ℕ) :
    (V.pow n).center = V.center.pow n :=
  center_pi _

end

/-! ## Separation -/

theorem Separates.mono (h : V.Separates) (he : V ≤ W) : W.Separates :=
  fun _ _ k => h fun s => he (k s)

@[simp]
theorem separates_atom (s : S) (X : Type) : (atom s X).Separates :=
  fun _ _ h => h s rfl

@[simp]
theorem separates_center [Zero S] (V : View S X) : V.center.Separates :=
  (separates_atom _ _).mono V.atom_le_center

@[simp]
theorem separates_map_iff (V : View S X) (p : S → S') :
    (V.map p).Separates ↔ V.Separates :=
  ⟨fun h _ _ k => h fun _ s _ => k s, fun h _ _ k => h fun s => k (p s) s rfl⟩

theorem Separates.map (h : V.Separates) (p : S → S') : (V.map p).Separates :=
  (separates_map_iff ..).mpr h

theorem Separates.comap (h : V.Separates) (r : Y → X) (hr : Function.Injective r) :
    (V.comap r).Separates :=
  fun _ _ k => hr (h k)

theorem Separates.prod (h : V.Separates) {W : View S Y} (h' : W.Separates) :
    (V.prod W).Separates :=
  fun _ _ k => Prod.ext (h fun s => (k s).1) (h' fun s => (k s).2)

theorem separates_pi {J : Type} [Finite J] {D : J → Type}
    {V : ∀ j, View S (D j)} (h : ∀ j, (V j).Separates) :
    (pi V).Separates :=
  fun _ _ k => funext fun j => h j fun s => k s j

theorem Separates.pow (h : V.Separates) (n : ℕ) : (V.pow n).Separates :=
  separates_pi fun _ => h

end OAI.NumberTheory.ExtendedRiemannHypothesis.View

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.View

/-! ## Support -/

variable {S S' X Y : Type} {A : Type*}

@[simp]
theorem supp_bot : (⊥ : View S X).supp = ∅ := by
  simp [supp]

@[gcongr]
theorem supp_mono {V W : View S X} (h : V ≤ W) : V.supp ⊆ W.supp := by
  rintro s ⟨x, y, hn⟩
  exact ⟨x, y, fun k => hn (h k)⟩

theorem supp_copy (s : S) (f : X → A) :
    (copy s f).supp ⊆ {s} := by
  rintro t ⟨x, y, hn⟩
  exact (Classical.not_imp.mp hn).1

theorem supp_copies (t : Finset S) (f : X → A) :
    (copies t f).supp ⊆ t := by
  rintro s ⟨x, y, hn⟩
  exact (Classical.not_imp.mp hn).1

theorem supp_atom (s : S) (X : Type) :
    (atom s X).supp ⊆ {s} :=
  supp_copy s _

@[simp]
theorem supp_sup (V W : View S X) : (V ⊔ W).supp = V.supp ∪ W.supp := by
  refine Set.Subset.antisymm ?_
    (Set.union_subset (supp_mono le_sup_left) (supp_mono le_sup_right))
  rintro s ⟨x, y, hn⟩
  rcases not_and_or.mp hn with hn | hn
  · exact Or.inl ⟨x, y, hn⟩
  · exact Or.inr ⟨x, y, hn⟩

@[simp]
theorem supp_join {I : Sort*} [Finite I] (V : I → View S X) :
    (join V).supp = ⋃ i, (V i).supp := by
  refine Set.Subset.antisymm ?_ (Set.iUnion_subset fun i => supp_mono (le_join V i))
  rintro s ⟨x, y, hn⟩
  obtain ⟨i, hn⟩ := not_forall.mp hn
  exact Set.mem_iUnion.mpr ⟨i, x, y, hn⟩

theorem supp_center [Zero S] (V : View S X) :
    V.center.supp ⊆ V.supp ∪ {0} := by
  rw [center, supp_sup]
  exact Set.union_subset_union (Set.Subset.refl _) (supp_atom ..)

theorem supp_comap (V : View S X) (r : Y → X) :
    (V.comap r).supp ⊆ V.supp := by
  rintro s ⟨x, y, hn⟩
  exact ⟨r x, r y, hn⟩

@[simp]
theorem supp_map (V : View S X) (p : S → S') :
    (V.map p).supp = p '' V.supp := by
  ext s
  constructor
  · rintro ⟨x, y, hn⟩
    obtain ⟨s, hn⟩ := not_forall.mp hn
    obtain ⟨e, hn⟩ := Classical.not_imp.mp hn
    exact ⟨s, ⟨x, y, hn⟩, e⟩
  · rintro ⟨s, ⟨x, y, hn⟩, rfl⟩
    exact ⟨x, y, fun h => hn (h s rfl)⟩

theorem supp_prod (V : View S X) (W : View S Y) :
    (V.prod W).supp ⊆ V.supp ∪ W.supp := by
  rw [prod, supp_sup]
  exact Set.union_subset_union (supp_comap ..) (supp_comap ..)

theorem supp_pi {J : Type} [Finite J] {D : J → Type} (V : ∀ j, View S (D j)) :
    (pi V).supp ⊆ ⋃ j, (V j).supp := by
  rw [pi, supp_join]
  exact Set.iUnion_mono fun _ => supp_comap ..

theorem supp_pow (V : View S X) (n : ℕ) :
    (V.pow n).supp ⊆ V.supp :=
  (supp_pi _).trans (Set.iUnion_subset fun _ => Set.Subset.refl _)

/-- Relocating sites only depends on the map on the support. -/
theorem map_congr (V : View S X) {p q : S → S'} (h : Set.EqOn p q V.supp) :
    V.map p = V.map q := by
  ext t x y
  constructor <;> intro k s e
  · by_cases hs : s ∈ V.supp
    · exact k s ((h hs).trans e)
    · exact V.rel_of_notMem hs _ _
  · by_cases hs : s ∈ V.supp
    · exact k s ((h hs).symm.trans e)
    · exact V.rel_of_notMem hs _ _

end OAI.NumberTheory.ExtendedRiemannHypothesis.View

/-! ## Compatibility with layout operations -/

namespace OAI.NumberTheory.Transcendence.Tensor.Layout

open OAI.NumberTheory.ExtendedRiemannHypothesis
variable {S S' X Y : Type} [Finite X] [Finite Y]

@[simp]
theorem separates_view (L : Layout S X) : L.view.Separates := fun _ _ => L.separate

@[simp]
theorem supp_view (L : Layout S X) : L.view.supp = L.supp := rfl

theorem view_atom (s : S) (X : Type) [Finite X] :
    (atom s X).view = View.atom s X := rfl

theorem view_subsingle (S X : Type) [Subsingleton X] :
    (subsingle S X).view = ⊥ := rfl

theorem view_prod (L : Layout S X) (M : Layout S Y) :
    (L.prod M).view = L.view.prod M.view := rfl

theorem view_pi {I : Type} [Finite I] {A : I → Type} [∀ i, Finite (A i)]
    (L : ∀ i, Layout S (A i)) :
    (pi L).view = View.pi (fun i => (L i).view) := rfl

theorem view_pow (L : Layout S X) (n : ℕ) :
    (L.pow n).view = L.view.pow n := rfl

theorem view_comap (L : Layout S X) (e : Y ≃ X) :
    (L.comap e).view = L.view.comap e := rfl

theorem view_map (L : Layout S X) (p : S → S') :
    (L.map p).view = L.view.map p := rfl

theorem has_view_iff (L : Layout S X) (s : S) {A : Type} (f : X → A) :
    L.view.Has s f ↔ L.At s f := Iff.rfl

end OAI.NumberTheory.Transcendence.Tensor.Layout

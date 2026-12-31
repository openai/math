module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Basic

/-!
# Stone carriers and compact predicates

Positive compact logic on a point: products, subsorts and quotients;
images, intersections and hull.
-/

@[expose] public section

noncomputable section

open scoped ENNReal
open Set

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Point

variable {E : Point} {X Y : Type} [MulAction E.M X] [MulAction E.M Y]
variable {A B : Set X}

theorem compact_empty : E.Compact (∅ : Set X) := Or.inl rfl

theorem compact_orbit (x : X) : E.Compact (MulAction.orbit E.M x) := Or.inr ⟨x, rfl⟩

theorem Compact.stable (ha : E.Compact A) : E.Stable A := by
  rcases ha with rfl|⟨x, rfl⟩
  · exact stable_empty
  · exact stable_orbit x

theorem Stable.orbit_subset (ha : E.Stable A) {x : X} (hx : x ∈ A) :
    MulAction.orbit E.M x ⊆ A := by
  rintro _ ⟨m, rfl⟩
  exact ha m hx

theorem Compact.image {f : X → Y} (ha : E.Compact A) (hf : E.Equivar f) :
    E.Compact (f '' A) := by
  rcases ha with rfl|⟨x, rfl⟩
  · rw [image_empty]; exact compact_empty
  · refine Or.inr ⟨f x, Subset.antisymm ?_ ?_⟩
    · rintro _ ⟨m, rfl⟩
      exact ⟨_, ⟨m, rfl⟩, hf m x⟩
    · rintro _ ⟨_, ⟨m, rfl⟩, rfl⟩
      exact ⟨m, (hf m x).symm⟩

theorem compact_singleton {x : X} (hx : ∀ m : E.M, m • x = x) : E.Compact {x} := by
  refine Or.inr ⟨x, Subset.antisymm ?_ (singleton_subset_iff.mpr (MulAction.mem_orbit_self x))⟩
  rintro _ ⟨m, rfl⟩
  exact hx m

theorem subset_hull (E : Point) {X : Type} [MulAction E.M X] (A : Set X) :
    A ⊆ E.hull A :=
  subset_iInter₂ fun _ h => h.2

theorem Compact.hull_min (hb : E.Compact B) (h : A ⊆ B) : E.hull A ⊆ B :=
  iInter₂_subset B ⟨hb, h⟩

theorem Compact.hull_eq (ha : E.Compact A) : E.hull A = A :=
  Subset.antisymm (ha.hull_min Subset.rfl) (E.subset_hull A)

namespace Stone

theorem pi {ι : Type} [Countable ι] {X : ι → Type} [∀ i, MulAction E.M (X i)]
    (h : ∀ i, E.Stone (X i)) : E.Stone (∀ i, X i) := E.valid.pi h

theorem iInter {ι : Sort*} {A : ι → Set X} (x : E.Stone X) (h : ∀ i, E.Compact (A i)) :
    E.Compact (⋂ i, A i) := by
  have e : (⋂ i, A i) = ⋂ s : Set.range A, s.val := by ext; simp
  rw [e]
  apply E.valid.inter x
  rintro ⟨_, i, rfl⟩
  exact h i

theorem compact (x : E.Stone X) : E.Compact (univ : Set X) := by
  simpa using x.iInter (A := fun _ : Empty => univ) Empty.elim

theorem inter (x : E.Stone X) (ha : E.Compact A) (hb : E.Compact B) : E.Compact (A ∩ B) := by
  let C : Bool → Set X := Bool.rec A B
  have e : A ∩ B = ⋂ i, C i := by ext; simp [C]
  rw [e]
  exact x.iInter (Bool.rec ha hb)

theorem compact_hull (x : E.Stone X) (A : Set X) : E.Compact (E.hull A) :=
  x.iInter fun _ => x.iInter fun h => h.1

theorem range {f : X → Y} (x : E.Stone X) (hf : E.Equivar f) : E.Compact (Set.range f) :=
  image_univ (f := f) ▸ x.compact.image hf

theorem sub {f : X → Y} (y : E.Stone Y) (hf : E.Equivar f)
    (hinj : Function.Injective f) (hk : E.Compact (Set.range f)) :
    E.Stone X := E.valid.sub y hf hinj hk

theorem quotient {f : X → Y} (x : E.Stone X) (hf : E.Equivar f)
    (hs : Function.Surjective f) (hk : E.Compact {p : X × X | f p.1 = f p.2}) :
    E.Stone Y := E.valid.quotient x hf hs hk

theorem of_bijective {f : X → Y} (y : E.Stone Y) (hf : E.Equivar f)
    (hb : Function.Bijective f) : E.Stone X :=
  y.sub hf hb.1 (hb.2.range_eq ▸ y.compact)

theorem subtype (x : E.Stone X) (ha : E.Compact A) : E.Stone ha.stable.sub :=
  x.sub (f := Subtype.val) (fun _ _ => rfl) Subtype.val_injective (by
    rw [Subtype.range_val]; exact ha)

theorem subsingleton [Subsingleton X] : E.Stone X := by
  have y : E.Stone (Empty → X) := pi Empty.elim
  apply y.sub (f := fun _ => Empty.elim) (fun _ _ => funext fun e => e.elim)
    (fun _ _ _ => Subsingleton.elim _ _)
  rcases isEmpty_or_nonempty X with h|h
  · rw [range_eq_empty]
    exact compact_empty
  · have hs : Function.Surjective (fun _ : X => (Empty.elim : Empty → X)) :=
      fun _ => ⟨h.some, Subsingleton.elim _ _⟩
    rw [hs.range_eq]
    exact y.compact

private theorem prod_aux (Z : Bool → Type) [∀ i, MulAction E.M (Z i)]
    (hz : ∀ i, E.Stone (Z i)) : E.Stone (Z false × Z true) := by
  apply (pi hz).of_bijective (f := fun p => Bool.rec p.1 p.2)
  · intro _ _
    funext i
    cases i <;> rfl
  · constructor
    · exact fun _ _ h => Prod.ext (congrFun h false) (congrFun h true)
    · exact fun v => ⟨⟨v false, v true⟩, funext fun | false | true => rfl⟩

theorem prod (x : E.Stone X) (y : E.Stone Y) : E.Stone (X × Y) :=
  @prod_aux E (Bool.rec X Y)
    (Bool.rec (show MulAction E.M X from inferInstance) (show MulAction E.M Y from inferInstance))
    (Bool.rec x y)

theorem compact_prod {B : Set Y} (x : E.Stone X) (y : E.Stone Y)
    (ha : E.Compact A) (hb : E.Compact B) : E.Compact (A ×ˢ B) := by
  let f (p : ha.stable.sub × hb.stable.sub) := (p.1.val, p.2.val)
  have e : A ×ˢ B = Set.range f := by
    apply Subset.antisymm
    · exact fun p h => ⟨⟨⟨p.1, h.1⟩, ⟨p.2, h.2⟩⟩, rfl⟩
    · rintro _ ⟨p, rfl⟩
      exact ⟨p.1.property, p.2.property⟩
  rw [e]
  exact ((x.subtype ha).prod (y.subtype hb)).range (fun _ _ => rfl)

theorem preimage {B : Set Y} {f : X → Y} (x : E.Stone X) (y : E.Stone Y)
    (hf : E.Equivar f) (hb : E.Compact B) : E.Compact (f ⁻¹' B) := by
  have e : f ⁻¹' B = Prod.fst '' (Set.range (fun a => (a, f a)) ∩ univ ×ˢ B) := by
    apply Subset.antisymm
    · exact fun a h => ⟨(a, f a), ⟨⟨a, rfl⟩, trivial, h⟩, rfl⟩
    · rintro _ ⟨_, ⟨⟨_, rfl⟩, _, h⟩, rfl⟩; exact h
  rw [e]
  exact ((x.prod y).inter (x.range ((Equivar.id E X).prodMk hf))
    (x.compact_prod y x.compact hb)).image equivar_fst

theorem image_hull {f : X → Y} (x : E.Stone X) (y : E.Stone Y) (hf : E.Equivar f)
    (A : Set X) : f '' E.hull A = E.hull (f '' A) := by
  apply Subset.antisymm
  · exact image_subset_iff.mpr ((x.preimage y hf (y.compact_hull _)).hull_min
      (image_subset_iff.mp (E.subset_hull _)))
  · exact ((x.compact_hull A).image hf).hull_min (image_mono (E.subset_hull _))

theorem equalizer {f g : X → Y} (x : E.Stone X) (y : E.Stone Y)
    (hf : E.Equivar f) (hg : E.Equivar g) :
    E.Compact {a | f a = g a} := by
  have e : {a | f a = g a} = (fun a => (f a, g a)) ⁻¹' Set.range (fun b => (b, b)) := by
    ext; simp
  rw [e]
  exact x.preimage (y.prod y) (hf.prodMk hg) (y.range (fun _ _ => rfl))

theorem image_iInter {ι : Type} [Nonempty ι] {f : X → Y} {A : ι → Set X}
    (x : E.Stone X) (y : E.Stone Y) (hf : E.Equivar f)
    (hd : Directed (· ⊇ ·) A) (ha : ∀ i, E.Compact (A i)) :
    f '' (⋂ i, A i) = ⋂ i, f '' A i :=
  Subset.antisymm (image_iInter_subset A f) (E.valid.project x y hf hd ha)

theorem nonempty_iInter {ι : Type} [Nonempty ι] {A : ι → Set X}
    (x : E.Stone X) (hd : Directed (· ⊇ ·) A) (ha : ∀ i, E.Compact (A i))
    (hne : ∀ i, (A i).Nonempty) : (⋂ i, A i).Nonempty := by
  let f : X → (Empty → X) := fun _ => Empty.elim
  have : Empty.elim ∈ f '' (⋂ i, A i) := by
    rw [x.image_iInter subsingleton (f := f) (fun _ _ => Subsingleton.elim _ _) hd ha]
    exact mem_iInter.mpr fun i => (hne i).imp fun _ h => ⟨h, rfl⟩
  exact this.imp fun _ h => h.1

theorem reflect (x : E.Stone X) (hb : E.Compact B) (hh : E.h A B = 0) : A ⊆ B :=
  fun _ ha => E.valid.reflect x hb (le_antisymm ((E.le_h ha B).trans hh.le) bot_le)

theorem h_eq_zero_iff (x : E.Stone X) (hb : E.Compact B) : E.h A B = 0 ↔ A ⊆ B :=
  ⟨x.reflect hb, fun h =>
    le_antisymm ((E.h_mono h Subset.rfl).trans hb.stable.h_self.le) bot_le⟩

theorem h_iInter {ι : Type} {B : ι → Set X}
    (x : E.Stone X) (hd : Directed (· ⊇ ·) B) (hb : ∀ i, E.Compact (B i))
    (A : Set X) : E.h A (⋂ i, B i) = ⨆ i, E.h A (B i) :=
  le_antisymm (E.valid.from_above x hd hb A) (iSup_le fun i =>
    E.h_mono Subset.rfl (iInter_subset B i))

theorem h_hull_iUnion {ι : Type} [Countable ι] {A : ι → Set X}
    (x : E.Stone X) (ha : ∀ i, E.Compact (A i)) (hb : E.Compact B) :
    E.h (E.hull (⋃ i, A i)) B = ⨆ i, E.h (A i) B :=
  le_antisymm (E.valid.countable x ha hb) (iSup_le fun i =>
    E.h_mono ((subset_iUnion A i).trans (E.subset_hull _)) Subset.rfl)

end Stone

end OAI.NumberTheory.Langlands.BlochKato.TP.Point

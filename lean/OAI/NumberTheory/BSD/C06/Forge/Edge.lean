module

public import OAI.NumberTheory.BSD.AG.Widths.Axis

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BSD

namespace Renames

variable {s t : Scope} {f g : Axis → Axis}

theorem amalgamate (d : Disjoint s t) (hf : Renames s f) (hg : Renames t g)
    (d' : Disjoint (s.image f) (t.image g)) :
    ∃ h, Renames (s ∪ t) h ∧ Set.EqOn h f s ∧ Set.EqOn h g t := by
  let h := fun i => if i ∈ s then f i else g i
  have e : Set.EqOn h f s := fun _ hi => ite_eq_left hi
  have e' : Set.EqOn h g t := fun _ hi => ite_eq_right (fun his => Finset.disjoint_left.mp d his hi)
  have cap {i} (hi : i ∈ s) {j} (hj : j ∈ t) (he : f i = g j) : False := by
    apply Finset.disjoint_left.mp d' (Finset.mem_image_of_mem f hi)
    rw [he]
    exact Finset.mem_image_of_mem g hj
  refine ⟨h, ⟨?_, ?_, ?_⟩, e, e'⟩
  · intro i hi j hj he
    rcases Finset.mem_union.mp hi with hs | ht <;> rcases Finset.mem_union.mp hj with hs' | ht'
    · exact hf.inj hs hs' ((e hs).symm.trans (he.trans (e hs')))
    · exact (cap hs ht' ((e hs).symm.trans (he.trans (e' ht')))).elim
    · exact (cap hs' ht ((e hs').symm.trans (he.symm.trans (e' ht)))).elim
    · exact hg.inj ht ht' ((e' ht).symm.trans (he.trans (e' ht')))
  · intro i hi
    rcases Finset.mem_union.mp hi with hs | ht
    · rw [e hs, hf.color i hs]
    · rw [e' ht, hg.color i ht]
  · intro i hi
    rcases Finset.mem_union.mp hi with hs | ht
    · rw [e hs, hf.div i hs]
    · rw [e' ht, hg.div i ht]

theorem maps_disjoint (hf : Renames (s ∪ t) f) (d : Disjoint s t) :
    Disjoint (s.image f) (t.image f) := by
  rw [Finset.disjoint_left]
  intro x h h'
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp h
  obtain ⟨j, hj, he⟩ := Finset.mem_image.mp h'
  obtain rfl := hf.inj (Finset.mem_union_right _ hj) (Finset.mem_union_left _ hi) he
  exact Finset.disjoint_left.mp d hi hj

/-- Compare two independent freshenings. -/
theorem redirect (hf : Renames s f) (hg : Renames s g) :
    ∃ h, Renames (s.image f) h ∧ Set.EqOn (h ∘ f) g s := by
  let k := Function.invFunOn f s
  have e : ∀ i ∈ s, k (f i) = i := fun _ hi => hf.inj.leftInvOn_invFunOn hi
  have hs : (s.image f).image k = s := by
    rw [Finset.image_image]
    exact (Finset.image_congr (g := _root_.id) (fun i hi => e i hi)).trans Finset.image_id
  refine ⟨g ∘ k, ?_, fun i hi => congrArg g (e i hi)⟩
  exact Renames.comp (by rwa [hs]) hf.inv

end Renames

namespace C06

/-- An edge with tag given by its input color, output the auxiliary marker color. -/
@[ext]
structure Edge where
  a : Axis
  b : Axis
  adiv : a.div = true
  bdiv : b.div = true
  bc : b.color = .M
  ne : a ≠ b
  deriving DecidableEq

namespace Edge
variable (e : Edge)

def scope : Scope := {e.a, e.b}

@[simp] theorem mem_scope {i : Axis} :
    i ∈ e.scope ↔ i = e.a ∨ i = e.b := by simp [scope]

theorem a_mem : e.a ∈ e.scope := by simp

theorem b_mem : e.b ∈ e.scope := by simp

theorem allDiv : AllDiv e.scope := by
  intro i hi
  rcases e.mem_scope.mp hi with rfl | rfl
  · exact e.adiv
  · exact e.bdiv

theorem fresh (c : Color) (avoid : Scope) :
    ∃ e : Edge, e.a.color = c ∧ Disjoint e.scope avoid := by
  obtain ⟨a, ha, ca, da⟩ := exists_fresh_axis c true avoid
  obtain ⟨b, hb, cb, db⟩ := exists_fresh_axis .M true (insert a avoid)
  have hab : a ≠ b := by
    rintro rfl
    exact hb (Finset.mem_insert_self _ _)
  refine ⟨⟨a, b, da, db, cb, hab⟩, ca, ?_⟩
  rw [Finset.disjoint_left]
  intro x hx h
  rcases mem_scope _ |>.mp hx with rfl | rfl
  · exact ha h
  · exact hb (Finset.mem_insert_of_mem h)

instance : Nonempty Edge := by
  obtain ⟨e, _⟩ := fresh .E ∅
  exact ⟨e⟩

/-- Reindex. The projections are strict. -/
def map (f : Axis → Axis) (hf : Renames e.scope f) : Edge where
  a := f e.a
  b := f e.b
  adiv := (hf.div _ e.a_mem).trans e.adiv
  bdiv := (hf.div _ e.b_mem).trans e.bdiv
  bc := (hf.color _ e.b_mem).trans e.bc
  ne h := e.ne (hf.inj e.a_mem e.b_mem h)

variable {f : Axis → Axis}

@[simp] theorem map_a (hf : Renames e.scope f) : (e.map f hf).a = f e.a := rfl
@[simp] theorem map_b (hf : Renames e.scope f) : (e.map f hf).b = f e.b := rfl

@[simp] theorem scope_map (hf : Renames e.scope f) :
    (e.map f hf).scope = e.scope.image f := by simp [scope]

/-- Any two edges of the same kind are related by a renaming, independently
of the actual labels. -/
theorem exists_map (e' : Edge) (hc : e.a.color = e'.a.color) :
    ∃ (f : Axis → Axis) (hf : Renames e.scope f), e.map f hf = e' := by
  let f : Axis → Axis := fun i => if i = e.a then e'.a else e'.b
  have a : f e.a = e'.a := ite_eq_left rfl
  have b : f e.b = e'.b := ite_eq_right (Ne.symm e.ne)
  have hf : Renames e.scope f := by
    constructor
    · intro i hi j hj he
      rcases e.mem_scope.mp hi with rfl | rfl <;> rcases e.mem_scope.mp hj with rfl | rfl
      · rfl
      · exact (e'.ne (a.symm.trans (he.trans b))).elim
      · exact (e'.ne (a.symm.trans (he.symm.trans b))).elim
      · rfl
    · intro i hi
      rcases e.mem_scope.mp hi with rfl | rfl
      · rw [a, hc]
      · rw [b, e.bc, e'.bc]
    · intro i hi
      rcases e.mem_scope.mp hi with rfl | rfl
      · rw [a, e.adiv, e'.adiv]
      · rw [b, e.bdiv, e'.bdiv]
  exact ⟨f, hf, Edge.ext a b⟩

end Edge
end C06
end OAI.NumberTheory.BSD

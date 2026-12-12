import OAI.CategoryTheory.DG.SubstitutionSystem

/-!
Substitution of typed operations tracks the disjoint sets of inputs they use.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

namespace SlotAction
open OAI.CategoryTheory.DG Set Function _root_.CategoryTheory

/-- Context with slot set for indexing. -/
structure Inputs (C : Type) where
  ι : Type
  color : ι → C

variable {C D : Type}

abbrev Inputs.post (x : Inputs C) (p : C → D) : Inputs D :=
  ⟨x.ι, fun i => p (x.color i)⟩

abbrev inputs (x : TermContext C) : Inputs C := ⟨_, x.color⟩

class LinearGrammar (C : Type) where
  Op (x : Inputs C) (c : C) : Type
  used {x : Inputs C} {c : C} (t : Op x c) : Set x.ι
  /-- Variable (color implicitly exactly output). -/
  var (x : Inputs C) (i : x.ι) : Op x (x.color i)
  sub {x y : Inputs C} {c : C} (t : Op x c)
    (f : ∀ i, Op y (x.color i)) (hf : DisjointSupports fun i => used (f i)) : Op y c

  ascribe {x : Inputs C} {c : C} (t : Op x c) (d : C) (h : c = d) : Op x d
  vac (x : Inputs C) (c : C) : Op x c
  used_var (x : Inputs C) (i : x.ι) : used (var x i) = {i}
  used_sub {x y : Inputs C} {c : C} (t : Op x c)
      (f : ∀ i, Op y (x.color i)) (hf) :
    used (sub t f hf) = {j | ∃ i ∈ used t, j ∈ used (f i)}
  var_sub {x y : Inputs C} (i : x.ι) (f : ∀ i, Op y (x.color i)) (hf) :
    sub (var x i) f hf = f i

  sub_vars {x : Inputs C} {c : C} (t : Op x c) (f : ∀ i, Op x (x.color i)) (hf)
    (h : ∀ i ∈ used t, f i = var x i) : sub t f hf = t
  sub_sub {x y z : Inputs C} {c : C} (t : Op x c)
      (f : ∀ i, Op y (x.color i)) (hf)
      (g : ∀ i, Op z (y.color i)) (hg) (h) :
    sub (sub t f hf) g hg = sub t (fun i => sub (f i) g hg) h
  ascribe_refl {x : Inputs C} {c : C} (t : Op x c) : ascribe t c rfl = t
  used_empty {x : Inputs C} {c : C} (t : Op x c) : used t = ∅ ↔ t = vac x c

open LinearGrammar

variable [LinearGrammar C] [LinearGrammar D]

variable {x y z : Inputs C} {c d : C}

namespace LinearGrammar

attribute [simp] var_sub used_var used_sub ascribe_refl

@[simp] theorem used_ascribe (t : Op x c) (e : c = d) :
    used (ascribe t d e) = used t := by
  subst e
  simp

@[simp] theorem used_vac : used (vac x c) = ∅ :=
  (used_empty _).mpr rfl

theorem sub_ascribe (t : Op x c) (e : c = d) (f : ∀ i, Op y (x.color i)) (hf) :
    sub (ascribe t d e) f hf = ascribe (sub t f hf) d e := by
  subst e; simp

end LinearGrammar

namespace Inputs

@[ext] structure Hom (x y : Inputs C) where
  term (i : y.ι) : Op x (y.color i)
  disjointInputs : DisjointSupports fun i => used (term i)

def Hom.id (x : Inputs C) : Hom x x :=
  ⟨var x, by simp [DisjointSupports]⟩

def Hom.comp (f : Hom x y) (g : Hom y z) : Hom x z where
  term i := sub (g.term i) f.term f.disjointInputs
  disjointInputs := by
    intro i i' a hi hi'
    simp only [used_sub, Set.mem_ofPred] at hi hi'
    obtain ⟨b, hg, hf⟩ := hi
    obtain ⟨b', hg', hf'⟩ := hi'
    obtain rfl := f.disjointInputs hf hf'
    exact g.disjointInputs hg hg'

instance : Category (Inputs C) where
  Hom := Hom
  id := Hom.id
  comp := Hom.comp
  id_comp _ := Hom.ext <| funext fun _ => sub_vars _ _ _ fun _ _ => rfl
  comp_id _ := Hom.ext <| funext fun _ => var_sub _ _ _
  assoc _ _ _ := Hom.ext <| funext fun _ => (sub_sub _ _ _ _ _ _).symm

@[ext] theorem hom_ext {f g : x ⟶ y} (h : ∀ i, f.term i = g.term i) : f = g :=
  Hom.ext (funext h)

@[simp] theorem term_id (i : x.ι) : (𝟙 x : x ⟶ x).term i = var x i := rfl

theorem term_comp (f : x ⟶ y) (g : y ⟶ z) (i : z.ι) :
    (f ≫ g).term i = sub (g.term i) f.term f.disjointInputs := rfl

def Total (f : x ⟶ y) : Prop := ∀ i, ∃ j, i ∈ used (f.term j)

theorem Total.id (x : Inputs C) : Total (𝟙 x) := fun i => ⟨i, by simp⟩

theorem Total.comp {f : x ⟶ y} {g : y ⟶ z} (hf : Total f) (hg : Total g) :
    Total (f ≫ g) := by
  intro i
  obtain ⟨j, hj⟩ := hf i
  obtain ⟨k, hk⟩ := hg j
  exact ⟨k, by rw [term_comp, used_sub]; exact ⟨j, hk, hj⟩⟩

def pick (x y : Inputs C) (r : y.ι → x.ι) (hr : Injective r)
    (hc : ∀ i, x.color (r i) = y.color i) : x ⟶ y where
  term i := ascribe (var x (r i)) _ (hc i)
  disjointInputs := by
    simp only [DisjointSupports, used_ascribe, used_var, mem_singleton_iff]
    exact fun _ _ _ h k => hr (h.symm.trans k)

variable (r : y.ι → x.ι) (hr : Injective r) (hc : ∀ i, x.color (r i) = y.color i)

theorem term_pick (i : y.ι) : (x.pick y r hr hc).term i =
    ascribe (var x (r i)) _ (hc i) := rfl

theorem term_comp_pick (f : z ⟶ x) (i : y.ι) :
    (f ≫ x.pick y r hr hc).term i =
    ascribe (f.term (r i)) _ (hc i) := by
  rw [term_comp, term_pick, sub_ascribe, var_sub]

theorem total_pick (h : Surjective r) : Total (x.pick y r hr hc) := by
  intro i
  obtain ⟨j, rfl⟩ := h i
  exact ⟨j, by simp [term_pick]⟩

open Classical in
def inject (y x : Inputs C) (r : y.ι → x.ι) (_hr : Injective r)
    (hc : ∀ i, x.color (r i) = y.color i) : y ⟶ x where
  term i :=
    if h : i ∈ range r then ascribe (var y h.choose) _
      ((hc h.choose).symm.trans (congrArg _ h.choose_spec))
    else vac y (x.color i)
  disjointInputs := by
    have a (i : x.ι) {j : y.ι} (h : i ∈ range r)
        (e : j = h.choose) : r j = i := by rw [e,h.choose_spec]
    intro i i' j hi hi'
    beta_reduce at hi hi'
    split at hi <;> simp at hi
    split at hi' <;> simp at hi'
    exact (a i _ hi).symm.trans (a i' _ hi')

private theorem ascribe_var_eq {i j : y.ι} (e : i = j)
    (h : y.color i = c) (k : y.color j = c) :
    ascribe (var y i) c h = ascribe (var y j) c k := by subst e; rfl

theorem term_inject (i : y.ι) :
    (y.inject x r hr hc).term (r i) =
      ascribe (var y i) _ (hc i).symm := by
  classical
  have h : r i ∈ range r := ⟨_, rfl⟩
  simp only [inject, dite_eq_left h]
  exact ascribe_var_eq (hr h.choose_spec) _ _

theorem total_inject : Total (y.inject x r hr hc) := fun i =>
  ⟨r i, by rw [term_inject]; simp⟩

theorem chase_ascribe (t : Op x c) {e : C} (h : c = d) (k : d = e) :
    ascribe (ascribe t d h) e k = ascribe t e (h.trans k) := by
  subst h; subst k; simp

theorem inject_pick :
    y.inject x r hr hc ≫ x.pick y r hr hc = 𝟙 y := by
  apply hom_ext
  intro i
  rw [term_comp_pick, term_inject, chase_ascribe, ascribe_refl, term_id]

def pull (f : x ⟶ y) (t : Op y c) : Op x c := sub t f.term f.disjointInputs

theorem pull_comp (f : x ⟶ y) (g : y ⟶ z) (t : Op z c) :
    pull (f ≫ g) t = pull f (pull g t) :=
  (sub_sub t g.term g.disjointInputs f.term f.disjointInputs (f ≫ g).disjointInputs).symm

theorem pull_id (t : Op x c) : pull (𝟙 x) t = t :=
  sub_vars _ _ _ fun _ _ => rfl

theorem focused (t : Op x c) (ht : used t ⊆ range r) :
    ∃! s, pull (x.pick y r hr hc) s = t := by
  refine ⟨pull (y.inject x r hr hc) t, ?_, ?_⟩
  · dsimp only
    rw [← pull_comp]
    apply sub_vars
    intro i hi
    obtain ⟨j, rfl⟩ := ht hi
    rw [term_comp, term_inject, sub_ascribe, var_sub, term_pick, chase_ascribe, ascribe_refl]
  · rintro s rfl
    rw [← pull_comp, inject_pick, pull_id]

end Inputs

@[implicit_reducible]
def asGrammar (C : Type) [LinearGrammar C] : SubstitutionSystem.{0} C where
  Term x c := Op (inputs x) c
  used := used
  var x := var (inputs x)
  sub := sub
  used_var _ _ := used_var _ _
  used_sub := used_sub
  var_sub := fun {x y} => var_sub (x := inputs x) (y := inputs y)
  sub_vars _ _ := sub_vars _ _ _ fun _ _ => rfl
  sub_sub := sub_sub
  restrictSupport x {_} r hr c t ht h := by
    have a := Inputs.focused (x := inputs x) (y := inputs (x.pre r)) r hr (fun _ => rfl) t ht
    let p : inputs x ⟶ inputs (x.pre r) := ⟨fun i => var (inputs x) (r i), h⟩
    have e : (inputs x).pick (inputs (x.pre r)) r hr (fun _ => rfl) = p :=
      Inputs.hom_ext fun _ => ascribe_refl _
    rw [e] at a
    exact a

attribute [local instance] asGrammar

variable {u v w : TermContext C}

def asHom (f : inputs u ⟶ inputs v) : u ⟶ v := ⟨f.term, f.disjointInputs⟩

def asInputs (f : u ⟶ v) : inputs u ⟶ inputs v := ⟨f.term, f.apart⟩

structure ChangeOfColors (p : C → D) where
  op {x : Inputs C} {c : C} : Op x c → Op (x.post p) (p c)
  support {x : Inputs C} {c : C} (t : Op x c) : used (op t) = used t
  variable_eq (x : Inputs C) (i : x.ι) :
    op (var x i) = var (x.post p) i
  substitution {x y : Inputs C} {c : C} (t : Op x c) (f : ∀ i, Op y (x.color i)) (hf) (h) :
    op (sub t f hf) = sub (op t) (fun i => op (f i)) h

namespace ChangeOfColors

variable {p : C → D} (r : ChangeOfColors p)

def rename : SubstitutionMap p where
  term {x _} := r.op (x := inputs x)
  support {x _} := r.support (x := inputs x)
  variable_eq x := r.variable_eq (inputs x)
  substitution {x y _} := r.substitution (x := inputs x) (y := inputs y)

def arrow (f : x ⟶ y) : x.post p ⟶ y.post p where
  term i := r.op (f.term i)
  disjointInputs := by simpa only [r.support] using f.disjointInputs

theorem arrow_var : r.arrow (𝟙 x) = 𝟙 (x.post p) :=
  Inputs.hom_ext fun i => r.variable_eq _ i

theorem arrow_comp (f : x ⟶ y) (g : y ⟶ z) :
    r.arrow (f ≫ g) = r.arrow f ≫ r.arrow g :=
  Inputs.hom_ext fun i =>
    r.substitution (g.term i) f.term f.disjointInputs (r.arrow f).disjointInputs

theorem total_arrow (f : x ⟶ y) : Inputs.Total (r.arrow f) ↔ Inputs.Total f :=
  forall_congr' fun i => exists_congr fun j =>
    Set.ext_iff.mp (r.support (f.term j)) i

theorem op_ascribe (t : Op x c) (e : c = d) :
    r.op (ascribe t d e) = ascribe (r.op t) _ (congrArg p e) := by
  subst e; simp

theorem arrow_pick (s : y.ι → x.ι) (hs : Injective s)
    (hc : ∀ i, x.color (s i) = y.color i) :
    r.arrow (x.pick y s hs hc) =
      (x.post p).pick (y.post p) s hs (fun i => congrArg p (hc i)) := by
  apply Inputs.hom_ext
  intro i
  change r.op (ascribe (var x (s i)) _ (hc i)) = _
  rw [op_ascribe, variable_eq]; rfl

end ChangeOfColors

end SlotAction

end

end OAI.Geometry.ExoticSphere

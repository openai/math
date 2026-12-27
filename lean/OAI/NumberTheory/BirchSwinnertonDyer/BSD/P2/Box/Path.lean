module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Box.Binary

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits

/-!
# Paths in binary box systems

A step on one axis consists of projecting onto a child in a unary splitting.
A path (`List (Node P)`) acts between poles by these projections,
with implicit increases before, between, after.
A route combines finitely many paths on distinct axes.
-/

namespace BSD.P2.Box

variable {I P : Type*} [AddCommGroup P] [Lattice P] [Mass P ℝ] {r : P}
variable {i : I} {D E F : Box I r}

/-- A binary split on one axis. -/
@[ext]
structure Node (P : Type*) [AddCommGroup P] [Lattice P] [Mass P ℝ] where
  top : P
  left : P
  right : P
  split : UnarySplit top left right

/-- A path works from pole `p` to pole `q`. -/
def Through : List (Node P) → P → P → Prop
  | [], p, q => p ≤ q
  | s :: l, p, q => p ≤ s.top ∧ Through l s.left q

variable {l l' : List (Node P)} {p q p' q' : P} {s : Node P}

@[simp] lemma through_nil : Through [] p q ↔ p ≤ q := .rfl
@[simp] lemma through_cons : Through (s :: l) p q ↔ p ≤ s.top ∧ Through l s.left q := .rfl

lemma Through.mono (h : Through l p q) (hp : p' ≤ p) (hq : q ≤ q') : Through l p' q' := by
  induction l generalizing p p' with
  | nil => exact hp.trans (le_trans h hq)
  | cons _ _ ih => exact ⟨hp.trans h.1, ih h.2 le_rfl⟩

lemma Through.append (h : Through l p q) (h' : Through l' q q') :
    Through (l ++ l') p q' := by
  induction l generalizing p with
  | nil => exact h'.mono h le_rfl
  | cons _ _ ih => exact ⟨h.1, ih h.2⟩

/-- One path per axis, mostly empty. -/
abbrev Route (I P : Type*) [AddCommGroup P] [Lattice P] [Mass P ℝ] :=
  Box I ([] : List (Node P))

variable {u t : Route I P}

/-- A route works from box `D` to box `E`. -/
def Valid (u : Route I P) (D E : Box I r) : Prop :=
  ∀ i, Through (u i) (D i) (E i)

instance : Append (Route I P) := ⟨fun u t => u.zip t (fun _ => (· ++ ·)) (fun _ => rfl)⟩

@[simp] lemma append_apply (u t : Route I P) (i) : (u ++ t) i = u i ++ t i := rfl

@[simp] lemma append_base (u : Route I P) : u ++ (base : Route I P) = u := by ext; simp

@[simp] lemma base_append (u : Route I P) : (base : Route I P) ++ u = u := rfl

lemma append_assoc (u t v : Route I P) : u ++ t ++ v = u ++ (t ++ v) := by ext; simp

@[simp] lemma valid_base : Valid base D E ↔ D ≤ E := .rfl

lemma Valid.mono {D' E'} (h : u.Valid D E) (hD : D' ≤ D) (hE : E ≤ E') : u.Valid D' E' :=
  fun i => (h i).mono (hD i) (hE i)

lemma Valid.append (h : u.Valid D E) (h' : t.Valid E F) : (u ++ t).Valid D F :=
  fun i => (h i).append (h' i)

/-- One step. -/
def step (i : I) (s : Node P) : Route I P := single i [s]

@[simp] lemma step_self (i : I) (s : Node P) : step i s i = [s] := single_self ..
@[simp] lemma step_of_ne {j : I} (h : j ≠ i) (s : Node P) : step i s j = [] := single_of_ne h _

lemma valid_cons :
    (step i s ++ u).Valid D E ↔ D i ≤ s.top ∧ u.Valid (D.update i s.left) E := by
  constructor
  · intro h
    have hi := h i
    simp only [append_apply, step_self, List.singleton_append, through_cons] at hi
    refine ⟨hi.1, fun j => ?_⟩
    by_cases hj : j = i
    · simpa only [hj, update_self] using hi.2
    · simpa [hj] using h j
  · rintro ⟨hi, h⟩ j
    by_cases hj : j = i
    · simpa [hj, hi] using h i
    · simpa [hj] using h j

lemma valid_step (D : Box I r) (i : I) (s : Node P) :
    (step i s).Valid (D.update i s.top) (D.update i s.left) := by
  rw [← append_base (step i s), valid_cons]
  simp

/-- Number of projections. -/
def length (u : Route I P) : ℕ := ∑ᶠ i, (u i).length

@[simp] lemma length_base : (base : Route I P).length = 0 := by simp [length]
@[simp] lemma length_step (i : I) (s : Node P) : (step i s).length = 1 := by
  rw [length, finsum_eq_single _ i (fun j hj => by simp [hj])]
  simp

@[simp] lemma length_append (u t : Route I P) : (u ++ t).length = u.length + t.length := by
  simp only [length, append_apply, List.length_append]
  exact finsum_add_distrib
    (u.finite.subset (fun i hi e => hi (by simp [e])))
    (t.finite.subset (fun i hi e => hi (by simp [e])))

lemma cases_route (u : Route I P) : u = base ∨ ∃ i s t, u = step i s ++ t := by
  by_cases h : ∀ i, u i = []
  · exact .inl (ext h)
  obtain ⟨i, hi⟩ := not_forall.mp h
  cases e : u i with
  | nil => exact (hi e).elim
  | cons s l =>
    refine .inr ⟨i, s, u.update i l, ?_⟩
    ext j
    by_cases hj : j = i <;> simp [hj, e]

@[elab_as_elim]
lemma route_induction {motive : Route I P → Prop} (empty : motive base)
    (cons : ∀ (i : I) (s : Node P) (t : Route I P), motive t → motive (step i s ++ t))
    (u : Route I P) : motive u := by
  induction u using (measure length).wf.induction with
  | h u ih =>
    rcases cases_route u with rfl | ⟨i, s, t, rfl⟩
    · exact empty
    exact cons i s t (ih t (show t.length < _ from by simp))

variable {C : Type*} [Category C] [Preadditive C]
variable (V : Box I r ⥤ C) [Binary V]

/-- Specification of simultaneous evaluation. -/
structure Action where
  act {D E : Box I r} {u : Route I P} : u.Valid D E → (V.obj D ⟶ V.obj E)
  empty {D E : Box I r} (h : Valid base D E) : act h = inc V h
  node (D : Box I r) (i : I) (s : Node P) : act (valid_step D i s) = (s.split.update D i).proj V
  append {D E F : Box I r} {u t : Route I P} (h : u.Valid D E) (h' : t.Valid E F) :
    act h ≫ act h' = act (h.append h')

end BSD.P2.Box
namespace BSD.P2.Box

variable {I P : Type*} [AddCommGroup P] [Lattice P] [Mass P ℝ] {r : P}
variable {i : I} {D E F : Box I r}
namespace Word


variable {s : Node P} {u t : Route I P}
variable {C : Type*} [Category C] [Preadditive C]
variable (V : Box I r ⥤ C) [Binary V]


variable {w : List (I × Node P)}

private def tr : List (I × Node P) → Route I P
  | [] => base
  | (i,s) :: w => step i s ++ tr w

@[simp] private lemma tr_append (v w : List (I × Node P)) : tr (v ++ w) = tr v ++ tr w := by
  induction v with
  | nil => rfl
  | cons a v ih => simp [tr, ih, append_assoc]

private theorem surj_tr : Function.Surjective (tr (I := I) (P := P)) := by
  intro u
  induction u using route_induction with
  | empty => exact ⟨[], rfl⟩
  | cons i s u ih =>
    obtain ⟨w, rfl⟩ := ih
    exact ⟨(i,s)::w, rfl⟩

private def run : (w : List (I × Node P)) → {D E : Box I r} →
    (tr w).Valid D E → (V.obj D ⟶ V.obj E)
  | [], _, _, h => inc V h
  | (i,s) :: w, D, _, h =>
    inc V (le_update_self.2 (valid_cons.1 h).1) ≫
    (s.split.update D i).proj V ≫ run w (valid_cons.1 h).2

@[reassoc] private lemma inc_run (e : D ≤ E) (h : (tr w).Valid E F) :
    inc V e ≫ run V w h = run V w (h.mono e le_rfl) := by
  induction w generalizing D E with
  | nil => exact inc_trans V _ _
  | cons a w ih =>
    obtain ⟨i,s⟩ := a
    have eu (p : P) := update_le_update e i (le_refl p)
    rw [run, run, inc_trans_assoc,
        ← inc_trans_assoc V (le_update_self.2 ((e i).trans (valid_cons.1 h).1)) (eu _),
        ← Split.proj_inc_assoc V (s.split.update D i) _ _ (eu _) (eu _),
        ih]

private lemma run_append {v w : List (I × Node P)}
    (h : (tr v).Valid D E) (h' : (tr w).Valid E F) :
    run V v h ≫ run V w h' = run V (v ++ w) (by rw [tr_append]; exact h.append h') := by
  induction v generalizing D with
  | nil => exact inc_run V h h'
  | cons a v ih =>
    simp only [List.cons_append, run, Category.assoc, ih]

private lemma run_cons_left (h : (tr ((i,s)::w)).Valid D E)
    (h' : (tr w).Valid D E) (hle : D i ≤ s.left) :
    run V _ h = run V _ h' := by
  rw [run, ← inc_trans_assoc V (le_update_self.2 hle) (s.split.update D i).left,
    Split.left_proj_assoc V, inc_run]

private lemma run_cons_right (h : (tr ((i,s)::w)).Valid D E) (hle : D i ≤ s.right) :
    run V _ h = 0 := by
  rw [run, ← inc_trans_assoc V (le_update_self.2 hle) (s.split.update D i).right,
    Split.right_proj_assoc V, zero_comp, comp_zero]

/-- If axis `i` has initial node `s`, restricting the source to the left child
deletes that node; restricting to the right child gives zero. -/
private lemma restrict (l : List (Node P)) (h : tr w i = s :: l) :
    ∃ v, tr w = step i s ++ tr v ∧
      ∀ (D E : Box I r) (h : (tr w).Valid D E),
        (∀ (h' : (tr v).Valid D E), D i ≤ s.left → run V _ h = run V _ h') ∧
        (D i ≤ s.right → run V _ h = 0) := by
  induction w with
  | nil => simp [tr] at h
  | cons a w ih =>
    obtain ⟨j, s'⟩ := a
    by_cases hij : i = j
    · subst j
      simp [tr] at h
      obtain ⟨rfl, _⟩ := h
      exact ⟨w, rfl, fun _ _ h => ⟨run_cons_left V h, run_cons_right V h⟩⟩
    obtain ⟨v, e, he⟩ := ih (by simpa [tr,hij] using h)
    refine ⟨(j,s')::v, ?_, fun D E h => ?_⟩
    · rw [tr, tr, e]
      ext k
      by_cases hk : k = i
      · simp [hk,hij]
      · simp [hk]
    obtain ⟨hl, hr⟩ := he _ _ (valid_cons.1 h).2
    constructor
    · intro h' hle
      rw [run, run, hl (valid_cons.1 h').2 (by simpa [hij])]
    · intro hle
      rw [run, hr (by simpa [hij]), comp_zero, comp_zero]

private lemma unique {v : List (I × Node P)}
    (e : tr w = tr v) (h : (tr w).Valid D E) (h' : (tr v).Valid D E) :
    run V _ h = run V _ h' := by
  induction w generalizing D v with
  | nil =>
    cases v with
    | nil => rfl
    | cons a v =>
      have : length (tr ([] : List (I × Node P))) = length (tr (a::v)) := congrArg length e
      simp [tr] at this
      omega
  | cons a w ih =>
    obtain ⟨i, s⟩ := a
    obtain ⟨v', ev, hv⟩ :=
      restrict V (w := v) (i := i) (s := s) (tr w i) (by rw [← e]; simp [tr])
    have e' : tr w = tr v' := by
      ext1 j
      have hh := congrArg (fun x => x.pole j) (e.trans ev)
      simpa [tr] using hh
    obtain ⟨hi, htail⟩ := valid_cons.1 h
    have ht : (tr ((i,s)::w)).Valid (D.update i s.top) E :=
      valid_cons.mpr ⟨by simp, by simpa⟩
    have ht' : (tr v).Valid (D.update i s.top) E := e ▸ ht
    suffices run V _ ht = run V _ ht' by
      rw [← inc_run V (le_update_self.2 hi) ht, this, inc_run]
    refine (s.split.update D i).ext V ?_ ?_
    · rw [inc_run, inc_run, run_cons_left V _ htail (by simp),
        (hv _ _ (ht'.mono (s.split.update D i).left le_rfl)).1 (e' ▸ htail) (by simp)]
      exact ih e' _ _
    · rw [inc_run, inc_run, run_cons_right V _ (by simp)]
      exact ((hv _ _ _).2 (by simp)).symm

private lemma node_run (D : Box I r) (i : I) (s : Node P)
    (h : (tr [(i,s)]).Valid (D.update i s.top) (D.update i s.left)) :
    run V _ h = (s.split.update D i).proj V := by
  refine (s.split.update D i).ext V ?_ ?_
  · rw [inc_run, Split.left_proj,
        run_cons_left V _ (show (tr []).Valid _ _ from le_refl (D.update i s.left)) (by simp)]
    exact inc_id V _
  · rw [inc_run, Split.right_proj, run_cons_right V _ (by simp)]

theorem exists_action : Nonempty (Action V) := by
  choose wr hwr using (surj_tr (I := I) (P := P))
  refine ⟨⟨fun {D E u} h => run V (wr u) ((hwr u).symm ▸ h), ?_, ?_, ?_⟩⟩
  · intro D E h
    exact (unique V (v := []) (hwr _) _ h)
  · intro D i s
    have hh := valid_step D i s
    have hw : tr [(i,s)] = step i s := by simp [tr]
    exact (unique V ((hwr _).trans hw.symm) _ (hw.symm ▸ hh)).trans (node_run V _ _ _ _)
  · intro D E F u t h h'
    rw [run_append]
    exact unique V (by rw [tr_append, hwr, hwr, hwr]) _ _

end Word

end BSD.P2.Box

namespace BSD.P2.Box

variable {I P : Type*} [AddCommGroup P] [Lattice P] [Mass P ℝ] {r : P}
variable {i : I} {D E F : Box I r}


variable {s : Node P} {u t : Route I P}
variable {C : Type*} [Category C] [Preadditive C]
variable (V : Box I r ⥤ C) [Binary V]


/-- Evaluate a route. Typically written `h.eval V`, with `h` a validity proof. -/
def Valid.eval (h : u.Valid D E) : V.obj D ⟶ V.obj E := (Word.exists_action V).some.act h

namespace Valid

lemma eval_congr (h : u.Valid D E) (h' : t.Valid D E) (e : u = t) : h.eval V = h'.eval V := by
  cases e; rfl

lemma eval_base (h : Valid base D E) : h.eval V = inc V h := (Word.exists_action V).some.empty h

lemma eval_step (D : Box I r) (i : I) (s : Node P) :
    (valid_step D i s).eval V = (s.split.update D i).proj V :=
  (Word.exists_action V).some.node D i s

@[reassoc]
lemma eval_eval (h : u.Valid D E) (h' : t.Valid E F) :
    h.eval V ≫ h'.eval V = (h.append h').eval V :=
  (Word.exists_action V).some.append h h'

@[reassoc]
lemma inc_eval (e : D ≤ E) (h : u.Valid E F) :
    inc V e ≫ h.eval V = (h.mono e le_rfl).eval V := by
  rw [← eval_base V (valid_base.2 e)]
  exact eval_eval V _ _

@[reassoc]
lemma eval_inc (h : u.Valid D E) (e : E ≤ F) :
    h.eval V ≫ inc V e = (h.mono le_rfl e).eval V := by
  rw [← eval_base V (valid_base.2 e), eval_eval, eval_congr V _ (h.mono le_rfl e) (append_base u)]

lemma eval_cons (h : (step i s ++ u).Valid D E) :
    h.eval V =
      inc V (le_update_self.2 (valid_cons.1 h).1) ≫
        (s.split.update D i).proj V ≫ ((valid_cons.1 h).2).eval V := by
  rw [← eval_step, eval_eval, inc_eval]

@[reassoc]
lemma natural {V W : Box I r ⥤ C} [Binary V] [Binary W]
    (h : u.Valid D E) (f : V ⟶ W) :
    h.eval V ≫ f.app E = f.app D ≫ h.eval W := by
  induction u using route_induction generalizing D with
  | empty => rw [eval_base, eval_base]; exact f.naturality _
  | cons i s u ih =>
      rw [eval_cons V h, eval_cons W h, Category.assoc, Category.assoc,
        ih, Split.proj_natural_assoc _ f]
      exact f.naturality_assoc _ _

end Valid

/-- Node of a box split. -/
def Split.node (h : Split i D E F) : Node P := ⟨_, _, _, h.unary⟩

lemma Split.valid_node (h : Split i D E F) : (step i h.node).Valid D E := by
  intro j
  by_cases hj : j = i
  · simp [hj, Split.node]
  · simp [hj, h.left_off j hj]

lemma Split.eval_node (h : Split i D E F) :
    h.valid_node.eval V = h.proj V := by
  let s := h.node
  have eD : D.update i s.top = D := update_eq_self ..
  have eE : D.update i s.left = E := by
    ext j; by_cases hj : j = i
    · simp [hj, s, Split.node]
    · simp [hj, h.left_off j hj]
  have eF : D.update i s.right = F := by
    ext j; by_cases hj : j = i
    · simp [hj, s, Split.node]
    · simp [hj, h.right_off j hj]
  have hh : ∀ (X Y Z) (_ : X = D) (_ : Y = E) (_ : Z = F)
      (g : Split i X Y Z) (h' : (step i s).Valid X Y),
      h'.eval V = g.proj V → h.valid_node.eval V = h.proj V := by
    rintro X Y Z eX eY eZ; subst X; subst Y; subst Z; exact fun _ _ => id
  exact hh _ _ _ eD eE eF _ _ (Valid.eval_step V D i s)

end BSD.P2.Box

end OAI.NumberTheory.BirchSwinnertonDyer

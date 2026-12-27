module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Box.Basis
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.ControlRaw
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Support
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits

/-!
# Matrix presentations

The ring `A` maps injectively into the endomorphisms of the base,
and contains the loop evaluations. The presentation of every box
from the base therefore makes sense as an idempotent matrix over `A`.
-/

open Preadditive

namespace BSD.P2.Box

open Log

variable {I : Type} {P : Type*} [AddCommGroup P] [Lattice P] [Mass P ℝ] {r : P}
variable [IsOrderedAddMonoid P] [Fresh P] [Positive r]
variable {C : Type*} [Category C] [Preadditive C] (V : Box I r ⥤ C) [Binary V]

variable {V} {A : Type*} [Ring A]
variable {D E F : Box I r} {u t : Route I P}

/-- Ring in which we present. -/
structure Rep (V : Box I r ⥤ C) [Binary V] (A : Type*) [Ring A] where
  emb : A →+* End (V.obj base)
  inj : Function.Injective emb
  mem {u : Route I P} (h : IsLoop r u) : ∃ a : A, emb a = h.eval V

namespace Rep

variable (ρ : Rep V A)

/-- Element representing a loop. -/
def loop (h : IsLoop r u) : A := (ρ.mem h).choose

section
omit [IsOrderedAddMonoid P] [Fresh P] [Positive r]
lemma emb_loop (h : IsLoop r u) : ρ.emb (ρ.loop h) = h.eval V := (ρ.mem h).choose_spec

lemma loop_congr (h : IsLoop r u) (k : IsLoop r t) (e : u = t) : ρ.loop h = ρ.loop k := by
  cases e; rfl

lemma loop_base : ρ.loop (valid_base.mpr le_rfl) = 1 := by
  apply ρ.inj
  rw [emb_loop, map_one, Valid.eval_base, inc_id, End.one_def]

lemma loop_append (h : IsLoop r u) (k : IsLoop r t) :
    ρ.loop k * ρ.loop h = ρ.loop (h.append k) := by
  apply ρ.inj
  rw [map_mul, emb_loop, emb_loop, emb_loop, End.mul_def, Valid.eval_eval]

end
/-- Entrywise certificate for a presenting matrix. -/
def Shows (M : Matrix E.Index D.Index A) (f : V.obj D ⟶ V.obj E) : Prop :=
  ∀ j i, ρ.emb (M j i) = d V D i ≫ f ≫ c V E j

namespace Shows

variable {ρ} {M N : Matrix E.Index D.Index A} {L : Matrix F.Index E.Index A}
  {f g : V.obj D ⟶ V.obj E} {l : V.obj E ⟶ V.obj F}

lemma unique (hf : ρ.Shows M f) (hg : ρ.Shows N f) : M = N :=
  Matrix.ext fun _ _ => ρ.inj ((hf ..).trans (hg ..).symm)

lemma inject (hf : ρ.Shows M f) (hg : ρ.Shows M g) : f = g :=
  ext_d V fun _ => ext_c V fun _ => by rw [Category.assoc, Category.assoc, ← hf, ← hg]

lemma zero : ρ.Shows (0 : Matrix E.Index D.Index A) 0 := by
  intro j i; simp

lemma add (hf : ρ.Shows M f) (hg : ρ.Shows N g) : ρ.Shows (M + N) (f + g) := by
  intro j i
  rw [Matrix.add_apply, map_add, hf, hg, add_comp, comp_add]

lemma mul (hf : ρ.Shows M f) (hl : ρ.Shows L l) : ρ.Shows (L * M) (f ≫ l) := by
  intro j i
  rw [Matrix.mul_apply, map_sum]
  unfold Shows at hf hl
  simp only [map_mul, hf, hl, End.mul_def]
  simpa only [Category.assoc] using! sum_cd V (d V D i ≫ f) (l ≫ c V F j)

end Shows

def matrix (h : u.Valid D E) : Matrix E.Index D.Index A :=
  Matrix.of fun j i => ρ.loop (((valid_d D i).append h).append (valid_c E j))

lemma shows_matrix (h : u.Valid D E) : ρ.Shows (ρ.matrix h) (h.eval V) := by
  intro j i
  rw [matrix, Matrix.of_apply, emb_loop, d, c, ← Category.assoc, Valid.eval_eval, Valid.eval_eval]

lemma shows_id (D : Box I r) :
    ρ.Shows (ρ.matrix (valid_base.mpr (le_refl D))) (𝟙 _) := by
  simpa [Valid.eval_base] using ρ.shows_matrix (valid_base.mpr (le_refl D))

open scoped Classical

@[instance_reducible]
def obj (D : Box I r) : Raw A :=
  Raw.mk (Shape.of D.Index) (ρ.matrix (valid_base.mpr (le_refl D))) (by
    apply Shows.unique _ (ρ.shows_id D)
    simpa only [Category.id_comp] using (ρ.shows_id D).mul (ρ.shows_id D))

def Shows.hom {M : Matrix E.Index D.Index A} {f : V.obj D ⟶ V.obj E} (h : ρ.Shows M f) :
    ρ.obj D ⟶ ρ.obj E :=
  Raw.hom M
    (Shows.unique (by simpa only [Category.id_comp] using! (ρ.shows_id D).mul h) h)
    (Shows.unique (by simpa only [Category.comp_id] using! h.mul (ρ.shows_id E)) h)

/-- The arrow in C represented by this matrix arrow. -/
def Hits {D E : Box I r} (a : ρ.obj D ⟶ ρ.obj E) (f : V.obj D ⟶ V.obj E) : Prop :=
  ρ.Shows a.matrix f

namespace Hits

lemma id (D : Box I r) : ρ.Hits (𝟙 (ρ.obj D)) (𝟙 _) := ρ.shows_id D

lemma zero (D E : Box I r) : ρ.Hits (0 : ρ.obj D ⟶ ρ.obj E) 0 := Shows.zero

variable {ρ} {a b : ρ.obj D ⟶ ρ.obj E} {f g : V.obj D ⟶ V.obj E}

lemma add (h : ρ.Hits a f) (k : ρ.Hits b g) : ρ.Hits (a+b) (f+g) := Shows.add h k

lemma comp {b : ρ.obj E ⟶ ρ.obj F} {g : V.obj E ⟶ V.obj F}
    (h : ρ.Hits a f) (k : ρ.Hits b g) : ρ.Hits (a ≫ b) (f ≫ g) := Shows.mul h k

lemma reflect (h : ρ.Hits a f) (k : ρ.Hits b g) (e : f = g) : a = b := by
  cases e
  exact Proj.Hom.ext_matrix (Shows.unique h k)

lemma inject (h : ρ.Hits a f) (k : ρ.Hits a g) : f = g := Shows.inject h k

lemma exists_of_mem (hf : ∀ j i, ∃ a, ρ.emb a = d V D i ≫ f ≫ c V E j) :
    ∃ a, ρ.Hits a f := by
  choose m hm using hf
  have h : ρ.Shows (Matrix.of m) f := hm
  exact ⟨h.hom ρ,h⟩
end Hits

def arrow (h : u.Valid D E) : ρ.obj D ⟶ ρ.obj E := (ρ.shows_matrix h).hom ρ

lemma hits (h : u.Valid D E) : ρ.Hits (ρ.arrow h) (h.eval V) := ρ.shows_matrix h

@[instance_reducible]
def rect : Box I r ⥤ Raw A where
  obj := ρ.obj
  map f := ρ.arrow (valid_base.mpr f.le)
  map_id _ := (ρ.hits _).reflect (Hits.id ρ _) (by rw [Valid.eval_base, inc_id])
  map_comp f g :=
    ((ρ.hits (valid_base.mpr f.le)).comp (ρ.hits (valid_base.mpr g.le))).reflect
      (ρ.hits (valid_base.mpr (f ≫ g).le)) (Valid.eval_eval V (valid_base.mpr f.le) (valid_base.mpr g.le)) |>.symm

lemma hits_inc (h : D ≤ E) : ρ.Hits (inc ρ.rect h) (inc V h) := by
  have H := ρ.hits (valid_base.mpr h)
  rw [Valid.eval_base] at H
  exact H

variable {i : I}

lemma hits_node (h : Split i D E F) : ρ.Hits (ρ.arrow h.valid_node) (h.proj V) := by
  rw [← Split.eval_node]
  exact ρ.hits _

instance : Binary ρ.rect where
  vanishes D i h := by
    rw [IsZero.iff_id_eq_zero]
    exact (Hits.id ρ D).reflect (Hits.zero ρ _ _) ((Binary.vanishes _ i h).eq_of_src _ _)
  split h := by
    have p := ρ.hits_node h
    have q := ρ.hits_node h.symm
    have a := ρ.hits_inc h.left
    have b := ρ.hits_inc h.right
    exact ⟨_, _, (a.comp p).reflect (Hits.id ρ _) (h.left_proj V),
      (a.comp q).reflect (Hits.zero ρ _ _) (h.symm.right_proj V),
      (b.comp p).reflect (Hits.zero ρ _ _) (h.right_proj V),
      (b.comp q).reflect (Hits.id ρ _) (h.symm.left_proj V),
      ((p.comp a).add (q.comp b)).reflect (Hits.id ρ _) (h.add_proj V)⟩

lemma hits_proj (h : Split i D E F) : ρ.Hits (h.proj ρ.rect) (h.proj V) := by
  have p := ρ.hits_node h
  have eqn : h.proj ρ.rect = ρ.arrow h.valid_node :=
    h.ext ρ.rect
      ((h.left_proj ρ.rect).trans
        (((ρ.hits_inc h.left).comp p).reflect (Hits.id ρ _) (h.left_proj V)).symm)
      ((h.right_proj ρ.rect).trans
        (((ρ.hits_inc h.right).comp p).reflect (Hits.zero ρ _ _) (h.right_proj V)).symm)
  rw [eqn]; exact p

lemma hits_eval (h : u.Valid D E) : ρ.Hits (h.eval ρ.rect) (h.eval V) := by
  induction u using route_induction generalizing D with
  | empty => rw [Valid.eval_base, Valid.eval_base]; exact ρ.hits_inc _
  | cons i s u ih =>
      rw [Valid.eval_cons, Valid.eval_cons V]
      exact (ρ.hits_inc _).comp ((ρ.hits_proj _).comp (ih (valid_cons.mp h).2))

lemma entry_eval (h : u.Valid D E) (j : E.Index) (i : D.Index) :
    Proj.Hom.matrix (h.eval ρ.rect) j i =
      ρ.loop (((valid_d D i).append h).append (valid_c E j)) := by
  have e := (ρ.hits_eval h).reflect (ρ.hits h) rfl
  rw [e]
  rfl

lemma entry_inc (h : D ≤ E) (j : E.Index) (i : D.Index) :
    Proj.Hom.matrix (inc ρ.rect h) j i =
      ρ.loop (((valid_d D i).mono le_rfl h).append (valid_c E j)) := by
  rw [← Valid.eval_base ρ.rect (valid_base.mpr h), entry_eval]
  exact ρ.loop_congr _ _ (by rw [append_base])

lemma entry_obj (D : Box I r) (j i : D.Index) :
    (ρ.rect.obj D).proj j i = ρ.loop ((valid_d D i).append (valid_c D j)) := by
  rw [← Proj.Hom.matrix_id, ← inc_id ρ.rect D]
  exact ρ.entry_inc le_rfl _ _

lemma entry_loop (h : IsLoop r u) (j i : Index (base : Box I r)) :
    Proj.Hom.matrix (h.eval ρ.rect) j i = ρ.loop h := by
  rw [entry_eval]
  exact ρ.loop_congr _ _ (by simp)

lemma entry_base (j i : Index (base : Box I r)) : (ρ.rect.obj base).proj j i = 1 := by
  rw [entry_obj, ← ρ.loop_base]
  exact ρ.loop_congr _ _ (by simp)

/-- Support criterion. -/
def Supported (M : Support I A) : Prop :=
  ∀ ⦃S⦄ ⦃u : Route I P⦄ (h : IsLoop r u), u.live ⊆ S → ρ.loop h ∈ M S

end Rep

omit [IsOrderedAddMonoid P] [Fresh P] in
@[simp] lemma live_append (u t : Route I P) : (u ++ t).live = u.live ∪ t.live := by
  ext i; simp only [mem_live, append_apply, ne_eq, List.append_eq_nil_iff,
    Set.mem_union, not_and_or]

namespace Rep.Supported

variable {ρ : Rep V A} {M : Support I A} (h : ρ.Supported M) {S : Set I}
include h

lemma eval (e : u.Valid D E) (hD : D.live ⊆ S) (hE : E.live ⊆ S) (hu : u.live ⊆ S) :
    Proj.Hom.over (e.eval ρ.rect) (M S) := by
  intro j i
  rw [ρ.entry_eval]
  apply h
  rw [live_append, live_append]
  exact Set.union_subset (Set.union_subset ((dpath_live D i).trans hD) hu)
    ((cpath_live E j).trans hE)

lemma map (e : D ≤ E) (hD : D.live ⊆ S) (hE : E.live ⊆ S) :
    Proj.Hom.over (inc ρ.rect e) (M S) := by
  rw [← Valid.eval_base _ (valid_base.mpr e)]
  exact h.eval _ hD hE (by simp)

lemma obj (D : Box I r) (hD : D.live ⊆ S) : (ρ.rect.obj D).over (M S) := by
  have hh := h.map le_rfl hD hD
  rw [inc_id] at hh
  exact hh

lemma proj {i} (e : Split i D E F) (hD : D.live ⊆ S) (hi : i ∈ S) :
    Proj.Hom.over (e.proj ρ.rect) (M S) := by
  rw [← Split.eval_node]
  refine h.eval _ hD ?_ ?_
  · intro j hj
    by_cases he : j = i
    · exact he.symm ▸ hi
    exact hD (fun eq => hj ((e.left_off j he).trans eq))
  · intro j hj
    by_cases he : j = i
    · exact he.symm ▸ hi
    exact (hj (step_of_ne he _)).elim

end Rep.Supported
end BSD.P2.Box

end OAI.NumberTheory.BirchSwinnertonDyer

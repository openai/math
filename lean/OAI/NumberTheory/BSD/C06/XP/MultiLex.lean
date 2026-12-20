module

public import OAI.NumberTheory.BSD.C06.XP.Geometry
import OAI.NumberTheory.BSD.C06.Lex.Basic
import OAI.NumberTheory.BSD.Cat.NaryBasic
import OAI.NumberTheory.BSD.Cat.NAdd
import OAI.NumberTheory.BSD.Cat.NExact
import OAI.NumberTheory.BSD.AG.Nary.Exact
import OAI.NumberTheory.BSD.AG.VB.Section

/-!
# Functors left exact separately in each variable

Two examples for the upgrade from probes: a Lex functor evaluated
on split bundles, and a tensor of Lex functors taking flat values.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.LexMod

open ShaFiniteness Stage AG Function

variable {ι : Type}

namespace MultiLex

abbrev Tuple (S : ι → LexChart) := ∀ i : ι, (S i).Obj

abbrev Ar {S : ι → LexChart} (U V : Tuple S) := ∀ i, (U i).vb ⟶ᵥ (V i).vb

def IsIso {X : Space} {A B : VB X} (f : A ⟶ᵥ B) : Prop := ∃ e : A ≃ᵥ B, f = e.hom

end MultiLex

open MultiLex

/-- Multivariate functor, additive and left exact in each variable. -/
structure MultiLex (S : ι → LexChart) (C : Stage) where
  obj : Tuple S → C.Obj
  map (U V) : Ar U V → (obj U ⟶ₒ obj V)
  map_id U : map U U (fun i => (U i).vb.id) = (obj U).id
  map_comp (U V W : Tuple S) (g : Ar V W) (f : Ar U V) :
    map U W (fun i => (g i).comp (f i)) = (map V W g).comp (map U V f)
  map_add (U V : Tuple S) (i : ι) (f g h : Ar U V)
    (hi : h i = f i + g i) (hn : ∀ j ≠ i, f j = h j ∧ g j = h j) :
    map U V h = map U V f + map U V g
  map_ses (U V W : Tuple S) (i : ι) (f : Ar U V) (g : Ar V W)
    (hi : VB.SES (f i) (g i)) (hn : ∀ j ≠ i, IsIso (f j) ∧ IsIso (g j)) :
    (map U V f).LExact (map V W g)

namespace MultiLex

variable {S : ι → LexChart} {C : Stage}

section Examples

variable [Finite ι]

theorem IsIso.pull_bij {X Y : Space} {A B : VB X} {f : A ⟶ᵥ B}
    (h : IsIso f) (p : AG.Hom Y X) : (f.pull p).Bij := by
  obtain ⟨e, rfl⟩ := h
  exact (e.pull p).bij

/-- The functor on split bundles. -/
@[implicit_reducible]
def split {T : LexChart} (p : ∀ i, AG.Hom T.X (S i).X)
    (G : LexMod T C) : MultiLex S C where
  obj U := G.on (splitVB p fun i => (U i).vb)
  map _ _ f := G.hom (splitHom p f)
  map_id U := by
    simp only [splitHom, VB.Hom.id_pull, VB.Hom.prodTensor_id, hom_id]
  map_comp U V W g f := by
    simp only [splitHom, VB.Hom.comp_pull, VB.Hom.prodTensor_comp, hom_comp]
  map_add U V i f g h hi hn := by
    rw [← hom_add]
    refine congrArg _ (VB.Hom.prodTensor_add i ?_ ?_)
    · rw [hi, VB.Hom.add_pull]
    · intro j hj
      rw [(hn j hj).1, (hn j hj).2]; exact ⟨rfl, rfl⟩
  map_ses U V W i f g hi hn := by
    exact G.hom_ses (VB.Hom.prodTensor_ses i (hi.pull _)
      (fun j hj => (hn j hj).1.pull_bij _)
      (fun j hj => (hn j hj).2.pull_bij _))

theorem IsIso.map_bijective {R : LexChart} (F : LexMod R C)
    (U V : R.Obj) {f : U.vb ⟶ᵥ V.vb} (h : IsIso f) : Bijective (F.map U V f) := by
  obtain ⟨e, rfl⟩ := h
  exact (F.mapIso U V e).bijective

/-- Tensor of functors. -/
@[implicit_reducible]
def tensor [C.Tensor] (F : ∀ i, LexMod (S i) C)
    (flat : ∀ i U, ((F i).obj U).Flat) : MultiLex S C where
  obj U := Obj.tensor fun i => (F i).obj (U i)
  map U V f := Obj.Hom.tensor fun i => (F i).map (U i) (V i) (f i)
  map_id U := by simp only [LexMod.map_id, Obj.tensor_id]
  map_comp U V W g f := by
    rw [← Obj.Hom.tensor_comp]
    exact congrArg _ (funext fun i => (F i).map_comp ..)
  map_add U V i f g h hi hn := by
    refine Obj.Hom.tensor_add i ?_ ?_
    · rw [hi, LexMod.map_add]
    · intro j hj
      rw [(hn j hj).1, (hn j hj).2]; exact ⟨rfl, rfl⟩
  map_ses U V W i f g hi hn := by
    exact Obj.Hom.LExact.tensor _ _ i ((F i).map_ses _ _ _ hi)
      fun j hj => ⟨(hn j hj).1.map_bijective _ _ _, (hn j hj).2.map_bijective _ _ _, flat _ _⟩

end Examples

/-! ## Currying in one slot -/

section Transport

variable {R : LexChart} {A A' B B' D D' : R.Obj}

def retype (u : A' = A) (v : B' = B) (f : A.vb ⟶ᵥ B.vb) : A'.vb ⟶ᵥ B'.vb := by
  cases u; cases v; exact f

theorem retype_id (u : A' = A) : retype u u A.vb.id = A'.vb.id := by cases u; rfl

theorem retype_comp (u : A' = A) (v : B' = B) (w : D' = D)
    (g : B.vb ⟶ᵥ D.vb) (f : A.vb ⟶ᵥ B.vb) :
    (retype v w g).comp (retype u v f) = retype u w (g.comp f) := by
  cases u; cases v; cases w; rfl

theorem retype_add (u : A' = A) (v : B' = B) (f g : A.vb ⟶ᵥ B.vb) :
    retype u v (f + g) = retype u v f + retype u v g := by cases u; cases v; rfl

theorem isIso_retype_id (u : A' = A) (v : B' = A) : IsIso (retype u v A.vb.id) := by
  cases u; cases v; exact ⟨.refl _, rfl⟩

theorem ses_retype (u : A' = A) (v : B' = B) (w : D' = D)
    {f : A.vb ⟶ᵥ B.vb} {g : B.vb ⟶ᵥ D.vb} (h : VB.SES f g) :
    VB.SES (retype u v f) (retype v w g) := by cases u; cases v; cases w; exact h

theorem factor_retype (u : A' = A) (v : B' = B) (w : D = B)
    (k : A'.vb ⟶ᵥ D.vb) :
    ∃ (f : A.vb ⟶ᵥ B.vb) (g : B'.vb ⟶ᵥ D.vb), k = g.comp (retype u v f) := by
  cases u; cases v; cases w; exact ⟨k, _, VB.Hom.id_comp k |>.symm⟩

end Transport

variable [DecidableEq ι]

def slot (U : Tuple S) (i : ι) (A B : (S i).Obj) (f : A.vb ⟶ᵥ B.vb) :
    Ar (update U i A) (update U i B) :=
  fun j => if h : j = i then by subst j; exact retype (update_self i A U) (update_self i B U) f
    else retype (update_of_ne h ..) (update_of_ne h ..) (U j).vb.id

section

variable (U : Tuple S) (i : ι) (A B D : (S i).Obj)

theorem slot_self (f : A.vb ⟶ᵥ B.vb) :
    slot U i A B f i = retype (update_self i A U) (update_self i B U) f := by
  rw [slot, dite_eq_left rfl]

theorem slot_of_ne (f : A.vb ⟶ᵥ B.vb) {j : ι} (hj : j ≠ i) :
    slot U i A B f j =
      retype (update_of_ne hj ..) (update_of_ne hj ..) (U j).vb.id := by
  rw [slot, dite_eq_right hj]

theorem isIso_slot_of_ne (f : A.vb ⟶ᵥ B.vb) {j : ι} (hj : j ≠ i) :
    IsIso (slot U i A B f j) := by
  rw [slot_of_ne _ _ _ _ _ hj]
  exact isIso_retype_id _ _

theorem slot_id :
    slot U i A A A.vb.id = fun j => (update U i A j).vb.id := by
  funext j
  by_cases hj : j = i
  · subst j; rw [slot_self, retype_id]
  · rw [slot_of_ne _ _ _ _ _ hj, retype_id]

theorem slot_comp (g : B.vb ⟶ᵥ D.vb) (f : A.vb ⟶ᵥ B.vb) :
    slot U i A D (g.comp f) =
      fun j => (slot U i B D g j).comp (slot U i A B f j) := by
  funext j
  by_cases hj : j = i
  · subst j; rw [slot_self, slot_self, slot_self, retype_comp]
  · simp only [slot_of_ne _ _ _ _ _ hj, retype_comp, VB.Hom.id_comp]

theorem factor_slot (V : Tuple S) (h : V i = B) (k : Ar (update U i A) V) :
    ∃ (f : A.vb ⟶ᵥ B.vb) (g : Ar (update U i B) V),
      k = fun j => (g j).comp (slot U i A B f j) := by
  obtain ⟨f, gi, hi⟩ := factor_retype (update_self i A U) (update_self i B U) h (k i)
  have fact (j) : ∃ g, k j = VB.Hom.comp g (slot U i A B f j) := by
    by_cases hj : j = i
    · subst j; rw [slot_self]; exact ⟨gi, hi⟩
    · obtain ⟨e, he⟩ := isIso_slot_of_ne U i A B f hj
      exact ⟨(k j).comp e.inv, by rw [he, VB.Hom.assoc, e.inv_hom, VB.Hom.comp_id]⟩
  choose g hg using fact
  exact ⟨f, g, funext hg⟩

end

/-- Restrict to one variable. -/
@[implicit_reducible]
def slice (F : MultiLex S C) (U : Tuple S) (i : ι) : LexMod (S i) C where
  obj A := F.obj (update U i A)
  map A B f := F.map _ _ (slot U i A B f)
  map_id A := by rw [slot_id, map_id]
  map_comp A B D g f := by rw [slot_comp _ _ _ B]; exact F.map_comp _ _ _ _ _
  map_add A B f g := by
    refine F.map_add _ _ i _ _ _ ?_ ?_
    · rw [slot_self, slot_self, slot_self, retype_add]
    · intro j hj
      simp only [slot_of_ne _ _ _ _ _ hj, and_self]
  map_ses A B D f g h := by
    refine F.map_ses _ _ _ i _ _ ?_ ?_
    · rw [slot_self, slot_self]; exact ses_retype _ _ _ h
    · exact fun j hj => ⟨isIso_slot_of_ne _ _ _ _ _ hj, isIso_slot_of_ne _ _ _ _ _ hj⟩

end MultiLex
end OAI.NumberTheory.BSD.LexMod

/-!
## Extension from probes for multi-variable Lex functors

If each variable admits detection and extension of isomorphisms on a
family of probes, one can use the probes simultaneously. Vary one
slot at a time. Finite arity.

For upgrading partial XP structures.
-/

namespace OAI.NumberTheory.BSD.LexMod.MultiLex

open ShaFiniteness Stage AG Function

/-- Probe property in a single variable. -/
structure ProbeFamily {S : LexChart} (C : Stage) {J : Type*} (P : J → S.Obj) : Prop where
  detect (F : LexMod S C) (U : S.Obj) (x y : F.obj U)
    (h : ∀ a f, F.map U (P a) f x = F.map U (P a) f y) : x = y
  extend (F G : LexMod S C) (e : ∀ a, F.obj (P a) ≅ₒ G.obj (P a))
    (nat : ∀ a b f, (e b).hom ∘ₒ F.map (P a) (P b) f =
      G.map (P a) (P b) f ∘ₒ (e a).hom) :
    ∃ x : F.Iso G, ∀ a, x.app (P a) = e a

variable {ι : Type} {S : ι → LexChart} {C : Stage}

variable [Finite ι]
variable {J : ι → Type*} (P : ∀ i, J i → (S i).Obj)

abbrev probe (a : ∀ i, J i) : Tuple S := fun i => P i (a i)

/-- To prove a property on all tuples, prove it on probe tuples,
then show it propagates in each variable separately. -/
theorem probe_induction [DecidableEq ι] (D : Tuple S → Prop)
    (base : ∀ a, D (probe P a))
    (step : ∀ (U : Tuple S) (i : ι) (A : (S i).Obj),
      (∀ a, D (update U i (P i a))) → D (update U i A)) (U : Tuple S) : D U := by
  let := Fintype.ofFinite ι
  suffices ∀ s : Finset ι, ∀ V : Tuple S, (∀ j ∉ s, V j ∈ Set.range (P j)) → D V from
    this Finset.univ U fun i hi => (hi (Finset.mem_univ i)).elim
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro V h
    choose a ha using fun i => h i (Finset.notMem_empty i)
    rw [← show probe P a = V from funext ha]
    exact base _
  | @insert i s _ ih =>
    intro V h
    rw [← update_eq_self i V]
    refine step V i _ fun a => ih _ ?_
    intro j hj
    by_cases hi : j = i
    · subst j; rw [update_self]; exact ⟨a, rfl⟩
    · rw [update_of_ne hi]
      exact h j (by simpa only [Finset.mem_insert, or_iff_left hj] using hi)

variable (ok : ∀ i, ProbeFamily C (P i))
include ok

/-- Detect elements by arrows to probe tuples. -/
theorem detect (F : MultiLex S C) (U : Tuple S) :
    ∀ x y : F.obj U, (∀ a f, F.map U (probe P a) f x = F.map U (probe P a) f y) → x = y := by
  classical
  induction U using probe_induction P with
  | base a =>
    intro x y h
    specialize h a (fun i => (probe P a i).vb.id)
    rw [map_id] at h
    exact h
  | step U i A ih =>
    intro x y h
    refine (ok i).detect (F.slice U i) A x y fun b f => ih b _ _ fun a g => ?_
    specialize h a (fun j => (g j).comp (slot U i A (P i b) f j))
    rw [F.map_comp _ (update U i (P i b))] at h
    exact h

theorem detect_hom (F : MultiLex S C) (U : Tuple S) {Z : C.Obj} {u v : Z ⟶ₒ F.obj U}
    (h : ∀ a f, F.map U (probe P a) f ∘ₒ u = F.map U (probe P a) f ∘ₒ v) : u = v :=
  Obj.Hom.ext fun x => F.detect P ok U _ _ (fun a f => DFunLike.congr_fun (h a f) x)

/-- Extend comparison isomorphisms from probe tuples to all tuples. -/
theorem extend (F G : MultiLex S C)
    (e : ∀ a, F.obj (probe P a) ≅ₒ G.obj (probe P a))
    (nat : ∀ a b f, (e b).hom ∘ₒ F.map (probe P a) (probe P b) f =
      G.map (probe P a) (probe P b) f ∘ₒ (e a).hom) :
    ∃ x : ∀ U, F.obj U ≅ₒ G.obj U,
      (∀ a, x (probe P a) = e a) ∧
      ∀ U V f, (x V).hom ∘ₒ F.map U V f = G.map U V f ∘ₒ (x U).hom := by
  classical
  -- Characterize the extension at a tuple by all arrows to probe tuples.
  let R (U) (x : F.obj U ≅ₒ G.obj U) :=
    ∀ a f, (e a).hom ∘ₒ F.map U (probe P a) f =
      G.map U (probe P a) f ∘ₒ x.hom
  -- Naturality follows by detection.
  have natural {U V x y} (hx : R U x) (hy : R V y) (f) :
      y.hom ∘ₒ F.map U V f = G.map U V f ∘ₒ x.hom := by
    apply G.detect_hom P ok V
    intro a g
    rw [← Obj.Hom.assoc, ← hy, Obj.Hom.assoc, ← map_comp, hx,
      ← Obj.Hom.assoc _ _ x.hom, ← map_comp]
  have exists_iso : ∀ U, ∃ x, R U x := by
    refine probe_induction P _ (fun a => ⟨e a, nat a⟩) ?_
    intro U i A ih
    -- Use the single-variable theorem at this slot.
    choose x hx using ih
    obtain ⟨z, hz⟩ := (ok i).extend (F.slice U i) (G.slice U i) x fun a b f =>
      natural (hx a) (hx b) (slot U i (P i a) (P i b) f)
    refine ⟨z.app A, ?_⟩
    intro a k
    -- Factor through a tuple changing just this slot to a probe.
    obtain ⟨f, g, rfl⟩ := factor_slot U i A (P i (a i)) (probe P a) rfl k
    rw [F.map_comp _ (update U i (P i (a i))), G.map_comp _ (update U i (P i (a i))),
      ← Obj.Hom.assoc, hx, Obj.Hom.assoc]
    have w := z.naturality A (P i (a i)) f
    rw [hz] at w
    exact congrArg (G.map _ _ g ∘ₒ ·) w
  choose x hx using exists_iso
  refine ⟨x, ?_, fun U V => natural (hx U) (hx V)⟩
  intro a
  have h := hx (probe P a) a (fun i => (probe P a i).vb.id)
  rw [map_id, map_id] at h
  exact Obj.Iso.ext fun v => DFunLike.congr_fun h.symm v

end OAI.NumberTheory.BSD.LexMod.MultiLex

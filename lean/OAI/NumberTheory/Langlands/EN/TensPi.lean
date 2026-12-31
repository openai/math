module

public import OAI.NumberTheory.Langlands.Lab.Parts
public import OAI.NumberTheory.Langlands.EN.Canvas
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Finite tensor products of states

`tensPi p x` is the tensor on arbitrary product coordinates `p : Parts L A`.
It is uniquely characterized by `tile_tensPi` in canvas syntax.
An induction principle `tensPi_induct` for predicates preserved by tensoring
is also provided.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.EN

open Lab Canvas

variable {K : LabelKit} {ι : Type*}

/-- Assembly of states on a target label from a family of labels. -/
abbrev Assembly (A : ι → Lab K) (L : Lab K) :=
  (G : Geo K) → (∀ i, State G (A i)) → State G L

variable {A : ι → Lab K} {L : Lab K}

private theorem build_assembly
    [DecidableEq ι]
    (P : Finset ι → (L : Lab K) → Assembly A L → Prop)
    (nil : P ∅ K.unit (fun _ _ => 0))
    (cons : ∀ (i : ι) (s : Finset ι), i ∉ s → ∀ L (g : Assembly A L),
      P s L g → P (insert i s) ((A i).prod L) (fun G x => x i ⊗ₑ g G x))
    {s} {f} (h : Parts.Build A s L f) :
    ∃ g : Assembly A L, P s L g ∧
      ∀ G x, tile f (g G x) = ∏ i ∈ s, tile (fun t => t i) (x i) := by
  induction h with
  | nil => exact ⟨_, nil, fun _ _ => by rw [Finset.prod_empty]; rfl⟩
  | cons hi _ ih =>
    obtain ⟨g, hg, hg'⟩ := ih
    refine ⟨_, cons _ _ hi _ _ hg, ?_⟩
    intro G x
    rw [Finset.prod_insert hi, ← hg']
    rfl

variable [Fintype ι]

private theorem full_assembly
    (p : Parts L A)
    [DecidableEq ι]
    (P : Finset ι → (L : Lab K) → Assembly A L → Prop)
    (nil : P ∅ K.unit (fun _ _ => 0))
    (cons : ∀ (i : ι) (s : Finset ι), i ∉ s → ∀ L (g : Assembly A L),
      P s L g → P (insert i s) ((A i).prod L) (fun G x => x i ⊗ₑ g G x))
    (gate : ∀ L' (e : Gate L' L) (g : Assembly A L'), P Finset.univ L' g →
      P Finset.univ L (fun G x => push e (g G x))) :
    ∃ g : Assembly A L, P Finset.univ L g ∧
      ∀ G x, tile id (g G x) = ∏ i, tile (p.get i) (x i) := by
  obtain ⟨B, f, hf⟩ := Parts.Build.exists_pack A Finset.univ
  let e : Gate L B :=
    ⟨p.equiv.trans (Equiv.ofBijective f hf.bijective),
      (hf.isMap_iff L p.equiv).mpr (fun i _ => p.isMap i)⟩
  obtain ⟨g, hg, hg'⟩ := build_assembly P nil cons hf
  refine ⟨_, gate _ e.symm _ hg, ?_⟩
  intro G x
  have h := congrArg (pre p.equiv) (hg' G x)
  rw [map_prod] at h
  rw [tile_push]
  exact h

variable {G : Geo K}

/-- Tensor of a finite family of states in product coordinates. -/
def tensPi (p : Parts L A) (x : ∀ i, State G (A i)) : State G L :=
  eval L (∏ i, tile (p.get i) (x i))

lemma tile_id_tensPi (p : Parts L A) (x : ∀ i, State G (A i)) :
    tile id (tensPi p x) = ∏ i, tile (p.get i) (x i) := by
  classical
  obtain ⟨g, _, hg⟩ := full_assembly p (fun _ _ _ => True) trivial (by intros; trivial)
    (by intros; trivial)
  rw [tensPi, ← hg, eval_tile_id]

lemma tile_tensPi {I : Type*} (p : Parts L A) (x : ∀ i, State G (A i)) (f : I → L) :
    tile f (tensPi p x) = ∏ i, tile (fun t => p.get i (f t)) (x i) := by
  have h := congrArg (pre f) (tile_id_tensPi p x)
  rw [map_prod] at h
  exact h

/-- Deduce a property of tensors by induction (e.g. compatibility of a
predicate, relation, or operation with finite tensors from compatibility
with binary tensors). Index the motive also by the finite set of slots used.
-/
lemma tensPi_induct
    (p : Parts L A)
    [DecidableEq ι]
    (P : Finset ι → (L : Lab K) → Assembly A L → Prop)
    (nil : P ∅ K.unit (fun _ _ => 0))
    (cons : ∀ (i : ι) (s : Finset ι), i ∉ s → ∀ L (g : Assembly A L),
      P s L g → P (insert i s) ((A i).prod L) (fun G x => x i ⊗ₑ g G x))
    (gate : ∀ L' (e : Gate L' L) (g : Assembly A L'), P Finset.univ L' g →
      P Finset.univ L (fun G x => push e (g G x))) :
    P Finset.univ L (fun _ x => tensPi p x) := by
  obtain ⟨g, hg, hg'⟩ := full_assembly p P nil cons gate
  have h : (fun (_ : Geo K) x => tensPi p x) = g := by
    funext G x
    rw [← tile_id_eq, tile_id_tensPi, hg']
  rwa [h]

lemma tensPi_zero (p : Parts L A) :
    tensPi p (fun _ => 0) = (0 : State G L) := by
  classical
  exact tensPi_induct p (fun _ _ g => g G (fun _ => 0) = 0) rfl
    (fun _ _ _ _ _ ih => by dsimp only; rw [ih]; exact G.prod_zero ..)
    (fun _ _ _ ih => by dsimp only; rw [ih]; exact G.act_zero ..)


lemma dist_tensPi (p : Parts L A) (x y : ∀ i, State G (A i)) :
    dist (tensPi p x) (tensPi p y) ^ 2 = ∑ i, dist (x i) (y i) ^ 2 := by
  classical
  refine tensPi_induct p
    (fun s _ g => dist (g G x) (g G y) ^ 2 = ∑ i ∈ s, dist (x i) (y i) ^ 2)
    (by simp) ?_ ?_
  · intro i s h L g ih
    rw [Finset.sum_insert h, ← ih]
    exact G.dist_prod ..
  · intro L e g ih
    rw [← ih]
    exact congrArg (· ^ 2) (G.dist_act ..)

lemma warm_tensPi (p : Parts L A) (x : ∀ i, State G (A i)) (t : ℝ) :
    warm (tensPi p x) t = tensPi p (fun i => warm (x i) t) := by
  classical
  refine tensPi_induct p (fun _ _ g => warm (g G x) t = g G (fun i => warm (x i) t))
    (Subsingleton.elim ..) ?_ ?_
  · intro i s h L g ih
    dsimp only
    rw [← ih]
    exact G.translate_prod ..
  · intro L e g ih
    dsimp only
    rw [← ih]
    exact (G.act_translate ..).symm

lemma tensPi_anchor (p : Parts L A) (t : ℝ) :
    tensPi p (fun i => anchor G (A i) t) = anchor G L t := by
  unfold anchor
  rw [← warm_tensPi, tensPi_zero]


variable {A' : ι → Lab K} {L' : Lab K}

lemma push_tensPi (p : Parts L A) (q : Parts L' A') (e : ∀ i, Gate (A i) (A' i))
    (x : ∀ i, State G (A i)) :
    push (p.congrGate q e) (tensPi p x) = tensPi q (fun i => push (e i) (x i)) := by
  rw [← tile_id_eq, tile_push, tile_tensPi, tile_id_tensPi]
  simp only [id_eq, Parts.get_congrGate_symm, tile_push]

lemma tensPi_prod (p : Parts L A) (q : Parts L' A') (x : ∀ i, State G (A i))
    (y : ∀ i, State G (A' i)) :
    tensPi (p.prod q) (fun i => x i ⊗ₑ y i) = tensPi p x ⊗ₑ tensPi q y := by
  rw [← tile_id_eq, tile_id_tensPi, tile_tens, tile_tensPi, tile_tensPi, ← Finset.prod_mul_distrib]
  rfl

lemma tensPi_reindex {κ : Type*} [Fintype κ] (p : Parts L A) (e : κ ≃ ι)
    (x : ∀ i, State G (A i)) :
    tensPi (p.reindex e) (fun j => x (e j)) = tensPi p x := by
  rw [← tile_id_eq, tile_id_tensPi, tile_id_tensPi]
  exact e.prod_comp (fun i => tile (p.get i) (x i))

end OAI.NumberTheory.Langlands.EN

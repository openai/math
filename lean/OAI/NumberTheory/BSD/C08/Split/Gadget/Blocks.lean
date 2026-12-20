module

public import OAI.NumberTheory.ShaFiniteness.Direct.Ortho
public import OAI.NumberTheory.BSD.C08.Split.Gadget.Probability

import OAI.NumberTheory.RankCircuits.Cash

/-!
# Block lemmas

* Intersection with an event distributes over a span of cuts each supported in one block.
* Directness by axes separating assignments.
* Domination by a probability law.
* Gap and leakage tools for projective measurements.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C08.Split.GadgetProof
open Finset
open scoped BigOperators

open HeckeWeil.AR ShaFiniteness

section
variable {L I X : Type*} [RankLat L]

section masks
variable [Fintype I] (b : Blocks L I)

lemma mask_inf_span (s : Set I) (u : X → L) (f : X → I)
    (h : ∀ x, u x ≤ b.block (f x)) :
    b.mask s ⊓ (⨆ x, u x) = ⨆ x, ⨆ (_ : f x ∈ s), u x := by
  classical
  have hu (x) := b.split_of_le (h x)
  refine le_antisymm ?_ (iSup₂_le fun x hx => le_inf
    ((h x).trans (b.block_le_mask hx)) (le_iSup u x))
  rw [b.mask_inf_split (Blocks.Split.iSup hu)]
  refine iSup₂_le fun i hi => ?_
  rw [Blocks.Split.block_inf_iSup hu]
  refine iSup_le fun x => ?_
  by_cases he : i = f x
  · subst i
    exact le_iSup₂_of_le x hi inf_le_right
  refine (inf_le_inf le_rfl (h x)).trans ?_
  rw [← b.mask_singleton (f x), b.block_inf_mask]
  simp [he]

/-- Restrict a partial readout to an event, without paying again for missing mass. -/
lemma gap_mask (s : Set I) (Y : L) (u : X → L) (f : X → I)
    (h : ∀ x, u x ≤ b.block (f x))
    (v : L) (hv : ∀ x, f x ∈ s → u x ≤ v) :
    gap (b.mask s ⊓ Y) v ≤ gap Y (⨆ x, u x) := by
  apply le_trans _ (gap_inf_left_le (b.mask s) _ _)
  apply gap_anti_right
  rw [mask_inf_span b s u f h]
  exact iSup₂_le hv

end masks

section axes
variable {J : I → Type*} [∀ i, Fintype (J i)]

/-- If distinct cells are separated on some axis (depending on the pair),
the sum of cells is direct. -/
lemma len_span_axes [Fintype X] (b : ∀ i, Blocks L (J i)) (u : X → L)
    (f : X → ∀ i, J i) (hf : Function.Injective f)
    (h : ∀ x i, u x ≤ (b i).block (f x i)) :
    len (⨆ x, u x) = ∑ x, len (u x) := by
  classical
  have sep (x) (s : Finset X) (hx : x ∉ s) : u x ⊓ s.sup u = ⊥ := by
    induction s using Finset.induction with
    | empty => simp
    | @insert y s _ ih =>
      simp only [mem_insert, not_or] at hx
      obtain ⟨i, hi⟩ : ∃ i, f x i ≠ f y i := by
        by_contra! hh
        exact hx.1 (hf (funext hh))
      have hu (z) := (b i).split_of_le (h z i)
      have hs : (b i).Split (s.sup u) := by
        rw [Finset.sup_eq_iSup]
        exact Blocks.Split.iSup fun z => Blocks.Split.iSup fun _ => hu z
      apply le_bot_iff.mp
      refine le_trans ?_ (ih hx.2).le
      refine le_inf inf_le_left ((inf_le_inf (h x i) le_rfl).trans ?_)
      rw [sup_insert, (hu y).block_inf_sup hs]
      refine sup_le ((inf_le_inf le_rfl (h y i)).trans ?_) inf_le_right
      rw [← (b i).mask_singleton (f y i), (b i).block_inf_mask]
      simp [hi]
  have aux (s : Finset X) : len (s.sup u) = ∑ x ∈ s, len (u x) := by
    induction s using Finset.induction with
    | empty => simp
    | @insert x s hx ih =>
      rw [sup_insert, sum_insert hx, ← ih, ← len_val, sep x s hx]
      simp
  simpa [Finset.sup_eq_iSup] using aux univ

end axes

/-- The law induced by intersecting a cut of length one with events
of a block decomposition. Only domination is desired; such laws needn't be unique. -/
lemma mask_law {A : Type} [Fintype A] (b : Blocks L A) (Y : L) (hy : len Y = 1) :
    ∃ p : Weights A, (∀ a, p.w a ≤ len (b.block a)) ∧
      (∀ P : A → Prop, len (b.mask {a | P a} ⊓ Y) ≤ p.prob P) := by
  have step (s t) :
      len (b.mask s ⊓ Y) + len (b.mask t ⊓ Y) ≤
        len (b.mask (s ∩ t) ⊓ Y) + len (b.mask (s ∪ t) ⊓ Y) := by
    rw [← len_val, b.mask_inter, b.mask_union]
    exact add_le_add
      (len_mono (le_inf (le_inf (inf_le_left.trans inf_le_left)
        (inf_le_right.trans inf_le_left)) (inf_le_left.trans inf_le_right)))
      (len_mono (sup_le (inf_le_inf le_sup_left le_rfl) (inf_le_inf le_sup_right le_rfl)))
  obtain ⟨p, hp⟩ := Weights.dominate (fun s => len (b.mask s ⊓ Y))
    (by simp) (by simp [hy]) (fun _ _ h => len_mono (inf_le_inf (b.mono_mask h) le_rfl)) step
  refine ⟨p, fun a => ?_, hp⟩
  let s := {x | x ≠ a}
  have h := hp (fun x => ¬ x = a)
  rw [p.prob_not, p.prob_eq, inf_comm] at h
  calc
    _ ≤ gap Y (b.mask s) := by
      rw [gap_eq, hy]; exact le_sub_comm.mp h
    _ ≤ gap (b.mask s ⊔ b.block a) (b.mask s) := by
      refine gap_mono_left ?_ _
      rw [← b.mask_singleton a, ← b.mask_union,
        show s ∪ {a} = Set.univ from Set.compl_union_self _, b.mask_univ]
      exact le_top
    _ ≤ _ := by simpa using gap_le_len (b.block a) (b.mask s)

lemma gap_span [Fintype I] (u : I → L) (z : L) :
    gap (⨆ i, u i) z ≤ ∑ i, gap (u i) z := by
  simpa [Finset.sup_eq_iSup] using gap_sup_sum univ u z

lemma gap_infMany [Fintype I] (x : L) (u : I → L) :
    gap x (⨅ i, u i) ≤ ∑ i, gap x (u i) := by
  classical
  have aux (s : Finset I) : gap x (s.inf u) ≤ ∑ i ∈ s, gap x (u i) := by
    induction s using Finset.induction with
    | empty => simp [gap_eq]
    | @insert i s hi ih =>
      rw [inf_insert, sum_insert hi]
      exact (gap_add_target ..).trans (add_le_add le_rfl ih)
  simpa [Finset.inf_eq_iInf] using aux univ

end

section tests

open Stage Obj

variable {C : Stage} {X Y : C.Obj}

/-- A projective measurement with finite outcome type. -/
@[ext] structure Test (X : C.Obj) (I : Type) [Fintype I] where
  p : I → (X ⟶ₒ X)
  ortho : Ortho p
  total : ∑ i, p i = 1

namespace Test
variable {I : Type} [Fintype I]
variable (t : Test X I)

def via (F : (X ⟶ₒ X) →+* (Y ⟶ₒ Y)) : Test Y I where
  p i := F (t.p i)
  ortho := {
    sq i := by rw [← map_mul, t.ortho.sq]
    mul h := by rw [← map_mul, t.ortho.mul h, map_zero] }
  total := by rw [← map_sum, t.total, map_one]

lemma via_p (F : (X ⟶ₒ X) →+* (Y ⟶ₒ Y)) (i) : (t.via F).p i = F (t.p i) := rfl

variable [C.Full]

def blocks : Blocks X.Cut I := t.ortho.blocks t.total

def block (i : I) : X.Cut := t.blocks.block i

lemma block_def (i) : t.block i = (t.p i).range := rfl

lemma acts {i x} (hx : x ∈ t.block i) (j) [Decidable (j = i)] :
    t.p j x = if j = i then x else 0 :=
  t.ortho.apply_of_mem_block t.total hx j

lemma block_iff {i x} : x ∈ t.block i ↔ t.p i x = x := by
  classical
  exact ⟨fun h => (t.acts h i).trans (ite_eq_left rfl), fun h => Hom.mem_range.mpr ⟨x, h⟩⟩

lemma block_ker (i) : t.block i = (1 - t.p i).ker := by
  ext x
  rw [block_iff, Hom.mem_ker, Hom.sub_apply, Hom.one_apply, sub_eq_zero, eq_comm]

end Test

/-- Guarded one-step rank leakage. -/
def leak (U : X.Cut) (f : X ⟶ₒ X) : ℝ :=
  gap (f.map U) U

lemma leak_nonneg (U : X.Cut) (f : X ⟶ₒ X) : 0 ≤ leak U f := gap_nonneg ..

@[simp] lemma leak_one (U : X.Cut) : leak U 1 = 0 := by simp [leak]

lemma leak_mul (U : X.Cut) (f g : X ⟶ₒ X) :
    leak U (f*g) ≤ leak U f + leak U g := by
  rw [leak, Hom.mul_map, add_comm]
  exact (gap_triangle _ (f.map U) _).trans (add_le_add (f.gap_map_le_map ..) le_rfl)

lemma leak_one_sub (U : X.Cut) (f : X ⟶ₒ X) :
    leak U (1-f) ≤ leak U f := by
  rw [sub_eq_add_neg]
  have h : (1 + -f).map U ≤ U ⊔ f.map U :=
    Hom.add_map_le (by rw [Hom.one_map]; exact le_sup_left)
      (by rw [Hom.neg_map]; exact le_sup_right)
  simpa [leak] using gap_mono_left h U

namespace Test
variable [C.Full] {I : Type} [Fintype I] (t : Test X I)

def excess (U : X.Cut) := (∑ i, len ((t.p i).map U)) - len U

lemma excess_eq (U : X.Cut) : t.excess U = gap (⨆ i, (t.p i).map U) U := by
  have h : U ≤ ⨆ i, (t.p i).map U := Ortho.le_of_map_le t.total
    (fun i => le_iSup (fun i => (t.p i).map U) i)
  rw [gap_of_ge h, t.blocks.len_iSup (fun i => (t.p i).map_le_range U)]
  rfl

lemma excess_nonneg (U : X.Cut) : 0 ≤ t.excess U := by
  rw [excess_eq]
  exact gap_nonneg ..

lemma excess_le (U : X.Cut) : t.excess U ≤ ∑ i, leak U (t.p i) := by
  rw [excess_eq]
  exact gap_span ..

lemma leak_le (U : X.Cut) (i) : leak U (t.p i) ≤ t.excess U := by
  rw [excess_eq]
  exact gap_mono_left (le_iSup (fun i => (t.p i).map U) i) _

lemma leak_le_block (U : X.Cut) (i j) : leak U (t.p j) ≤ gap U (t.block i) := by
  have h : (t.p j).map (U ⊓ t.block i) ≤ U :=
    le_trans (t.ortho.stable_of_le_block t.total inf_le_right j) inf_le_left
  refine (gap_anti_right _ h).trans ?_
  simpa using (t.p j).gap_map_le_map U (U ⊓ t.block i)

lemma len_le (U : X.Cut) :
    len U ≤ (∑ i, len (U ⊓ t.block i)) + ∑ i, leak U (t.p i) := by
  refine (sub_nonneg.mp (t.excess_nonneg U)).trans ?_
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro i _
  rw [leak, gap_eq]
  have h : (t.p i).map U ⊓ U ≤ U ⊓ t.block i :=
    le_inf inf_le_right (inf_le_left.trans ((t.p i).map_le_range U))
  cash only [len_mono h]

/-- Basic commutator leakage estimate against a single prescribed outcome. -/
lemma gap_block_comm (U : X.Cut) (i) (hu : U ≤ t.block i) (f : X ⟶ₒ X) :
    gap (f.map U) (t.block i) ≤ len ((f * t.p i - t.p i * f).map U) := by
  rw [block_ker, ← Hom.len_map]
  apply len_mono
  intro z hz
  obtain ⟨y, hy, rfl⟩ := Hom.mem_map.mp hz
  obtain ⟨x, hx, rfl⟩ := Hom.mem_map.mp hy
  refine Hom.mem_map.mpr ⟨x, hx, ?_⟩
  simp [t.block_iff.mp (hu hx)]

end Test
end tests
end OAI.NumberTheory.BSD.C08.Split.GadgetProof

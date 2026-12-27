module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Invoice.Invoice
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.LegTwist.Spectator

/-!
# Leaf endpoints of an interval star

Record row data away from the hub. If only one cut touches the row,
there are just the two endpoints to consider. If that cut itself
only changes the spoke seam, we say we're between two endpoints for
the seam. The invoice is then purely leaf-wise.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Invoice

open CategoryTheory P2 SharedCat LegTwist

-- Keep a uniform suite of structural hypotheses throughout these generic lemmas.
open scoped BigOperators

variable {I P S L C : Type*} {W : Type}
variable [AddCommGroup P] [PartialOrder P] [IsOrderedAddMonoid P]
variable [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S] [SeamFlip S]
variable [AddCommGroup L] [PartialOrder L] [IsOrderedAddMonoid L]
variable [AddCommGroup W] [PartialOrder W] [IsOrderedAddMonoid W] [Mass P W] [Mass S W]
variable [Apart S] [Nulls S]

/-- The position in the leaf row i around hub r at x, given
by a pole, a leg twist, and a seam endpoint e (spoke twist −e). -/
structure Position (x : LegTwist I P S L) (r i : I) (p : P) (l : L) (e : S) : Prop where
  pole : x.twist.pole i = p
  leg : x.leg i = l
  off (j : I) : j ≠ r → x.twist.seam i j = 0
  seam : x.twist.seam i r = -e

variable {x : LegTwist I P S L} {r i : I} {p : P} {l : L} {e : S}

namespace Position

lemma width {I P S L : Type*} {W : Type}
    [AddCommGroup P] [PartialOrder P] [IsOrderedAddMonoid P]
    [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S] [SeamFlip S]
    [AddCommGroup L] [PartialOrder L] [IsOrderedAddMonoid L]
    [AddCommGroup W] [PartialOrder W] [IsOrderedAddMonoid W] [Mass P W] [Mass S W]
    [Apart S] [Nulls S] {x : LegTwist I P S L} {r i : I} {p : P} {l : L} {e : S}
    (h : Position x r i p l e) :
    x.twist.width i = mass p - mass e := by
  rw [Twist.width_def, h.pole, SeamTuple.offset,
    finsum_eq_single _ r (fun j hj => by rw [h.off j hj,map_zero]), h.seam, map_neg,
    sub_eq_add_neg]

lemma edge {I P S L : Type*} [AddCommGroup P] [PartialOrder P] [IsOrderedAddMonoid P]
    [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S] [SeamFlip S]
    [AddCommGroup L] [PartialOrder L] [IsOrderedAddMonoid L] [Apart S] [Nulls S] {r i : I}
    (n : i ≠ r) (e : S) :
    Position (pair (P := P) (L := L) i r e) r i 0 0 (-e) where
  pole := by simp
  leg := by simp
  off j m := by classical simp [SeamTuple.pair_apply,n,m]
  seam := by simp [n]

lemma rectangle {I P S L : Type*} [AddCommGroup P] [PartialOrder P] [IsOrderedAddMonoid P]
    [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S] [SeamFlip S]
    [AddCommGroup L] [PartialOrder L] [IsOrderedAddMonoid L] [Apart S] [Nulls S]
    (r i : I) (p : I → P) :
    Position (rectangle (S := S) (L := L) p) r i (p i) 0 0 where
  pole := rfl
  leg := rfl
  off _ _ := rfl
  seam := by rw [neg_zero]; rfl

lemma outside {I P S L : Type*} [AddCommGroup P] [PartialOrder P] [IsOrderedAddMonoid P]
    [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S] [SeamFlip S]
    [AddCommGroup L] [PartialOrder L] [IsOrderedAddMonoid L] [Apart S] [Nulls S]
    {x : LegTwist I P S L} {i : I} {p : P}
    (h : i ∉ x.live p) (r : I) : Position x r i p 0 0 :=
  let ⟨p,s,l⟩ := (notMem_live ..).mp h
  ⟨p,l,fun _ _ => s _,by rw [s,neg_zero]⟩

variable {y : LegTwist I P S L} {p' : P} {l' : L} {e' : S}

lemma add {I P S L : Type*} [AddCommGroup P] [PartialOrder P] [IsOrderedAddMonoid P]
    [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S] [SeamFlip S]
    [AddCommGroup L] [PartialOrder L] [IsOrderedAddMonoid L] [Apart S] [Nulls S]
    {x : LegTwist I P S L} {r i : I} {p : P} {l : L} {e : S} {y : LegTwist I P S L} {p' : P}
    {l' : L} {e' : S}
    (h : Position x r i p l e) (k : Position y r i p' l' e') :
    Position (x+y) r i (p+p') (l+l') (e+e') :=
  ⟨by simp [h.pole,k.pole],by simp [h.leg,k.leg],fun _ m => by simp [h.off _ m,k.off _ m],
    by simp [h.seam,k.seam,add_comm]⟩

lemma sub {I P S L : Type*} [AddCommGroup P] [PartialOrder P] [IsOrderedAddMonoid P]
    [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S] [SeamFlip S]
    [AddCommGroup L] [PartialOrder L] [IsOrderedAddMonoid L] [Apart S] [Nulls S]
    {x : LegTwist I P S L} {r i : I} {p : P} {l : L} {e : S} {y : LegTwist I P S L} {p' : P}
    {l' : L} {e' : S}
    (h : Position x r i p l e) (k : Position y r i p' l' e') :
    Position (x-y) r i (p-p') (l-l') (e-e') :=
  ⟨by simp [h.pole,k.pole],by simp [h.leg,k.leg],fun _ m => by simp [h.off _ m,k.off _ m],
    by simp [h.seam,k.seam,sub_eq_add_neg,add_comm]⟩

lemma add_out (h : Position x r i p l e) (k : i ∉ y.live 0) :
    Position (x+y) r i p l e := by
  simpa using h.add (outside k r)

lemma sub_out (h : Position x r i p l e) (k : i ∉ y.live 0) :
    Position (x-y) r i p l e := by
  simpa using h.sub (outside k r)

lemma sub_pair (h : Position x r i p l e) (n : i ≠ r) (a : S) :
    Position (x - pair i r a) r i p l (e + a) := by
  simpa using h.sub (edge n a)

lemma sub_pair_sum (h : Position x r i p l e) (n : i ≠ r) (s : Finset I) (a : I → S)
    (z : i ∉ s → a i = 0) :
    Position (x - ∑ j ∈ s, pair j r (a j)) r i p l (e + a i) := by
  classical
  rw [show (∑ j ∈ s, pair j r (a j)) = (pair (P := P) (L := L) i r (a i)) +
      ∑ j ∈ s.erase i, pair j r (a j) from ?_, ← sub_sub]
  · exact (h.sub_pair n _).sub_out (fun m =>
      LegTwist.live_sum_subset _ _ {i}ᶜ (fun _ hj _ hji hi => by
        rw [Set.mem_singleton_iff] at hi
        exact (hi ▸ live_pair _ _ _ hji).elim (Finset.ne_of_mem_erase hj).symm n) m rfl)
  · by_cases m : i ∈ s
    · exact (Finset.add_sum_erase _ _ m).symm
    simp [m,z m]

lemma corners {ps : List (Cut (LegTwist I P S L))} (h : Position x r i p l e)
    (ha : Away ps i) : Corners ps x (fun y => Position y r i p l e) :=
  fun _ hm => h.sub_out (ha.subset hm.subset).sum

end Position

/-- At leaf i, the corner row always has one of the two endpoint seams. -/
def Between (ps : List (Cut (LegTwist I P S L))) (x : LegTwist I P S L)
    (r i : I) (p : P) (l : L) (e e' : S) : Prop :=
  Corners ps x (fun y => Position y r i p l e ∨ Position y r i p l e')

/-- At leaf i, only this one cut. -/
def Focus (ps : List (Cut (LegTwist I P S L))) (i : I) (a : Cut (LegTwist I P S L)) : Prop :=
  ∃ qs, ps.Perm (a :: qs) ∧ Away qs i

variable {ps qs : List (Cut (LegTwist I P S L))} {a : Cut (LegTwist I P S L)} {e' : S}

lemma Focus.mem {I P S L : Type*} [AddCommGroup P] [PartialOrder P] [IsOrderedAddMonoid P]
    [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S] [SeamFlip S]
    [AddCommGroup L] [PartialOrder L] [IsOrderedAddMonoid L] [Apart S] [Nulls S] {i : I}
    {ps : List (Cut (LegTwist I P S L))} {a : Cut (LegTwist I P S L)}
    (h : Focus ps i a) : a ∈ ps :=
  let ⟨_,e,_⟩ := h; e.mem_iff.mpr List.mem_cons_self

lemma Focus.cons {I P S L : Type*} [AddCommGroup P] [PartialOrder P] [IsOrderedAddMonoid P]
    [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S] [SeamFlip S]
    [AddCommGroup L] [PartialOrder L] [IsOrderedAddMonoid L] [Apart S] [Nulls S] {i : I}
    {ps : List (Cut (LegTwist I P S L))} {a : Cut (LegTwist I P S L)}
    (h : Focus ps i a) {b : Cut (LegTwist I P S L)}
    (hb : i ∉ b.val.live 0) : Focus (b :: ps) i a :=
  let ⟨_,e,t⟩ := h; ⟨_,(e.cons b).trans (.swap ..),Away.cons.mpr ⟨hb,t⟩⟩

lemma away_list {I P S L : Type*} [AddCommGroup P] [PartialOrder P] [IsOrderedAddMonoid P]
    [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S] [SeamFlip S]
    [AddCommGroup L] [PartialOrder L] [IsOrderedAddMonoid L] [Apart S] [Nulls S] {i : I}
    {ws : List I} {cuts : I → Cut (LegTwist I P S L)}
    (hi : i ∉ ws) (hc : ∀ j ∈ ws, j ≠ i → i ∉ (cuts j).val.live 0) :
    Away (ws.map cuts) i := by
  intro a ha
  obtain ⟨j,m,rfl⟩ := List.mem_map.mp ha
  exact hc j m (ne_of_mem_of_not_mem m hi)

lemma focus_list {ws : List I} {cuts : I → Cut (LegTwist I P S L)}
    (hn : ws.Nodup) (hi : i ∈ ws) (hc : ∀ j ∈ ws, j ≠ i → i ∉ (cuts j).val.live 0) :
    Focus (ws.map cuts) i (cuts i) := by
  classical
  refine ⟨_,(List.perm_cons_erase hi).map cuts,
    away_list hn.not_mem_erase (fun _ m => hc _ (List.erase_subset m))⟩

lemma Between.subperm {I P S L : Type*}
    [AddCommGroup P] [PartialOrder P] [IsOrderedAddMonoid P]
    [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S] [SeamFlip S]
    [AddCommGroup L] [PartialOrder L] [IsOrderedAddMonoid L] [Apart S] [Nulls S]
    {x : LegTwist I P S L} {r i : I} {p : P} {l : L} {e : S}
    {ps qs : List (Cut (LegTwist I P S L))} {e' : S}
    (h : Between ps x r i p l e e') (t : qs.Subperm ps) :
    Between qs x r i p l e e' :=
  Corners.subperm h t

lemma Position.between_self (h : Position x r i p l e) (ha : Away ps i) :
    Between ps x r i p l e e :=
  (h.corners ha).mono (fun _ => Or.inl)

lemma Position.between (h : Position x r i p l e) (n : i ≠ r) (f : Focus ps i a)
    (hc : a.val = pair i r (e' - e)) :
    Between ps x r i p l e e' := by
  obtain ⟨_,perm,t⟩ := f
  apply Between.subperm _ perm.subperm
  have h' : Position (x - a.val) r i p l e' := hc ▸ (by simpa using h.sub_pair n (e' - e))
  exact (Corners.cons _).mpr ⟨(h.corners t).mono (fun _ => Or.inl),
    (h'.corners t).mono (fun _ => Or.inr)⟩

variable {dir : Dir} {margin : (I → L) → I → W} {U : Set I} {c fee g f : W}

lemma Position.leaf {I P S L : Type*} {W : Type}
    [AddCommGroup P] [PartialOrder P] [IsOrderedAddMonoid P]
    [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S] [SeamFlip S]
    [AddCommGroup L] [PartialOrder L] [IsOrderedAddMonoid L]
    [AddCommGroup W] [PartialOrder W] [IsOrderedAddMonoid W] [Mass P W] [Mass S W]
    [Apart S] [Nulls S] {x : LegTwist I P S L} {r i : I} {p : P} {l : L} {e : S} {dir : Dir}
    {margin : (I → L) → I → W} {U : Set I} {c fee g f : W}
    (h : Position x r i p l e)
    (hm : ∀ k : I → L, k i = l → margin k i = fee)
    (s : Stamp dir (i ∈ U) e (dir.wt (mass p) - fee + g) (c - f)) :
    Leaf dir margin U r i c g f x :=
  ⟨h.off,by rwa [budget,h.seam,neg_neg,h.pole,hm _ h.leg]⟩

lemma Between.leaf (h : Between ps x r i p l e e')
    (hm : ∀ k : I → L, k i = l → margin k i = fee)
    (s : Stamp dir (i ∈ U) e (dir.wt (mass p) - fee + g) (c - f))
    (s' : Stamp dir (i ∈ U) e' (dir.wt (mass p) - fee + g) (c - f)) :
    Corners ps x (Leaf dir margin U r i c g f) :=
  Corners.mono h fun _ m => m.elim (fun t => t.leaf hm s) (fun t => t.leaf hm s')

/-- Corner invariance of budgets when only seams change. -/
lemma budget_fixed {I P S L : Type*} {W : Type}
    [AddCommGroup P] [PartialOrder P] [IsOrderedAddMonoid P]
    [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S] [SeamFlip S]
    [AddCommGroup L] [PartialOrder L] [IsOrderedAddMonoid L]
    [AddCommGroup W] [PartialOrder W] [IsOrderedAddMonoid W] [Mass P W] [Mass S W]
    [Apart S] [Nulls S] {x : LegTwist I P S L} {ps : List (Cut (LegTwist I P S L))}
    {dir : Dir} {margin : (I → L) → I → W}
    (v : I)
    (hp : ∀ a ∈ ps, a.val.twist.pole v = 0) (hl : ∀ a ∈ ps, a.val.leg = 0) :
    Corners ps x (fun y => budget dir margin y v = budget dir margin x v) := by
  induction ps generalizing x with
  | nil => simp
  | cons a ps ih =>
    simp only [List.mem_cons, forall_eq_or_imp] at hp hl
    refine (Corners.cons a).mpr ⟨ih hp.2 hl.2,(ih hp.2 hl.2).mono (fun y e => ?_)⟩
    rw [e]
    simp [budget,hp.1,hl.1]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Invoice

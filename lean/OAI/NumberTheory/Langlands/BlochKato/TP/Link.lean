module

public import OAI.NumberTheory.Langlands.RankedBasic
public import OAI.NumberTheory.Langlands.LengthRanked

/-!
# A lattice link, not necessarily linking the tops
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP


/-- Partial isomorphism of ranked lattices, on no particular interval. -/
structure Link (A B : Type*) [Lattice A] [Lattice B] [Ranked A] [Ranked B] where
  rel : A → B → Prop
  pairSup {a a' b b'} : rel a b → rel a' b' → rel (a ⊔ a') (b ⊔ b')
  pairInf {a a' b b'} : rel a b → rel a' b' → rel (a ⊓ a') (b ⊓ b')
  rank_eq {a b} : rel a b → rk a = rk b

namespace Link

variable {A B C : Type*} [Lattice A] [Lattice B] [Lattice C] [Ranked A] [Ranked B] [Ranked C]
  (L : Link A B) (M : Link B C) {a a' : A} {b b' : B} {c : C}

/-- Identity. -/
def refl (A : Type*) [Lattice A] [Ranked A] : Link A A where
  rel := Eq
  pairSup := congrArg₂ _
  pairInf := congrArg₂ _
  rank_eq := congrArg _

/-- Swap. -/
def rev : Link B A where
  rel b a := L.rel a b
  pairSup := L.pairSup
  pairInf := L.pairInf
  rank_eq h := (L.rank_eq h).symm

/-- Composition. -/
def trans : Link A C where
  rel a c := ∃ b, L.rel a b ∧ M.rel b c
  pairSup := by
    rintro _ _ _ _ ⟨_,h,k⟩ ⟨_,h',k'⟩
    exact ⟨_, L.pairSup h h', M.pairSup k k'⟩
  pairInf := by
    rintro _ _ _ _ ⟨_,h,k⟩ ⟨_,h',k'⟩
    exact ⟨_, L.pairInf h h', M.pairInf k k'⟩
  rank_eq := by
    rintro _ _ ⟨_,h,k⟩
    exact (L.rank_eq h).trans (M.rank_eq k)

/-- Graph. -/
def graph (f : A → B) (hs : ∀ a a', f (a ⊔ a') = f a ⊔ f a')
    (hi : ∀ a a', f (a ⊓ a') = f a ⊓ f a')
    (hr : ∀ a, rk (f a) = rk a) : Link A B where
  rel a b := f a = b
  pairSup h h' := (hs ..).trans (congrArg₂ _ h h')
  pairInf h h' := (hi ..).trans (congrArg₂ _ h h')
  rank_eq h := (hr _).symm.trans (congrArg _ h)

namespace rel

variable {L M} (h : L.rel a b)
include h

lemma rev : L.rev.rel b a := h

lemma trans (k : M.rel b c) : (L.trans M).rel a c := ⟨_,h,k⟩

lemma sup : L.rel a' b' → L.rel (a ⊔ a') (b ⊔ b') := L.pairSup h

lemma inf : L.rel a' b' → L.rel (a ⊓ a') (b ⊓ b') := L.pairInf h

lemma rank : rk a = rk b := L.rank_eq h

variable (k : L.rel a' b')
include k

lemma gap_eq : gap a a' = gap b b' := congrArg₂ _ h.rank (h.inf k).rank

lemma le : a ≤ a' ↔ b ≤ b' :=
  gap_eq_zero.symm.trans ((iff_of_eq (congrArg (· = 0) (h.gap_eq k))).trans gap_eq_zero)

lemma eq : a = a' ↔ b = b' := by
  rw [le_antisymm_iff, h.le k, k.le h, le_antisymm_iff.symm]

end rel

variable {D : Ac} [Abel D] [Measured D] {X Y : D} (i : IsoA X Y)

/-- Link along an isomorphism. -/
def iso : Link (Sb X) (Sb Y) :=
  graph i.sub (map_sup _) (map_inf _) ((len D).sb_push_monic i.hom_monic)

/-- Pull back on right along an isomorphism. -/
def into (P : Link A (Sb Y)) (i : IsoA X Y) : Link A (Sb X) where
  rel a x := P.rel a (i.sub x)
  pairSup h k := by rw [map_sup]; exact h.sup k
  pairInf h k := by rw [map_inf]; exact h.inf k
  rank_eq h := h.rank.trans ((len D).sb_push_monic i.hom_monic _)

end Link


namespace Link

open Filter

variable {A B : Type*} [CompleteLattice A] [CompleteLattice B] [Ranked A] [Ranked B]
    (L : Link A B) {ι : Type*} {f : ι → A} {g : ι → B}
    (h : ∀ i, L.rel (f i) (g i))

include h

lemma finInf (ht : L.rel ⊤ ⊤) (s : Finset ι) : L.rel (s.inf f) (s.inf g) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using ht
  | insert i s _ ih => simpa using (h i).inf ih

/-- A linked pair transports the GLB property by approximation from above. -/
lemma transfer_lb [RankCC A] {a : A} {b : B}
    (hab : L.rel a b) (ht : L.rel ⊤ ⊤) (ha : a = ⨅ i, f i) :
    b = ⨅ i, g i := by
  refine eq_of_le_of_rk_ge (le_iInf fun i ↦ (hab.le (h i)).mp (ha.le.trans (iInf_le f i))) ?_
  rw [← hab.rank]
  let := Ranked.metricSpace A
  have := RankMetric.infConvergenceClass A
  have t : Tendsto (fun s : Finset ι ↦ s.inf f) atTop (nhds a) := by
    rw [ha, iInf_eq_iInf_finset, ← show (⨅ s : Finset ι, s.inf f) = _ from
      iInf_congr fun s ↦ Finset.inf_eq_iInf s f]
    exact tendsto_atTop_iInf (fun _ _ he ↦ Finset.le_inf fun _ hi ↦ Finset.inf_le (he hi))
  refine ge_of_tendsto ((continuous_rk.tendsto _).comp t) (.of_forall fun s ↦ ?_)
  rw [Function.comp_apply, (L.finInf h ht s).rank]
  exact rk_mono (Finset.le_inf fun _ _ ↦ iInf_le _ _)

end Link

end OAI.NumberTheory.Langlands.BlochKato.TP

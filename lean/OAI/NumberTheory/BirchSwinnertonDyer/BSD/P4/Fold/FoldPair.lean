module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fold.Parity
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Paired.Homotopy
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Paired.Tag
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fold.Step
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Entire.Entire
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Series

/-!
# Folding entire paired complexes

For a paired complex over entire series with integer lanes,
define its parity fold `foldPair` using parity products.

The hypothesis `LaneRapid` on coefficients of each perturbation
block suffices for existence, and gives strong estimates on the
folded coefficients too.
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory BSD.Bound BSD.P3.Paired BSD.P3.Vol

namespace BSD.P4.Fold
section

abbrev Offset.tag (t : Tag) : Offset where
  l := t.dst
  p := t.dst
  compat n := by cases t <;> simp
  translation := ⟨t.dst 0, by cases t <;> simp [add_assoc]⟩

variable {C : Type*} [Category C] {R : ℤ → C} {S : ZMod 2 → C}
  {π : Shuttle R S} {x y : Blocks R} {a b : Blocks S}

theorem Steps.get (h : Steps π x a) (t : Tag) :
    Step π π (.tag t) (x.get t) (a.get t) := by
  cases t
  · exact h.a
  · exact h.b
  · exact h.c
  · exact h.p

theorem Steps.of_get
    (h : ∀ t, Step π π (.tag t) (x.get t) (a.get t)) :
    Steps π x a :=
  ⟨h .a, h .b, h .c, h .p⟩

variable [Preadditive C]

theorem Steps.basic (π : Shuttle R S) : Steps π (.basic R) (.basic S) :=
  ⟨.zero .., .zero .., .zero .., .id _⟩

end

noncomputable section

variable {P : Probe} [P.Saturated] {𝕜 : Type} [RCLike 𝕜]

variable (X : ℤ → Entire (Ban 𝕜 P))

abbrev baseSeq : ℤ → Ban 𝕜 P := fun n => (X n).base

abbrev parityE : ZMod 2 → Entire (Ban 𝕜 P) :=
  fun i => Entire.of (parity (baseSeq X) i)

def eπ : Shuttle X (parityE X) :=
  fun _ _ h => Entire.const (Tame.of_ocost_zero (ocost_pπ (baseSeq X) _ _ h))

theorem joint_eπ : Joint (eπ X) := by
  intro i W a b h
  apply Entire.ext
  funext r
  refine joint_pπ (baseSeq X) i (fun n e => ?_)
  have h' := congrFun (congrArg Entire.Hom.series (h n e)) r
  simpa only [eπ,Entire.comp_series,Entire.const_series,Formal.comp_const_apply] using h'

theorem eval_eπ (z : 𝕜) :
    Shuttle.map (Entire.eval z) (eπ X) = pπ (baseSeq X) :=
  funext fun _ => funext fun _ => funext fun _ => Entire.eval_const ..

variable {X} {Y : ℤ → Entire (Ban 𝕜 P)} {k : Offset}
  {f : ∀ n, X n ⟶ Y (k.l n)} {g : ∀ i, parityE X i ⟶ parityE Y (k.p i)}

theorem Step.coeff (h : Step (eπ X) (eπ Y) k f g) (r : ℕ) :
    Rolls k (fun n => (f n).series r) (fun i => (g i).series r) := by
  constructor
  intro n i e
  have h' := congrFun (congrArg Entire.Hom.series (h.comm n i e)) r
  simpa only [eπ,Entire.comp_series,Entire.const_series,Formal.comp_const_apply,
    Formal.const_comp_apply] using h'

theorem Step.of_coeff (h : ∀ r, Rolls k (fun n => (f n).series r)
    (fun i => (g i).series r)) :
    Step (eπ X) (eπ Y) k f g := by
  constructor
  intro n i e
  apply Entire.ext
  funext r
  simp only [eπ,Entire.comp_series,Entire.const_series,Formal.comp_const_apply,
    Formal.const_comp_apply]
  exact (h r).comm _ _ e

theorem Step.eval (h : Step (eπ X) (eπ Y) k f g) (z : 𝕜) :
    Rolls k (fun n => (Entire.eval z).map (f n)) (fun i => (Entire.eval z).map (g i)) := by
  have h' := h.map (Entire.eval z)
  rw [eval_eπ,eval_eπ] at h'
  exact h'

section

variable [ShrinkRank (Ban 𝕜 P)]

/-- Rapid lane coefficient estimates for an entire series. -/
def LaneEntire (D : DeckPile (baseSeq Y)) (k : Offset) (f : ∀ n, X n ⟶ Y (k.l n)) : Prop :=
  ∀ c : ℝ, LaneStrong (fun j : ℕ => ell j) (fun j => -(c*j)) D k
    (fun p => (f p.1).series p.2)

namespace LaneEntire

variable {D : DeckPile (baseSeq Y)}

theorem strong (h : LaneEntire D k f) (n : ℤ) :
    StrongEntire (D.deck (k.l n)) (f n).series :=
  fun c => (h c).lane n

theorem fold_strong (h : LaneEntire D k f) (hg : Step (eπ X) (eπ Y) k f g) (i : ZMod 2) :
    StrongEntire (D.folded (k.p i)) (g i).series :=
  fun c => (h c).strong_fold (X := baseSeq X)
    (Y := baseSeq Y)
    (f := fun j n => (f n).series j) (g := fun j i => (g i).series j) hg.coeff i

theorem exists_fold (k : Offset) {f : ∀ n, X n ⟶ Y (k.l n)}
    (h : LaneEntire D k f) : ∃ g, Step (eπ X) (eπ Y) k f g := by
  let c j n := (f n).series j
  let a i : Series (parity (baseSeq X) i) (parity (baseSeq Y) (k.p i)) := fun j => roll k (c j) i
  have ha i : StrongEntire (D.folded (k.p i)) (a i) :=
    fun r => (h r).strong_roll (X := baseSeq X) (Y := baseSeq Y) c i
  exact ⟨fun i => ⟨a i, (ha i).isEntire⟩,
    Step.of_coeff (fun r => (h 0).canRoll (X := baseSeq X) (Y := baseSeq Y) c r)⟩

end LaneEntire

end

variable (Q : Pair (Entire (Ban 𝕜 P)) ℤ)

open Classical in
def foldBlocks : Blocks (parityE Q.R) :=
  if h : ∃ y, Steps (eπ Q.R) Q.blocks y then h.choose else .basic _

/-- Fold the lanes of an entire paired complex.
If this is not possible return the basic pairing.
See `LaneRapid.steps` and `LaneRapid.steps_eval`.
-/
@[instance_reducible]
def foldPair : Pair (Entire (Ban 𝕜 P)) (ZMod 2) where
  R := parityE Q.R
  blocks := foldBlocks Q
  isDiff := by
    rw [foldBlocks]
    split
    next h => exact h.choose_spec.isDiff (joint_eπ _) Q.isDiff
    next => exact Blocks.basic_isDiff _

@[simp] theorem foldPair_R : (foldPair Q).R = parityE Q.R := rfl

theorem steps_of_exists (h : ∃ y, Steps (eπ Q.R) Q.blocks y) :
    Steps (eπ Q.R) Q.blocks (foldPair Q).blocks := by
  change Steps _ _ (foldBlocks Q)
  rw [foldBlocks,_root_.dite_eq_left h]
  exact h.choose_spec

variable [ShrinkRank (Ban 𝕜 P)]

/-- Lane coefficient hypothesis for an entire paired complex. -/
def LaneRapid (D : DeckPile (baseSeq Q.R)) : Prop :=
  ∀ t, LaneEntire D (.tag t) ((Q.blocks - Blocks.basic _).get t)

namespace LaneRapid

variable {Q} {D : DeckPile (baseSeq Q.R)}

theorem steps (h : LaneRapid Q D) :
    Steps (eπ Q.R) Q.blocks (foldPair Q).blocks := by
  choose g hg using fun t => (h t).exists_fold (.tag t)
  have a : Steps (eπ Q.R) (Q.blocks - Blocks.basic _) (Blocks.of g) := by
    apply Steps.of_get
    intro t
    rw [show (Blocks.of g).get t = g t from funext (fun i => Blocks.of_apply ..)]
    exact hg t
  have b := a.add (.basic _)
  rw [sub_add_cancel] at b
  exact steps_of_exists Q ⟨_,b⟩

end LaneRapid

omit [ShrinkRank (Ban 𝕜 P)] in
theorem Steps.eval {Q : Pair (Entire (Ban 𝕜 P)) ℤ} (h : Steps (eπ Q.R) Q.blocks (foldPair Q).blocks) (z : 𝕜) :
    Steps (pπ (baseSeq Q.R))
      (Q.map (Entire.eval z)).blocks
      ((foldPair Q).map (Entire.eval z)).blocks := by
  have a := h.map (Entire.eval z)
  rw [eval_eπ] at a
  exact a

namespace LaneRapid

variable {Q} {D : DeckPile (baseSeq Q.R)}

theorem steps_eval (h : LaneRapid Q D) (z : 𝕜) :
    Steps (pπ (baseSeq Q.R))
      (Q.map (Entire.eval z)).blocks
      ((foldPair Q).map (Entire.eval z)).blocks :=
  h.steps.eval z

theorem pivot_eval (h : LaneRapid Q D) (z : 𝕜) :
    Rolls .id
      (fun n => (Entire.eval z).map (Q.blocks.p n))
      (fun i => (Entire.eval z).map ((foldPair Q).blocks.p i)) :=
  (h.steps_eval z).p

theorem fold_strong (h : LaneRapid Q D) (t : Tag) (i : ZMod 2) :
    StrongEntire (D.folded (t.dst i)) (((foldPair Q).blocks - Blocks.basic _).get t i).series :=
  (h t).fold_strong ((h.steps.sub (.basic _)).get t) i

end LaneRapid
end
end BSD.P4.Fold

end OAI.NumberTheory.BirchSwinnertonDyer

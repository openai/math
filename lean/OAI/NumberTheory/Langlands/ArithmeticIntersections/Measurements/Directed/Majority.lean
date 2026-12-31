module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.BatchDouble
import OAI.NumberTheory.Langlands.AcBasic
import Mathlib.Logic.Equiv.Fintype

/-!
# Power dominance via majority

Take any tensor T and a binary tag visible at one site. Write T₀,T₁ for
its two pieces. Then T ⊗ T (on doubled ports) is power dominated by
T₀ ⊗ T and T₁ ⊗ T, each piece chosen according to the majority in the
corresponding tag word. This simple observation will let a single
application of dominance give the needed coarse binary sum bound.
-/

public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed

open scoped Ac
open Tensor (Format)

variable {C : Ac.{0}} [Tensor C]

variable (A B : Ports C) {S L : Type}

lemma IsPiece.reindex_indicator (F : Format S L) (f g : L → Mor A.obj B.obj)
    (Q : Set L) (x : S) (hl : ∀ i j, F.eqAt x i j → i ∈ Q → j ∈ Q)
    (e : Equiv.Perm L) (he : ∀ i j y, F.eqAt y i j → F.eqAt y (e i) (e j))
    (a : Mor A.obj A.obj) (b : Mor B.obj B.obj)
    (ha : A.Wired a) (hb : B.Wired b)
    (h : ∀ i, e i ∈ Q → g (e i) = a ≫ₐ f i ≫ₐ b) :
    IsPiece A B F f (Q.indicator g) := by
  classical
  let r := fun i => if e i ∈ Q then some (e i) else none
  have hr : Erasure F F (fun _ => True) r := by
    constructor
    · intro i _ hi
      have hn : e i ∉ Q := by simpa [r] using hi
      exact ⟨x, fun j _ hij => ite_eq_right (mt (hl _ _ (he _ _ _ (F.eqAt_symm hij))) hn)⟩
    · intro i j _ _ k l hk hl
      simp [r] at hk hl
      rw [← hk.2, ← hl.2]
      exact he i j
  obtain ⟨u, hu, rfl⟩ := ha
  obtain ⟨v, hv, rfl⟩ := hb
  refine ⟨r, u, v, hr, hu, hv, ?_⟩
  rintro j
  obtain ⟨i, rfl⟩ := e.surjective j
  rw [eraseSum, finsum_eq_single _ i]
  · by_cases hi : e i ∈ Q <;> simp [hi, r, h]
  · intro j hne
    simp [r, hne]

private def flat {I : Type} : (I → L × L) ≃ (I ⊕ I → L) :=
  (Equiv.arrowProdEquivProdArrow ..).trans (Equiv.sumArrowEquivProdArrow ..).symm

private lemma majority {I : Type} [Fintype I] (w : I ⊕ I → Bool) :
    ∃ b, ∃ e : Equiv.Perm (I ⊕ I), ∀ i, w (e (.inl i)) = b := by
  obtain ⟨b, hb⟩ : ∃ b, Fintype.card I ≤ Fintype.card {i // w i = b} := by
    by_cases h : Fintype.card I ≤ Fintype.card {i // w i = true}
    · exact ⟨_, h⟩
    · refine ⟨false, ?_⟩
      have k := Fintype.card_subtype_compl (fun i => w i = true)
      simp at k
      omega
  obtain ⟨j⟩ := Function.Embedding.nonempty_of_card_le hb
  obtain ⟨e, he⟩ := Equiv.Perm.exists_extending_pair Sum.inl (fun i => (j i).val)
    Sum.inl_injective (Subtype.val_injective.comp j.injective)
  exact ⟨b, e, fun i => (congrArg w (he i)).trans (j i).property⟩

private abbrev db (f g : L → Mor A.obj B.obj) (i : L × L) :=
  duo A B (f i.1) (g i.2)

private abbrev pw (s : Shape) (f g : L → Mor A.obj B.obj) :=
  powEntries A.double B.double s (db A B f g)

variable (F : Format S L) (T : L → Mor A.obj B.obj)
    (tag : L → Bool) (x : S)

private lemma majority_piece (h : ∀ i j, F.eqAt x i j → tag i = tag j)
    (s : Shape) (w : s.pos ⊕ s.pos → Bool) (b : Bool)
    (e : Equiv.Perm (s.pos ⊕ s.pos)) (he : ∀ k, w (e (.inl k)) = b)
    (g : L → Mor A.obj B.obj) (hg : ∀ i, tag i = b → g i = T i) :
    IsPiece (A.double.pow s) (B.double.pow s) (.pi fun _ => F.prod F)
      (pw A B s g T) ({i | tag ∘ flat i = w}.indicator (pw A B s T T)) := by
  let f : Equiv.Perm (s.pos → L × L) :=
    flat.trans ((Equiv.arrowCongr e (Equiv.refl _)).trans flat.symm)
  have hf (i) : flat (f i) = flat i ∘ e.symm :=
    flat.apply_symm_apply _
  let G := Format.pi fun _ : s.pos => F.prod F
  have key (y i j) : G.eqAt y i j ↔ ∀ k, F.eqAt y (flat i k) (flat j k) := by
    constructor
    · rintro ij (k | k)
      · exact (ij k).1
      · exact (ij k).2
    · exact fun hh k => ⟨hh (.inl k), hh (.inr k)⟩
  refine IsPiece.reindex_indicator _ _ G _ _ _ x ?_ f ?_ _ _
    (A.doublePermutation_wired (s := s) e.symm).1
    (B.doublePermutation_wired (s := s) e.symm).2 ?_
  · intro i j hij (hi : tag ∘ flat i = w)
    exact (show tag ∘ flat i = tag ∘ flat j from
      funext fun k => h _ _ ((key ..).mp hij k)).symm.trans hi
  · intro i j y hij
    rw [key, hf, hf]
    exact fun k => (key ..).mp hij _
  · intro i (hi : tag ∘ flat (f i) = w)
    have hb (k) : tag (i k).1 = b := by
      rw [hf] at hi
      have u := congrFun hi (e (.inl k))
      rw [Function.comp_apply, Function.comp_apply, e.symm_apply_apply, he] at u
      exact u
    have eq : pw A B s g T i = pw A B s T T i := by
      refine congrArg (batch _ _ _) (funext fun k => ?_)
      rw [db, db, hg _ (hb k)]
    rw [eq]
    change batch _ _ s (fun k =>
      duo A B (T (flat (f i) (.inl k))) (T (flat (f i) (.inr k)))) = _
    rw [hf]
    exact batch_duo_permute A B s e.symm (T ∘ flat i)

/-- Majority dominance. Tag at any one site suffices. -/
theorem powerDominated_duo
    (h : ∀ i j, F.eqAt x i j → tag i = tag j)
    (g : Bool → L → Mor A.obj B.obj)
    (hg : ∀ b i, tag i = b → g b i = T i) :
    PowerDominated A.double B.double (F.prod F)
      (fun i => duo A B (g false i.1) (T i.2))
      (fun i => duo A B (g true i.1) (T i.2))
      (fun i => duo A B (T i.1) (T i.2)) := by
  intro s _
  let W := s.pos ⊕ s.pos → Bool
  choose b e he using fun w : W => majority w
  let p := fun w : W => b w = false
  let t := fun w : W => {i | tag ∘ flat i = w}.indicator (pw A B s T T)
  have card (q : W → Prop) : Nat.card (Subtype q) ≤ 4 ^ Nat.card s.pos := by
    refine (Nat.card_le_card_of_injective _ Subtype.val_injective).trans ?_
    classical
    simp [Nat.card_eq_fintype_card, W, pow_add, ← mul_pow]
  have piece (w : W) (c) (hw : b w = c) :=
    majority_piece A B F T tag x h s w c (e w) (fun i => (he w i).trans hw) (g c) (hg c)
  refine ⟨∑ᶠ w : Subtype p, t w, ∑ᶠ w : {w // ¬ p w}, t w,
    ⟨_, inferInstance, card p, _, rfl, fun w => piece _ _ w.property⟩,
    ⟨_, inferInstance, card (fun w => ¬ p w), _, rfl, fun w => piece _ _ ?_⟩, ?_⟩
  · simpa [p] using w.property
  · classical
    rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype,
      Fintype.sum_subtype_add_sum_subtype p t]
    funext i
    rw [Finset.sum_apply, Fintype.sum_eq_single (tag ∘ flat i)]
    · exact (Set.indicator_of_mem (show i ∈ {j | tag ∘ flat j = tag ∘ flat i} from rfl) _).symm
    · intro w hw
      exact Set.indicator_of_notMem (show i ∉ {j | tag ∘ flat j = w} from Ne.symm hw) _

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed

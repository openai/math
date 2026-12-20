module
public import OAI.NumberTheory.HeckeWeil.T.Core.Book

/-!
# Sparse view values

Sparse tensors are priced via expansion onto a layout. Invariance under
sitewise matching (including zero padding/reindexing and pushing along
a map preserving site information on support).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.T

open OAI.NumberTheory.Transcendence Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis (View)
open scoped Classical

variable {E K X Y Z : Type} [NormedAddCommGroup E] [Field K]
variable {C : Tariff K} {p : Book E K}
variable [Finite X] [Finite Y] [Finite Z]

namespace Rules

variable (h : Rules C p)
include h

private lemma match_le {L : Layout E X} {M : Layout E Y} {f : Z → X} {g : Z → Y}
    {T : Z → K} (r : ∀ i, T i ≠ 0 → ∀ j, T j ≠ 0 → ∀ a,
      L.rel a (f i) (f j) ↔ M.rel a (g i) (g j)) :
    p.val M (View.push g T) ≤ p.val L (View.push f T) := by
  let := Fintype.ofFinite X
  let := Fintype.ofFinite Z
  obtain ⟨A, hA, ha, e⟩ := match_local f g (Function.support T) r C
  have hm : View.push g T = mv A (View.push f T) := by
    ext y
    rw [View.push_apply, mv_apply, Finset.sum_congr rfl (fun x _ => mul_comm (A y x) _),
      View.sum_push_mul]
    refine Finset.sum_congr rfl fun z _ => ?_
    by_cases h0 : T z = 0
    · simp [h0]
    · simp [e z h0]
  rw [hm]
  exact h.mono_mv hA ha _

lemma val_match {L : Layout E X} {M : Layout E Y} {f : Z → X} {g : Z → Y}
    {T : Z → K} (r : ∀ i, T i ≠ 0 → ∀ j, T j ≠ 0 → ∀ a,
      L.rel a (f i) (f j) ↔ M.rel a (g i) (g j)) :
    p.val L (View.push f T) = p.val M (View.push g T) :=
  le_antisymm (h.match_le fun i hi j hj a => (r i hi j hj a).symm) (h.match_le r)

lemma vval_encode (f : X → Y) {V : View E X} {M : Layout E Y}
    (r : ∀ a x y, V.rel a x y ↔ M.rel a (f x) (f y)) (T) :
    p.vval V T = p.val M (View.push f T) :=
  h.val_match fun _ _ _ _ _ => (V.rel_layout_encode ..).trans (r ..)

lemma vval_view (L : Layout E X) (T) : p.vval L.view T = p.val L T := by
  rw [h.vval_encode (M := L) id (fun _ _ _ => Iff.rfl), View.push_id]

lemma vval_push {V : View E X} {W : View E Y} {f : X → Y} {T : X → K}
    (r : ∀ x, T x ≠ 0 → ∀ y, T y ≠ 0 → ∀ a, V.rel a x y ↔ W.rel a (f x) (f y)) :
    p.vval V T = p.vval W (View.push f T) := by
  unfold Book.vval View.expand
  rw [View.push_push]
  exact h.val_match fun x hx y hy a => by
    simp only [Function.comp_apply, View.rel_layout_encode, r x hx y hy]

lemma vval_comap (W : View E Y) (f : X → Y) (T) :
    p.vval (W.comap f) T = p.vval W (View.push f T) :=
  h.vval_push fun _ _ _ _ _ => Iff.rfl

lemma vval_congr {V W : View E X} {T : X → K}
    (r : ∀ x, T x ≠ 0 → ∀ y, T y ≠ 0 → ∀ a, V.rel a x y ↔ W.rel a x y) :
    p.vval V T = p.vval W T := by
  rw [h.vval_push (W := W) (f := id) r, View.push_id]

lemma vval_embed {V : View E X} {W : View E Y} {T : X → K} {U : Y → K}
    (f : X → Y) (hf : Function.Injective f)
    (r : ∀ x, T x ≠ 0 → ∀ y, T y ≠ 0 → ∀ a, V.rel a x y ↔ W.rel a (f x) (f y))
    (hm : ∀ x, T x = U (f x)) (hc : ∀ y, U y ≠ 0 → ∃ x, f x = y) :
    p.vval V T = p.vval W U := by
  rw [h.vval_push r]
  congr 1; ext y
  by_cases he : y ∈ Set.range f
  · obtain ⟨x, rfl⟩ := he
    rw [View.push_injective _ hf, hm]
  · rw [View.push_of_notMem _ _ he]
    exact (by_contra fun hn => he (hc y (Ne.symm hn)))

lemma vval_iso {V : View E X} {W : View E Y} {T : X → K} {U : Y → K}
    (f : X ≃ Y)
    (r : ∀ a x y, V.rel a x y ↔ W.rel a (f x) (f y))
    (hm : ∀ x, T x = U (f x)) :
    p.vval V T = p.vval W U :=
  h.vval_embed f f.injective (fun _ _ _ _ _ => r ..) hm fun y _ => f.surjective y

lemma val_iso {L : Layout E X} {M : Layout E Y} {T : X → K} {U : Y → K}
    (f : X ≃ Y)
    (r : ∀ a x y, L.rel a x y ↔ M.rel a (f x) (f y))
    (hm : ∀ x, T x = U (f x)) :
    p.val L T = p.val M U := by
  rw [← h.vval_view, ← h.vval_view]
  exact h.vval_iso f r hm

lemma vval_tmul (V : View E X) (W : View E Y) (T U) :
    p.vval (V.prod W) (tmul T U) = p.vval V T + p.vval W U := by
  rw [h.vval_encode (M := V.layout.prod W.layout) (Prod.map V.encode W.encode),
    View.push_tmul, h.val_tmul]
  · rfl
  · simp

lemma vval_smul (V : View E X) (a) (T) :
    p.vval V (a • T) = C.scalar a + p.vval V T := by
  rw [Book.vval, View.expand_smul, h.val_smul]; rfl

lemma vval_zero (V : View E X) : p.vval V 0 = ⊥ := by
  rw [Book.vval, View.expand_zero, h.val_zero]

lemma vval_eq_bot {V : View E X} (hv : V.Separates) {T} : p.vval V T = ⊥ ↔ T = 0 := by
  rw [Book.vval, h.val_eq_bot, hv.expand_eq_zero]

lemma vval_ne {V : View E X} (hv : V.Separates) {T} (hT : T ≠ 0) : p.vval V T ≠ ⊥ :=
  mt (h.vval_eq_bot hv).mp hT

lemma vval_map {F : Type} (f : F → E) (V : View F X) (T) :
    p.vval (V.map f) T = (p.map f).vval V T :=
  h.vval_encode (M := V.layout.map f) V.encode (by simp) T

lemma vval_subsingleton [Unique X] (V : View E X) (T) :
    p.vval V T = C.scalar (T default) := by
  have vs : V.Separates := fun _ _ _ => Subsingleton.elim ..
  have hu : p.vval V 1 = 0 := by
    have hm := h.vval_tmul V V 1 1
    have he : p.vval (V.prod V) (tmul (1 : X → K) 1) = p.vval V 1 := by
      apply h.vval_iso (Equiv.prodUnique _ _)
      · intro a x y; rw [Subsingleton.elim x y]; exact iff_of_true (View.refl ..) (View.refl ..)
      · simp
    rw [he] at hm
    exact (WithBot.add_left_inj (h.vval_ne vs one_ne_zero)).mp (hm.symm.trans (add_zero _).symm)
  have ht : T default • (1 : X → K) = T := by ext x; simp [Unique.eq_default x]
  calc
    _ = p.vval V (T default • 1) := by rw [ht]
    _ = _ := by rw [h.vval_smul, hu, add_zero]

lemma vval_single [DecidableEq X] (V : View E X) (x : X) (a : K) :
    p.vval V (Pi.single x a) = C.scalar a := by
  symm
  rw [← h.vval_subsingleton (⊥ : View E Unit) (fun _ => a)]
  refine h.vval_embed (fun _ => x) (fun _ _ _ => rfl) (by simp) (by simp) ?_
  intro y hy
  simp only [Pi.single_apply] at hy
  split at hy
  · exact ⟨(), by symm; assumption⟩
  · contradiction

lemma val_single [DecidableEq X] (L : Layout E X) (x : X) (a : K) :
    p.val L (Pi.single x a) = C.scalar a := by
  rw [← h.vval_view, h.vval_single]

end Rules

end OAI.NumberTheory.HeckeWeil.T

module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Marker.Ops
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Rank
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.End
import OAI.NumberTheory.BirchSwinnertonDyer.DirectSum
public import Mathlib.Algebra.Module.BigOperators

/-!
# Joint column rank
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits


namespace BSD.P3.Adj

open SharedCat
attribute [local instance] Abelian.hasFiniteBiproducts
attribute [-simp] End.one_def End.mul_def

variable {C : Type*} [Category* C] [Abelian C] [Length C] {X Y Z W T : C}

private lemma leakage (f : X ⟶ Y) (g : X ⟶ Z) :
    rk f ≤ rk g + rk (kernel.ι g ≫ f) := by
  have h := rk_add_rk_le_rk_comp_add_len (kernel.ι g) f
  rw [rk_of_mono, len_kernel] at h
  linarith

private lemma test {f : X ⟶ Y} {g : X ⟶ Z}
    (h : ∀ {T} (t : T ⟶ X), t ≫ g = 0 → t ≫ f = 0) : rk f ≤ rk g :=
  (leakage f g).trans (by rw [h _ (kernel.condition g), rk_zero, add_zero])

variable {ι κ : Type} [Finite ι] [Finite κ]

/-- Rank of a column of operations. -/
def col (f : ι → (X ⟶ Y)) : ℝ :=
  rk (Pi.lift f)

omit [Length C] in
private lemma check (t : T ⟶ X) (f : ι → (X ⟶ Y)) :
    t ≫ Pi.lift f = 0 ↔ ∀ i, t ≫ f i = 0 := by
  constructor
  · intro h i; rw [← Pi.lift_comp_π f i, ← Category.assoc, h, zero_comp]
  · exact fun h => Pi.hom_ext _ _ fun i => by rw [Category.assoc, Pi.lift_comp_π, h, zero_comp]

lemma col_test {f : ι → (X ⟶ Y)} {g : κ → (X ⟶ Z)}
    (h : ∀ {T} (t : T ⟶ X), (∀ i, t ≫ g i = 0) → ∀ i, t ≫ f i = 0) :
    col f ≤ col g := by
  refine test fun t => ?_
  rw [check, check]
  exact h t

lemma col_pre (f : ι → (X ⟶ Y)) (t : T ⟶ X) :
    col (fun i => t ≫ f i) = rk (t ≫ Pi.lift f) := by
  unfold col
  congr 1
  exact Pi.hom_ext _ _ fun i => by rw [Pi.lift_comp_π, Category.assoc, Pi.lift_comp_π]

lemma col_pre_le (f : ι → (X ⟶ Y)) (t : T ⟶ X) :
    col (fun i => t ≫ f i) ≤ col f := by
  rw [col_pre]
  exact rk_comp_le_right ..

lemma col_rk (f : ι → (X ⟶ Y)) (i : ι) : rk (f i) ≤ col f :=
  test fun _ e => (check ..).mp e i

lemma col_const [Nonempty ι] (f : X ⟶ Y) : col (fun _ : ι => f) = rk f :=
  le_antisymm (test fun _ e => (check ..).mpr fun _ => e)
    (col_rk (fun _ => f) (Classical.ofNonempty : ι))

variable {α : Type} [Fintype α]

lemma col_upper {f : ι → (X ⟶ Y)} (g : α → (X ⟶ Z))
    (h : ∀ {T} (t : T ⟶ X), (∀ i, t ≫ g i = 0) → ∀ i, t ≫ f i = 0) :
    col f ≤ ∑ i, rk (g i) := by
  rw [← rk_biproduct_map]
  let D := biproduct.lift (fun _ : α => 𝟙 X)
  apply le_trans _ (rk_comp_le_right D _)
  refine test fun t ht => (check ..).mpr (h t fun i => ?_)
  simpa [D] using congrArg (· ≫ biproduct.π _ i) ht

lemma col_upper_self (f : α → (X ⟶ Y)) :
    col f ≤ ∑ i, rk (f i) :=
  col_upper f fun _ => id

lemma col_cover {f : ι → (X ⟶ Y)} (g : α → κ → (X ⟶ Z))
    (h : ∀ {T} (t : T ⟶ X), (∀ i j, t ≫ g i j = 0) → ∀ i, t ≫ f i = 0) :
    col f ≤ ∑ i, col (g i) :=
  col_upper (fun i => Pi.lift (g i)) fun t ht => h t fun i => (check ..).mp (ht i)

/-- Obstruction to factoring through a test. -/
lemma col_error (f : ι → (X ⟶ Y)) (g : κ → (X ⟶ Z)) {b : ℝ}
    (h : ∀ {T} (t : T ⟶ X), (∀ i, t ≫ g i = 0) → col (fun i => t ≫ f i) ≤ b) :
    col f ≤ col g + b := by
  apply (leakage _ (Pi.lift g)).trans
  rw [← col_pre f]
  exact add_le_add le_rfl (h _ ((check ..).mp (kernel.condition _)))

variable {β : Type} [Finite β]

lemma col_error_many (f : α × ι → (X ⟶ Y)) (g : β → (X ⟶ Z)) {b : ℝ}
    (h : ∀ {T} (t : T ⟶ X), (∀ i, t ≫ g i = 0) →
      ∀ i, col (fun j => t ≫ f (i,j)) ≤ b) :
    col f ≤ col g + Fintype.card α * b := by
  refine col_error _ _ fun t ht => ?_
  refine (col_cover (fun i j => t ≫ f (i,j)) (fun _ hk q => hk q.1 q.2)).trans ?_
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => h t ht i)

lemma col_spill {D E : C} (f : ι → (X ⟶ Y)) (g : α → (X ⟶ Z))
    (p : D ⟶ X) [Epi p] (q : E ⟶ W) (m : α → (D ⟶ E))
    (h : ∀ (U) (u : U ⟶ D),
      (∀ i, u ≫ m i ≫ q = 0 ↔ u ≫ p ≫ g i = 0) ∧
      ((∀ i, u ≫ m i = 0) → ∀ i, u ≫ p ≫ f i = 0))
    (t : T ⟶ X) (ht : ∀ i, t ≫ g i = 0) :
    col (fun i => t ≫ f i) ≤ Fintype.card α * len (kernel q) := by
  let r := pullback.fst t p
  let s := pullback.snd t p
  have e : r ≫ t = s ≫ p := pullback.condition
  rw [← show col (fun i => r ≫ t ≫ f i) = col (fun i => t ≫ f i) by
    rw [col_pre (fun i => t ≫ f i), rk_epi_comp]; rfl]
  apply le_trans (col_upper (fun i => s ≫ m i) ?_)
  · rw [← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
    refine Finset.sum_le_sum fun i _ => ?_
    apply (rk_le_rk_comp_add_len_kernel _ q).trans
    rw [Category.assoc, ((h _ s).1 i).mpr, rk_zero, zero_add]
    rw [← Category.assoc, ← e, Category.assoc, ht, comp_zero]
  · intro U u hu i
    rw [← Category.assoc r t, e, Category.assoc, ← Category.assoc]
    exact (h _ _).2 (fun i => by rw [Category.assoc, hu]) i

/-- Joint spill, using the same forcing claim on each entry in a family of
operations. -/
lemma col_batch {γ : Type} [Fintype γ] {D E : C} (f : ι → (X ⟶ Y)) (g : α → (X ⟶ Z))
    (p : D ⟶ X) [Epi p] (q : E ⟶ W) (m : α → (D ⟶ E))
    (h : ∀ (U) (u : U ⟶ D),
      (∀ i, u ≫ m i ≫ q = 0 ↔ u ≫ p ≫ g i = 0) ∧
      ((∀ i, u ≫ m i = 0) → ∀ i, u ≫ p ≫ f i = 0))
    (b : γ → (T ⟶ X)) :
    col (fun x : γ × ι => b x.1 ≫ f x.2) ≤
      col (fun x : γ × α => b x.1 ≫ g x.2) +
        Fintype.card γ * (Fintype.card α * len (kernel q)) := by
  refine col_error_many _ _ (fun t ht i => ?_)
  simpa only [Category.assoc] using col_spill f g p q m h (t ≫ b i)
    (fun j => by rw [Category.assoc]; exact ht (i,j))

/-- Many outputs recovered by one family, via columns feeding one input. -/
lemma col_recover (f : α → ι → (X ⟶ Y)) (g : κ → (Z ⟶ W)) (m : α → (X ⟶ Z))
    (h : ∀ {T} (u : α → (T ⟶ X)), (∀ j, ∑ i, u i ≫ m i ≫ g j = 0) →
      ∀ i k, u i ≫ f i k = 0) :
    ∑ i, col (f i) ≤ col g := by
  unfold col
  rw [← rk_biproduct_map]
  let P : α → C := fun _ => X
  let a : ⨁ P ⟶ Z := ∑ i, biproduct.π P i ≫ m i
  apply le_trans _ (rk_comp_le_right a _)
  refine test fun {T} t ht => ?_
  rw [← Category.assoc, check] at ht
  have d := h (fun i => t ≫ biproduct.π P i) (by
    simpa [a, Preadditive.comp_sum, Preadditive.sum_comp] using ht)
  apply biproduct.hom_ext
  intro i
  rw [zero_comp, Category.assoc, biproduct.map_π, ← Category.assoc]
  exact (check ..).mpr (d i)

def wt (f : ι → End X) : ℝ := col (fun i => End.coeHom (f i))

lemma wt_nonneg (f : ι → End X) : 0 ≤ wt f :=
  rk_nonneg _

lemma wt_test {f : ι → End X} {g : κ → End X}
    (h : ∀ {T} (t : T ⟶ X), (∀ i, g i • t = 0) → ∀ i, f i • t = 0) :
    wt f ≤ wt g :=
  col_test h

lemma wt_mul_right (f : ι → End X) (c : End X) :
    wt (fun i => f i * c) ≤ wt f :=
  col_pre_le _ _

lemma wt_mul_left (f : ι → End X) (c : End X) :
    wt (fun i => c * f i) ≤ wt f :=
  wt_test (fun _ h i => by rw [mul_smul,h,smul_zero])

lemma wt_const [Nonempty ι] (f : End X) : wt (fun _ : ι => f) = rk (End.coeHom f) :=
  col_const _

lemma wt_recover (f : α → ι → End X) (g : κ → End X) (m : α → End X)
    (h : ∀ {T} (u : α → (T ⟶ X)), (∀ j, g j • ∑ i, m i • u i = 0) →
      ∀ i k, f i k • u i = 0) :
    ∑ i, wt (f i) ≤ wt g :=
  col_recover _ _ (fun i => End.coeHom (m i))
    (fun u hu => h u (fun j => by
      simp_rw [Finset.smul_sum, ← mul_smul]; exact hu j))

lemma wt_groups (g : ι × α → End X) :
    wt g ≤ ∑ k, wt (fun i => g (i,k)) :=
  col_cover _ fun _ h _ => h _ _

lemma wt_tiles (g : κ → End X) (e : α → End X)
    (ortho : Pairwise fun i j => e i * e j = 0)
    (total : ∑ i, e i = 1) (comm : ∀ i j, Commute (e i) (g j)) :
    ∑ i, wt (fun j => e i * g j) = wt g := by
  classical
  have idem (i) : e i * e i = e i := calc
    _ = ∑ j, e j * e i := (Fintype.sum_eq_single i (fun _ h => ortho h)).symm
    _ = _ := by rw [← Finset.sum_mul,total,one_mul]
  apply le_antisymm
  · apply wt_recover _ _ e
    intro T u hu i k
    have := congrArg (e i • ·) (hu k)
    rw [smul_zero, ← mul_smul, (comm i k).eq, Finset.smul_sum,
      Fintype.sum_eq_single i] at this
    · rwa [← mul_smul, mul_assoc, idem, ← (comm i k).eq] at this
    · intro j hj; rw [← mul_smul, mul_assoc, ortho (Ne.symm hj), mul_zero, zero_smul]
  · refine col_cover _ fun t ht j => ?_
    change g j • t = 0
    rw [← one_mul (g j), ← total, Finset.sum_mul, Finset.sum_smul]
    exact Finset.sum_eq_zero fun i _ => ht i j

lemma wt_swap (g : κ → End X) (a : End X) (h : ∀ j, Commute (g j) a) :
    wt (fun j => a * g j) = wt (fun j => g j * a) :=
  congrArg wt (funext fun j => (h j).symm.eq)

/-- Same range conditions translate to column-weight equality when other
factor commutes. -/
lemma wt_range (g : κ → End X) {a b : End X} (ab : a*b=b) (ba : b*a=a)
    (ca : ∀ j, Commute (g j) a) (cb : ∀ j, Commute (g j) b) :
    wt (fun j => a * g j) = wt (fun j => b * g j) := by
  rw [wt_swap _ _ ca, wt_swap _ _ cb]
  apply le_antisymm
  · simpa only [mul_assoc, ba] using wt_mul_right (fun j => g j * b) a
  · simpa only [mul_assoc, ab] using wt_mul_right (fun j => g j * a) b

lemma wt_kernel (g : κ → End X) {a b : End X} (ab : a*b=a) (ba : b*a=b) :
    wt (fun j => a * g j) = wt (fun j => b * g j) := by
  apply le_antisymm
  · simpa only [← mul_assoc, ab] using wt_mul_left (fun j => b * g j) a
  · simpa only [← mul_assoc, ba] using wt_mul_left (fun j => a * g j) b


open Marker

/-- The rows in a fresh orientation pay their exact relative depth against
*any* column commuting with those marker operations. -/
lemma wt_marker {K : Type*} [Zero K] [Inv K] {U : K → Prop} {v : K} (hv : U v)
    {O : Ops K (End X)} (h : O.Laws U) (o : Ori)
    (g : κ → End X)
    (comm : ∀ j b I, Commute (g j) (O.repl o b I))
    {n : ℕ} {d : ℝ} (hd : 0 ≤ d) (ha : n * d = o.aperture)
    (a : K) :
    wt g = n * wt (fun j => O.tay o a d * g j) := by
  have ct (b t j) : Commute (g j) (O.tay o b t) := comm ..
  have cp (I j) : Commute (g j) (O.proj o I) := by
    rw [h.proj_eq]; exact (ct ..).sub_right (ct ..)
  have uniform (b) : wt (fun j => O.tay o b d * g j) =
      wt (fun j => O.proj o (o.head d) * g j) :=
    wt_range g (h.tay_proj ..) (h.proj_tay ..) (ct b d) (cp _)
  let l (i : ℕ) := i * d
  have mono : Monotone l :=
    fun _ _ hij => mul_le_mul_of_nonneg_right (by exact_mod_cast hij) hd
  let I (i : ℕ) : NonemptyInterval ℝ := ⟨⟨l i,l (i+1)⟩,mono (Nat.le_succ _)⟩
  let e (i : Fin n) := O.proj o (I i.val)
  have he (i : Fin n) : wt (fun j => e i * g j) = wt (fun j => O.tay o a d * g j) := by
    rw [uniform a, ← uniform v]
    have hi : I i.val ≤ o.span := by
      refine ⟨?_,?_⟩
      · exact mul_nonneg (Nat.cast_nonneg _) hd
      · exact (mono i.isLt).trans (le_of_eq ha)
    have di : (I i.val).length = d := by
      change l _ - l _ = _
      simp [l, add_mul]
    rw [show e i = _ from (rfl : e i = O.proj o (I i.val)),
      wt_range g (h.proj_repl hi (.inr hv)) (h.repl_proj hi (.inr hv))
        (cp _) (fun j => comm ..),
      wt_kernel g (h.repl_tay hi (.inr hv)) (h.tay_repl hi (.inr hv)), di]
  rw [← wt_tiles g e _ _ (fun i j => (cp _ j).symm)]
  · simp [he]
  · intro i j hij
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with h'|h'
    · exact h.proj_mul_zero _ (mono h')
    · exact h.proj_mul_zero' _ (mono h')
  · simp only [e, h.proj_eq]
    rw [Fin.sum_univ_eq_sum_range (fun i => O.tay o 0 (l (i+1)) - O.tay o 0 (l i)),
      Finset.sum_range_sub (fun i => O.tay o 0 (l i))]
    rw [← h.proj_span o, h.proj_eq]
    rw [show l 0 = 0 by simp [l], show l n = _ from ha]
    rfl

end BSD.P3.Adj

end OAI.NumberTheory.BirchSwinnertonDyer

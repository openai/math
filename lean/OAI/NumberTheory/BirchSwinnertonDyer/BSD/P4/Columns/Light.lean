module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Columns.Fly

/-!
# Light families
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Columns
open P2 P3 Proxy Log _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound
open scoped _root_.Matrix

variable {R : Realization} [R.World]
variable {c d : ℝ} {f g : Melody R}

private lemma sum_mulShape {A : Type*} [AddCommMonoid A] {x y : Log.Shape}
    (v : (x*y : Log.Shape).carrier → A) : ∑ i, v i = ∑ i : x, ∑ j : y, v (i,j) :=
  Fintype.sum_prod_type (α₁ := x.carrier) (α₂ := y.carrier) v

private lemma sum_addShape {A : Type*} [AddCommMonoid A] {x y : Log.Shape}
    (v : (x+y : Log.Shape).carrier → A) :
    ∑ i, v i = ∑ i : x, v (Sum.inl i) + ∑ j : y, v (Sum.inr j) :=
  Fintype.sum_sum_type (α₁ := x.carrier) (α₂ := y.carrier) v

lemma Few.prodShape {x y : Trial → Log.Shape}
    (h : Few (fun t => Fintype.card (x t))) (k : Few (fun t => Fintype.card (y t))) :
    Few (fun t => Fintype.card ((x t * y t : Log.Shape).carrier)) :=
  (h.mul k).of_le (fun t => (Fintype.card_prod (x t).carrier (y t).carrier).le)

namespace Dictionary

variable (D : Dictionary c f) (E : Dictionary d g)

/-- Any sum of a subset of the entries. -/
def spans : Melody R :=
  fun t => {x | ∃ s : D.ι t → Bool, x = ∑ j, if s j then D.a t j else 0}

lemma zero (t) : 0 ∈ D.spans t := ⟨fun _ => false, by simp⟩

variable {I : Type} {b : Budget I} {t : I → Trial}

lemma cheap (h : Budgeted b t) {x : ∀ i, Notes R (t i)}
    (hx : ∀ i, x i ∈ D.spans (t i)) :
    Trade b (fun i => (t i).α c) x := by
  choose s he using hx
  rw [funext he]
  refine Trade.manyShape (D.few h) _ ?_
  apply Trade.cases (fun ij => s ij.1 ij.2)
  · exact (D.trade (h.comp (fun ij : {ij : (Σ i, D.ι (t i)) // s ij.1 ij.2} => ij.1.1)) (fun ij => ij.1.2)).congr
      (fun ij => (_root_.ite_eq_left ij.prop).symm)
  · exact Trade.zero.congr (fun ij => (_root_.ite_eq_right ij.prop).symm)

end Dictionary

open scoped Pointwise
namespace Light

lemma paid (h : Light c f) {t} {x} (hx : x ∈ f t) : Paid (t.α c) x := by
  obtain ⟨D⟩ := h
  obtain ⟨s,rfl⟩ := D.covers t x hx
  apply Paid.sum
  intro j _
  split
  · exact D.paid t j
  · exact .zero

lemma trade (h : Light c f)
    {I : Type} {b : Budget I} {t : I → Trial}
    (ht : Budgeted b t) {x : ∀ i, Notes R (t i)} (hx : ∀ i, x i ∈ f (t i)) :
    Trade b (fun i => (t i).α c) x := by
  obtain ⟨D⟩ := h
  exact D.cheap ht (fun i => D.covers _ _ (hx i))

lemma of_list (ι : Trial → Log.Shape) (a : ∀ t, ι t → Notes R t)
    (few : Few (fun t => Fintype.card (ι t)))
    (paid : ∀ t j, Paid (t.α c) (a t j))
    (trade : ∀ {I : Type} {b : Budget I} {t : I → Trial},
      Budgeted b t → ∀ j : ∀ i, ι (t i),
        Trade b (fun i => (t i).α c) (fun i => a (t i) (j i))) :
    Light c (fun t => Set.range (a t)) := by
  refine ⟨⟨ι,a,?_,few,paid,trade⟩⟩
  rintro t _ ⟨j,rfl⟩
  exact ⟨fun k => decide (k = j), by simp⟩

lemma subset (h : Light c f) (le : ∀ t, g t ⊆ f t) : Light c g := by
  obtain ⟨D⟩ := h
  exact ⟨{ D with covers := fun t x hx => D.covers t x (le t hx) }⟩

lemma mono (h : Light c f) (le : c ≤ d) : Light d f := by
  obtain ⟨D⟩ := h
  exact ⟨{ D with
    paid := fun t j => (D.paid t j).mono (t.α_mono le)
    trade := fun ht j => (D.trade ht j).mono (fun _ => Trial.α_mono _ le) }⟩

lemma zero : Light (R := R) c (fun _ => {0}) :=
  (of_list (R := R) (fun _ => 1) (fun _ _ => 0) (Few.const _)
    (fun _ _ => .zero) (fun _ _ => .zero)).subset fun _ =>
      Set.singleton_subset_iff.mpr ⟨(),rfl⟩

lemma one : Light (R := R) 0 (fun _ => {1}) :=
  (of_list (R := R) (fun _ => 1) (fun _ _ => 1) (Few.const _)
    (fun _ _ => Paid.one.mono (Trial.α_zero _).ge)
    (fun _ _ => Trade.one.mono (fun _ => (Trial.α_zero _).ge))).subset fun _ =>
      Set.singleton_subset_iff.mpr ⟨(),rfl⟩

lemma insert_zero (h : Light c f) : Light c (fun t => insert 0 (f t)) := by
  obtain ⟨D⟩ := h
  refine ⟨{ D with covers := ?_ }⟩
  rintro t x (rfl | hx)
  · exact D.zero t
  · exact D.covers _ _ hx

lemma neg (h : Light c f) : Light c (fun t => -f t) := by
  obtain ⟨D⟩ := h
  refine ⟨⟨D.ι,fun t j => -D.a t j,?_,D.few,?_,fun ht j => (D.trade ht j).neg⟩⟩
  · intro t x hx
    obtain ⟨s,e⟩ := D.covers t (-x) hx
    refine ⟨s, ?_⟩
    rw [← neg_neg x, e, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    split <;> simp
  · intro t j
    simpa using Paid.zero.sub (D.paid t j)

lemma add (h : Light c f) (g' : Light c g) : Light c (fun t => f t + g t) := by
  obtain ⟨D⟩ := h
  obtain ⟨E⟩ := g'
  refine ⟨⟨fun t => D.ι t + E.ι t, fun t => Sum.elim (D.a t) (E.a t), ?_, ?_, ?_, ?_⟩⟩
  · rintro t _ ⟨x,hx,y,hy,rfl⟩
    obtain ⟨s,rfl⟩ := D.covers _ _ hx
    obtain ⟨r,rfl⟩ := E.covers _ _ hy
    exact ⟨Sum.elim s r,by rw [sum_addShape]; rfl⟩
  · exact (D.few.add E.few).of_le (fun t => Fintype.card_sum.le)
  · rintro t (j|j)
    · exact D.paid t j
    · exact E.paid t j
  · intro I b t ht j
    change ∀ i, D.ι (t i) ⊕ E.ι (t i) at j
    apply Trade.cases (fun i => (j i).isLeft)
    · exact (D.trade (ht.comp (fun i : {i // (j i).isLeft} => i.1)) (fun i => (j i).getLeft i.prop)).congr
        fun i => congrArg (Sum.elim (D.a _) (E.a _)) (Sum.inl_getLeft _ i.prop)
    · exact (E.trade (ht.comp (fun i : {i // ¬ (j i).isLeft} => i.1))
        (fun i => (j i).getRight (by simpa using i.prop))).congr
        fun i => congrArg (Sum.elim (D.a _) (E.a _)) (Sum.inr_getRight (j i) (by simpa using i.prop))

lemma union (h : Light c f) (g' : Light c g) : Light c (fun t => f t ∪ g t) := by
  refine (h.insert_zero.add g'.insert_zero).subset ?_
  rintro t x (hx|hx)
  · exact ⟨x,.inr hx,0,.inl rfl,add_zero _⟩
  · exact ⟨0,.inl rfl,x,.inr hx,zero_add _⟩

lemma mul (h : Light c f) (g' : Light d g) : Light (c+d) (fun t => f t * g t) := by
  obtain ⟨D⟩ := h
  obtain ⟨E⟩ := g'
  refine ⟨⟨fun t => D.ι t * E.ι t, fun t j => D.a t j.1 * E.a t j.2, ?_, ?_, ?_, ?_⟩⟩
  · rintro t _ ⟨x,hx,y,hy,rfl⟩
    obtain ⟨s,rfl⟩ := D.covers _ _ hx
    obtain ⟨r,rfl⟩ := E.covers _ _ hy
    refine ⟨fun j => s j.1 && r j.2, ?_⟩
    dsimp only
    rw [sum_mulShape,Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hs : s i <;> by_cases hr : r j <;> simp [hs,hr]
  · exact D.few.prodShape E.few
  · intro t j
    rw [Trial.α_add]
    exact (D.paid t j.1).mul (E.paid t j.2)
  · intro I b t ht j
    simp_rw [Trial.α_add]
    exact (D.trade ht (fun i => (j i).1)).mul (E.trade ht (fun i => (j i).2))

lemma sums (h : Light c f) (ι : Trial → Log.Shape) (few : Few (fun t => Fintype.card (ι t))) :
    Light c (fun t => {x | ∃ a : ι t → Notes R t, (∀ i, a i ∈ f t) ∧ ∑ i, a i = x}) := by
  obtain ⟨D⟩ := h
  refine ⟨⟨fun t => ι t * D.ι t, fun t j => D.a t j.2, ?_, ?_, fun _ _ => D.paid _ _,
    fun ht j => D.trade ht (fun i => (j i).2)⟩⟩
  · rintro t _ ⟨a,h,rfl⟩
    choose s hs using fun i => D.covers _ _ (h i)
    exact ⟨fun j => s j.1 j.2, by rw [sum_mulShape]; exact Finset.sum_congr rfl (fun i _ => hs i)⟩
  · exact few.prodShape D.few

lemma cast (n : ℤ) : Light (R := R) 0 (fun _ => {↑n}) := by
  suffices h : ∀ k : ℕ, Light (R := R) 0 (fun _ => {↑k}) by
    cases n with
    | ofNat k => simpa using h k
    | negSucc k => simpa using (h (k+1)).neg
  intro k
  induction k with
  | zero => simpa using (zero (R := R) (c := 0))
  | succ _ ih => simpa using ih.add one

lemma iUnion {I : Type*} [Finite I] (f : I → Melody R) (h : ∀ i, Light c (f i)) :
    Light c (fun t => ⋃ i, f i t) := by
  classical
  let := Fintype.ofFinite I
  suffices k : ∀ s : Finset I, Light c (fun t => ⋃ i ∈ s, f i t) by simpa using k .univ
  intro s
  induction s using Finset.induction with
  | empty => exact zero.subset (fun _ => by simp)
  | insert i s _ ih => simpa using (h i).union ih


lemma sums_const (h : Light c f) (ι : Type) [Fintype ι] :
    Light c (fun t => {x | ∃ a : ι → Notes R t, (∀ i, a i ∈ f t) ∧ ∑ i, a i = x}) := by
  classical
  exact h.sums (fun _ => .of ι) (.const _)

lemma sums_fin (h : Light c f) {n : Trial → ℕ} (hn : Few n) :
    Light c (fun t => {x | ∃ a : Fin (n t) → Notes R t, (∀ i, a i ∈ f t) ∧ ∑ i, a i = x}) :=
  h.sums (fun t => .of (Fin (n t))) (hn.of_le (fun _ => (Fintype.card_fin _).le))

end Light
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Columns

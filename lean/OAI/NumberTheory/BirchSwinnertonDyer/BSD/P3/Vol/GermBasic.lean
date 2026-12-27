module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Formal.Series
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.WeightBasic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Tactic.Tactic

/-!
# Elementary weight rules for entire series

Checks taking weights coefficientwise on arbitrarily large disks.
We work with families of morphisms in formal-series categories
whose underlying categories are cost categories.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Filter Topology BSD.Bound

namespace BSD.P3.Vol

instance {C : Type*} [Category C] [Preadditive C] [CostCat C] :
    IsTopCat (Formal C) where
  isAdd _ _ := inferInstance
  t2 _ _ := inferInstance
  continuous_pre _ := Formal.continuous_comp continuous_const continuous_id
  continuous_post _ := Formal.continuous_comp continuous_id continuous_const

section

variable {ι : Type*} {C : ι → Type*} [∀ i, Category (C i)]
  [∀ i, Preadditive (C i)] [∀ i, CostCat (C i)]
  {X Y : ∀ i, C i} {u v w w' : ι → ℝ}
  {F G : ∀ i, Series (X i) (Y i)}

namespace EWeight

lemma reindex (hf : EWeight u w F) {κ : Type*} (r : κ → ι) :
    EWeight (fun i => u (r i)) (fun i => w (r i)) (fun i => F (r i)) :=
  fun c => (hf c).reindex (fun i : κ × ℕ => (r i.1, i.2))

lemma mono (hf : EWeight u w F) (hu : Poly v u) :
    EWeight v w F :=
  fun c => (hf c).mono (by growth_bound)

lemma of_le (hf : EWeight u w F) (h : ∀ i, w i ≤ w' i) :
    EWeight u w' F :=
  fun c => (hf c).of_le (fun _ => sub_le_sub (h _) le_rfl)

lemma congr (hf : EWeight u w F) (h : ∀ i, F i = G i) :
    EWeight u w G :=
  funext h ▸ hf

lemma zero : EWeight u w (fun i => (0 : Series (X i) (Y i))) :=
  fun _ => ScaledWeight.zero

lemma of_ocost_le (hf : EWeight u w F)
    {D : ι → Type*} [∀ i, Category (D i)] [∀ i, Preadditive (D i)] [∀ i, CostCat (D i)]
    {U V : ∀ i, D i} {G : ∀ i, Series (U i) (V i)}
    (h : ∀ i n t, ocost (G i n) t ≤ ocost (F i n) t) :
    EWeight u w G :=
  fun c => (hf c).of_ocost_le (fun _ => h _ _)

lemma of_le_add (hf : EWeight u w F)
    {p : ι → ℝ} (hp : Poly u p) (h : ∀ i, w i ≤ w' i + p i) :
    EWeight u w' F := by
  intro c
  refine (hf c).of_le_add (p := fun i => p i.1) (by growth_bound) ?_
  intro i
  rw [sub_add_eq_add_sub]
  exact sub_le_sub (h _) le_rfl

lemma neg (hf : EWeight u w F) :
    EWeight u w (fun i => -F i) :=
  fun c => (hf c).neg

lemma add (hf : EWeight u w F) (hg : EWeight u w G) :
    EWeight u w (fun i => F i + G i) :=
  fun c => (hf c).add (hg c)

lemma add_max (hf : EWeight u w F) (hg : EWeight u w' G) :
    EWeight u (fun i => max (w i) (w' i)) (fun i => F i + G i) :=
  (hf.of_le (fun _ => le_max_left ..)).add (hg.of_le (fun _ => le_max_right ..))

lemma sub (hf : EWeight u w F) (hg : EWeight u w G) :
    EWeight u w (fun i => F i - G i) :=
  fun c => (hf c).sub (hg c)

section Linear

variable {𝕜 : Type*} [RCLike 𝕜] [∀ i, Linear 𝕜 (C i)] [∀ i, CostLinear 𝕜 (C i)]
  {a : ι → 𝕜}

lemma smul (hf : EWeight u w F) {b : ι → ℝ}
    (ha : ∀ i, ‖a i‖ ≤ Real.exp (b i)) :
    EWeight u (fun i => b i + w i) (fun i => a i • F i) :=
  fun c => ((hf c).smul (fun i => ha i.1)).of_le (fun _ => (add_sub_assoc ..).ge)

lemma smul_moderate (hf : EWeight u w F)
    (ha : Moderate u (fun i => ‖a i‖)) :
    EWeight u w (fun i => a i • F i) :=
  fun c => (hf c).smul_moderate (a := fun i => a i.1) (by growth_bound)

end Linear

lemma of_surjective {κ : Type*} {r : κ → ι} (hr : Function.Surjective r)
    (hf : EWeight (fun i => u (r i)) (fun i => w (r i)) (fun i => F (r i))) :
    EWeight u w F :=
  fun c => ScaledWeight.of_surjective
    (show Function.Surjective (fun i : κ × ℕ => (r i.1, i.2)) from by
      rintro ⟨i,n⟩; obtain ⟨j,rfl⟩ := hr i; exact ⟨(j,n), rfl⟩)
    (hf c)

lemma cases (p : ι → Prop)
    (ht : EWeight (fun i : Subtype p => u i) (fun i => w i) (fun i => F i))
    (hf : EWeight (fun i : {i // ¬ p i} => u i) (fun i => w i) (fun i => F i)) :
    EWeight u w F := by
  intro c
  refine ScaledWeight.cases (fun i => p i.1) ?_ ?_
  · exact (ht c).reindex (fun i : {i : ι × ℕ // p i.1} => (⟨i.val.1,i.property⟩,i.val.2))
  · exact (hf c).reindex (fun i : {i : ι × ℕ // ¬ p i.1} => (⟨i.val.1,i.property⟩,i.val.2))

lemma ite (p : ι → Prop) [DecidablePred p]
    (hf : EWeight u w F) (hg : EWeight u w G) :
    EWeight u w (fun i => if p i then F i else G i) :=
  cases p ((hf.reindex Subtype.val).congr (fun i => (_root_.ite_eq_left i.property).symm))
    ((hg.reindex Subtype.val).congr (fun i => (_root_.ite_eq_right i.property).symm))

lemma limit {J : ι → Type*} {l : ∀ i, Filter (J i)} [∀ i, (l i).NeBot]
    {G : ∀ i, J i → Series (X i) (Y i)}
    (hg : EWeight (fun x : Sigma J => u x.1) (fun x => w x.1) (fun x => G x.1 x.2))
    (hf : ∀ i, Tendsto (G i) (l i) (𝓝 (F i))) :
    EWeight u w F := by
  intro c
  refine ScaledWeight.limit ?_ (fun i => Formal.tendsto_iff.mp (hf _) _)
  exact (hg c).reindex (fun x : (i : ι × ℕ) × J i.1 => (⟨_,x.2⟩,x.1.2))

lemma of_seq (hf : ∀ r : ℕ → ι, EWeight (fun n => u (r n)) (fun n => w (r n))
    (fun n => F (r n))) : EWeight u w F :=
  fun c => ScaledWeight.of_seq fun r =>
    (hf (fun n => (r n).1) c).reindex (fun n => (n,(r n).2))

lemma const {f : ∀ i, X i ⟶ Y i} (hf : Weight u w f) :
    EWeight u w (fun i => Formal.const (f i)) := by
  intro c
  refine ScaledWeight.cases (fun i => i.2 = 0) ?_ ?_
  · refine (((hf.reindex (fun i : {i : ι × ℕ // i.2 = 0} => i.val.1)).mono ?_).of_le ?_).congr ?_
    · growth_bound
    · intro i; simp [i.property]
    · intro i; simp [i.property]
  · refine ScaledWeight.zero.congr ?_
    intro i
    simp [Formal.const_apply, i.property]

lemma id : EWeight u (fun _ => 0) (fun i => 𝟙 (Formal.of (X i))) :=
  const ScaledWeight.id

lemma isEntire (hf : EWeight u w F) (i : ι) : IsEntire (F i) := by
  intro c
  refine (((hf c).reindex (fun n => (i,n))).mono ?_).of_le_add (Poly.const _ (w i)) ?_
  · dsimp only; growth_bound
  · intro n; rw [sub_eq_neg_add]

end EWeight

end

namespace IsEntire

variable {C : Type*} [Category C] [Preadditive C] [CostCat C]
  {X Y : C} {f g : Series X Y}

lemma eWeight (hf : IsEntire f) {ι : Type*} (u : ι → ℝ) :
    EWeight u (fun _ => 0) (fun _ => f) := by
  intro c
  simp only [zero_sub]
  exact ((hf c).reindex Prod.snd).mono (by growth_bound)

lemma zero : IsEntire (0 : Series X Y) :=
  fun _ => ScaledWeight.zero

lemma add (hf : IsEntire f) (hg : IsEntire g) : IsEntire (f + g) :=
  fun c => (hf c).add (hg c)

lemma neg (hf : IsEntire f) : IsEntire (-f) :=
  fun c => (hf c).neg

lemma sub (hf : IsEntire f) (hg : IsEntire g) : IsEntire (f - g) :=
  fun c => (hf c).sub (hg c)

lemma id (X : C) : IsEntire (𝟙 (Formal.of X)) :=
  (EWeight.id (X := fun _ => X) (u := fun _ => 0)).isEntire ()

lemma smul {𝕜 : Type*} [RCLike 𝕜] [Linear 𝕜 C] [CostLinear 𝕜 C]
    (hf : IsEntire f) (a : 𝕜) : IsEntire (a • f) :=
  fun c => (hf c).smul_moderate (a := fun _ => a) (by growth_bound)

lemma sum {ι : Type*} {f : ι → Series X Y} {s : Finset ι}
    (h : ∀ i ∈ s, IsEntire (f i)) :
    IsEntire (∑ i ∈ s, f i) := by
  classical induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (zero (X := X) (Y := Y))
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    simp only [Finset.forall_mem_insert] at h
    exact add h.1 (ih h.2)

lemma of_ocost_le (hf : IsEntire f)
    {D : Type*} [Category D] [Preadditive D] [CostCat D]
    {U V : D} {g : Series U V}
    (h : ∀ n t, ocost (g n) t ≤ ocost (f n) t) :
    IsEntire g :=
  fun c => (hf c).of_ocost_le h

end IsEntire
end BSD.P3.Vol

end OAI.NumberTheory.BirchSwinnertonDyer

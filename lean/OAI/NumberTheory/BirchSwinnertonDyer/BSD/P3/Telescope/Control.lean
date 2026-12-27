module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Basic
public import Mathlib.CategoryTheory.Preadditive.Basic


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Telescope

open CategoryTheory
open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

universe v u

/-- Staying within bounded distance. -/
def Near {I : Type} (d e : I → ℝ) : Prop :=
  ∃ c : ℝ, ∀ i, |d i - e i| ≤ c

variable {I J : Type} {d : I → ℝ}

lemma Near.refl (d : I → ℝ) : Near d d :=
  ⟨0, by simp⟩

lemma Near.comp {e : I → ℝ} (h : Near d e) (r : J → I) :
    Near (fun j => d (r j)) (fun j => e (r j)) :=
  ⟨_,fun j => h.choose_spec (r j)⟩

/-- Size predicates in a category. -/
structure Meter (C : Type u) [Category.{v} C] where
  Good {I : Type} {X Y : I → C} : (I → ℝ) → (∀ i, X i ⟶ Y i) → Prop
  Thin {I : Type} {X Y : I → C} : (I → ℝ) → (∀ i, X i ⟶ Y i) → Prop

namespace Meter

variable {C : Type u} [Category.{v} C] [Preadditive C]
variable {X Y Z : I → C}

class Lawful (m : Meter C) : Prop where
  const {I : Type} (d : I → ℝ) {X Y : C} (f : X ⟶ Y) :
    m.Good d (fun _ => f)
  zero {I : Type} {X Y : I → C} (d : I → ℝ) :
    m.Good d (fun _ => 0 : ∀ i, X i ⟶ Y i)
  add {I : Type} {X Y : I → C} {d : I → ℝ} {f g : ∀ i, X i ⟶ Y i} :
    m.Good d f → m.Good d g → m.Good d (fun i => f i + g i)
  neg {I : Type} {X Y : I → C} {d : I → ℝ} {f : ∀ i, X i ⟶ Y i} :
    m.Good d f → m.Good d (fun i => -f i)
  comp {I : Type} {X Y Z : I → C} {d : I → ℝ} {f : ∀ i, X i ⟶ Y i} {g : ∀ i, Y i ⟶ Z i} :
    m.Good d f → m.Good d g → m.Good d (fun i => f i ≫ g i)
  supports {I : Type} {X Y : I → C} {d : I → ℝ} (p : I → Prop) {f : ∀ i, X i ⟶ Y i} :
    m.Good (fun i : Subtype p => d i) (fun i => f i) → (∀ i, ¬p i → f i = 0) → m.Good d f
  sum {I : Type} {X Y : I → C} {d : I → ℝ} {K : I → Type} [∀ i, Fintype (K i)]
      (f : ∀ i, K i → (X i ⟶ Y i)) :
    m.Good (fun ik : Sigma K => d ik.1) (fun ik => f ik.1 ik.2) →
    Moderate d (fun i => Fintype.card (K i)) → m.Good d (fun i => ∑ k, f i k)
  reindex {I J : Type} {X Y : I → C} {d : I → ℝ} {f : ∀ i, X i ⟶ Y i}
      {e : J → ℝ} (r : J → I) :
    m.Good d f → Near (fun j => d (r j)) e → m.Good e (fun j => f (r j))
  thin_reindex {I J : Type} {X Y : I → C} {d : I → ℝ} {f : ∀ i, X i ⟶ Y i}
      {e : J → ℝ} (r : J → I) :
    m.Thin d f → Near (fun j => d (r j)) e → m.Thin e (fun j => f (r j))


section
variable {m : Meter C} [Lawful m] {f g : ∀ i, X i ⟶ Y i}

namespace Good
export Lawful (const zero add neg comp sum supports reindex)

omit [Preadditive C] [m.Lawful] in
lemma congr (hf : m.Good d f) (eq : ∀ i, f i = g i) : m.Good d g := funext eq ▸ hf

lemma sub (hf : m.Good d f) (hg : m.Good d g) : m.Good d (fun i => f i - g i) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

lemma pull (hf : m.Good d f) (r : J → I) :
    m.Good (fun j => d (r j)) (fun j => f (r j)) :=
  hf.reindex r (Near.refl _)

lemma cases (p : I → Prop)
    (h : m.Good (fun i : Subtype p => d i) (fun i => f i))
    (h' : m.Good (fun i : {i // ¬p i} => d i) (fun i => f i)) :
    m.Good d f := by
  classical
  have a : m.Good d (fun i => if p i then f i else 0) :=
    supports p (h.congr fun i => (_root_.ite_eq_left i.2).symm) fun _ hn => _root_.ite_eq_right hn
  have b : m.Good d (fun i => if p i then 0 else f i) :=
    supports (fun i => ¬p i) (h'.congr fun i => (_root_.ite_eq_right i.2).symm) fun _ hn => _root_.ite_eq_left (not_not.mp hn)
  exact (a.add b).congr fun _ => by split <;> simp

end Good
end

variable {S : C} {D : ℕ → ℝ} {π : I → ℕ}

/-- A family of indices is narrow if it has size O(exp |D|). -/
def Few (D : ℕ → ℝ) (K : ℕ → Type) [∀ j, Fintype (K j)] : Prop :=
  ∃ c : ℝ, 0 ≤ c ∧ ∀ j, Fintype.card (K j) ≤ c * Real.exp |D j|

lemma Few.moderate {K : ℕ → Type} [∀ j, Fintype (K j)] (h : Few D K) :
    Moderate D (fun j => Fintype.card (K j)) := by
  obtain ⟨c,-,hle⟩ := h
  have hm : Moderate D (fun j => c * Real.exp |D j|) :=
    (Moderate.const _ _).mul ((Poly.refl _).abs.exp)
  exact hm.of_le' fun i => by simpa using hle i

lemma Few.retime {K : ℕ → Type} [∀ j, Fintype (K j)] (h : Few D K)
    (σ : ℕ → ℕ) (hσ : Near (fun j => D (σ j)) D) :
    Few D (fun j => K (σ j)) := by
  obtain ⟨b,hb⟩ := hσ
  obtain ⟨c,hc,hle⟩ := h
  refine ⟨c * Real.exp b, by positivity, fun j => (hle (σ j)).trans ?_⟩
  rw [mul_assoc, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hc
  simpa using (abs_sub_le (D (σ j)) (D j) 0 |>.trans (add_le_add_left (hb _) _))

/-- A small column. -/
inductive Sparse (m : Meter C) (D : ℕ → ℝ) (π : I → ℕ) {S : C} {X : I → C} :
    (∀ i, S ⟶ X i) → Prop where
  | zero : Sparse m D π (fun _ => 0)
  | add {f g} (hf : Sparse m D π f) (hg : Sparse m D π g) :
      Sparse m D π (fun i => f i + g i)
  | narrow {K : ℕ → Type} [∀ j, Fintype (K j)] {A B : ∀ j, K j → C}
      (a : ∀ j k, S ⟶ A j k) (t : ∀ j k, A j k ⟶ B j k) (b : ∀ i k, B (π i) k ⟶ X i)
      (hk : Few D K)
      (ha : m.Good (fun jk : Sigma K => D jk.1) (fun jk => a jk.1 jk.2))
      (ht : m.Thin (fun jk : Sigma K => D jk.1) (fun jk => t jk.1 jk.2))
      (hb : m.Good (fun ik : Σ i, K (π i) => D (π ik.1)) (fun ik => b ik.1 ik.2)) :
      Sparse m D π (fun i => ∑ k, a (π i) k ≫ t (π i) k ≫ b i k)

namespace Sparse

open Preadditive
variable {m : Meter C} {f g : ∀ i, S ⟶ X i}

lemma congr (hf : m.Sparse D π f) (e : ∀ i, f i = g i) : m.Sparse D π g :=
  funext e ▸ hf

variable [m.Lawful]

lemma neg (hf : m.Sparse D π f) : m.Sparse D π (fun i => -f i) := by
  induction hf with
  | zero => simpa using (Sparse.zero (m := m) (D := D) (π := π) (S := S) (X := X))
  | add _ _ hf hg => exact (hf.add hg).congr fun _ => (neg_add ..).symm
  | narrow a t b hk ha ht hb =>
    have h := Sparse.narrow (π := π) a t (fun i k => -b i k) hk ha ht hb.neg
    exact h.congr fun _ => by simp only [comp_neg, Finset.sum_neg_distrib]

lemma post (hf : m.Sparse D π f) {g : ∀ i, X i ⟶ Y i}
    (hg : m.Good (fun i => D (π i)) g) :
    m.Sparse D π (fun i => f i ≫ g i) := by
  induction hf with
  | zero => simp only [Limits.zero_comp]; exact .zero
  | add _ _ hf hg => exact (hf.add hg).congr fun _ => (add_comp ..).symm
  | narrow a t b hk ha ht hb =>
    have h := Sparse.narrow (π := π) a t (fun i k => b i k ≫ g i) hk ha ht
      (hb.comp (hg.pull Sigma.fst))
    exact h.congr fun _ => by simp only [sum_comp, Category.assoc]

lemma pull (hf : m.Sparse D π f) (r : J → I) :
    m.Sparse D (fun j => π (r j)) (fun j => f (r j)) := by
  induction hf with
  | zero => exact .zero
  | add _ _ hf hg => exact hf.add hg
  | @narrow K _ _ _ a t b hk ha ht hb =>
    let r' : (Σ j : J, K (π (r j))) → Σ i, K (π i) := fun jk => ⟨r jk.1,jk.2⟩
    exact .narrow a t (fun j => b (r j)) hk ha ht (hb.pull r')

lemma retime (σ : ℕ → ℕ) (hσ : Near (fun j => D (σ j)) D)
    (hf : m.Sparse D (fun i => σ (π i)) f) :
    m.Sparse D π f := by
  induction hf with
  | zero => exact .zero
  | add _ _ hf hg => exact hf.add hg
  | @narrow K _ A B a t b hk ha ht hb =>
    let r : (Σ j, K (σ j)) → Sigma K := fun jk => ⟨σ jk.1,jk.2⟩
    exact .narrow (A := fun j => A (σ j)) (B := fun j => B (σ j)) (fun j => a (σ j)) (fun j => t (σ j)) b
      (hk.retime σ hσ) (ha.reindex r (hσ.comp Sigma.fst))
      (Lawful.thin_reindex r ht (hσ.comp Sigma.fst))
      (hb.reindex id (hσ.comp (fun ik => π (Sigma.fst ik))))

lemma sum {J : I → Type} [∀ i, Fintype (J i)]
    {f : ∀ ij : Sigma J, S ⟶ X ij.1}
    (hf : m.Sparse D (fun ij => π ij.1) f)
    (hc : Moderate (fun i => D (π i)) (fun i => Fintype.card (J i))) :
    m.Sparse D π (fun i => ∑ j, f ⟨i,j⟩) := by
  induction hf with
  | zero => simp only [Finset.sum_const_zero]; exact .zero
  | add _ _ hf hg => exact (hf.add hg).congr fun _ => Finset.sum_add_distrib.symm
  | @narrow K _ _ B a t b hk ha ht hb =>
    have h := Sparse.narrow (π := π) a t (fun i k => ∑ j, b ⟨i,j⟩ k) hk ha ht (by
      let r (ikj : Σ ik : (Σ i, K (π i)), J ik.1) :
          (Σ ij : Sigma J, K (π ij.1)) :=
        ⟨⟨ikj.1.1,ikj.2⟩,ikj.1.2⟩
      exact Good.sum (K := fun ik : Σ i, K (π i) => J ik.1)
        (X := fun ik => B (π ik.1) ik.2)
        (Y := fun ik => X ik.1) (fun ik j => b ⟨ik.1,j⟩ ik.2)
        (hb.pull r) (hc.comp Sigma.fst))
    exact h.congr fun _ => by simp only [comp_sum]; exact Finset.sum_comm

lemma supports (p : I → Prop)
    (hf : m.Sparse D (fun i : Subtype p => π i) (fun i => f i))
    (h : ∀ i, ¬p i → f i = 0) :
    m.Sparse D π f := by
  classical
  let K (i : I) := {_k : Unit // p i}
  let r (ik : Sigma K) : Subtype p := ⟨ik.1,ik.2.2⟩
  have g := (hf.pull r).sum (X := X) (π := π)
    ((Moderate.const _ 1).of_le' (fun i => by
      simpa using Fintype.card_subtype_le (fun _ : Unit => p i)))
  refine g.congr fun i => ?_
  by_cases hp : p i
  · rw [Finset.sum_eq_single (⟨(),hp⟩ : K i)]
    · exact fun _ _ h => (h (Subsingleton.elim ..)).elim
    · simp
  · simp [r, h i hp]

end Sparse

variable {m : Meter C} [m.Lawful]

lemma Good.pull_support {f : ∀ i, X i ⟶ Y i} (r : J → I)
    (h : m.Good (fun j => d (r j)) (fun j => f (r j)))
    (hf : ∀ i, i ∉ Set.range r → f i = 0) :
    m.Good d f := by
  choose s hs using (fun i : Set.range r => i.2)
  have hs' : r ∘ s = Subtype.val := funext hs
  exact Good.supports _ (by rw [← hs']; exact h.pull s) hf

/-- Many sparse columns *jointly* from a single array. -/
lemma Sparse.diagonal {K : ℕ → Type} [∀ j, Fintype (K j)]
    {A B X : Sigma K → C}
    {a : ∀ i, S ⟶ A i} {t : ∀ i, A i ⟶ B i} {b : ∀ i, B i ⟶ X i}
    (hk : Few D K)
    (ha : m.Good (D ∘ Sigma.fst) a)
    (ht : m.Thin (D ∘ Sigma.fst) t)
    (hb : m.Good (D ∘ Sigma.fst) b) :
    m.Sparse D Sigma.fst (fun i => a i ≫ t i ≫ b i) := by
  classical
  let diag (i : Sigma K) (k : K i.1) : B ⟨i.1,k⟩ ⟶ X i :=
    if h : k = i.2 then h.symm ▸ b i else 0
  have g (i : Sigma K) : diag i i.2 = b i := by simp [diag]
  have hn := Sparse.narrow (A := fun j k => A ⟨j,k⟩) (B := fun j k => B ⟨j,k⟩)
    (π := Sigma.fst) (fun j k => a ⟨j,k⟩) (fun j k => t ⟨j,k⟩) diag hk ha ht (by
      refine Good.pull_support (fun i : Sigma K => ⟨i,i.2⟩)
        (hb.congr (fun i => (g i).symm)) ?_
      rintro ⟨i,k⟩ h
      exact _root_.dite_eq_right fun (e : k = i.2) => h ⟨i, by cases e; rfl⟩)
  refine hn.congr fun i => ?_
  rw [Finset.sum_eq_single i.2]
  · rw [g]
  · intro k _ h; simp [diag,h]
  · simp

/-- Image-of-a-vector palette condition. The tag tells whether the face
still has an unreserved label. Untagged faces require sparsity. -/
structure Permit (m : Meter C) (D : ℕ → ℝ) (π : I → ℕ) (tag : Prop)
    {S : C} {X : I → C} (f : ∀ i, S ⟶ X i) : Prop where
  good : m.Good (fun i => D (π i)) f
  sparse : ¬tag → m.Sparse D π f

namespace Permit

variable {t t' : Prop} {f g : ∀ i, S ⟶ X i}

omit [m.Lawful] in
lemma congr (hf : m.Permit D π t f) (e : ∀ i, f i = g i) : m.Permit D π t g :=
  funext e ▸ hf

omit [m.Lawful] in
lemma mono (hf : m.Permit D π t f) (h : t → t') : m.Permit D π t' f :=
  ⟨hf.good, fun ht' => hf.sparse (mt h ht')⟩

lemma zero : m.Permit D π t (fun i => (0 : S ⟶ X i)) :=
  ⟨.zero _, fun _ => .zero⟩

lemma neg (hf : m.Permit D π t f) : m.Permit D π t (fun i => -f i) :=
  ⟨hf.good.neg, fun ht => (hf.sparse ht).neg⟩

lemma add (hf : m.Permit D π t f) (hg : m.Permit D π t g) :
    m.Permit D π t (fun i => f i + g i) :=
  ⟨hf.good.add hg.good, fun ht => (hf.sparse ht).add (hg.sparse ht)⟩

lemma sub (hf : m.Permit D π t f) (hg : m.Permit D π t g) :
    m.Permit D π t (fun i => f i - g i) :=
  (hf.add hg.neg).congr fun _ => (sub_eq_add_neg ..).symm

lemma post (hf : m.Permit D π t f) {g : ∀ i, X i ⟶ Y i}
    (hg : m.Good (fun i => D (π i)) g) :
    m.Permit D π t (fun i => f i ≫ g i) :=
  ⟨hf.good.comp hg, fun ht => (hf.sparse ht).post hg⟩

lemma pull (hf : m.Permit D π t f) (r : J → I) :
    m.Permit D (fun j => π (r j)) t (fun j => f (r j)) :=
  ⟨hf.good.pull r,fun ht => (hf.sparse ht).pull r⟩

lemma retime (σ : ℕ → ℕ) (hσ : Near (fun j => D (σ j)) D)
    (hf : m.Permit D (fun i => σ (π i)) t f) :
    m.Permit D π t f :=
  ⟨hf.good.reindex id (hσ.comp π), fun ht => (hf.sparse ht).retime σ hσ⟩

lemma sum {J : I → Type} [∀ i, Fintype (J i)]
    (f : ∀ i, J i → (S ⟶ X i))
    (hf : m.Permit D (fun ij : Sigma J => π ij.1) t (fun ij => f ij.1 ij.2))
    (hc : Moderate (fun i => D (π i)) (fun i => Fintype.card (J i))) :
    m.Permit D π t (fun i => ∑ j, f i j) :=
  ⟨.sum f hf.good hc, fun ht => (hf.sparse ht).sum hc⟩

lemma supports (p : I → Prop)
    (hf : m.Permit D (fun i : Subtype p => π i) t (fun i => f i))
    (h : ∀ i, ¬p i → f i = 0) :
    m.Permit D π t f :=
  ⟨.supports p hf.good h, fun ht => (hf.sparse ht).supports p h⟩

lemma cases (p : I → Prop)
    (h : m.Permit D (fun i : Subtype p => π i) t (fun i => f i))
    (h' : m.Permit D (fun i : {i // ¬p i} => π i) t (fun i => f i)) :
    m.Permit D π t f := by
  classical
  have a : m.Permit D π t (fun i => if p i then f i else 0) :=
    supports p (h.congr fun i => (_root_.ite_eq_left i.2).symm) fun _ hn => _root_.ite_eq_right hn
  have b : m.Permit D π t (fun i => if p i then 0 else f i) :=
    supports (fun i => ¬p i) (h'.congr fun i => (_root_.ite_eq_right i.2).symm) fun _ hn => _root_.ite_eq_left (not_not.mp hn)
  exact (a.add b).congr fun _ => by split <;> simp

end Permit

end Meter
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Telescope

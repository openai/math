module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Seed.Cost
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Plot.GoodOver
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.DAG
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Budget.BudgetLight

/-!
# Bookkeeping for tidy maps

We work with families of raw arrows. A tidy arrow meets the joint
tameness and support constraints. This is closely related to
`Plot.GoodOver` but independent of choices of lifted objects and
arrows. It makes sense even when the object projectors themselves
aren't known tidy.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Plot
open CategoryTheory _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

variable {R : Type*} [Ring R] (L : Plot R)
  {I J : Type} (b : Budget I) (S : I → Subring R) {X Y Z : I → Raw R}

structure Tidy (f : ∀ i, X i ⟶ Y i) : Prop where
  good : L.Good b (m := fun i => (Y i).shape) (n := fun i => (X i).shape)
    (fun i => (f i).matrix)
  over : ∀ i, (f i).over (S i)

abbrev Clean (X : I → Raw R) : Prop := L.Tidy b S (fun i => 𝟙 (X i))

variable {L b S} {f g : ∀ i, X i ⟶ Y i}

lemma GoodOver.tidy {X Y : ∀ i, RawOver (S i)} {f : ∀ i, X i ⟶ Y i}
    (h : L.GoodOver b f) : L.Tidy b S (fun i => (f i).raw) :=
  ⟨h, fun i => (f i).raw_over⟩

namespace Tidy

lemma src (hf : L.Tidy b S f) : b.Fits (fun i => (X i).shape) := hf.good.col

lemma tgt (hf : L.Tidy b S f) : b.Fits (fun i => (Y i).shape) := hf.good.row

lemma congr (hf : L.Tidy b S f) (h : ∀ i, f i = g i) : L.Tidy b S g :=
  funext h ▸ hf

lemma reindex (hf : L.Tidy b S f) (r : J → I) {c} (le : (b.comp r).Le c) :
    L.Tidy c (fun j => S (r j)) (fun j => f (r j)) :=
  ⟨hf.good.reindex r le, fun _ => hf.over _⟩

lemma pull (hf : L.Tidy b S f) (r : J → I) :
    L.Tidy (b.comp r) (fun j => S (r j)) (fun j => f (r j)) :=
  hf.reindex r .rfl

lemma mono (hf : L.Tidy b S f) {c} (le : b.Le c) : L.Tidy c S f :=
  hf.reindex (fun i => i) le

lemma enlarge (hf : L.Tidy b S f) {T : I → Subring R} (le : ∀ i, S i ≤ T i) :
    L.Tidy b T f :=
  ⟨hf.good, fun i _ _ => le i (hf.over ..)⟩

lemma basic {u v : I → ℝ} (hf : L.Tidy (.basic u) S f) (le : Poly v u) :
    L.Tidy (.basic v) S f :=
  hf.mono (.of_same_scale le rfl)


lemma zero (hx : b.Fits (fun i => (X i).shape)) (hy : b.Fits (fun i => (Y i).shape)) :
    L.Tidy b S (fun i => (0 : X i ⟶ Y i)) :=
  ⟨Good.zero hy hx, fun _ => .zero⟩

lemma neg (hf : L.Tidy b S f) : L.Tidy b S (fun i => -f i) :=
  ⟨hf.good.neg, fun i => (hf.over i).neg⟩

lemma add (hf : L.Tidy b S f) (hg : L.Tidy b S g) : L.Tidy b S (fun i => f i + g i) :=
  ⟨hf.good.add hg.good, fun i => (hf.over i).add (hg.over i)⟩

lemma sub (hf : L.Tidy b S f) (hg : L.Tidy b S g) : L.Tidy b S (fun i => f i - g i) :=
  (hf.add hg.neg).congr fun _ => (sub_eq_add_neg ..).symm

lemma comp {g : ∀ i, Y i ⟶ Z i} (hf : L.Tidy b S f) (hg : L.Tidy b S g) :
    L.Tidy b S (fun i => f i ≫ g i) :=
  ⟨hg.good.mul hf.good, fun i => (hf.over i).comp (hg.over i)⟩


private def entry (A B : Raw R) (i : B.shape) (j : A.shape) : (A ⟶ B) →+ R where
  toFun f := f.matrix i j
  map_zero' := rfl
  map_add' _ _ := rfl

lemma zsmul (hf : L.Tidy b S f) {z : I → ℤ}
    (hz : ScaledModerate b.v b.T (fun i => z i)) :
    L.Tidy b S (fun i => z i • f i) := by
  have cast : L.Tame b (fun i => (z i : R)) := Tame.intCast hz
  refine ⟨Good.test hf.tgt hf.src (fun r u v => ?_), fun i u v => ?_⟩
  · refine ((cast.comp r).mul (hf.good.entry_reindex r .rfl u v)).congr fun j => ?_
    exact (zsmul_eq_mul ..).symm.trans (map_zsmul (entry _ _ (u j) (v j)) _ _).symm
  · change entry _ _ u v (z i • f i) ∈ S i
    rw [map_zsmul]
    exact zsmul_mem (hf.over ..) _

lemma nsmul (hf : L.Tidy b S f) {n : I → ℕ}
    (hn : ScaledModerate b.v b.T (fun i => n i)) :
    L.Tidy b S (fun i => n i • f i) := by
  simpa using hf.zsmul (z := fun i => n i) (by simpa)

lemma sum_fixed {κ : Type*} (s : Finset κ) (f : κ → ∀ i, X i ⟶ Y i)
    (hx : b.Fits (fun i => (X i).shape)) (hy : b.Fits (fun i => (Y i).shape))
    (hf : ∀ k ∈ s, L.Tidy b S (f k)) :
    L.Tidy b S (fun i => ∑ k ∈ s, f k i) := by

  classical
  induction s using Finset.induction with
  | empty =>
    simpa only [Finset.sum_empty] using zero (L := L) (S := S) hx hy
  | @insert k s h ih =>
    exact ((hf _ (Finset.mem_insert_self ..)).add
      (ih fun _ hm => hf _ (Finset.mem_insert_of_mem hm))).congr fun _ =>
      by rw [Finset.sum_insert h]

lemma cover {κ : Type*} [Finite κ] (A : κ → Set I) (hc : ∀ i, ∃ k, i ∈ A k)
    (hf : ∀ k, L.Tidy (b.comp Subtype.val) (fun i : A k => S i) (fun i => f i)) :
    L.Tidy b S f := by
  refine ⟨Good.cover A hc (fun k => (hf k).good), fun i => ?_⟩
  obtain ⟨k,h⟩ := hc i
  exact (hf k).over ⟨i,h⟩

lemma cases (p : I → Prop)
    (hf : L.Tidy (b.comp Subtype.val) (fun i : Subtype p => S i) (fun i => f i))
    (hg : L.Tidy (b.comp Subtype.val) (fun i : {i // ¬p i} => S i) (fun i => f i)) :
    L.Tidy b S f := by
  apply cover (fun k : Bool => if k then {i | p i} else {i | ¬p i})
  · intro i; by_cases h : p i
    · exact ⟨true,h⟩
    · exact ⟨false,h⟩
  · rintro (_|_)
    · exact hg
    · exact hf


lemma sum (hx : b.Fits (fun i => (X i).shape)) (hy : b.Fits (fun i => (Y i).shape))
    {ι : I → Type} [∀ i, Fintype (ι i)]
    (card : ScaledModerate b.v b.T (fun i => Fintype.card (ι i)))
    (f : ∀ i, ι i → (X i ⟶ Y i))
    (hf : L.Tidy (b.comp Sigma.fst) (fun j => S j.1) (fun j => f j.1 j.2)) :
    L.Tidy b S (fun i => ∑ k, f i k) := by
  have eq (i : I) : ∑ k, (f i k).matrix = (∑ k, f i k).matrix := by
    ext u v
    rw [Matrix.sum_apply]
    exact (map_sum (entry _ _ u v) _ _).symm
  refine ⟨(Good.sum hy hx card (fun i k => (f i k).matrix) hf.good).congr eq, ?_⟩
  intro i u v
  rw [← eq, Matrix.sum_apply]
  exact sum_mem fun k _ => hf.over ⟨i,k⟩ u v


lemma list_prod (hx : L.Clean b S X)
    (f : ∀ i, List (End (X i))) (hl : Poly b.v (fun i => (f i).length))
    (hf : L.Tidy (b.comp Sigma.fst) (fun j => S j.1)
      (fun j : Σ i, Fin (f i).length => (f j.1).get j.2)) :
    L.Tidy b S (fun i => (f i).prod) := by
  let g (i : I) := (f i).map fun x => x.matrix
  refine ⟨((Good.list_prod hx.tgt g (by simpa [g]) ?_).mul hx.good).congr ?_, ?_⟩
  · let k (j : Σ i, Fin (g i).length) : Σ i, Fin (f i).length :=
      ⟨j.1, Fin.cast (by simp [g]) j.2⟩
    exact (hf.pull k).good.congr fun _ => by simp [k, g]
  · intro i
    change (g i).prod * (𝟙 (X i) : X i ⟶ X i).matrix = _
    unfold g
    induction f i with
    | nil =>
      rw [List.map_nil, List.prod_nil, List.prod_nil, one_mul]
      rfl
    | cons x l ih =>
      rw [List.map_cons, List.prod_cons, List.prod_cons, mul_assoc, ih]
      rfl
  · intro i
    have hh (x) (h : x ∈ f i) : x.over (S i) := by
      obtain ⟨k,rfl⟩ := List.mem_iff_get.mp h
      exact hf.over ⟨i,k⟩
    revert hh
    induction f i with
    | nil => exact fun _ => hx.over i
    | cons x l ih =>
      rw [List.prod_cons, End.mul_def]
      exact fun h => (ih fun _ hm => h _ (List.mem_cons_of_mem _ hm)).comp
        (h x List.mem_cons_self)


/-- Pointwise certificates of bounded word complexity in jointly tidy
generators suffice. Allows non-uniformity (at each index choose *any*
valid interpolation solution independently). -/
lemma word (hx : L.Clean b S X)
    {A : ∀ i, Set (End (X i))} {f : ∀ i, End (X i)} {n : I → ℕ}
    (cost : ∀ i, P4.Seed.Cost (A i) (f i) (n i))
    (hn : Poly b.v (fun i => n i))
    (hA : ∀ {J : Type} (r : J → I) (x : ∀ j, End (X (r j))),
      (∀ j, x j ∈ A (r j)) → L.Tidy (b.comp r) (fun j => S (r j)) x) :
    L.Tidy b S f := by
  choose ι inst g eq card len mem using cost
  have hc : ScaledModerate b.v b.T (fun i => Fintype.card (ι i)) := by
    apply (hn.exp.scaled _).of_le
    intro i
    rw [Nat.abs_cast, abs_of_pos (Real.exp_pos _), ← mul_one (n i : ℝ), Real.exp_nat_mul]
    apply le_trans (b := 2^(n i))
    · exact_mod_cast card i
    · exact pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp 1]) _
  refine (sum hx.src hx.tgt hc (fun i k => (g i k).prod)
    (list_prod (hx.pull (fun j : Sigma ι => j.1)) (fun j => g j.1 j.2) ?_ ?_)).congr ?_
  · apply (hn.comp _).of_le
    intro j
    simpa using len j.1 j.2
  · exact hA (fun _ => _) _ (fun j => mem _ _ _ (List.get_mem ..))
  · exact fun i => (eq i).symm

end Tidy
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Plot

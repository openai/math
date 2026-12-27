module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Purify.Species.Tiles
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Purify.Species.Exact
public import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-!
Exponential generating polynomial of a species; evaluating at
the desired positive parameter gives its length.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Purify.Species

open _root_.CategoryTheory CategoryTheory SharedCat FM MonoidalCategory Graph

variable {C : Type*} [Category* C] [Abelian C] [Length C]
variable {X : C} [System X] {I J : Shape}

def wt (X : C) [System X] (n : ℕ) : ℝ :=
  System.t X ^ n / n.factorial

lemma Cut.rk_card [Equivariant X] (A : Cut (El X) I) (s : Finset ℕ) :
    A.rk s = A.rk (Finset.range s.card) :=
  A.coded.size_eq A.fiber_splits (Finset.card_range _).symm

lemma Cut.rk_top (s) : (⊤ : Cut (El X) I).rk s = Nat.card (I.fiber s) := by
  rw [rk_eq, fiber_top, ← PCut.copies_top, PCut.size_copies, size_top, System.norm, mul_one]

lemma Cut.rk_zero (A : Cut (El X) I) (n) (h : ∀ i, (I.supp i).card ≠ n) :
    A.rk (Finset.range n) = 0 := by
  have : IsEmpty (I.fiber (Finset.range n)) :=
    ⟨fun i => h i.val (by rw [i.property, Finset.card_range])⟩
  exact le_antisymm ((rk_mono le_top _).trans (by simp [rk_top])) (A.rk_nonneg _)

namespace Obj

variable (A B : Obj (El X))

def coeff (n : ℕ) : ℝ := length A (Finset.range n)

lemma length_card [Equivariant X] (s) : length A s = A.coeff s.card := by
  rw [coeff, length_obj, Pi.sub_apply, A.num.rk_card s, A.den.rk_card s]
  rfl

lemma coeff_zero (n) (h : ∀ i, (A.shape.supp i).card ≠ n) : A.coeff n = 0 := by
  rw [coeff, length_obj, Pi.sub_apply, A.num.rk_zero n h, A.den.rk_zero n h, sub_self]

lemma coeff_tensor [Equivariant X] (n) :
    (A ⊗ B).coeff n =
      ∑ k ∈ Finset.range (n+1), (n.choose k : ℝ) * (A.coeff k * B.coeff (n-k)) := by
  have h : ∀ a ∈ (Finset.range n).powerset, a.card ∈ Finset.range (n+1) :=
    fun a ha => Finset.mem_range.mpr (Nat.lt_succ_of_le
      ((Finset.card_le_card (Finset.mem_powerset.mp ha)).trans (Finset.card_range _).le))
  rw [coeff, length_tensor, cauchy, ← Finset.sum_fiberwise_of_maps_to h]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [← Finset.powersetCard_eq_filter]
  calc
    _ = ∑ _a ∈ (Finset.range n).powersetCard k, A.coeff k * B.coeff (n-k) := by
      refine Finset.sum_congr rfl (fun a ha => ?_)
      obtain ⟨ha, hk⟩ := Finset.mem_powersetCard.mp ha
      rw [length_card, length_card, Finset.card_sdiff_of_subset ha, Finset.card_range, hk]
    _ = _ := by simp

lemma wt_pos (n) : 0 < wt X n :=
  div_pos (pow_pos System.pos _) (by exact_mod_cast Nat.factorial_pos _)

lemma wt_choose {k n : ℕ} (h : k ≤ n) :
    wt X n * n.choose k = wt X k * wt X (n-k) := by
  unfold wt
  rw [div_mul_div_comm, ← pow_add, Nat.add_sub_of_le h, div_mul_eq_mul_div]
  have hp (m : ℕ) : (m.factorial : ℝ) ≠ 0 := by positivity
  rw [div_eq_div_iff (hp _) (mul_ne_zero (hp _) (hp _)), mul_assoc]
  congr 1
  rw [← mul_assoc]
  exact_mod_cast Nat.choose_mul_factorial_mul_factorial h

def mass : ℝ := ∑' n, wt X n * A.coeff n

lemma summable : Summable (fun n => wt X n * A.coeff n) := by
  obtain ⟨d, hd⟩ := A.shape.bound
  refine summable_of_ne_finset_zero (s := Finset.range (d+1)) (fun n hn => ?_)
  have : d < n := by simpa [Nat.succ_le_iff] using hn
  rw [A.coeff_zero _ (fun i => ((hd i).trans_lt this).ne), mul_zero]

private lemma summable_norm : Summable (fun n => ‖wt X n * A.coeff n‖) := by
  simpa [Real.norm_eq_abs] using A.summable.abs

lemma mass_tensor [Equivariant X] : (A ⊗ B).mass = A.mass * B.mass := by
  unfold mass
  rw [tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm A.summable_norm B.summable_norm]
  refine tsum_congr (fun n => ?_)
  rw [coeff_tensor, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun k hk => ?_)
  rw [← mul_assoc, wt_choose (Nat.le_of_lt_succ (Finset.mem_range.mp hk))]
  ring

def analytic : Len (Obj (El X)) ℝ where
  toFun := mass
  zero' h := by simp [mass, coeff, length.zero' h]
  iso' e := by simp [mass, coeff, length.iso' e]
  nonneg' Y := tsum_nonneg (fun _ => mul_nonneg (wt_pos _).le (length.nonneg' Y _))
  exact' {S} h := by
    unfold mass
    rw [← S.X₁.summable.tsum_add S.X₃.summable]
    simp [coeff, length.exact' h, mul_add]

instance [Equivariant X] : Length (Obj (El X)) :=
  .ofLen analytic (by
    intro Y h
    have pos n : 0 ≤ wt X n * Y.coeff n := mul_nonneg (wt_pos _).le (length.nonneg' Y _)
    have hh n := le_antisymm ((Y.summable.le_tsum n (fun i _ => pos i)).trans h.le) (pos n)
    apply faithful
    funext s
    rw [length_card]
    exact (mul_eq_zero.mp (hh _)).resolve_left (wt_pos _).ne')

variable [Equivariant X]

lemma len_top (p : A.num = ⊤) (q : A.den = ⊥)
    (d : ℕ) (hd : ∀ i, (A.shape.supp i).card = d)
    (u : Unique (A.shape.fiber (Finset.range d))) :
    len A = wt X d := by
  let := u
  change A.mass = _
  rw [mass, tsum_eq_single d]
  · simp [coeff, length_obj, p, q, Cut.rk_top]
  · intro n hn
    rw [A.coeff_zero _ (fun i => (hd i).trans_ne hn.symm), mul_zero]

instance : Length.Multiplicative (Obj (El X)) where
  len_tensor Y Z := mass_tensor Y Z
  len_unit := by
    rw [len_top (𝟙_ (Obj (El X))) rfl rfl 0 (fun _ => rfl)
      ⟨⟨⟨(),rfl⟩⟩, fun _ => Subtype.ext (Subsingleton.elim (α := Unit) _ _)⟩]
    simp [wt]

end Obj

/-! ### Pointwise ratio rule -/

def Reads (A : Cut (El X) I) (f : I → Subobject X) : Prop :=
  ∀ x, x ∈ A ↔ ∀ i, x i ∈ f i

namespace Reads

variable {A B : Cut (El X) I} {f g : I → Subobject X}

lemma bot : Reads (⊥ : Cut (El X) I) (fun _ => ⊥) := by
  intro x
  simp [funext_iff]

lemma inf (h : Reads A f) (h' : Reads B g) :
    Reads (A ⊓ B) (fun i => f i ⊓ g i) := by
  intro x
  simp [h x, h' x, forall_and]

lemma sup (h : Reads A f) (h' : Reads B g) :
    Reads (A ⊔ B) (fun i => f i ⊔ g i) := by
  intro x
  rw [Cut.mem_sup]
  simp only [FM.mem_sup]
  constructor
  · rintro ⟨y, hy, z, hz, rfl⟩ i
    exact ⟨_, (h y).mp hy i, _, (h' z).mp hz i, rfl⟩
  · intro hx
    choose y hy using hx
    choose z hz e using fun i => (hy i).2
    exact ⟨y, (h y).mpr fun i => (hy i).1, z, (h' z).mpr hz, funext e⟩


lemma ratio [Equivariant X] {Y : Obj (El X)} (hy : Y.den = ⊥)
    {S : Subobject Y} {f g : Y.shape → Subobject X}
    (h : Reads (readCut S) f) (h' : Reads Y.num g) (c : ℝ)
    (hr : ∀ i, size (f i) = size (g i) * c) :
    size S = len Y * c := by
  change (S : Obj (El X)).mass = Y.mass * c
  unfold Obj.mass
  rw [← tsum_mul_right]
  refine tsum_congr (fun n => ?_)
  let := Fintype.ofFinite (Y.shape.fiber (Finset.range n))
  unfold Obj.coeff
  rw [length_obj Y, Len.len_subobject, size_readCut, hy, Cut.rk_bot, sub_zero, sub_zero,
      Cut.rk_eq, Cut.rk_eq]
  rw [(readCut S).fiber_pointwise f h, Y.num.fiber_pointwise g h']
  unfold PCut Power
  rw [size_directSum, size_directSum, mul_assoc, Finset.sum_mul]
  simp_rw [hr]

end Reads
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Purify.Species

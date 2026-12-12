module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.TwistCost
import Mathlib.Analysis.Subadditive

/-!
# Twist limit

Fekete's lemma and passage to the limit finish `t:twist`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.Twist

open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice
open scoped Classical

open Equiv Filter Topology OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate

variable {K : Type} [Field K] {S : Finset Plane} (p : Price K Plane)

/-- Twist price. -/
def twistPrice (x : Obj K (Pages S)) : ℝ :=
  -sInf ((fun n => -cost p (full (Fin n)) x / n) '' Set.Ici 1)

variable [PriceCorrespondence] [Nonempty ↥S] (copy : CopyLaw)
include copy

/-- The net cost per lane tends to the twist price, and is bounded above by it. -/
lemma twistPrice_limit (x : Obj K (Pages S)) :
    Tendsto (fun n => cost p (full (Fin n)) x / n) atTop (𝓝 (twistPrice p x)) ∧
      ∀ n, 0 < n → cost p (full (Fin n)) x / n ≤ twistPrice p x := by
  obtain ⟨C, hC⟩ := cost_bound p x
  have hb : BddBelow (Set.range fun n => -cost p (full (Fin n)) x / n) := by
    refine ⟨min (-C) 0, ?_⟩
    rintro _ ⟨n, rfl⟩
    rcases n.eq_zero_or_pos with rfl | hn
    · simp
    refine (min_le_left _ _).trans ?_
    dsimp only
    rw [neg_div, neg_le_neg_iff, div_le_iff₀' (by positivity : 0 < (n:ℝ))]
    simpa using hC (Fin n)
  have hs : Subadditive (fun n => -cost p (full (Fin n)) x) := by
    intro m n
    simpa only [← neg_add, neg_le_neg_iff] using cost_add p copy x m n
  rw [show twistPrice p x = -hs.lim by rw [twistPrice, Subadditive.lim]]
  constructor
  · simpa only [neg_div, neg_neg] using (hs.tendsto_lim hb).neg
  · intro n hn
    rw [← neg_le_neg_iff, neg_neg, ← neg_div]
    exact hs.lim_le_div hb hn.ne'

lemma cost_le {N I : Type} [Fintype N] [Nonempty N] [Finite I] [Nonempty I]
    (π : I → Perm N) (x : Obj K (Pages S)) :
    cost p π x ≤ Fintype.card N * twistPrice p x := by
  apply (cost_list_le p π copy x).trans
  rw [cost_congr p x (Fintype.equivFin N)]
  exact (div_le_iff₀' (by positivity)).mp ((twistPrice_limit p copy x).2 _ Fintype.card_pos)

lemma twistPrice_laws : CoreLaws p (twistPrice (S := S) p) := by
  have lim := fun x : Obj K (Pages S) => (twistPrice_limit p copy x).1
  have factor {x : Obj K (Pages S)} {y} (hx : x ≠ 0) (hy : y ≠ 0)
      {f} (hf : f = page1 S ∨ f = page2 S) :
      twistPrice p (x * Obj.map f y) = twistPrice p x + p y := by
    refine tendsto_nhds_unique (lim _) (((lim x).add_const _).congr' ?_)
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [cost_factor _ _ hx hy hf, Fintype.card_fin, add_div, mul_div_cancel_left₀]
    positivity
  exact {
    zero := tendsto_nhds_unique (lim _) (by simp [cost_zero])
    one := tendsto_nhds_unique (lim _) (by simp [cost_one])
    res := fun h => le_of_tendsto_of_tendsto' (lim _) (lim _) fun n =>
      div_le_div_of_nonneg_right (cost_res p _ h) (Nat.cast_nonneg _)
    mul_le := fun x y => le_of_tendsto_of_tendsto' (lim _) ((lim x).add (lim y)) fun n => by
      rw [← add_div]
      exact div_le_div_of_nonneg_right (cost_pair p _ copy _ _) (Nat.cast_nonneg _)
    mul_page1 := fun hx hy => factor hx hy (.inl rfl)
    mul_page2 := fun hx hy => factor hx hy (.inr rfl) }

variable {A : Type} [Finite A]

omit copy [PriceCorrespondence] in
/-- For a label on two pages the twist is the mirror tensor. -/
lemma twist_mirror (a : A → Plane) (b : Plane) (hb : b ∉ S) (D : Type) [Finite D] (n : ℕ) :
    twist (full (Fin n)) (Raw.label K (double a b S) D) = (mirrorRaw K a b S D n).obj := by
  rw [twist, mirrorRaw, ← tagObj_eq_stamp]
  apply tagObj_congr (Equiv.piComm (fun (_ : Fin n) (_ : Option A) => D))
  · intro s x y h i hi
    have e : s = foldPages (double a b S i) := by
      rw [hi]; cases i <;> simp [double]
    exact funext fun k => h _ e.symm k i rfl
  · intro σ x
    let y := pullLanes (Layout.shared (double a b S) D) (action S σ) x
    change (∏ k, shared (Option A) D K (y k)) = _
    have cond (z : Option A → D) : (∀ i j, z i = z j) ↔ ∀ i, z none = z (some i) := by
      refine ⟨fun h i => h .., fun h i j => ?_⟩
      have h' (i) : z none = z i := by cases i; rfl; exact h _
      exact (h' i).symm.trans (h' j)
    simp only [shared, cond, y, pull_shared, double, Option.elim_none, Option.elim_some,
      Function.comp_apply, action_page1, Perm.one_apply, action_page2, ite_eq_right hb,
      Finset.prod_boole, Finset.mem_univ, forall_true_left, funext_iff]
    exact if_congr forall_comm rfl rfl

lemma mirror_limit (a : A → Plane) (b : Plane) (hb : b ∉ S)
    (D : Type) [Finite D] [Nonempty D] :
    Tendsto (fun n => (p (mirrorRaw K a b S D n).obj -
      wid p S * bits (Equiv.Perm (Fin n))) / n) atTop
      (𝓝 (twistPrice p (Raw.label K (double a b S) D).obj)) :=
  (twistPrice_limit p copy _).1.congr (fun n => by
    rw [cost_eq _ _ (Raw.label_ne _ _ _), twist_mirror _ _ hb])

end OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.Twist

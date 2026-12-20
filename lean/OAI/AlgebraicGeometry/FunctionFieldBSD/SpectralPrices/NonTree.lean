module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.SpectralPrices.Spec
import OAI.AlgebraicGeometry.FunctionFieldBSD.SpectralPrices.Exact
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
If all Bursa prices obeyed the tree condition, a crossing could
be resolved.

Adapts `OAI.NumberTheory.Transcendence.Tensor.Tropical.Crossing` and
`OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Square` for exact mod p.
-/

noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Prices

open Filter
open OAI.NumberTheory.Transcendence.Tensor WireGeometry Diagonal Crossing
open OAI.NumberTheory.Transcendence.Schanuel.TensorPrice
open scoped Pointwise

variable (p : ℕ) [Fact p.Prime]
local notation "K" => ZMod p

abbrev S := Fin 4

variable {p} in
lemma span {X : Type} [Fintype X] (t : X → K) (W : Finset (X → K))
    (b : ℝ) (h : ∀ f : X → K, (∀ x, ShortEntry b (f x)) →
      (∀ w ∈ W, ∑ x, f x * w x = 0) → ∑ x, f x * t x = 0) :
    ∃ c : W → K, t = ∑ i, c i • i.1 := by
  classical
  simp_rw [eq_comm (a:=t)]
  apply (Submodule.mem_span_range_iff_exists_fun _).mp
  by_contra hmem
  obtain ⟨g,ne,zero⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hmem inferInstance
  let f x := g (fun j => if x = j then 1 else 0)
  have eq (u : X → K) : ∑ x, f x * u x = g u := by
    conv => rhs; rw [pi_eq_sum_univ u]
    simp [f, mul_comm]
  apply ne
  rw [← eq]
  apply h
  · intro _ _
    exact (not_infinite_iff_finite.mpr inferInstance (inferInstance : Infinite K)).elim
  intro w hw
  rw [eq, ← Submodule.mem_bot K, ← zero]
  exact ⟨_, Submodule.subset_span (Set.mem_range_self (⟨w,hw⟩ : W)), rfl⟩

abbrev pair (a b c d : S) (w : ℕ) :=
  (Raw.edge K a b (Label w)).prod (Raw.edge K c d (Label w))

abbrev cross := pair p 0 2 1 3
abbrev horiz := pair p 0 1 2 3
abbrev vert := pair p 1 2 0 3

def sides : Set (Obj K S) := {(horiz p 1).obj, (vert p 1).obj}

lemma pair_ne (a b c d : S) : (pair p a b c d 1).obj ≠ 0 :=
  by rw [pair, Raw.prod_obj]; exact mul_ne_zero (Raw.edge_ne _ _ _ _) (Raw.edge_ne _ _ _ _)

lemma pair_pow (a b c d : S) (w : ℕ) :
    (pair p a b c d 1).obj ^ w = (pair p a b c d w).obj := by
  have e : (Fin w → Label 1) ≃ Label w :=
    Fintype.equivOfCardEq (by simp [Label])
  simp only [pair, Raw.prod_obj, mul_pow, Raw.edge_pow, Raw.edge_equiv _ _ _ e]

lemma buy (h : ∀ P : Price K S, ¬ NonTree P.d) :
    AsymptoticSpan (cross p 1).obj (sides p) := by
  refine AsymptoticOrder.buy (AsymptoticOrder.of_prices {(cross p 1).obj} (sides p) (Set.finite_singleton _)
    ⟨_, rfl, pair_ne p _ _ _ _⟩ ((Set.finite_singleton _).insert _) ⟨_, .inl rfl, pair_ne p _ _ _ _⟩ ?_) rfl
  rintro P _ rfl
  have cost (a b c d : S) :
      P (pair p a b c d 1).obj = P.d a b + P.d c d := by
    rw [pair, Raw.prod_obj]; exact P.mul (Raw.edge_ne _ _ _ _) (Raw.edge_ne _ _ _ _)
  have g : P (cross p 1).obj ≤ max (P (horiz p 1).obj) (P (vert p 1).obj) := by
    rw [cost, cost, cost, P.d_symm 1 2, add_comm (P.d 2 1)]
    exact le_of_not_gt fun e => h P ⟨0,2,1,3,e⟩
  rcases le_max_iff.mp g with g|g
  · exact ⟨_, .inl rfl, g⟩
  · exact ⟨_, .inr rfl, g⟩

abbrev boundary (u v : ℕ) := (horiz p u).prod (vert p v)

variable {p}

lemma boundary_of_mem {w x} (h : x ∈ sides p ^ w) :
    ∃ u v, u + v = w ∧ x = (boundary p u v).obj := by
  suffices ∃ u v, u + v = w ∧ x = (horiz p 1).obj^u * (vert p 1).obj^v by
    obtain ⟨u,v,rfl,rfl⟩ := this
    exact ⟨u,v,rfl,by rw [pair_pow, pair_pow, ← Raw.prod_obj]⟩
  induction w generalizing x with
  | zero =>
    rw [pow_zero] at h
    exact ⟨0,0,rfl,by simpa using h⟩
  | succ w ih =>
    rw [pow_succ] at h
    obtain ⟨y,hy,z,hz,rfl⟩ := h
    obtain ⟨u,v,rfl,rfl⟩ := ih hy
    rcases hz with rfl|rfl
    · exact ⟨u+1,v,by omega,by rw [pow_succ,mul_right_comm]⟩
    · exact ⟨u,v+1,rfl,by rw [pow_succ,← mul_assoc]⟩

variable {w u v : ℕ}

abbrev diag (i j : Label u) (a b : Label v) : (boundary p u v).X :=
  (((i, i), (j, j)), ((a, a), (b, b)))

abbrev same (x : Label w) : (cross p w).X := ((x, x), (x, x))

lemma diag_sum (g : (boundary p u v).X → K) :
    ∑ y, (boundary p u v).val y * g y =
      ∑ i, ∑ j, ∑ a, ∑ b, g (diag i j a b) := by
  change ∑ y, (wire _ K y.1.1 * wire _ K y.1.2 *
    (wire _ K y.2.1 * wire _ K y.2.2)) * g y = _
  simp only [Fintype.sum_prod_type, mul_assoc, ← Finset.mul_sum]
  simp [wire, diag]

lemma table (he : u+v = w) (hp : p ≤ 2^w)
    (g : (cross p w).X → K)
    (hg : (boundary p u v).obj.Res (Raw.of (cross p w).lay g).obj)
    (c : K) :
    ∃ t : Term w, t.Small 1 ∧
      ∀ a b d e, c * g ((a,d),(b,e)) = (t.contract a b d e : K) := by
  obtain ⟨k,hk,eq⟩ := (Layout.res_iff ..).mp (Obj.res_obj.mp hg)
  change ∀ y, g y = _ at eq
  obtain ⟨f,hf,fac⟩ := ((Layout.pure_const _ c).mul hk).factor_all
  let T (s : S) : Table w u v := fun x i a =>
    (f s (diag i i a a, same x)).val
  have ht s x i a : |T s x i a| ≤ 2^(1*w) := by
    dsimp [T]
    rw [one_mul, abs_of_nonneg (Int.natCast_nonneg _)]
    exact_mod_cast (ZMod.val_lt _).le.trans hp
  refine ⟨⟨u,v,he.le,T 0,T 1,T 2,T 3,0⟩, ⟨?_,ht _,ht _,ht _,ht _⟩, ?_⟩
  · simp
  intro a b d e
  rw [eq, diag_sum]
  simp only [Term.contract, Finset.mul_sum, Int.cast_sum]
  iterate 4
    refine Finset.sum_congr rfl (fun _ _ => ?_)
  rw [fac, Fin.prod_univ_four]
  simp only [T, Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val]
  iterate 3
    refine congrArg₂ (· * ·) ?_ ?_
  all_goals
    refine hf _ _ _ ?_
    simp +decide [diag, same, cross, boundary, horiz, vert, pair, Raw.edge,
      Raw.prod, Raw.of, Layout.wire]

variable (p)

public theorem non_tree :
    ∃ P : Price K (Fin 4), NonTree P.d := by
  classical
  by_contra! h
  apply impossible (Fact.out (p := p.Prime)).two_le
  intro D hD
  obtain ⟨A,-,sub,ev⟩ := buy p h 0 (1/(2*D)) (by positivity)
  filter_upwards [ev, eventually_ge_atTop p, eventually_ge_atTop D] with w ticket wp wd
  obtain ⟨W,card,word,test⟩ := ticket _ (cross p w).lay (cross p w).val (pair_pow p _ _ _ _ w).symm
  obtain ⟨c,eq⟩ := span _ W _ test
  have term (i : W) : ∃ t : Term w, t.Small 1 ∧
      ∀ a b d e, c i * i.val ((a,d),(b,e)) = (t.contract a b d e : K) := by
    obtain ⟨x,hx,res⟩ := goods_of_word (words_mono sub (word _ i.2))
    obtain ⟨u,v,e,rfl⟩ := boundary_of_mem hx
    exact table e (wp.trans Nat.lt_two_pow_self.le) i.val res (c i)
  choose t ht cost using term
  refine ⟨W, inferInstance, t, ?_, ht, fun a b d e => ?_⟩
  · rw [Fintype.card_coe]
    rw [← Nat.cast_le (α := ℝ)]
    refine card.trans ?_
    rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    rw [one_div, inv_mul_le_iff₀ (by positivity)]
    have := Nat.lt_div_mul_add (a := w) hD
    have := Nat.div_pos wd hD
    exact_mod_cast (show w ≤ 2 * D * (w / D) by nlinarith)
  · simp_rw [← cost]
    have val : (cross p w).val ((a,d),(b,e)) =
        if a = d ∧ b = e then 1 else 0 := by
      change wire _ K (a,d) * wire _ K (b,e) = _
      by_cases e : a = d <;> simp [wire, e]
    rw [← val, eq]
    simp

end OAI.AlgebraicGeometry.FunctionFieldBSD.Prices

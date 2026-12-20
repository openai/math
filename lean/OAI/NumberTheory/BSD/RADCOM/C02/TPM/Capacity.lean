module

public import OAI.NumberTheory.BSD.RADCOM.C02.TPM.Fabric
import OAI.NumberTheory.BSD.RADCOM.C02.TPM.Tangent
import OAI.NumberTheory.BSD.RADCOM.C02.TPM.Resource
import OAI.NumberTheory.BSD.RADCOM.C02.TPM.IceLimits
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Restrict

/-!
# Capacity theorem
-/

noncomputable section

open Filter Topology OAI.NumberTheory.RankCircuits
open scoped Classical

namespace OAI.NumberTheory.BSD.RADCOM.TPM.Tile

variable {S I : Type} [Fintype I]
variable (p : Ice S ℚ) (o : S) (f : I → S) (a b : ℕ) (c : ℝ)
  (h : ∀ k : ℕ, Cap p o f (k*a) (k*b) (k*c))

lemma bill_pull {T : Type} (q : Ice (T ⊕ I) ℚ) (g : S → T) :
    bill o f (q.pull (Sum.map g id)) a b = bill (g o) (g ∘ f) q a b := by
  simp only [bill, QPrice.pull_dist, Sum.map_inl, Sum.map_inr, id_eq, Function.comp_apply]
  rw [QPrice.pull_width,QPrice.pull_width,QPrice.pull_width,Finset.image_image,
    show Sum.map g id ∘ star o = (star (g o) : Option I → _) from funext (by rintro (_|_) <;> rfl)]

lemma bound (q : Ice (S ⊕ I) ℚ) (ha : 0 < a) (hq : bill o f q a b ≤ c) (i : I) :
    q.dist (.inr i) (.inl o) ≤ c / Real.log 2 / a := by
  apply (le_div_iff₀' (by positivity)).mpr
  rw [le_div_iff₀ (Real.log_pos one_lt_two)]
  refine le_trans (mul_le_mul_of_nonneg_right (le_add_of_le_of_nonneg
    (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)) (mul_nonneg (Nat.cast_nonneg _)
      (Finset.sum_nonneg fun _ _ => q.dist_nonneg ..))) (Real.log_nonneg (by simp))) hq
  have w := (q.pull (star o)).width_mono (Finset.subset_univ {some i, none})
  rw [← QPrice.dist_eq, QPrice.pull_dist] at w
  exact w

include h

lemma finite_trial (s : Finset S) :
    ∃ q : Ice (S ⊕ I) ℚ, bill o f q a b ≤ c ∧
      ∀ x ∈ s, ∀ y ∈ s, q.dist (.inl x) (.inl y) = p.dist x y := by
  let t := insert o (s ∪ Finset.univ.image f)
  let g (x : S) : t := if h : x ∈ t then ⟨x,h⟩ else ⟨o,Finset.mem_insert_self ..⟩
  have gval (x) (hx : x ∈ t) : (g x).val = x := by simp [g,hx]
  have h' (k : ℕ) : Cap (p.pull Subtype.val) (g o) (g ∘ f) (k*a) (k*b) (k*c) := by
    rw [cap_pull,gval o (Finset.mem_insert_self ..),
      show Subtype.val ∘ g ∘ f = f from funext fun i => gval _ (by simp [t])]
    exact h k
  obtain ⟨q,d,w⟩ := finite_dual _ _ _ _ _ _ h'
  refine ⟨q.pull (Sum.map g id), by rwa [bill_pull], fun x hx y hy => ?_⟩
  rw [QPrice.pull_dist,Sum.map_inl,Sum.map_inl,d,QPrice.pull_dist,
    gval x (by simp [t,hx]),gval y (by simp [t,hy])]

lemma dual (ha : 0 < a) :
    ∃ q : Ice (S ⊕ I) ℚ, bill o f q a b ≤ c ∧
      ∀ x y, q.dist (.inl x) (.inl y) = p.dist x y := by
  let u : Ultrafilter (Finset S) := Ultrafilter.of atTop
  choose trial w d using finite_trial p o f a b c h
  have ev (x y) : ∀ᶠ s in u.toFilter, (trial s).dist (.inl x) (.inl y) = p.dist x y := by
    refine Ultrafilter.of_le _ ?_
    filter_upwards [eventually_finset_mem_atTop x, eventually_finset_mem_atTop y] with s hx hy
      using d s x hx y hy
  have bd (z) : ∃ C, ∀ᶠ s in u.toFilter, (trial s).dist z (.inl o) ≤ C := by
    cases z with
    | inl x => exact ⟨_, (ev x o).mono fun _ => le_of_eq⟩
    | inr i => exact ⟨_, .of_forall fun s => bound _ _ _ _ _ _ ha (w s) i⟩
  obtain ⟨q,m⟩ := Ice.limit u trial _ bd
  have t : Tendsto (fun s => bill o f (trial s) a b) u.toFilter (𝓝 (bill o f q a b)) :=
    (((QPrice.Converges.width (m.pull _) _).const_mul _).add
      ((tendsto_finsetSum _ (fun i _ => m.dist ..)).const_mul _)).mul_const _
  exact ⟨q, le_of_tendsto t (.of_forall w),
    fun x y => tendsto_nhds_unique_of_eventuallyEq (m.dist ..) tendsto_const_nhds (ev x y)⟩

omit h

open OAI.NumberTheory.Transcendence.Tensor

lemma cap_zero : Cap p o f 0 0 0 := by
  intro C D _ _ _ _ hC hD v
  rw [pow_zero,Nat.card_eq_one_iff_unique] at hC hD
  have sub := hC.1
  have := hD.1
  rw [show loom o f C D = Layout.atom o _ by ext i x y; simp [Subsingleton.elim x y], p.atom]

public theorem capacity : Capacity := by
  intro K S _ _ m hm p f hd c L h
  let e := Rat.castHom K
  let p' : Ice S ℚ := Ice.ofPrice (p.price.restrict e (fun x => by simp [OAI.NumberTheory.ExtendedRiemannHypothesis.trivAV_apply]))
  let n := Nat.card (Sign m)
  let l := L+1
  have hl : 0 < l := Nat.succ_pos _
  have caps (k : ℕ) : Cap p' (f 0) (f ∘ dir) (k*(l*n)) (k*(l*m)) (k*(l*c)) := by
    rcases k.eq_zero_or_pos with rfl|hk
    · simpa using cap_zero p' (f 0) (f ∘ dir)
    rw [← mul_assoc, ← mul_assoc k l, ← mul_assoc (k:ℝ), ← Nat.cast_mul]
    intro C D _ _ _ _ hC hD v
    change p.real _ (e ∘ fabric v) ≤ _
    rw [show e ∘ fabric v = fabric (fun i x y => e (v i x y)) by ext; simp [fabric]]
    exact h _ ((Nat.le_succ L).trans (Nat.le_mul_of_pos_left l hk)) _ _ hC hD _
  obtain ⟨q,w,d⟩ := dual _ _ _ _ _ _ caps (Nat.mul_pos hl Nat.card_pos)
  have flat (x y) : q.dist (.inl (f x)) (.inl (f y)) = dist x y := by
    rw [d, ← hd, QPrice.dist_eq,QPrice.dist_eq, Ice.ofPrice_width _ (Finset.insert_nonempty ..)]
  have u := Ice.cube_cost hm q _ flat Sum.inr
  have eq : Finset.univ.image (star (f 0)) =
      insert (.inl (f 0)) (Finset.univ.image (Sum.inr (β := Sign m))) := by
    ext
    simp [star,Option.exists,eq_comm]
  rw [bill,QPrice.pull_width,eq,Nat.cast_mul,Nat.cast_mul] at w
  apply le_of_mul_le_mul_left _ (show 0 < (l:ℝ) by positivity)
  simp only [Function.comp_apply] at w
  linear_combination (l * Real.log 2) * u + w

end OAI.NumberTheory.BSD.RADCOM.TPM.Tile

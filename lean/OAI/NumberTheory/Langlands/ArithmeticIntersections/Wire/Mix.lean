module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Wire.Merge.Shear

/-!
# Removing the twist

Signed price dominates unsigned. Add a second set of tags for the edge
pebble, displaced by `a • H`, then translate the entire edge system
by `t • H`. For `t=1` and `t=1-a`, the sign twist can be applied
locally, so signed price equals unsigned price (constant in `t`).
By convexity signed dominates unsigned at 0. Then let `a` go to 0.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open OAI.NumberTheory.Langlands.Tensor
open scoped Classical

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Wire

variable {K : Type} [Field K]

lemma Fare.toll_convex_right {α β X : Type} [Finite α] [Nonempty α] [Finite β] [Nonempty β]
    (p : Fare K) (T : Tape ℂ α) (U : Tape X β) (t : α × β → Kˣ)
    (x y z : X → ℂ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : a+b = 1) (hz : ∀ i, z i = a • x i + b • y i) :
    p.toll (T.prod (U.map z)) t ≤
      a * p.toll (T.prod (U.map x)) t + b * p.toll (T.prod (U.map y)) t := by
  let S : Tape (ℂ ⊕ X) (α × β) := (T.map Sum.inl).prod (U.map Sum.inr)
  have e (x : X → ℂ) : T.prod (U.map x) = S.map (Sum.elim id x) := by
    unfold S
    simp only [Tape.map_prod, Tape.map_map]
    rw [show T.map (Sum.elim id x ∘ Sum.inl) = T by ext <;> simp]
    rfl
  rw [e x, e y, e z]
  refine p.toll_convex S t _ _ _ ha hb h ?_
  rintro (w|w)
  · change w = a • w + b • w
    rw [← add_smul, h, one_smul]
  · exact hz _

namespace Merge

variable (p : Fare K)

/-- When the edge bit is available at each of the two right vertices,
we can apply the twist locally. -/
lemma aligned (q : R → Point) (U : Tape ℂ Bool)
    (h : ∀ j a b, U.fmt.eqAt (q (true,j)).1 a b → a=b) :
    p.toll ((Tape.hot q).prod U) (twist K) = p.cost ((Tape.hot q).prod U) := by
  let d (j : Bool) (i : R × Bool) : Kˣ :=
    if i.1 = (true,j) ∧ i.2 then -1 else 1
  have e : twist K = fun i => d false i * d true i := by
    funext ⟨⟨s,j⟩,b⟩
    cases s <;> cases j <;> cases b <;> simp [twist, d]
  have l (j) (a b) (e : ((Tape.hot q).prod U).fmt.eqAt (q (true,j)).1 a b) :
      d j a = d j b := by simp [d, e.1 (true,j) rfl, h j _ _ e.2]
  rw [e, p.toll_site _ _ _ _ (l false), p.toll_eq_cost _ _ _ (l true)]

variable (H V : Point)

def tags : Tape R Bool where
  fmt := .diag Finset.univ Finset.univ_nonempty
  score j := (H + edge V j).2
  valid := .diag ..

def loc (a t : ℝ) (j : R) : ℂ :=
  (H + edge V j.2).1 + (t + if j.1 then a else 0) • H.1

def D (a t : ℝ) : Tape ℂ Bool :=
  (tags H V).map (loc H V a t)

lemma D_eqAt (a t x i j) : (D H V a t).fmt.eqAt x i j ↔
    ∀ k, loc H V a t k = x → i=j := by simp [D, tags]

lemma D_zero : D H V 0 0 = Tape.hot (fun j => H + edge V j) := by
  rw [Tape.hot_bool]
  refine Tape.ext (fun x i j => ?_) (fun _ => rfl)
  simp [D_eqAt, R, loc, or_imp]
  simp only [eq_comm]

lemma D_mono (a) : p.cost (D H V 0 0) ≤ p.cost (D H V a 0) := by
  refine p.cost_read _ _ (fun x i j => ?_) (fun _ => le_rfl)
  rw [D_eqAt, D_eqAt]
  exact fun h k e => h (false,k.2) (by rw [← e]; simp [loc])

lemma D_translate (a t) : p.cost (D H V a t) = p.cost (D H V a 0) := by
  rw [← p.cost_translate (D H V a 0) (t • H.1)]
  unfold D
  have e : loc H V a t = (t • H.1 + ·) ∘ loc H V a 0 := by
    funext k
    simp only [Function.comp_apply, loc, zero_add, add_smul]; abel
  rw [Tape.map_map, e]

abbrev T : Tape ℂ R := Tape.hot (square (H+H) V)

def signed (a t : ℝ) : ℝ :=
  p.toll ((T H V).prod (D H V a t)) (twist K)

lemma signed_aligned (a t : ℝ) (b : Bool) (he : t + (if b then a else 0) = 1) :
    signed p H V a t = p.cost (T H V) + p.cost (D H V a 0) := by
  unfold signed T
  rw [aligned, p.cost_prod, D_translate]
  intro j
  simp only [D_eqAt]
  intro _ _ h
  apply h (b,j)
  simp [loc, square, edge, he]; abel

lemma signed_zero (a : ℝ) (ha : 0 < a) (hb : 0 ≤ 1-a) :
    p.cost (T H V) + p.cost (D H V 0 0) ≤
      (1-a) * signed p H V 0 0 + a * signed p H V 1 0 := by
  have c : signed p H V a (1-a) ≤
      a * signed p H V a 0 + (1-a) * signed p H V a 1 := by
    apply p.toll_convex_right _ _ _ _ _ _ ha.le hb (by ring)
    intro i; unfold loc; module
  rw [signed_aligned p H V a (1-a) true (by simp),
    signed_aligned p H V a 1 false (by simp)] at c
  calc
    _ ≤ p.cost (T H V) + p.cost (D H V a 0) :=
      add_le_add le_rfl (D_mono ..)
    _ ≤ signed p H V a 0 := (mul_le_mul_iff_right₀ ha).mp (by linarith only [c])
    _ ≤ _ := by
      apply p.toll_convex_right _ _ _ _ _ _ hb ha.le (by ring)
      intro i; unfold loc; split_ifs <;> module

open Filter
open scoped Topology

lemma double :
    p.W (square (H+H) V) + p.L V ≤ 2 * p.W (square H V) := by
  have h : p.cost (T H V) + p.cost (D H V 0 0) ≤ signed p H V 0 0 := by
    let f := fun a => (1-a) * signed p H V 0 0 + a * signed p H V 1 0
    have hf : Continuous f := by unfold f; fun_prop
    have e : signed p H V 0 0 = f 0 := by simp [f]
    rw [e]
    refine ge_of_tendsto (hf.continuousWithinAt (s := Set.Ioi 0)) ?_
    filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with a ha
    exact signed_zero p H V a ha.1 (sub_nonneg.mpr ha.2)
  unfold signed at h
  rw [D_zero] at h
  have h' := h.trans (shear_square p H V)
  change p.W (square (H+H) V) + p.W _ ≤ _ at h'
  rw [p.W_translate, ← add_assoc] at h'
  exact le_of_add_le_add_right h'

end Merge

namespace Fare

variable (p : Fare K)

lemma rectangle (H V : Point) :
    p.L H + p.L V ≤ p.W (square H V) := by
  let g H := p.L H + p.L V - p.W (square H V)
  have hb : BddAbove (Set.range g) := by
    refine ⟨p.L V, ?_⟩
    rintro _ ⟨x,rfl⟩
    have ge : p.L x ≤ p.W (square x V) :=
      p.W_select _ _ (fun j => (j,false)) (by simp [square, edge])
    unfold g; linarith
  have hd : (⨆ x, g x) ≤ (⨆ x, g x)/2 := by
    apply ciSup_le
    intro x
    suffices 2 * g x ≤ g (x+x) from by linarith [le_ciSup hb (x+x)]
    have e := p.L_smul x (show (0:ℝ) < 2 by norm_num)
    rw [two_smul] at e
    unfold g
    rw [e]
    linarith [Merge.double p x V]
  exact sub_nonpos.mp ((le_ciSup hb H).trans (by linarith))

end Fare
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Wire

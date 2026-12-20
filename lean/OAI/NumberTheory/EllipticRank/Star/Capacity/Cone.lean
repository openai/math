module

public import OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Tensor
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Envelope.Extract

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.EllipticRank.Star

namespace Capacity
open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Transcendence.Schanuel.TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis
open scoped Classical

variable {S T I X : Type}

abbrev lot [Finite X] (L : Layout S X) (t : X → ℚ) := (Raw.of L t).obj

/-- Witness that x is an ordinary binary sum. -/
inductive Split : Obj ℚ S → Obj ℚ S → Obj ℚ S → Prop
| atSum {X : Type} [Finite X] (L : Layout S X) (a b : X → ℚ) :
    Split (lot L (a+b)) (lot L a) (lot L b)

theorem Split.mul {x y z : Obj ℚ S} (h : Split x y z) (w : Obj ℚ S) :
    Split (x*w) (y*w) (z*w) := by
  obtain ⟨R,rfl⟩ := w.exists_rep
  cases h with
  | atSum L a b =>
    change Split (lot (L.prod R.lay) (tmul (a+b) R.val)) _ _
    rw [show tmul (a+b) R.val = tmul a R.val + tmul b R.val by ext; exact add_mul ..]
    exact .atSum _ _ _

theorem Split.thru (f : T → S) {x y z : Obj ℚ S} {a : Obj ℚ T}
    (h : Split x y z) (r : x.Res (Obj.map f a)) :
    ∃ b c, Split a b c ∧ y.Res (Obj.map f b) ∧ z.Res (Obj.map f c) := by
  obtain ⟨R,rfl⟩ := a.exists_rep
  cases h with
  | @atSum X _ L t u =>
    let := Fintype.ofFinite X
    rw [← Raw.map_obj, Obj.res_obj, Layout.res_iff] at r
    obtain ⟨k,hk,g⟩ := r
    let p (t : X → ℚ) (i : R.X) := ∑ x, t x * k (x,i)
    have e : R.val = p t + p u := by
      ext i
      simpa only [p, Pi.add_apply, add_mul, Finset.sum_add_distrib] using
        (g i : R.val i = ∑ x, (t + u) x * k (x,i))
    refine ⟨lot R.lay (p t), lot R.lay (p u), ?_, Layout.res_kernel t hk, Layout.res_kernel u hk⟩
    change Split (lot R.lay R.val) _ _
    rw [e]; exact .atSum _ _ _

/-- Exponential tensor price with crude triangle inequality. -/
structure Spot (S : Type) where
  q : Obj ℚ S →* ℝ
  nonneg : ∀ x, 0 ≤ q x
  zero : q 0 = 0
  res {x y} : x.Res y → q y ≤ q x
  K : ℝ
  hp : 0 < K
  triangle {x y z} : Split x y z → q x ≤ K * q y + K * q z

theorem Spot.pos (p : Spot S) {x : Obj ℚ S} (h : x ≠ 0) : 0 < p.q x :=
  lt_of_lt_of_le (by simp) (p.res (.one h))

variable {p : Spot S} {f : S → T}

/-- Suggested upper bounds for an extension. -/
structure Offers (p : Spot S) (f : S → T) where
  cheap : Obj ℚ T → ℝ → Prop
  pos {x a} : cheap x a → 0 < a
  mul {x y a b} : cheap x a → cheap y b → cheap (x*y) (a*b)
  old {x} : x ≠ 0 → cheap (Obj.map f x) (p.q x)
  sound {x a y} : cheap x a → x.Res (Obj.map f y) → p.q y ≤ a

namespace Offers
variable (o : Offers p f) {x y z : Obj ℚ T} {a b : ℝ}

lemma one : o.cheap 1 1 := by simpa using o.old (x := 1) one_ne_zero

/-- An upper bound on how much we can make with catalysts. -/
def Top (x : Obj ℚ T) (a : ℝ) : Prop :=
  ∀ {z b w}, o.cheap z b → (x*z).Res (Obj.map f w) → p.q w ≤ a*b

lemma top_nonneg (h : o.Top x a) : 0 ≤ a := by
  simpa [p.zero] using h (w := 0) o.one (by rw [map_zero]; exact .zero _)

lemma top_one : o.Top 1 1 := fun h r => by
  rw [one_mul] at r ⊢
  exact o.sound h r

lemma top_res (h : x.Res y) (g : o.Top x a) : o.Top y a :=
  fun c r => g c ((h.mul (.refl _)).trans r)

lemma top_split (h : Split x y z) (hy : o.Top y a) (hz : o.Top z b) :
    o.Top x (p.K * a + p.K * b) := by
  intro w c t hc r
  obtain ⟨_,_,g,ry,rz⟩ := (h.mul w).thru f r
  rw [add_mul, mul_assoc, mul_assoc]
  exact (p.triangle g).trans (add_le_add (mul_le_mul_of_nonneg_left (hy hc ry) p.hp.le)
    (mul_le_mul_of_nonneg_left (hz hc rz) p.hp.le))

private def Bounded (x : Obj ℚ T) : Prop :=
  ∃ c : ℝ, ∀ {y a}, o.Top y a → o.Top (x*y) (c*a)

private lemma bounded_res (h : (1 : Obj ℚ T).Res x) : o.Bounded x :=
  ⟨1, fun g => o.top_res (h.mul (.refl _)) (by simpa)⟩

private lemma bounded_split (h : Split x y z) (hy : o.Bounded y) (hz : o.Bounded z) :
    o.Bounded x := by
  obtain ⟨a,ha⟩ := hy
  obtain ⟨b,hb⟩ := hz
  refine ⟨p.K * a + p.K * b, fun g => ?_⟩
  rw [add_mul, mul_assoc, mul_assoc]
  exact o.top_split (h.mul _) (ha g) (hb g)

private lemma bounded (x : Obj ℚ T) : o.Bounded x := by
  obtain ⟨@⟨X, fin, L, t⟩, rfl⟩ := x.exists_rep
  let := Fintype.ofFinite X
  change o.Bounded (lot L t)
  rw [← Finset.univ_sum_single t]
  induction (Finset.univ : Finset X) using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, show lot L 0 = 0 from Raw.obj_zero.mpr rfl]
    exact o.bounded_res (.zero _)
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    refine o.bounded_split (.atSum ..) (o.bounded_res (.pure one_ne_zero ?_)) ih
    change L.Pure (Pi.single i (t i))
    rw [show Pi.single i (t i) = fun j => (if j = i then 1 else 0) * t i by
      funext j; by_cases e : j = i <;> simp [e]]
    exact (Layout.pure_eq L.local_id (L.local_const L i)).mul (L.pure_const _)

def g (x : Obj ℚ T) := sInf {a | o.Top x a}

lemma g_le (h : o.Top x a) : o.g x ≤ a :=
  csInf_le ⟨0, fun _ => o.top_nonneg⟩ h

lemma g_top (x) : o.Top x (o.g x) := by
  obtain ⟨a,h⟩ := o.bounded x
  have ha : o.Top x a := by rw [← mul_one x, ← mul_one a]; exact h o.top_one
  intro _ _ _ c r
  apply (div_le_iff₀ (o.pos c)).mp
  exact le_csInf ⟨a,ha⟩ (fun _ hb => (div_le_iff₀ (o.pos c)).mpr (hb c r))

lemma g_one : o.g 1 = 1 := by
  refine le_antisymm (o.g_le o.top_one) ?_
  simpa using o.g_top 1 (w := 1) o.one (by rw [map_one, mul_one])

lemma g_zero : o.g 0 ≤ 0 := by
  apply o.g_le
  intro z b w _ r
  have : Obj.map f w = 0 := of_not_not fun h => (r.ne h) (zero_mul _)
  rw [Obj.map_eq_zero] at this
  rw [this,p.zero,zero_mul]

lemma g_cheap (c : o.cheap x a) (t) : o.g (x*t) ≤ a * o.g t := by
  apply o.g_le
  intro z b w bz r
  rw [mul_comm x, mul_assoc] at r
  rw [mul_comm a, mul_assoc]
  exact o.g_top t (o.mul c bz) r

lemma g_old {x : Obj ℚ S} (hx : x ≠ 0) (t) :
    p.q x * o.g t ≤ o.g (Obj.map f x * t) := by
  rw [mul_comm, ← le_div_iff₀ (p.pos hx)]
  apply o.g_le
  intro z b w c r
  have g := o.g_top (Obj.map f x * t) (w := x*w) c
    (by rw [map_mul, mul_assoc]; exact (.mul (.refl _) r))
  rw [map_mul] at g
  rw [div_mul_eq_mul_div, le_div_iff₀ (p.pos hx), mul_comm (p.q w)]
  exact g

open Envelope

theorem extend : ∃ r : Spot T,
    (∀ x, r.q (Obj.map f x) = p.q x) ∧ ∀ x a, o.cheap x a → r.q x ≤ a := by
  have gn x := o.top_nonneg (o.g_top x)
  obtain ⟨q,hq,-⟩ := OrbitCone.extract gn o.g_one (fun x =>
    (o.bounded x).imp (fun _ h t => o.g_le (h (o.g_top t)))) 1
  have zero : q 0 = 0 := by
    refine le_antisymm (hq.bound (map_one q) ?_) (hq.nonneg gn _)
    simp only [zero_mul]; exact fun _ => o.g_zero
  have cheap x a (c : o.cheap x a) : q x ≤ a :=
    hq.bound (map_one q) (o.g_cheap c)
  have old x : q (Obj.map f x) = p.q x := by
    by_cases h : x = 0
    · simp [h,p.zero,zero]
    refine le_antisymm (cheap _ _ (o.old h)) ?_
    rw [← one_mul (q _), ← mul_one (p.q _)]
    nth_rw 1 [← map_one q]
    exact hq.coeff_le (by simp only [one_mul]; exact o.g_old h)
  refine ⟨⟨q,hq.nonneg gn,zero,?_,p.K,p.hp,?_⟩,old,cheap⟩
  · intro x y r
    exact hq.le fun _ => o.g_le (o.top_res (r.mul (.refl _)) (o.g_top _))
  · intro x y z s
    simpa using hq 1 (fun _ : Bool => p.K) x (fun b => if b then y else z) (by
      intro t
      simpa using o.g_le (o.top_split (s.mul t) (o.g_top _) (o.g_top _)))

end Offers
end Capacity
end OAI.NumberTheory.EllipticRank.Star

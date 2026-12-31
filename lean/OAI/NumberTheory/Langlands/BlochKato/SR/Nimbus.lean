module

public import OAI.NumberTheory.Langlands.BlochKato.Cal.SolarMidCAT
public import OAI.NumberTheory.Langlands.BlochKato.SR.Line
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.LinearCombination

/-!
# Solar isometry by reward saturation

We package properties of the readings in the core limit. Nothing
here requires the rays to be mapped between different spaces: we
work just with solar distances and reward increments. We propagate
solar isometry along a chart.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SR

open Filter
open scoped Topology

open Cal

variable {X : Type} [MetricSpace X]

/-- Solar distances at all depths. -/
abbrev Nimbus (X : Type) := ℝ → X → X → ℝ

namespace Nimbus

structure Law (D : Nimbus X) : Prop where
  nonneg {t} : 0 < t → ∀ x y, 0 ≤ D t x y
  symm {t} : 0 < t → ∀ x y, D t x y = D t y x
  tri {t} : 0 < t → ∀ x y z, D t x z ≤ D t x y + D t y z
  le {t} : 0 < t → ∀ x y, D t x y ≤ t * dist x y
  quad {t} : 0 < t → ∀ x y p z, SolarQuad
    (D t x y ^ 2) (D t x p ^ 2) (D t y p ^ 2)
    (D t x z ^ 2) (D t y z ^ 2) (D t p z ^ 2)

structure Reading (D : Nimbus X) (k : ℝ) (f : X → ℝ) : Prop where
  lip {t} : 0 < t → ∀ x y, SolarLip t k (f x) (f y) (D t x y ^ 2)
  mid {t} : 0 < t → ∀ x y p, SolarMid t k (f x) (f y) (f p)
    (D t x y ^ 2) (D t x p ^ 2) (D t y p ^ 2) (D (2*t) x y ^ 2)


def Full (D : Nimbus X) (x y : X) : Prop :=
  ∀ t, 0 < t → D t x y ^ 2 = t^2 * dist x y ^ 2

namespace Law
variable {D : Nimbus X}

lemma self (h : D.Law) {t} (ht : 0 < t) (x) : D t x x = 0 :=
  le_antisymm (by simpa using h.le ht x x) (h.nonneg ht x x)

lemma le_sq (h : D.Law) {t} (ht : 0 < t) (x y) :
    D t x y ^ 2 ≤ t^2 * dist x y ^ 2 := by
  rw [←mul_pow]
  exact pow_le_pow_left₀ (h.nonneg ht x y) (h.le ht x y) _

lemma swap (h : D.Law) {x y} (e : D.Full x y) : D.Full y x := by
  intro t ht; rw [h.symm ht, e t ht, dist_comm]

lemma full (h : D.Law) (x y)
    (sat : ∀ u, 0 < u → ∃ f, D.Reading (u^2 * dist x y ^ 2) f ∧
        u * dist x y ^ 2 ≤ f y - f x) :
    D.Full x y := by
  intro t ht
  refine le_antisymm (h.le_sq ht ..) (SolarLip.exact ht ?_)
  intro u hu
  obtain ⟨f,r,e⟩ := sat u hu
  exact ⟨_,_,e,r.lip ht x y⟩

lemma concave (h : D.Law) {k f} (r : D.Reading k f)
    {x y p} (e : D.Full x y)
    (hp : (dist x p ^ 2 + dist y p ^ 2)/2 ≤ dist x y ^ 2/4) :
    f x + f y ≤ 2*f p := by
  apply SolarMid.exact (k := k) (q := dist x y ^ 2)
  intro t ht
  rw [←e _ (by positivity : 0 < 2*t), ←e t ht]
  refine ⟨_,_,?_,r.mid ht x y p⟩
  rw [e t ht]
  linear_combination (h.le_sq ht x p + h.le_sq ht y p)/2 + t^2*hp

private lemma flat {f : ℝ → ℝ}
    (m : ∀ a b, f a + f b ≤ 2*f ((a+b)/2)) (lo : ∀ t, 0 ≤ f t) (s t) :
    f s = f t := by
  have a := uphill m (.of_forall lo)
  have b : Monotone fun t => f (-t) := uphill (by
      intro x y; rw [←neg_div,neg_add]; exact m _ _) (.of_forall fun _ => lo _)
  have eq (x y) (e : x ≤ y) : f x = f y :=
    le_antisymm (a e) (by simpa using b (neg_le_neg e))
  exact (le_total s t).elim (eq s t) (fun e => (eq t s e).symm)

/-- Along a full solar line the solar gap to a spectator is constant,
as soon as true distances to that spectator are Euclidean. -/
lemma const_gap (h : D.Law) {l q} (r : Ruler l q) (e : ∀ a b, D.Full (l a) (l b))
    (p : X) (A B : ℝ) (w : ∀ u, dist (l u) p ^ 2 = A + u*B + u^2*q)
    {t} (ht : 0 < t) (u v) :
    t^2 * dist (l u) p ^ 2 - D t (l u) p ^ 2 =
      t^2 * dist (l v) p ^ 2 - D t (l v) p ^ 2 := by
  refine flat ?_ (fun a => sub_nonneg.mpr (h.le_sq ht (l a) p)) u v
  intro a b
  have d (a b) : D t (l a) (l b) ^ 2 = t^2 * ((a-b)^2*q) := by rw [e a b t ht,r]
  have c := (h.quad ht (l a) (l b) (l ((a+b)/2)) p).exact
    (by rw [d,d,d]; exact le_of_eq (by ring))
  rw [d] at c
  rw [w,w,w]
  linear_combination 2*c

lemma parallel (h : D.Law) {l m : ℝ → X} {A B q : ℝ}
    (L : Ruler l q) (le : ∀ a b, D.Full (l a) (l b))
    (M : Ruler m q) (me : ∀ a b, D.Full (m a) (m b))
    (w : ∀ a b, dist (l a) (m b) ^ 2 = A + (a-b)*B + (a-b)^2*q)
    {t} (ht : 0 < t) (u v) :
    D t (l u) (m u) ^ 2 = D t (l v) (m v) ^ 2 := by
  have e := h.const_gap L le (m u) (A - u*B + u^2*q) (B-2*u*q)
    (fun _ => by rw [w]; ring) ht u v
  have f := h.const_gap M me (l v) (A + v*B + v^2*q) (-B-2*v*q)
    (fun _ => by rw [dist_comm,w]; ring) ht u v
  rw [dist_comm (m u), h.symm ht (m u), dist_comm (m v), h.symm ht (m v)] at f
  have := e.trans f
  rw [w,w] at this
  linear_combination -this

lemma const_chill (h : D.Law) {l m l' m'} (hl : Chills l l') (hm : Chills m m')
    {t} (ht : 0 < t) {A B}
    (e : ∀ u, D t (l u) (m u) ^ 2 = A) (f : ∀ u, D t (l' u) (m' u) ^ 2 = B) :
    A = B := by
  suffices D t (l 0) (m 0) = D t (l' 0) (m' 0) by rw [←e 0,←f 0,this]
  have b (x y p q) : D t x y - D t p q ≤ t * (dist x p + dist y q) := by
    have w := h.le ht q y; rw [dist_comm] at w
    linear_combination h.tri ht x p y + h.tri ht p q y + h.le ht x p + w
  apply sub_eq_zero.mp
  apply abs_nonpos_iff.mp
  have lim := (Tendsto.add hl hm).const_mul t
  rw [add_zero,mul_zero] at lim
  apply ge_of_tendsto lim
  refine Eventually.of_forall fun u => ?_
  have c {x y p q} (w : D t x y ^ 2 = D t p q ^ 2) :=
    (sq_eq_sq₀ (h.nonneg ht x y) (h.nonneg ht p q)).mp w
  rw [c ((e 0).trans (e u).symm),c ((f 0).trans (f u).symm),abs_sub_le_iff]
  exact ⟨b ..,by rw [dist_comm (l u),dist_comm (m u)]; exact b ..⟩

end Law
end Nimbus
end OAI.NumberTheory.Langlands.BlochKato.SR

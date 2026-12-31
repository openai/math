module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Venue.Rhythm.PrismView
import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Venue.Rhythm.Blend

/-!
# Divisibility of vault elements via image on windows and pieces
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Local.Venue

open Studio DC BKF

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K]
  {R₀ : Type} [Ring R₀]
  {p : ℕ} [Fact p.Prime] {W : Warp R₀ (Paint K)}
  {V : Venue p W}

namespace Rhythm

variable (g : V.Rhythm)


variable {I J : Gap p}

/-- The image of b lies in that of a on this slot. -/
@[expose] public def Pays (i : V.Box) (a b : g.vault I J) : Prop :=
  ∀ z, ∃ y, (g.pay I J i a).f y = (g.pay I J i b).f z

variable {g} {i : V.Box} {a b a' b' : g.vault I J}

private lemma pay_mul (i : V.Box) (a b : g.vault I J) (z : i.obj) :
    (g.pay I J i (a*b)).f z = (g.pay I J i a).f ((g.pay I J i b).f z) := by
  rw [map_mul]; rfl

namespace Pays

private lemma cong (h : g.Pays i a b) (hb : g.pay I J i b = g.pay I J i b') :
    g.Pays i a b' :=
  fun z => by rw [← hb]; exact h z

private lemma dvd (h : a ∣ b) : g.Pays i a b := by
  obtain ⟨r,rfl⟩ := h
  exact fun z => ⟨_,(pay_mul ..).symm⟩

private lemma mul (h : g.Pays i a b) (h' : g.Pays i a' b') :
    g.Pays i (a * a') (b * b') := by
  intro z
  obtain ⟨x,hx⟩ := h' z
  obtain ⟨y,hy⟩ := h x
  exact ⟨y, by rw [mul_comm a, pay_mul, hy, ← pay_mul, mul_comm a', pay_mul,hx,pay_mul]⟩

private lemma mul_left (h : g.Pays i a b) (c) : g.Pays i a (c * b) := by
  simpa only [one_mul] using mul (dvd (one_dvd c)) h

private lemma sum {ι : Type} (s : Finset ι) (v : ι → g.vault I J)
    (h : ∀ j ∈ s, g.Pays i a (v j)) :
    g.Pays i a (∑ j ∈ s, v j) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact dvd (dvd_zero _)
  | @insert j s hj ih =>
    intro z
    obtain ⟨x,hx⟩ := h j (Finset.mem_insert_self ..) z
    obtain ⟨y,hy⟩ := ih (fun j hj => h j (Finset.mem_insert_of_mem hj)) z
    exact ⟨x+y,by rw [map_add,hx,hy,Finset.sum_insert hj,map_add]; rfl⟩

private lemma projectPow {e : g.vault I J}
    (he : e * e = e) (h : g.Pays i a (e * b)) (n : ℕ) :
    g.Pays i (a^n) (e * b^n) := by
  induction n with
  | zero => rw [_root_.pow_zero]; exact dvd (one_dvd _)
  | succ n ih =>
    rw [pow_succ, pow_succ, ← he, mul_mul_mul_comm]
    exact mul ih h

end Pays

public lemma pay_pow (h : a.Stable) (k : ℕ)
    (hy : ∀ n d {t} (ht : 0 ≤ t), g.Pays (g.X.win n d ht) (a^k) b) : a^k ∣ b :=
  h.pow_dvd k fun i z =>
    let ⟨y,hh⟩ := g.X.pay_image hy i z
    ⟨y,by rw [← pay_act,← pay_act]; exact hh⟩

namespace Linked

variable {cost : ℝ} (hl : g.Linked cost)
variable (F : GField)
include hl

/-- Glue a divisibility test across color pieces. -/
private lemma glue (k : ℕ) (hk : 4*(cost/I.slow) * F.toll ⟨p,Fact.out⟩ < k)
    (hy : ∀ (σ : F.G) n d {t} (ht : 0 ≤ t), g.Pays (g.twig F σ n d ht) a b)
    (n d) {s} (hs : 0 ≤ s) :
    g.Pays (g.X.win n d hs) a ((g.zed I J)^k * b) := by
  obtain ⟨t,le,l⟩ := hl.joint n d F hs
  have ht := hs.trans le
  intro z
  let r := (W.F n).shortenTo g.X.e {V.cut} d hs le
  obtain ⟨z,rfl⟩ := r.same_surj z
  choose v hv using fun σ => hy σ n d ht ((g.sprout F σ n t d).map.f z)
  obtain ⟨y,-,hy⟩ := hl.lift_pay F I J n d (pow_ne_zero k (p_ne p))
    (by simpa [tv_pow (p_ne p)] using hk) ht v
  refine ⟨r.map.f y, ?_⟩
  rw [← g.X.pay_shorten _ _ hs le,← g.X.pay_shorten _ _ hs le,← sub_eq_zero,← map_sub]
  apply l
  intro σ
  rw [map_sub,pay_sprout,pay_sprout,hy,← pay_mul,mul_comm a,pay_mul,hv,← pay_mul,
    map_pow,map_pow,map_pow]
  exact sub_self _

public lemma mask_power (k : ℕ) (hk : 4*(cost/I.slow) * F.toll ⟨p,Fact.out⟩ < k)
    (v : Gp p) {c m : g.vault I J}
    (hm : (hl.prism I J).Shows F (ico p F {F.localProj (base p) v}) c m)
    (ha : a.Stable)
    (hp : ∀ (r s : F.G) n d {t} (ht : 0 ≤ t),
      g.Pays (g.twig F (label p F r s v) n d ht) a (g.stamp I J F r s * b))
    (l : ℕ) :
    a^l ∣ ((g.zed I J)^k * m) * b^l := by
  rw [mul_assoc]
  apply pay_pow ha
  refine hl.glue F k hk ?_
  intro σ n d t ht
  rw [← one_mul (b ^ l), ← g.sum_stamp I J F]
  simp only [Finset.sum_mul,Finset.mul_sum]
  refine Pays.sum _ _ (fun r _ => Pays.sum _ _ (fun s _ => ?_))
  by_cases h : σ = label p F r s v
  · subst σ
    exact Pays.mul_left (Pays.projectPow (by rw [stamp,← map_mul,Duet.tag_mul_self])
      (hp r s n d ht) l) m
  rw [← mul_assoc]
  refine Pays.cong (Pays.dvd (dvd_zero _)) ?_
  rw [map_zero,map_mul]
  refine (mul_eq_zero_of_left ?_ _).symm
  by_cases f : ∃ w, label p F r s w = σ
  · obtain ⟨w,rfl⟩ := f
    exact (hm w).2 (fun he => h (by
      rw [label_eq_iff]
      exact (Set.mem_singleton_iff.mp (mem_ico.mp he)).trans (label_eq_iff.mp rfl)))
      _ _ _ (g.twig_tag ..)
  exact hl.stamp_zero F σ r s _ (g.twig_tag ..) (not_exists.mp f) _

end Linked

end Rhythm
end OAI.NumberTheory.Langlands.BlochKato.TP.Local.Venue

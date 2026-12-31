module

public import OAI.NumberTheory.Langlands.Beam
public import OAI.NumberTheory.Langlands.AbelEnd
public import OAI.NumberTheory.Langlands.LengthRanked
import OAI.NumberTheory.Langlands.AcProjectors

/-!
# Split rays from an action in abelian categories
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands

variable {C : Ac} [Abel C]
variable {A : C} {f g : Mor A A}

namespace Mor

lemma range_mul_le (f g : Mor A A) : (f * g).range ≤ f.range := range_seq_le ..

lemma ker_le_mul (f g : Mor A A) : g.ker ≤ (f * g).ker := ker_le_seq ..

/-- Range and kernel are complementary for reflexive inverses. -/
lemma dual_isCompl (h : f * g * f = f) (k : g * f * g = g) : IsCompl f.range g.ker := by
  have h₁ : Idem (f * g) := mul_idem_left h
  have r : (f * g).range = f.range :=
    le_antisymm (range_mul_le ..) (by simpa only [h] using range_mul_le (f * g) f)
  have s : (f * g).ker = g.ker :=
    le_antisymm (by rw [mul_assoc] at k; simpa only [k] using ker_le_mul g (f * g)) (ker_le_mul ..)
  rw [← r, ← s]
  exact h₁.isCompl

/-- Rank additivity on orthogonal idempotents. -/
lemma rk_range_add [Measured C] (hf : IsIdempotentElem f) (hg : IsIdempotentElem g)
    (h : f * g = 0) (k : g * f = 0) :
    rk (f + g).range = rk f.range + rk g.range := by
  have s : (f + g).range = f.range ⊔ g.range := by
    refine le_antisymm ?_ (sup_le ?_ ?_)
    · rintro _ ⟨x, rfl⟩
      exact ⟨_, ⟨x, rfl⟩, _, ⟨x, rfl⟩, (add_apply f g x).symm⟩
    · simpa only [add_mul, hf.eq, k, add_zero] using range_mul_le (f + g) f
    · simpa only [add_mul, hg.eq, h, zero_add] using range_mul_le (f + g) g
  have r : g.range ≤ f.ker := range_le_ker_iff.mpr h
  have e := ((show Idem f from hf).isCompl.disjoint.mono_right r).eq_bot
  rw [s, ← rk_sup_add_rk_inf, e, Sb.rk_bot, add_zero]

end Mor

variable [Measured C]
variable {X : Type*} [Lattice X] [Ranked X] [BT X] [Zero X]
variable {R : Type*} [NonUnitalRing R]

namespace SplitRay

/-- Adjacent widths read in nested positions. -/
def Slants (x : ℝ → X) : Prop :=
  ∀ {t u}, 0 ≤ t → t ≤ u → x t ≤ x u ∧ x u ≤ shift (x t) (u - t)

/-- Data: one object per window, action (typically from evaluating
a horizontal category), and a lens reading subobjects into intervals.
Output: raw split ray, weight at width 1. -/
structure Rail (C : Ac) [Abel C] [Measured C] (R : Type*) [NonUnitalRing R] (X : Type*) where
  obj : ℝ → C
  act (t : ℝ) : R →ₙ+* Mor (obj t) (obj t)
  see (t : ℝ) : Sb (obj t) → X

namespace Rail
variable (s : Rail C R X)

def im (f : R) (t) := s.see t (s.act t f).range

def ker (f : R) (t) := s.see t (s.act t f).ker

def ray : SplitRay R X := beams s.im s.ker (fun f => rk (s.act 1 f).range)

structure Sound : Prop where
  seen_bot {t} (ht : 0 ≤ t) : s.see t ⊥ = 0
  seen_top {t} (ht : 0 ≤ t) : s.see t ⊤ = shift 0 t
  seen_inf {t} (ht : 0 ≤ t) (x y) : s.see t (x ⊓ y) = s.see t x ⊓ s.see t y
  seen_sup {t} (ht : 0 ≤ t) (x y) : s.see t (x ⊔ y) = s.see t x ⊔ s.see t y
  seen_rank {t} (ht : 0 ≤ t) (x) : rk (s.see t x) = rk (0 : X) + rk x
  slants_im (f : R) : Slants (s.im f)
  slants_ker (f : R) : Slants (s.ker f)

namespace Sound
variable {s} (h : s.Sound)
include h

lemma mono {t} (ht : 0 ≤ t) : Monotone (s.see t) := by
  intro x y hxy
  rw [← inf_eq_left, ← h.seen_inf ht, inf_eq_left.mpr hxy]

lemma length_eq {t} (ht : 0 ≤ t) : len C (s.obj t) = BT.mass X * t := by
  have q := h.seen_rank ht ⊤
  rw [h.seen_top ht, rk_shift, Sb.rk_top, add_right_inj] at q
  exact q.symm

lemma dual {f g : R} (a : f * g * f = f) (b : g * f * g = g)
    {t} (ht : 0 ≤ t) :
    s.im f t ⊓ s.ker g t = 0 ∧ s.im f t ⊔ s.ker g t = shift 0 t := by
  have q : IsCompl (s.act t f).range (s.act t g).ker :=
    Mor.dual_isCompl (by rw [← map_mul, ← map_mul, a]) (by rw [← map_mul, ← map_mul, b])
  rw [im, ker, ← h.seen_inf ht, ← h.seen_sup ht,
    q.inf_eq_bot, q.sup_eq_top]
  exact ⟨h.seen_bot ht, h.seen_top ht⟩

variable [MetricSpace X] [BTMetric X]

lemma beam_im {f : R} (hf : VReg f) : IsBTBeam (s.im f) (s.ray.weight f) := by
  obtain ⟨_, a, b⟩ := hf.exists_dual
  exact .of_span_complement _ _ (h.seen_rank zero_le_one _) (h.slants_im f)
    (fun ht => ⟨_, h.dual a b ht⟩)

lemma beam_ker {f : R} (hf : VReg f) :
    IsBTBeam (s.ker f) (BT.mass X - s.ray.weight f) := by
  obtain ⟨g, a, b⟩ := hf.exists_dual
  refine .of_span_complement _ _ ?_ (h.slants_ker f) fun {t} ht => ?_
  · rw [ker, h.seen_rank zero_le_one, add_right_inj, eq_sub_iff_add_eq]
    change rk _ + rk (s.act 1 f).range = _
    exact ((len C).ker_add_rk _).trans
      ((h.length_eq zero_le_one).trans (mul_one _))
  · exact ⟨s.im g t, by rw [inf_comm, sup_comm]; exact h.dual b a ht⟩

lemma rank {f : R} (hf : VReg f) {t} (ht : 0 ≤ t) :
    rk (s.act t f).range = t * s.ray.weight f := by
  have q := (h.beam_im hf).rank ht
  rwa [im, h.seen_rank ht, add_right_inj] at q

lemma valid : s.ray.Valid := by
  refine beams_valid (fun hf => h.beam_im hf) (fun hf => h.beam_ker hf)
    ?_ (fun a b ht => h.dual a b ht) ?_ ?_ ?_
  · intro p q hp hq pq qp
    simp only [map_add]
    exact Mor.rk_range_add (hp.map _) (hq.map _)
      (by rw [← map_mul, pq, map_zero]) (by rw [← map_mul, qp, map_zero])
  · intro f g t hz ht
    refine h.mono ht (Mor.range_le_ker_iff.mpr ?_)
    change _ * _ = (0 : Mor (s.obj t) (s.obj t))
    rw [← map_mul, hz, map_zero]
  · rintro _ g t ⟨a, rfl⟩ ht
    apply h.mono ht
    rw [map_mul]
    exact Mor.range_mul_le ..
  · rintro _ g t ⟨a, rfl⟩ ht
    apply h.mono ht
    rw [map_mul]
    exact Mor.ker_le_mul ..

end Sound
end Rail
end SplitRay
end OAI.NumberTheory.Langlands

module

public import OAI.NumberTheory.Langlands.Degree.Pay
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.ShortDegree
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Degree
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Fits

/-!
# Payoffs transferred along a short exact sequence or integral iso
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle

open scoped Ac

variable {R : Arith} [Coherent R] {A B C : R.Bundle}

/-- Embedding into an interval preserving gains up to translation. -/
structure Feed (A B : R.Bundle) (p : A.Cut → B.Cut) : Prop where
  mono : Monotone p
  full {u v y} : p u ≤ y → y ≤ p v → ∃ x, u ≤ x ∧ x ≤ v ∧ p x = y
  paid {x} : B.degree.Paid (p x) ↔ A.degree.Paid x
  gain_diff (t : ℝ) {x z} : A.degree.Paid x → A.degree.Paid z →
    B.degree.gain t (p x) - B.degree.gain t (p z) =
      A.degree.gain t x - A.degree.gain t z

theorem Feed.upside {p} (h : Feed A B p) {u v} (hu : A.degree.Paid u)
    (huv : u ≤ v) (t : ℝ) :
    B.degree.upside (p u) (p v) t = A.degree.upside u v t := by
  apply le_antisymm
  · apply B.degree.upside_le (h.paid.mpr hu) (h.mono huv)
    intro y hy huy hyv
    obtain ⟨x,hux,hxv,rfl⟩ := h.full huy hyv
    have hx := h.paid.mp hy
    rw [h.gain_diff t hx hu]
    exact A.degree.le_upside t hx hux hxv
  · apply A.degree.upside_le hu huv
    intro x hx hux hxv
    rw [← h.gain_diff t hx hu]
    exact B.degree.le_upside t (h.paid.mpr hx) (h.mono hux) (h.mono hxv)

theorem Feed.rank_diff {p} (h : Feed A B p) {u v}
    (hu : A.degree.Paid u) (hv : A.degree.Paid v) :
    rk (p v) - rk (p u) = rk v - rk u := by
  have h₀ := h.gain_diff 0 hv hu
  have h₁ := h.gain_diff 1 hv hu
  unfold Degree.gain at h₀ h₁
  linarith only [h₀,h₁]

theorem Feed.downside {p} (h : Feed A B p) {u v}
    (hu : A.degree.Paid u) (hv : A.degree.Paid v) (huv : u ≤ v) (t : ℝ) :
    B.degree.downside (p u) (p v) t = A.degree.downside u v t := by
  rw [B.degree.downside_eq_upside, h.upside hu huv, A.degree.downside_eq_upside,
    add_sub_assoc, h.gain_diff t hu hv, add_sub_assoc]

private theorem feed_push {i : Mor A.gen B.gen} (hm : i.Monic)
    (hd : ∀ x, B.d (i.push x) = A.d x) :
    Feed A B i.push where
  mono := i.push_mono
  full {u v y} huy hyv := by
    refine ⟨i.pull y, Mor.push_le_iff.mp huy,
      (i.pull_mono hyv).trans_eq (hm.pull_push _), ?_⟩
    rw [Mor.push_pull, inf_eq_left.mpr (hyv.trans (i.push_le_range v))]
  paid := by
    intro x
    simp only [Degree.Paid, degree_apply, hd]
  gain_diff t x z _ _ := by
    have hr (u : A.Cut) : rk (i.push u) = rk u := (len _).sb_push_monic hm _
    simp only [Degree.gain, degree_apply, hd, hr]

variable {i : Mor A.gen B.gen} {p : Mor B.gen C.gen}

theorem SES.feed_in (h : SES A B C i p) :
    Feed A B i.push :=
  feed_push h.short.monic h.d_push

theorem SES.feed_out (h : SES A B C i p) :
    Feed C B p.pull where
  mono := p.pull_mono
  full {u v y} huy hyv := by
    refine ⟨p.push y, (h.short.epic.push_pull u).ge.trans (p.push_mono huy),
      Mor.push_le_iff.mpr hyv, ?_⟩
    rw [Mor.pull_push, sup_eq_left.mpr ((p.ker_le_pull u).trans huy)]
  paid := by
    intro x
    simp only [Degree.Paid, degree_apply, h.d_pull, EReal.add_ne_bot_iff]
    exact and_iff_right (EReal.coe_ne_bot _)
  gain_diff t x z hx hz := by
    have hr (u : C.Cut) : rk (p.pull u) = rk u + rk p.ker := by
      have k := (len _).sb_pull p u
      rw [h.short.epic.range, inf_top_eq] at k
      exact k
    have hd (u : C.Cut) (hu : C.degree.Paid u) :
        (B.degree (p.pull u)).toReal = A.deg + (C.degree u).toReal := by
      have e : B.degree (p.pull u) = A.deg + C.degree u := h.d_pull u
      rw [← C.degree.coe_of_ne_bot hu, ← EReal.coe_add] at e
      rw [e, EReal.toReal_coe]
    unfold Degree.gain
    rw [hr, hr, hd x hx, hd z hz]
    ring

omit [Coherent R] in
theorem Fits.d_transport {e} (h : A.Fits B e) (x : A.Cut) :
    B.d (e.hom.push x) = A.d x := by
  rw [← h.map_lift_hom]
  exact A.d_push B (A.satMono_of_isIso B h.lift.hom_isIso) x

theorem Fits.feed {e} (h : A.Fits B e) :
    Feed A B e.hom.push :=
  feed_push e.hom_monic h.d_transport

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle

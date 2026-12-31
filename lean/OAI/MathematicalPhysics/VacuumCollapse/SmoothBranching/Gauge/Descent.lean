module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Gauge.Gauge
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Descent on a complete set

For the Picard iteration in the vacuum solve (V.D12), we have a contracting
map on some closed balls of gauges of high regularity. Contractivity is taken
in a lower gauge (the estimates of variations of the solver can involve a
lost derivative). Here the lower gauge is `p` and `S` is the set imposed by
the higher bounds. We package a completeness hypothesis and work directly
with ball estimates on raw spaces.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Gauge

set_option autoImplicit false

@[expose] public section

noncomputable section

open Filter Set

variable {E F : Type*} [AddCommGroup E] [Module ℝ E]

/-- A complete set in the finite part of a gauge, containing zero. -/
structure Cage (p : Gauge E) (S : Set E) : Prop where
  valid : p.Valid
  sep : p.Separated
  zero : 0 ∈ S
  mem ⦃x⦄ : x ∈ S → p.mem x
  complete (u : ℕ → E) : (∀ i, u i ∈ S) →
    (∀ ε > 0, ∃ N, ∀ i ≥ N, ∀ j ≥ N, p (u i - u j) ε) →
    ∃ x ∈ S, p.Tendsto u atTop x

/-- Invariant set and contraction by a factor two. -/
structure Descent (p : Gauge E) (S : Set E) (f : E → E) : Prop extends Cage p S where
  mapsTo : MapsTo f S S
  lip ⦃x y r⦄ : x ∈ S → y ∈ S → p (x-y) r → p (f x - f y) (r/2)

variable {p : Gauge E} {S : Set E} {f : E → E}

theorem Descent.reach (h : Descent p S f) :
    ∃ x ∈ S, f x = x ∧ p.Tendsto (fun i => f^[i] 0) atTop x := by
  let := h.valid.normed h.sep
  let X := {x : h.valid.Space // x.val ∈ S}
  let v (x : X) := x.1.val
  have d {x y : X} {r : ℝ} : dist x y ≤ r ↔ p (v x - v y) r := by
    rw [Subtype.dist_eq, dist_eq_norm]
    exact Valid.Space.ball_iff.symm
  have : CompleteSpace X := by
    refine Metric.complete_of_cauchySeq_tendsto fun u hu => ?_
    obtain ⟨x, hx, ht⟩ := h.complete (v ∘ u) (fun i => (u i).2) fun ε hε => by
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu ε hε
      exact ⟨N, fun i hi j hj => d.mp (hN i hi j hj).le⟩
    exact ⟨⟨⟨x, h.mem hx⟩, hx⟩, tendsto_subtype_rng.mpr (h.valid.tendsto_iff.mpr ht)⟩
  let g (x : X) : X := ⟨⟨_, h.mem (h.mapsTo x.2)⟩, h.mapsTo x.2⟩
  have hg : ContractingWith (1/2) g :=
    ⟨by norm_num, .of_dist_le_mul fun x y => by
      rw [d, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat, one_div_mul_eq_div]
      exact h.lip x.2 y.2 (d.mp le_rfl)⟩
  let z : X := ⟨0, h.zero⟩
  obtain ⟨x, hx, ht, -⟩ := hg.exists_fixedPoint z (edist_ne_top _ _)
  refine ⟨v x, x.2, congrArg v hx, ?_⟩
  have e : (fun i => v (g^[i] z)) = fun i => f^[i] 0 :=
    funext fun i => Function.Semiconj.iterate_right (show Function.Semiconj v g f from fun _ => rfl) i z
  rw [← e]
  exact h.valid.tendsto_iff.mp (tendsto_subtype_rng.mp ht)

theorem Descent.gap (h : Descent p S f) {x y : E} {r : ℝ} (hx : x ∈ S) (hy : y ∈ S)
    (hf : f y = y) (hr : p (x - f x) r) : p (x-y) (2*r) := by
  have hd := h.valid.self (h.valid.sub_mem (h.mem hx) (h.mem hy))
  have ha := h.valid.add hr (h.lip hx hy hd)
  rw [hf, sub_add_sub_cancel] at ha
  exact h.valid.mono hd (by linarith only [h.valid.norm_le ha])

theorem Descent.unique (h : Descent p S f) {x y : E}
    (hx : x ∈ S) (hy : y ∈ S) (fx : f x = x) (fy : f y = y) : x = y :=
  sub_eq_zero.mp (h.sep (mul_zero (2 : ℝ) ▸
    h.gap hx hy fy (by rw [fx, sub_self]; exact h.valid.zero)))

/-- A local form of the estimate, only required up to twice a bound for the set. -/
theorem Cage.descent (h : Cage p S) (hf : MapsTo f S S)
    {R : ℝ} (hR : ∀ x ∈ S, p x R)
    (hl : ∀ x ∈ S, ∀ y ∈ S, ∀ r ∈ Ioc 0 (2*R), p (x-y) r → p (f x - f y) (r/2)) :
    Descent p S f := by
  refine ⟨h, hf, fun x y r hx hy hr => ?_⟩
  have hd := h.valid.self (h.valid.sub_mem (h.mem hx) (h.mem hy))
  have hnorm : p.norm (x-y) ≤ 2*R :=
    two_mul R ▸ h.valid.norm_le (h.valid.sub (hR x hx) (hR y hy))
  rcases (h.valid.nonneg hd).eq_or_lt with h0 | hpos
  · obtain rfl := sub_eq_zero.mp (h.sep (h0 ▸ hd))
    rw [sub_self]
    exact h.valid.zero_of_nonneg (by linarith only [h.valid.nonneg hr])
  · exact h.valid.mono (hl x hx y hy _ ⟨hpos, hnorm⟩ hd)
      (by linarith only [h.valid.norm_le hr])

theorem cage_of_closed (hv : p.Valid) (hs : p.Separated) (hc : p.Complete)
    (hz : 0 ∈ S) (hm : ∀ x ∈ S, p.mem x)
    (h : ∀ (u : ℕ → E) x, (∀ i, u i ∈ S) → p.Tendsto u atTop x → x ∈ S) :
    Cage p S :=
  ⟨hv, hs, hz, hm, fun u hu hcu => by
    obtain ⟨x, _, ht⟩ := hc u (fun i => hm _ (hu i)) hcu
    exact ⟨x, h u x hu ht, ht⟩⟩

theorem cage_ball (hv : p.Valid) (hs : p.Separated) (hc : p.Complete)
    {R : ℝ} (hR : 0 ≤ R) : Cage p {x | p x R} :=
  cage_of_closed hv hs hc (hv.zero_of_nonneg hR) (fun _ hx => ⟨_, hx⟩)
    fun _ _ hu ht => hv.ball_of_tendsto ht (.of_forall hu)

theorem Cage.prod [AddCommGroup F] [Module ℝ F] {q : Gauge F} {T : Set F}
    (hp : Cage p S) (hq : Cage q T) : Cage (p.prod q) (S ×ˢ T) where
  valid := hp.valid.prod hq.valid
  sep _ h := Prod.ext (hp.sep h.1) (hq.sep h.2)
  zero := ⟨hp.zero, hq.zero⟩
  mem _ h := by
    obtain ⟨r, hr⟩ := hp.mem h.1
    obtain ⟨s, hs⟩ := hq.mem h.2
    exact ⟨_, hp.valid.mono hr (le_max_left r s), hq.valid.mono hs (le_max_right r s)⟩
  complete u hu hcu := by
    obtain ⟨x, hx, htx⟩ := hp.complete (fun i => (u i).1) (fun i => (hu i).1) fun ε hε =>
      (hcu ε hε).imp fun _ h _ hi _ hj => (h _ hi _ hj).1
    obtain ⟨y, hy, hty⟩ := hq.complete (fun i => (u i).2) (fun i => (hu i).2) fun ε hε =>
      (hcu ε hε).imp fun _ h _ hi _ hj => (h _ hi _ hj).2
    exact ⟨(x, y), ⟨hx, hy⟩, fun ε hε => (htx ε hε).and (hty ε hε)⟩

/-- Refine the gauge and set. It suffices to know that on sequences in the
new set with a limit in the old set (in the old gauge), membership and
convergence pass to the limit. -/
theorem Cage.refine {q : Gauge E} {T : Set E}
    (hp : Cage p S) (hq : q.Valid) (hsub : T ⊆ S) (hz : 0 ∈ T) (hm : ∀ x ∈ T, q.mem x)
    {a : ℝ} (ha : 0 < a)
    (hd : ∀ x r, q x r → p x (a*r))
    (h : ∀ (u : ℕ → E) x, (∀ i, u i ∈ T) → x ∈ S → p.Tendsto u atTop x →
      x ∈ T ∧ q.Tendsto u atTop x) : Cage q T where
  valid := hq
  sep x hx := hp.sep (by simpa only [mul_zero] using hd x 0 hx)
  zero := hz
  mem := hm
  complete u hu hcu := by
    obtain ⟨x, hx, htx⟩ := hp.complete u (fun i => hsub (hu i)) fun ε hε =>
      (hcu _ (div_pos hε ha)).imp fun _ h _ hi _ hj =>
        mul_div_cancel₀ ε ha.ne' ▸ hd _ _ (h _ hi _ hj)
    exact ⟨x, h u x hu hx htx⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Gauge

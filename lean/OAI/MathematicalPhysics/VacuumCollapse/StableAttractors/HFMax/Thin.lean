module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HFMax.Lower
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HFMax.Restore -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewAlgebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcHigher -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDom -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvBounds -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price -- internal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Thin-support maximum principle

* `Thin.band`, `Thin.low`: control on long slabs by HF stability.
* `Thin.of_low`: pointwise sufficient condition on coefficients.
* `InCavity`: in a domain, vanishing on a regular subdomain with
  thin complement. In particular gives the `Small` hypothesis on
  every slice. Used in `Filled`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HFMax

open scoped Accelerate FastAdditive

public section
noncomputable section

set_option autoImplicit false

open scoped Price

open Wave Set

variable {ι : Type}

/-- Vanishing passes to derivatives. -/
theorem Domain.pds_zero {D : Set (X 4)} (hd : Domain D) {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {u : X 4 → E}
    (hs : COn ⊤ u D) (hz : EqOn u 0 D) (w : List (Fin 4)) :
    EqOn (pds w u) 0 D := /-impl-/
  fun x hx =>
    (eq_pds (hd.dense hx) hz (hs x hx) (CAt.const 0) w le_top).trans (StableAttractors.pds_zero w)

variable [Fintype ι]

/-- A source vanishing on `W`; `D \ W` is a cavity with slice radii `≤ r`. -/
structure InCavity (D W : Set (X 4)) (A : LinearEq ι) (r : ℝ) (f : Field ι) : Prop where
  sub : W ⊆ D
  reg : Regular W A
  small (t : ℝ) : ∃ p : X 3, ∀ x ∈ D \ W, x 0 = t → dist x.tail p ≤ r
  smooth : COn ⊤ f D
  zero : EqOn f 0 W

theorem InCavity.small_at {D W : Set (X 4)} {A : LinearEq ι} {f : Field ι} {r : ℝ}
    (h : InCavity D W A r f) (t : ℝ) :
    Small D f t r := /-impl-/ by
  obtain ⟨p, hp⟩ := h.small t
  refine ⟨p, fun x hx ht hd => ?_⟩
  have hw : x ∈ W := by
    by_contra hn
    exact hd.not_ge (hp x ⟨hx, hn⟩ ht)
  exact ⟨h.zero hw, h.reg.domain.pds_zero
    (fun y hy => h.smooth y (h.sub hy)) h.zero [0] hw⟩

variable {D : ℋ (Set (X 4))} {A : ℋ (LinearEq ι)} {j : ℕ} {γ r : ℋ ℝ}
  {K : Scale} {x b : ℝ} {f : ℋ (Field ι)}

theorem Thin.of_low
    (hd : Ev (D ⊆ Cyl.tube 1)) (pos : Ev (0 < r)) (hr : K.Bd x r)
    (low : (View.of K D).Low (j-1) b A) (neg : x + max b 0 < 0) :
    Thin D A j r := /-impl-/ by
  refine ⟨pos, hr.cv_of_neg (by price only [neg]), fun t => ?_⟩
  exact ((hr.mul (.of_dom (h_unweighted hd low))).cv_of_neg (by price only [neg])).dom

variable [DecidableEq ι] {T : ℋ ℝ} {u : ℋ (Field ι)}

-- begin internal

/-- Maximum principle with thin support. At the sample time of
`Stable.energy`, absorb the lower-order cost against the energy by
`Thin.absorb`, leaving just the source. -/
private lemma Thin.energy (thin : Thin D A j r) (hs : Stable D A j γ)
    (hu : Ev (Solves (past D T) A u f)) (hfin : Ev (PastFinite T γ (y D j u)))
    (small : Ev (∀ t ≤ T, Small D u t r))
    (hf : (view K (past D T) γ).Low (j-1) b f) :
    ∀ t : ℋ ℝ, Ev (t ≤ T) → K.g.Dom (y D j u t) (Real.exp (γ*t) * K.val ^ b) := by
  refine hs.energy hu hfin fun s hst C hc hi => ?_
  refine .trans (.of_const (C := 2) ?_) (h_low_through hs.sub hf hst)
  have hj := hs.order
  have hl := thin.absorb hs.geom (by omega) (by positivity : 0 < 1/2 / C)
    (hu.mono fun h => h.smooth) hst ((small.and hst).mono fun h => h.1 s h.2)
  evt [hi, hl]
  rw [Real.norm_of_nonneg cost_nn, abs_of_nonneg h_nn]
  have le := hl.trans (mul_le_mul_of_nonneg_left hi (by positivity))
  rw [← mul_assoc, div_mul_cancel₀ _ hc.ne', cost] at le
  unfold cost
  price only [le]

-- end internal

/-- Thin-support band estimate. -/
theorem Thin.band (thin : Thin D A j r) (ready : ∀ k ≥ j, Stable D A k γ)
    (hu : Ev (Solves (past D T) A u f)) (hr : Ev (Retarded D u))
    (small : Ev (∀ t ≤ T, Small D u t r))
    (ha : (View.of K (past D T)).Band (j-4) x 0 A)
    (hf : (view K (past D T) γ).Band (j-1) x b f) :
    (view K (past D T) γ).Band (j-2) x b u := /-impl-/ by
  have hs := ready _ le_rfl
  exact restore ready hu hr ha (hf.lower (by omega))
    (thin.energy hs hu (past_fin hs hu hr) small hf.low)

/-- Thin-support Low estimate, not assuming retarded. -/
theorem Thin.low (thin : Thin D A j r) (hs : Stable D A j γ)
    {b' : ℝ}
    (hu : Ev (Solves (past D T) A u f))
    (small : Ev (∀ t ≤ T, Small D u t r))
    (ha : (View.of K (past D T)).Low (j-4) 0 A)
    (hf : (view K (past D T) γ).Low (j-1) b f)
    (apriori : (view K (past D T) γ).Low j b' u) :
    (view K (past D T) γ).Low (j-2) b u := /-impl-/ by
  refine energy_low hs hu ha (hf.lower (by omega)) (thin.energy hs hu ?_ small hf)
  have hj := hs.order
  have ht := (apriori.lower (show j-1+1 ≤ j by omega)).pd 0
  obtain ⟨R, _, h⟩ := sup_exp (I := Iic T) (p := y D j u) fun _ le =>
    (h_low_through hs.sub apriori le).add (h_low_through hs.sub ht le)
  exact h.mono fun h => ⟨R, fun t ht => (h.2 t ht).trans_eq (mul_comm ..)⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HFMax

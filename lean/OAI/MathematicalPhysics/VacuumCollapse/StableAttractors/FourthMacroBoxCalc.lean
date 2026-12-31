module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.OptTable
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthPowerSym
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.CalcImplicit

/-!
# Utilities on box charts

* Isotropic symbol control on the Jacobian; resolution-scaled drift,
  inversion and mean value estimates.
* Envelope specialization on a Deck.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

@[expose] public section
noncomputable section

open Topology Filter

namespace Gauge
variable {m n : ℕ}

variable {P : Gauge} {f : ℋ (X m → X n)} {x y : ℋ (X m)}
  {K : Scale} {a b : ℝ}

/-- The directional columns of the Jacobian. -/
theorem Dom.pd_of_jac {z : ℋ ℝ} (h : P.Dom (jac f x) z) (i : Fin m) :
    P.Dom (StableAttractors.pd i f x) z := by
  exact Dom.pi fun j =>
    (h.clm (ContinuousLinearMap.proj j)).clm (ContinuousLinearMap.proj i)

/-- Mean value estimate via Jacobian control. -/
theorem segment_jac {s : ℋ ℝ}
    (hf : ∀ z : ℋ (X m), Ev (z ∈ segment ℝ y x) →
      Ev (DifferentiableAt ℝ f z) ∧ P.Dom (jac f z) s) :
    P.Dom (f x - f y) (s * ‖x-y‖) :=
  dom_segment fun z hz => ⟨(hf z hz).1, (hf z hz).2.pd_of_jac⟩

theorem Drift.kjac (h : K.Wander a b f x) :
    K.Sym a (b+a) (jac f) x :=
  Sym.pi fun j => Sym.pi fun i => (h.kpd i).apply j

theorem Sym.kwander (h : K.Sym a (b+a) (jac f) x) (hf : UCAt ⊤ f x) :
    K.Wander a b f x :=
  Drift.kof_pd hf fun i => Sym.pi fun j => (h.apply j).apply i

theorem Sym.kwander₀ (h : K.Sym a 0 (jac f) x) (hf : UCAt ⊤ f x) :
    K.Wander a (-a) f x :=
  (h.kmono (neg_add_cancel a).ge).kwander hf

theorem Dom.lower_of_jac {g : ℋ (X m → X m)}
    (hi : P.Dom (jac g x).inv 1) (hd : Ev ((jac g x).det ≠ 0)) (v : ℋ (X m)) :
    P.Dom v ‖fderiv ℝ g x v‖ := by
  let w : ℋ (X m) := fderiv ℝ g x v
  have hc : P.Dom (jac g x).inv.clm 1 := hi.clm Mat.clmEquiv.toContinuousLinearMap
  have hm := hc.eval (show P.Dom w ‖w‖ from Dom.self_norm)
  simp only [one_mul] at hm
  apply hm.congr
  evt [hd]
  exact (congrArg (jac g x).inv.mv (jac_mv g x v).symm).trans (Mat.inv_mv_mv hd v)

/-- Wander for a local inverse, via a lower bound on the differential. -/
theorem Drift.kinverse {g : ℋ (X m → X m)} {r : ℋ (X m → X m)}
    (h : K.Wander a (-a) g (r x)) (hr : UCAt ⊤ r x)
    (he : Ev (∀ᶠ y in 𝓝 x, g (r y) = y))
    (hi : K.Bd 0 (jac g (r x)).inv) (hd : Ev ((jac g (r x)).det ≠ 0)) :
    K.Wander a (-a) r x := by
  have ih := Scale.Bd.zero_iff.mp hi
  have hpow [Cur] := Real.rpow_neg K.pos.le a
  simp only [Scale.Wander, hpow] at h ⊢
  exact h.inverse (Ev.all (Real.rpow_pos_of_pos K.pos a).ne') hr he (ih.lower_of_jac hd)

end Gauge

namespace Fourth

namespace Box.Valid

variable {b : Box} (h : b.Valid)
include h
variable {p x : X 4}

theorem land (hp : p ∈ b.patch) : b.inv p ∈ b.dom ∧ b.y (b.inv p) = p := by
  obtain ⟨x, hx, rfl⟩ := hp
  rw [h.inv_y hx]
  exact ⟨hx, rfl⟩

/-- Inverse Jacobian, on the box patch. -/
theorem jac_inv (hp : p ∈ b.patch) : jac b.inv p = (b.J (b.inv p)).inv := by
  have he : b.y ∘ b.inv =ᶠ[𝓝 p] id :=
    eventually_of_mem (h.open_patch.mem_nhds hp) fun _ hp => (h.land hp).2
  have hy := (h.smooth_y _ (h.land hp).1).diff le_top
  have hi := (h.smooth_inv _ hp).diff le_top
  exact (Mat.inv_eq_right_inv (by rw [J, ← jac_comp hy hi, jac_congr he, jac_id])).symm

theorem smooth_jac (hx : x ∈ b.dom) : CAt ⊤ b.J x :=
  jac_reg (by simpa only [top_add] using h.smooth_y _ hx)

end Box.Valid

namespace Opt
open Gauge

variable {K : Scale} {d : ℋ Deck} {loss size : ℋ ℝ}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℋ (X 4 → E)}
  {x : ℋ (X 4)}

/-- Evaluating an envelope in optical coordinates. Increase ordinary cap
in the U derivative also for the phase argument. -/
theorem Envelope.sym (h : Envelope K d loss size f)
    (hd : Ev (IsOpen d.dom)) (hx : Ev (x ∈ d.dom)) (c : ℋ (Fin 4 → ℝ))
    (hc : ∀ i : Fin 4, K.g.Dom (cap loss d.ℓ i) (c i)) (hp : K.g.Dom (loss * d.Ω) (c 0)) :
    K.g.Sym ⊤ f x c size := by
  obtain ⟨F, he, hs⟩ := h
  have fit : K.g.Fits ⊤ (fun y => (y, d.Ω * y 0)) x c (costPhase loss d.ℓ) := by
    apply Fits.prodMk
    · refine Fits.of_linear (.id ℝ (X 4)) fun i j => ?_
      by_cases e : j = i
      · subst j; simpa using hc i
      · simpa [e] using Dom.zero
    · refine Fits.of_linear (d.Ω • (Axes.coord 0 : X 4 →L[ℝ] ℝ)) fun i _ => ?_
      by_cases e : 0 = i
      · subst i; simpa using hp
      · simpa [e] using Dom.zero
  apply ((hs x hx _).comp (f := fun y => (y, d.Ω * y 0)) fit).congr
  evt [hd, hx, he]
  exact eventually_of_mem (hd.mem_nhds hx) fun y hy => (he y hy).2.symm

theorem Envelope.val (h : Envelope K d loss size f) (hx : Ev (x ∈ d.dom)) :
    K.g.Dom (f x) size := by
  obtain ⟨F, he, hs⟩ := h
  apply (hs x hx (d.Ω * x 0)).val.congr
  evt [hx, he]
  exact (he x hx).2

/-- Trivial envelope (no phase dependence). -/
theorem Slow.envelope (h : Slow K d loss size f) (hℓ : Ev (0 < d.ℓ ∧ d.ℓ ≤ 1)) :
    Envelope K d loss size f := by
  have hc (i : Fin 4) : K.g.Dom loss (cap loss d.ℓ i) := by
    apply Dom.of_le
    evt [hℓ]
    unfold cap
    split
    · exact le_rfl
    rw [abs_div, abs_of_pos hℓ.1]
    exact le_div_self (abs_nonneg _) hℓ.1 hℓ.2
  refine ⟨fun z => f z.1, Ev.all (fun _ _ => ⟨fun _ => rfl, rfl⟩), fun x hx θ => ?_⟩
  exact ((h x hx).cost hc).comp (x := (x, θ)) (f := Prod.fst) Fits.id.fst

end Opt
end Fourth

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

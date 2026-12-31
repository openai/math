module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.APIWingDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcTheory
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith

/-!
# Axis/cone estimates

For an even angularly averaged characteristic, the radial kernel
is controlled (against dt/t) by the axis values and the cone values
with an extra t⁻² for the latter when t is large. We require bounds in
an analytic neighborhood of the axis. This file proves generic
price estimates for the axis operator `fog`; in particular these also
apply to differences.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack

set_option autoImplicit false

public section
noncomputable section

open scoped RealArith

open ZoomCalc

variable [Zoom] [ArcTheory]
variable {p q Q : ℝ} {t : K}

private theorem price_cone {g : K → KC} (hg : Hol g (disc p 0))
    (pg : ∀ s ∈ disc p 0, Price q (g s)) (hQ : Q ≤ q - 2*p)
    (he : High p t → g (-t) = g t)
    (hl : Low p t → Price Q ((t^2)⁻¹ • g t)) :
    Price Q ((4/t^2) • (g 0 - g t)) := by
  by_cases ht : High p t
  · by_cases hz : t = 0
    · rw [hz, sub_self, smul_zero]; exact .zero
    obtain ⟨r, hr⟩ := exists_exact hz
    have td : t ∈ disc p 0 := by rwa [mem_disc, sub_zero]
    have maps : Set.MapsTo (fun s => s - t) (disc p 0) (disc p 0) := by
      intro s hs
      rw [mem_disc, sub_zero] at hs ⊢
      exact hs.sub ht
    have reg := (hg.comp (Hol.id.sub (.const t)) maps).sub hg
    have inc (s) (hs : s ∈ disc p 0) : Price (q + r - p) (g (s-t) - g s) :=
      hg.price_sub_disc pg (maps hs) hs (by
        rw [sub_right_comm, sub_self, zero_sub]; exact hr.price.neg)
    have sec := reg.price_sub_disc inc td mem_disc_self (q := r) (by rw [sub_zero]; exact hr.price)
    rw [sub_self, zero_sub, he ht,
      show g 0 - g t - (g t - g 0) = (2 : K) • (g 0 - g t) by rw [two_smul]; abel] at sec
    rw [show 4/t^2 = 2/t^2 * 2 by ring, mul_smul]
    exact (((Price.ofNat 2).div (hr.low.pow 2)).smul sec).mono (by rw [Nat.cast_ofNat]; rarith [hQ])
  · change Low p t at ht
    rw [div_eq_mul_inv, mul_smul, smul_sub ((t^2)⁻¹)]
    have axis : Price Q ((t^2)⁻¹ • g 0) :=
      ((ht.pow 2).inv.smul (pg 0 mem_disc_self)).mono (by rw [Nat.cast_ofNat]; rarith [hQ])
    simpa only [zero_add] using (Price.ofNat 4).smul (axis.sub (hl ht))

variable {G F : K → K → KC}

/-- Estimate `fog` against logarithmic measure dt/t.

* Price q analytically in the second variable near its origin.
* Even in that variable.
* Also need a bound on the cone for t outside this neighborhood; here
  we can benefit from the additional t⁻².
-/
theorem price_t_fog (hg : Hol (G t) (disc p 0))
    (pg : ∀ s ∈ disc p 0, Price q (G t s)) (hQ : Q ≤ q - 2*p)
    (he : High p t → G t (-t) = G t t)
    (hl : Low p t → Price Q ((t^2)⁻¹ • G t t)) :
    Price Q (t • fog G t) := by
  by_cases ht : t = 0
  · rw [ht, zero_smul]; exact .zero
  rw [fog, smul_inv_smul₀ ht]
  refine Price.sub ?_ (price_cone hg pg hQ he hl)
  have d := (hg.hol_difZ_const (.disc _ _) 1).price_difZ_disc
    (fun s hs => hg.price_difZ_disc pg hs .one) mem_disc_self (Price.one (A := K))
  exact ((Price.ofNat (A := K) 2).neg.smul d).mono (by rarith [hQ])

private theorem iter2_sub {g f : K → KC} (hg : Hol g (disc p 0)) (hf : Hol f (disc p 0)) :
    iterZ 2 (fun s => g s - f s) 0 1 = iterZ 2 g 0 1 - iterZ 2 f 0 1 := by
  refine (difZ_congr ?_ 1).trans
    (((hg.at_disc mem_disc_self).holAt_difZ_const 1).difZ_sub
      ((hf.at_disc mem_disc_self).holAt_difZ_const 1) 1)
  filter_upwards [mem_nhdsZ.mpr (NearZ.disc p (0 : K))] with s hs
  exact (hg.at_disc hs).difZ_sub (hf.at_disc hs) 1

theorem fog_sub (hg : Hol (G t) (disc p 0)) (hf : Hol (F t) (disc p 0)) :
    fog (fun r s => G r s - F r s) t = fog G t - fog F t := by
  rw [fog, fog, fog, iter2_sub hg hf, ← smul_sub t⁻¹,
    sub_sub_sub_comm (G t 0), smul_sub (-2 : K), smul_sub (4/t^2),
    sub_sub_sub_comm ((-2 : K) • _)]

theorem price_t_fog_sub (hg : Hol (G t) (disc p 0)) (hf : Hol (F t) (disc p 0))
    (pg : ∀ s ∈ disc p 0, Price q (G t s - F t s)) (hQ : Q ≤ q - 2*p)
    (he : High p t → G t (-t) - F t (-t) = G t t - F t t)
    (hl : Low p t → Price Q ((t^2)⁻¹ • (G t t - F t t))) :
    Price Q (t • (fog G t - fog F t)) := by
  rw [← fog_sub hg hf]
  exact price_t_fog (hg.sub hf) pg hQ he hl

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack

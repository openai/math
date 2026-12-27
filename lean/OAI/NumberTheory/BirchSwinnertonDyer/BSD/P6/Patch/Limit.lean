module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch.Rake.Euler

/-!
Euler derivative at a returning tape.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch

open Common Function
open Nat (Primes)
variable {p : Primes} {ι : Type} [Fintype ι] [DecidableEq ι]

open Brand IsLocalRing
open scoped PowerSeries.WithPiTopology MvPowerSeries.WithPiTopology

variable {S : Finset Primes} {ρ : RepMat Γ ι ℤ_[p]} {τ : Branch p}

open Topology Filter

private theorem choose_ev {X : ℕ → Type} [∀ i, Nonempty (X i)] {P : ∀ i, X i → Prop}
    (h : ∀ᶠ i in haze, ∃ x, P i x) : ∃ x : ∀ i, X i, ∀ᶠ i in haze, P i (x i) :=
  ⟨fun i => Classical.epsilon (P i), h.mono fun _ => Classical.epsilon_spec⟩

variable {w : Tape}

private theorem vanish (hw : Returning p w) {a : ℕ → Λ p} {b : Λ p}
    (ha : Tendsto a haze (𝓝 b))
    (hd : ∀ᶠ i in haze, (p.val : Λ p)^power p (w i) ∣ a i) : b = 0 := by
  obtain ⟨x,hx⟩ := choose_ev (X := fun _ => Λ p) (P := fun i x =>
    a i = (p.val : Λ p)^power p (w i) * x) hd
  have hp : ‖(p.val : ℤ_[p])‖ < 1 := by
    change ‖((p.val : ℤ_[p]) : ℚ_[p])‖ < 1
    simpa using Padic.norm_p_lt_one (p := p.val)
  have H : Tendsto (fun i => (p.val : Λ p)^power p (w i)) haze (𝓝 0) := by
    simpa [Function.comp_def] using PowerSeries.WithPiTopology.continuous_C.continuousAt.tendsto.comp
      ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one hp).comp (tendsto_atTop.mpr hw.power))
  simpa using tendsto_nhds_unique (ha.congr' hx) (H.mul (tendsto_fog x))


theorem Euler.derivative {z : Γ → ι → Λ p}
    (e : Euler S ρ τ z) (ready : Ready S ρ) (mem : p ∈ S)
    (hw : Returning p w) (r : G) (k : ι) :
    let T := MulAut.conj r (tau p w)
    let F := MulAut.conj r (frob w)
    let sense (g) := act (1 - lead ρ τ g).adjugate (z g) k
    ∃ u, e.seed {w} T k = key p {w} w * u ∧ trimTo p {w} u = - sense (blur F) := by
  intro T F sense
  have hs : Continuous sense := by
    simp only [sense, act_eq]
    exact (continuous_apply k).comp ((continuous_const.sub
      (ready.lead τ mem).continuous).matrix_adjugate.matrix_mulVec e.relative.continuous)
  have hm := Mobile.singleton hw
  have hv : ∀ᶠ i in haze, ∃ u,
      e.entry (slice {w} i) (T i) k = ((gen p _ (w i)).val - 1)*u ∧
        (p.val : Λ p)^power p (w i) ∣ trim p (slice {w} i) u + sense (F i) := by
    filter_upwards [hm.usable S e.avoid] with i hi
    rw [show slice {w} i = {w i} by simp [slice]] at *
    exact Rake.finite_step e ready mem hi (r i) k
  obtain ⟨u,hu⟩ := choose_ev hv
  refine ⟨hm.ferry u,?_,?_⟩
  · have k : hm.ferry (fun i => (gen p _ (w i)).val - 1) = key p {w} w := by
      rw [hm.ferry_sub, hm.ferry_gen (Finset.mem_singleton_self w),
        show hm.ferry (fun _ => 1) = 1 from map_one _,add_sub_cancel_left]
    rw [e.seed_eq hm, ← k, ← hm.ferry_mul]
    exact hm.ferry_congr (hu.mono fun _ hi => hi.1)
  · rw [eq_neg_iff_add_eq_zero]
    exact vanish hw ((trim_across u).add
      (hs.continuousAt.tendsto.comp (tendsto_blur F))) (hu.mono fun _ hi => hi.2)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch

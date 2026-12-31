module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Engine
import OAI.MathematicalPhysics.NavierStokes.StableCascade.MemoryGeometry.House
import OAI.MathematicalPhysics.NavierStokes.StableCascade.MemoryGeometry.Crate

/-!
# Recovery through both takes

At a single scale. Besides the real bill application in Burn (Paper IV),
we allow complex perturbations for analytic estimates in writing
the slot secant bills (Paper V).

* `Braze.Heat`: license with an anchor (before second recovery).
* Under this license, recover the second take with `finds`; this needs
  only the sup-norm fee for the edits in chamber packet units.
* `charge_fee`: tame estimate for high jets through reloading.
* `reset`: hot departure packet estimate. Only the weather
  has to pay at the indicated order.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.AsymptoticField.Tropical
open OAI.Analysis.Calculus.JetBounds OAI.Analysis.PotentialTheory.BiotSavart
open OAI.Analysis.VectorCalculus OAI.MathematicalPhysics.NavierStokes.VorticityPreparation
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates

@[expose] public noncomputable section

namespace OAI.MathematicalPhysics.NavierStokes.StableCascade.Fuse

open VorticityPreparation.LocalizedVorticity Set Metric Analysis.AsymptoticField
open scoped Analysis.VectorCalculus.FastVector ContDiff

open MemoryGeometry CapsuleExposure PhysicalCascade
variable [Scale] [p : Params] [Separated p] [Rental] {i : ℕ} [Funded i] [Stock i]

-- Single, stocked pointwise environment.
attribute [local instance] Stock.fees

abbrev accuracy (i) := ((cap i).u 4900)⁻¹
abbrev budget (i) := (cap i).u 100000

omit [Funded i] [Stock i] in
lemma allowed : (cap i).Allows (root i).Em := ⟨by bank [], by bank []⟩

structure Setup (i : ℕ) (s : MotionSchedule) : Prop where
  performs : s.Performs ((cap i).seated (home i))
  length : s.b - s.a ∈ Icc 0.001 1

lemma Setup.grade {S} (h : Setup i S) : Grade (cap i) S :=
  h.performs.grade ⟨le_trans (by bank []) h.length.1, h.length.2⟩

omit [Separated p] [Funded i] [Stock i] in
lemma Setup.right {S} (h : Setup i S) : S.b ∈ S.I :=
  right_mem_Icc.mpr (sub_nonneg.mp (le_trans (by norm_num) h.length.1))

/-! ## Prices through the edit -/

abbrev ingressErr (i) := (cap i).Q ^ (-0.88 : ℝ)
abbrev margin (i) := (cap i).Q ^ (-0.87 : ℝ)
abbrev postPrice (i) := (cap i).u 9900
abbrev postErr (i) := 2 * postPrice i * margin i

structure Slack (i : ℕ) : Prop where
  positive : 0 ≤ margin i / 2
  lo : (cap i).Q⁻¹ ≤ margin i
  room : ingressErr i + (cap i).Q⁻¹ ≤ margin i
  fits : postPrice i * margin i ≤ ((cap i).u 5000)⁻¹
  pre : ingressErr i ≤ accuracy i
  post : postErr i ≤ accuracy i

open scoped LocalizedVorticity.Finance in
omit [Separated p] [Funded i] in
lemma slack : Slack i := by
  constructor
  all_goals
    simp only [ingressErr, accuracy, postErr, margin, postPrice]
    have h := Stock.fees (i := i)
    generalize cap i = c at h ⊢
    finance

variable [Width] [Roster] [MemoryGeometry.Fleet] [Halves] [Overture] [Wound i]

omit [Separated p] [Funded i] [Stock i] in
lemma setup_prelude : Setup i (prelude i) where
  performs := Wound.fixed.pre
  length := by
    have h := Wound.fixed (i := i)
    rw [prelude, h.split, h.begin]; constructor <;> norm_num

omit [Stock i] in
lemma setup_coda : Setup i (coda i) where
  performs := Wound.fixed.post.seat (cap i) after_home
  length := by
    have h := Wound.fixed (i := i)
    rw [coda, h.finish, h.edit]; constructor <;> norm_num

namespace Braze

local notation "A" => prelude i
local notation "B" => coda i

structure Heat (r : Braze i) (y) (J K : ℝ → VF) (z) : Prop where
  active : Active (stage i) (Halves.pair i) r.e r.ingress y J K
  claim : Bridge.Claim (cap i) (stage i).slip A r.e r.ingress z J
  shadow : Shadow (cap i) B (pads i) (stage i).exit r.e z y K
    (postPrice i) (budget i) (Dress (cap i) B)
  has : (stage i).ingress.Has r.ingress
  grant : (pads i).Has r.grant
  small (j) : Jets m (cap i).Q⁻¹ (r.grant j)

omit [Separated p] [Funded i] [Stock i] [Overture] [Wound i] in
lemma warm {r : Braze i} {y J K}
    (active : Active (stage i) (Halves.pair i) r.e r.ingress y J K)
    (has : (stage i).ingress.Has r.ingress)
    (grant : (pads i).Has r.grant)
    (small : ∀ j, Jets m (cap i).Q⁻¹ (r.grant j)) : ∃ z, r.Heat y J K z := by
  obtain ⟨z, h, s⟩ := active.anchor
  exact ⟨z, active, h, s, has, grant, small⟩

namespace Heat

variable [KernelTheory] {r : Braze i} {y J K z} (h : r.Heat y J K z)
include h

omit h [Separated p] [Funded i] [Stock i] [KernelTheory] in
lemma pad_loose : (stage i).pad.Loose (cap i) := Wound.fixed.afield.award.1.loose

omit [Separated p] [Funded i] [Stock i] [KernelTheory] in
lemma offered_has : (pads i).Has r.offered := fun j =>
  (h.claim.has j).mono (mul_le_mul_of_nonneg_right (by norm_num) (pad_loose.rad j).1.le)

omit [Separated p] [Funded i] [Stock i] [KernelTheory] in
lemma restart_has : (pads i).Has r.restart :=
  h.offered_has.add h.grant

omit [Overture] [Wound i] [KernelTheory] [Separated p] [Funded i] in
lemma restart_near (j) : SupLe (r.restart j - z j) (margin i) := by
  rw [restart, Pi.add_apply, add_sub_right_comm]
  intro y
  exact (norm_add_le ..).trans ((add_le_add (h.claim.near j y)
    ((h.small j).everywhere y).norm_le).trans slack.room)

omit [KernelTheory] in
lemma finds :
    Finds (cap i) B (stage i).exit r.e r.charge
      y K (budget i) (postErr i) (Dress (cap i) B) := by
  have clear := (Wound.fixed (i := i)).clear
  have calm := (h.active.mild.mono (subset_univ (B).I)).calm allowed
  exact Stock.library.recover («A» := pads i) h.shadow setup_coda.grade clear.1 clear.2 le_rfl
    h.active.post.left calm h.restart_has h.restart_near
    (calm.toRegular.self slack.positive) slack.lo slack.fits

lemma fuel_fit : Duty.Fit (cap i) A r.e r.fuel :=
  Duty.fit h.claim.toRecovered setup_prelude.grade allowed
    (h.active.mild.mono (subset_univ _)) h.active.pre slack.pre

lemma charge_fit : Duty.Fit (cap i) B r.e r.charge :=
  Duty.fit h.finds.toRecovered setup_coda.grade allowed
    (h.active.mild.mono (subset_univ _)) h.active.post slack.post

/-! ## Reset -/

omit [KernelTheory] in
lemma matches_output {k} (hk : k ∈ Icc 2 1000011)
    (weather : Hot (stage i) k r.e) (j) :
    Jets k (accuracy i) (r.outLoad j - y j) := by
  refine (h.finds.match_silky (hk.2.trans Stock.depth)
    (fun t _ => (weather t trivial).weaken ?_) j
    ((h.active.hot k hk weather j).weaken ?_) (.inl rfl)).jetOn
  · rw [Caps.high, Rental.currency]; bank []
  · rw [Rental.currency]; bank []

omit [KernelTheory] in
lemma reset {k} (hk : k ∈ Icc 2 1000011)
    (weather : Hot (stage i) k r.e) (j) :
    Jets k (high 929.2 i) (r.outLoad j) := by
  rw [← sub_add_cancel (r.outLoad j) (y j)]
  exact ((h.matches_output hk weather j).add (h.active.hot k hk weather j).jetOn).weaken
    (by rw [accuracy, Rental.currency]; bank [])

/-! ## Tame through-price -/

variable {k : ℕ} (hk : k ≤ 1000011) {D : ℝ} (hD : 1 ≤ D)
variable (cargo : ∀ j, Jets k D (r.ingress j))
include hk hD cargo

omit [Funded i] [KernelTheory] in
lemma fuel_fee : Jets k (high 2 i * D) r.fuel :=
  (ingress_loose.weight_jets (hk.trans Stock.depth) h.has (by bank [hD]) cargo).weaken
    (by bank [tax_bound (cap i) (by bank []) hk, hD])

variable (weather : Pace univ k D r.e.w)
include weather

lemma early_fee : Pace (A).I k (high 3 i * D) r.early :=
  (h.fuel_fit.pace Stock.library.toHeater (hk.trans Stock.depth) (by bank [hD])
    ((weather.mono (subset_univ _)).weaken (by bank [hD])) (h.fuel_fee hk hD cargo)).weaken
    (by bank [tax_bound (cap i) (by bank []) hk, hD])

lemma charge_fee (grant : ∀ j, Jets k (cap i).Q⁻¹ (r.grant j)) :
    Jets k (high 5 i * D) r.charge := by
  -- The uniform pad fee can be tiny. It cancels the inverse-fee loss
  -- between extraction and reloading.
  let f := (cap i).fee (root i).Ei
  have hf : 0 < f ∧ f ≤ 1 := by
    unfold f Caps.fee Cell.unit Cell.a Caps.Q
    rw [Rental.currency]
    exact ⟨by bank [], by bank []⟩
  have d := hk.trans (Stock.depth (i := i))
  refine (pads_loose.load_jets (α := 1) d h.restart_has
    (show 0 ≤ f⁻¹ * high 4 i * D by bank [hf, hD])
    ?_ (fun j => by rw [Pi.one_apply, norm_one, one_mul]; exact le_rfl) hf.1.le).weaken ?_
  · intro j
    have offer : Jets k (f⁻¹ * _) (r.offered j) :=
      Wound.fixed.afield.award.1.jets_extract Stock.scissors d (by norm_num)
        (h.early_fee hk hD cargo weather _ setup_prelude.right) j
    refine (offer.add (grant j)).weaken ?_
    rw [Caps.Q, Rental.currency]
    bank [tax_bound (cap i) (by bank []) hk, hf, hD]
  · bank [tax_bound (cap i) (by bank []) hk, hf, hD]

end Heat
end Braze

/-!
## Marker fees

Pay edit grants in pad units. Tiny even paying without fee cancellation.
-/

open Analysis.IncompressibleFlow.Vorticity.Chamber

/-- Pad radius, fourfold. -/
abbrev span (j : (stage i).Pad) := (pads i).rad j

omit [Funded i] [Stock i] [Halves] [Overture] [Wound i] in
lemma aperture (j : (stage i).Pad) :
    ((stage i).mark j).cover ⊆ closedBall ((pads i).port j).center
      (((pads i).port j).h * span j) := by
  apply closedBall_subset_closedBall
  change 2 * (stage i).rangeR ≤ (root i).h (root i).Ei *
    (4 * LocalizedVorticity.Bridge.awardRadius (cap i))
  bank []

section

variable {r : Request i} (h : ∀ b, AdmitsEdit i b (r.add b))
include h

omit [Funded i] in
lemma drop_packet (j : (stage i).Pad) : IsPacket (span j) (drop r.add j) := by
  let d := (pads i).port j
  let e := h ((stage i).mark j)
  let f := r.add ((stage i).mark j)
  have sol : VorticityPreparation.LocalizedVorticity.Sol (complexify f) :=
    sol_complexify e.smooth e.sol
  refine ⟨d.localize_sol sol, fun y hy => ?_⟩
  have pos : 0 < d.h := pads_loose.h_pos j
  have hx : f (d.center + d.h • y) = 0 := by
    by_contra ne
    have k := mem_closedBall.mp (aperture j (e.support ne))
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos pos] at k
    exact (mul_lt_mul_of_pos_left hy pos).not_ge k
  change ofRealVec ℂ (f (d.center + d.h • y)) = _
  rw [hx, map_zero]

omit [Funded i] in
lemma grant_has : (pads i).Has r.grant := by
  intro j
  rw [Request.grant, allot, ← Complex.coe_smul]
  exact (drop_packet h j).smul _

omit h [Separated p] [Funded i] [Stock i] [Halves] [Overture] [Wound i] in
lemma grant_real (r : Request i) (j : (stage i).Pad) : RealVF (r.grant j) := by
  have real : RealVF (drop r.add j) := fun _ => imVec_ofRealVec _
  rw [Request.grant, allot, ← Complex.coe_smul]
  exact real.smul (Complex.ofReal_im _)

omit h [Funded i] in
lemma pad_size (j : (stage i).Pad) : ((pads i).port j).h ∈ Ioc (0 : ℝ) 1 :=
  ⟨pads_loose.h_pos j, by bank [pads_loose.h j]⟩

/-- Edit tolerance with room to spare. -/
abbrev editTolerance (i : ℕ) := Real.exp (-cash 166 i)

omit h in
lemma allot_fee {f : Mark → Flow} (j : (stage i).Pad) {k : ℕ}
    (fee : JetBoundOn k 1 1 (f ((stage i).mark j)) univ (editTolerance i)) :
    Jets k ((cap i).Q⁻¹ / 2) (allot f j) := by
  have pulled : Jets k (editTolerance i) (drop f j) := by
    let d := (pads i).port j
    refine (jet_complexify fee).pull (a := d.center) (d.h • (1 : R3 →L[ℝ] R3)) ?_ (mapsTo_univ ..)
    rw [mul_one, norm_smul, norm_one, mul_one, Real.norm_eq_abs, abs_of_pos (pad_size j).1]
    exact (pad_size j).2
  refine (pulled.const_smul ((pads i).fee j)⁻¹).weaken ?_
  rw [norm_inv, Real.norm_of_nonneg (pads_loose.fee_pos j).le]
  have lo := (pads_loose.fee j).1
  rw [Caps.Q, Rental.currency] at lo ⊢
  bank [lo]

lemma grant_small (j : (stage i).Pad) : Jets m (cap i).Q⁻¹ (r.grant j) := by
  refine (allot_fee j ((h _).size.weaken ?_)).weaken (half_le_self (inv_nonneg.mpr (Real.exp_pos _).le))
  rw [show xFund i ^ (0.99 : ℝ) = scalePower (p.S 165 * 0.99) i from cash_rpow ..]
  bank []

end

namespace Request

omit [Separated p] [Funded i] [Stock i] [Halves] [Overture] [Wound i] in
lemma ingress_has (r : Request i) : (stage i).ingress.Has r.ingress := by
  rintro (j | j) <;> exact Pkt.cell _

end Request

end OAI.MathematicalPhysics.NavierStokes.StableCascade.Fuse

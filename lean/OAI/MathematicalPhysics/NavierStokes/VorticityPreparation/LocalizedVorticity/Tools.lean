module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Real
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.SDKStatement
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Readout
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.StampAndShadowAlgebra
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.DensityOfSmoothInputs
import OAI.Analysis.IncompressibleFlow.Vorticity.Algebra

/-!
# Chamber tests; backend proof tools
-/

open OAI.Analysis.Calculus.JetBounds OAI.Analysis.IncompressibleFlow.Vorticity
open OAI.Analysis.NormEstimates OAI.Analysis.PotentialTheory.BiotSavart
open OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

public section

namespace VorticityPreparation.LocalizedVorticity

open Set
open scoped FastNormed FastVector Finance

/-! ## Testing chamber responses -/

section

open _root_.MeasureTheory SDK

namespace Scene

variable [KernelTheory] [Chamber.ViscousTheory]
  {c : Caps} [c.Funds] {S : MotionSchedule}

theorem real {e F} (h : Scene c S e F) (hv : ∀ t, (e.ν t).im = 0)
    (he : ∀ t ∈ S.I, RealVF (e.w t)) (hf : RealVF F) :
    (∀ t ∈ S.I, RealVF (run c.toRoom S e F t)) ∧
    ∀ {G}, WellField c.L G → RealVF G → ∀ t ∈ S.I, RealVF (probe c.toRoom S e F G t) := by
  have hL : 0 < c.L := by pay []
  have le := h.grade.lt.le
  have visc := h.calm.near.visc
  have rd (t) (ht : t ∈ S.I) : RealVF (S.drift e t) := by
    intro x
    rw [MotionSchedule.drift, Pi.add_apply, Pi.add_apply, map_add, imVec_ofRealVec, he t ht, add_zero]
  have drift := S.drift_regular hL h.grade.reg h.calm.toRegular
  have run := Flux.real .active hL le visc
    ((drift.of_le (nat_le_infty 0)).measPer hL measurableSet_Icc)
    h.prefix.ride.flux hv rd (by rwa [run_start])
  have rwnd (t) (ht : t ∈ S.I) : RealVF (wind c.toRoom S e F t) := by
    intro x
    rw [wind, induced, map_add, rd t ht x, (run t ht).bs, add_zero]
  exact ⟨run, fun hw hr => Flux.real .passive hL le visc
    h.prefix.course.meas (h.prefix.test hw).flux hv rwnd (by rwa [probe_start])⟩

theorem test
    {m : Mode} {e : ℂ → Env} {F : ℂ → VF} {M : ℝ}
    (h : ∀ z ∈ disk, Scene c S (e z) (F z))
    (hm : ∀ z ∈ disk, ∀ t ∈ S.I, SupLe (run c.toRoom S (e z) (F z) t) M)
    (he : TestEnv m S.I e) (hf : TestVF m F) :
    TestTape m S.I (fun z => run c.toRoom S (e z) (F z)) ∧
    ∀ {G : ℂ → VF} {C : ℝ}, (∀ z ∈ disk, WellField c.L (G z)) →
      (∀ z ∈ disk, SupLe (G z) C) → TestVF m G →
      TestTape m S.I (fun z => probe c.toRoom S (e z) (F z) (G z)) := by
  cases m with
  | hol =>
    obtain ⟨_, a, p⟩ := RunPrefix.disk Metric.isOpen_ball
      (fun z hz => (h z hz).prefix) (fun z hz => (h z hz).calm.near)
      (fun z hz => (h z hz).calm.speed) hm
      (TestEnv.hol_iff.mp he) (TestVF.hol_iff.mp hf)
    exact ⟨fun t ht => TestVF.hol_iff.mpr (a t ht),
      fun hw hb hg t ht => TestVF.hol_iff.mpr (p hw hb (TestVF.hol_iff.mp hg) t ht)⟩
  | real =>
    have r := fun z hz => (h z hz).real (fun t => he.ν t z hz)
      (fun t ht => TestVF.real_iff.mp (he.w t ht) z hz) (TestVF.real_iff.mp hf z hz)
    exact ⟨fun t ht => TestVF.real_iff.mpr fun z hz => (r z hz).1 t ht,
      fun hw _ hg t ht => TestVF.real_iff.mpr fun z hz =>
        (r z hz).2 (hw z hz) (TestVF.real_iff.mp hg z hz) t ht⟩

end Scene

end

/-!
## Backend proof tools

Common ingredients of recovery, tile pricing and attaching to
a shadow: interpolation and extraction estimates, preparation
for uncut, stamping a single chamber.
-/

section

/-! ## A silk upgrade

Small sup price plus crude high price implies good high price,
with a little loss in Hölder exponent.
-/

theorem Caps.silk_raise {c : Caps} [c.Funds] {k : ℕ} (i : ℕ) (hi : 0 < i)
    (hk : k ≤ c.depth) (cost : holderInterpCost k ≤ c.V)
    {D α β : ℝ} (ha : 0.6 ≤ α) (he : β = α * (5 / 6)) (hD : 1 ≤ D)
    {f : VF} (hf : Silky k α (c.u i * D) f)
    (hs : SupLe f (c.u (i + 1))⁻¹) :
    Silky k β ((c.u i)⁻¹ * D) f := by
  let B := c.u i
  have hb : c.high ≤ B := c.u_mono hi
  -- Use a little of the ample sup bound to save a lot on jets.
  let r := 2 * ((k : ℝ) + 1)
  have hr : 1 ≤ r := by unfold r; finance
  have θ := sub_nonneg.mpr (inv_le_one_of_one_le₀ hr)
  have θ' : 1 - r⁻¹ ≤ 1 := sub_le_self _ (by finance [hr])
  have interp : k ≤ (1 - r⁻¹) * ((k : ℝ) + α) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_le_add le_rfl ha) θ)
    rw [sub_mul, one_mul, le_sub_comm, add_sub_cancel_left]
    rw [inv_mul_le_iff₀ (by finance [hr])]
    unfold r; linarith only [Nat.cast_nonneg (α := ℝ) k]
  -- Even after taking a (2k+2)-th root the sup saving is large.
  have save : B ^ (150 : ℝ) ≤ c.u (i + 1) ^ r⁻¹ := by
    rw [Real.le_rpow_inv_iff_of_pos (by finance [hb]) (by finance) (by finance [hr]),
      ← Real.rpow_mul (by finance [hb])]
    exact c.pow_u_bump _ _ (by unfold r; finance [Nat.cast_le (α := ℝ) |>.mpr hk])
  have jets : Jets k (B ^ (-100 : ℝ) * D) f := by
    intro x _
    refine ((hf.subset (subset_univ _)).interp zero_lt_one
      (by finance [ha]) (fun y _ => hs y) θ θ' le_rfl interp).weaken ?_
    rw [sub_sub_cancel, Real.inv_rpow (by finance)]
    finance [hb, hD, cost, one_le_holderInterpCost k, save,
      Real.rpow_le_self_of_one_le (show 1 ≤ B * D by finance [hb, hD]) θ']
  -- Two prices on djet (sup and Hölder) combine to pay
  -- a slightly lower Hölder exponent.
  refine HolderJetOn.of_djet (jets.weaken (by finance [hb, hD])) ?_
  intro hr x hx y hy
  have high := hf.djet_le hr hx hy
  have low := djet_le_add.trans (add_le_add (jets x hx).le (jets y hy).le)
  rw [he, Real.rpow_mul (by positivity)]
  finance [hb, hD, high, low, Real.rpow_nonneg (show 0 ≤ dist x y / 1 by positivity) α]

/-! ## Smooth costs of extraction -/

namespace Board.OK

variable {ι : Type} {c : Caps} [c.Funds] {B : Board ι} {n : ℕ} {θ K A : ℝ} {f : VF}
variable (ok : B.OK c) (sc : c.Scissors) (hn : n ≤ c.depth) (hK : 1 ≤ K)
include ok sc hn hK

theorem silk_extract (hθ : θ ∈ Ioc (0 : ℝ) 1) (hf : Silky n θ A f) (i) :
    Silky n θ ((B.fee i)⁻¹ * (c.N ^ (0.000001 : ℝ) * A)) (B.extract K f i) := by
  have hs := sc.silk (d := B.port i) (R := K * B.rad i) hn hθ
    ⟨ok.loose.h_pos i, by finance [ok.h i]⟩ (by finance [hK, ok.rad i]) hf
  have hc := hs.const_smul (B.fee i)⁻¹
  rw [Real.norm_of_nonneg (inv_nonneg.mpr (ok.loose.fee_pos i).le)] at hc
  rw [extract_eq]
  exact hc

theorem jets_extract (hf : Jets n A f) (i) :
    Jets n ((B.fee i)⁻¹ * (c.N ^ (0.000001 : ℝ) * A)) (B.extract K f i) := by
  have hs := sc.extract (d := B.port i) (R := K * B.rad i) hn
    ⟨ok.loose.h_pos i, by finance [ok.h i]⟩ (by finance [hK, ok.rad i]) hf
  have hc := hs.const_smul (B.fee i)⁻¹
  rw [Real.norm_of_nonneg (inv_nonneg.mpr (ok.loose.fee_pos i).le)] at hc
  rw [extract_eq]
  exact hc

end Board.OK

/-! ## Uncut hypotheses -/

theorem Grade.size {c : Caps} [c.Funds] {S : MotionSchedule} {d : ℕ} {k : ℝ} {e B} (grade : Grade c S)
    (calm : c.Calm S.I e) (hd : d ≤ k) (hk : c.Q ≤ k)
    (budget : B ≤ (⟨k, k, k, (k ^ d)⁻¹⟩ : Budget)) :
    Track.UncutSize d k c.toRoom S e B where
  large := hd
  L_pos := by finance
  L_le := by finance [hk]
  V_ge := by finance
  V_le := by finance [hk]
  motionSchedule_reg := grade.reg
  H_le t ht x := (grade.speed t ht x).trans (by finance [hk])
  regular := calm.toRegular
  w_le t ht x := (calm.speed t ht x).trans (by finance [hk])
  visc := calm.viscosity
  budget := budget

/-! ## A single run for stamping -/

/-- A single successful chamber run with mild estimates and ambient
prices. These are enough for cheap first derivatives on exit and also
allow probes to have exit prices based on their sup size. -/
structure Show (c : Caps) (S : MotionSchedule) (e : Env) (F : VF) (g : ℝ) : Prop
    extends Scene c S e F where
  gentle : Gentle ∅ c.V c.V S.I e.w
  size : ∀ t ∈ S.I, SupLe (run c.toRoom S e F t) c.V
  gain : Gain c.L e.ν (wind c.toRoom S e F) S.a S.b g

namespace Show

variable {c : Caps} [c.Funds] {S : MotionSchedule} {e : Env} {F : VF} {g : ℝ}
  (h : Show c S e F g) (heat : c.Heater)
include h

theorem rough (t) (ht : t ∈ S.I) : SupLe (run c.toRoom S e F t) (c.V ^ (1e7 : ℝ)) :=
  (h.size t ht).mono (by finance)

include heat

theorem endpt : Jets 1 c.high (run c.toRoom S e F S.b) :=
  (heat.rough h.grade h.calm h.plays h.rough h.gentle).1

theorem warms {k D} (hk : k ≤ c.depth) (hd : 1 ≤ D) (p : Pace S.J k D e.w) :
    Caps.Heater.Warms c k D ((c.tax k) ^ (0.01 : ℝ) * D) S.a S.b
      e.ν (wind c.toRoom S e F) (run c.toRoom S e F) :=
  heat.active h.grade h.calm h.plays h.rough hk hd p

theorem passenger {z C} (hz : Caps.Heater.Kept c e.ν (wind c.toRoom S e F) z S.I C) :
    Jets 1 (c.high * C) (z S.b) :=
  (heat.rough h.grade h.calm h.plays h.rough h.gentle).2 hz

omit heat in
theorem kept [KernelTheory] [Chamber.ViscousTheory] {f C} (hf : WellField c.L f)
    (hs : ∀ t ∈ S.I, SupLe (probe c.toRoom S e F f t) C) :
    Caps.Heater.Kept c e.ν (wind c.toRoom S e F) (probe c.toRoom S e F f) S.I C :=
  ⟨(h.prefix.test hf).toAdvects, hs⟩

end Show

/-- Stamp a show by cutting only at the end. Increase the gain if
necessary, to pay for derivatives on the chosen outgoing field. -/
theorem Show.stamp {c : Caps} [c.Funds]
    {S e F g} (h : Show c S e F g) (heat : c.Heater)
    {G d} (gd : g ≤ d) (hd : c.u 2 ≤ d)
    (well : WellField c.L G) (jet : Jets 1 (d / 2) G)
    (near : SupLe (run c.toRoom S e F S.b - G) (c.reserve d)⁻¹) :
    Stamp c S d e F G (run c.toRoom S e F) := by
  refine Track.Good.segment h.grade.lt.le h.plays (run_start ..)
    (fun t ht => (h.size t ht).mono (by dsimp only [Caps.wallet]; finance))
    (h.gain.mono gd) well ?_ ?_
  · have j := (jet.sub (h.endpt heat)).sup_le Set.univ_nonempty
    exact j.trans (show _ ≤ d - 1 from (le_sub_iff_add_le).mpr (by
      rw [add_assoc]
      exact (add_le_add le_rfl (by finance [hd])).trans (add_halves d).le))
  · have p : 1 ≤ d - 1 := le_sub_iff_add_le.mpr (by finance [hd])
    exact near.symm.mono (by dsimp only [Caps.wallet]; finance [p, c.reserve_pos d])

end

end VorticityPreparation.LocalizedVorticity

end

end OAI.MathematicalPhysics.NavierStokes

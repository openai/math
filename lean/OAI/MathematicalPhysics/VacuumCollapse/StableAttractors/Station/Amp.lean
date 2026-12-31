module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.Repeat
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Kernel.PairDual
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinAlgebraAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Weak.Germ
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Weak.Param

/-!
# Adjoint on the clear: pairing, echo and front

Adjoint as a metric variation ([V] I1).
See also `Studio`.

Fix the unstable covector v. The corresponding adjoint field is the
metric-dual expression for the distribution of the bass listener v
(on acceleration tests). For its front we can use the *same*
microlocal control as when studying the device kernel: a smooth
operation like taking the metric dual won't introduce any new
singularities. So along outlet rays, singularities are again only
seen at the horizon, and only at transverse covectors.

We also give the echo rule (from `Repeat`) at the level of the
represented functional, the convenient form for flux arguments.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.Amp

set_option autoImplicit false

noncomputable section

open Set Filter Topology MeasureTheory Kernel ER Weak Veil Door Console
open scoped Accelerate FastAdditive

variable {c : Source.Config} [c.Ready]
variable {s : Station c}
variable (hs : s.Good) (v : s.U →L[ℝ] ℝ)
variable {x : Pt}
local notation "m" => (some v : s.Listener)
local notation "g" => s.orbit.pull

local notation "Op" => (fun z : Port × Pt => dualOp (g (Prod.snd z)) ((Prod.snd z) 0))
local notation "Adj" => (fun _ : Unit => fun z : Port × Pt => s.adjointField v (Prod.snd z))

variable {f : TenF}

section
omit [c.Ready]

/-! ## Identities -/

lemma temp (hx : x ∈ s.clear) : Temporal (unpack (g x)) :=
  (temporal_clear hx).eventually_temporal.self_of_nhds

lemma apply [Tick] (hx : x ∈ s.clear) :
    s.adjointField v x = dualOp (g x) (x 0) (Listener.field m 0 x) :=
  (dualOp_apply (temp hx) (x 0) _).symm

public lemma point [Tick] (hx : x ∈ s.clear) (q : Port) (f) :
    stressPair (g x) (s.adjointField v x) f (x 0) =
      Listener.field m q x ⬝ᵥ toAccel (g x) f :=
  dual_spec (temp hx) _ _ _

public lemma linear [Tick] (hx : x ∈ s.clear) :
    IsLinearMap ℝ (fun v => s.adjointField v x) := by
  simp only [apply _ hx]
  constructor
  · intro a b
    rw [← map_add]
    rfl
  · intro r a
    rw [← map_smul]
    rfl

lemma empty (a) : toAccel a 0 = 0 := (accel_linear a).map_zero

lemma tv (hf : Test s.clear f) : Test s.clear (fun x => toAccel (g x) (f x)) :=
  hf.of_vanish
    (fun _ hx => Route.gain (clear_pull _ hx) hf.smooth.contDiffAt (temp hx))
    fun _ hz => by rw [hz, empty]

/-! ## Validity, front and support -/

lemma near_clear (hx : x ∈ s.clear) :
    ∀ᶠ z : Port × Pt in 𝓝 (0, x), z.2 ∈ s.clear :=
  continuousAt_snd (isOpen_clear.mem_nhds hx)

lemma op_aux (a : TenF) (z : Port × Pt)
    (ha : CAt ⊤ a z.2) (ht : Temporal (unpack (a z.2))) :
    CAt ⊤ (fun y => dualOp (a y.2) (y.2 0)) z :=
  (dualOp_reg ht (z.2 0)).comp (f := fun y => (a y.2, y.2 0)) z
    ((ha.comp z contDiffAt_snd).prodMk (contDiffAt_pi.mp contDiffAt_snd _))

lemma op (hx : x ∈ s.clear) : ∀ᶠ z in 𝓝 (0, x), CAt ⊤ Op z :=
  (near_clear hx).mono fun z hz => op_aux g z (clear_pull _ hz) (temp hz)

end

include hs

lemma pw (hx : x ∈ s.clear) : PWAt (Listener.family m) 0 x :=
  pw_packReg (hs.bass_param v) isOpen_univ isOpen_clear 0 trivial _ hx

lemma field (hx : x ∈ s.clear) : PWAt Adj 0 x :=
  ((pw hs v hx).op (op hx)).congr <| (near_clear hx).mono fun _ hy _ _ => (apply v hy).symm

public lemma valid : WOn (s.adjointField v) s.clear := fun _ hx => (field hs v hx).slice ()

public lemma front (hx : x ∈ s.clear) {ξ} (h : WF (s.adjointField v) x ξ) :
    PWF (Listener.family m) 0 x ξ := by
  have hw : PWF Adj 0 x ξ := Front.of_slice (a := ()) h (field hs v hx)
  refine Front.of_op ?_ (pw hs v hx) (op hx)
  refine (front_congr (field hs v hx) ?_).mp hw
  exact (near_clear hx).mono fun _ hy _ _ => apply v hy

public lemma zero (hx : x ∈ s.clear) (hz : 0 < s.airGap x) :
    ∀ᶠ z : Pt × ℕ in 𝓝 x ×ˢ atTop, Weak.seq (s.adjointField v z.1) z.2 = 0 := by
  filter_upwards [(dead_bass (q := 0) hs v hz).zero (D := s.clear) (),
    tendsto_fst (isOpen_clear.mem_nhds hx)] with z h0 hy
  let : Tick := ⟨z.2⟩
  have h1 : Listener.field m 0 z.1 = 0 := h0
  change s.adjointField v z.1 = 0
  rw [apply _ hy, h1, map_zero]

public lemma exterior (hx : x ∈ s.clear) (hz : 0 < s.airGap x) :
    WEq (s.adjointField v) 0 x :=
  (wEq_of_late (Eventually.of_forall fun _ _ => contDiffAt_const) (valid hs v x hx)
    ((zero hs v hx hz).mono fun _ h => h.symm)).symm

/-! ## Pairing -/

public lemma test (hf : Test s.clear f) : Test univ (s.labFromStress f) :=
  (hs.lab_test (tv hf)).mono (subset_univ _)

public lemma pairing (hf : Test s.clear f) :
    wlim (∫ x, stressPair (g x) (s.adjointField v x) (f x) (x 0)) =
      v (s.orbit.retU (s.labFromStress f)) := by
  have lim : Tendsto (Weak.seq (∫ x, Listener.field m 0 x ⬝ᵥ toAccel (g x) (f x))) atTop
      (𝓝 (v (s.orbit.retU (s.labFromStress f)))) :=
    tends_packReg (hs.bass_param v) isOpen_univ isOpen_clear () (mem_univ 0) (tv hf)
  refine wlim_eq (lim.congr fun i => ?_)
  let : Tick := ⟨i⟩
  change (∫ x, Listener.field m 0 x ⬝ᵥ _) = ∫ x, stressPair _ _ _ _
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  dsimp only
  by_cases hz : f y = 0
  · rw [hz, ← pairDual_apply, map_zero, empty, dotProduct_zero]
  · exact (point v (hf.mem hz) 0 _).symm

/-! ## Echo -/

variable (n : ℤ)
local notation "d" => ((n : ℝ)*s.L)

lemma ret_power (hf : Test s.clear f) :
    (s.orbit.act ^ (-n)) (s.orbit.retU (s.labFromStress (ER.shift d f))) =
      s.orbit.retU (s.labFromStress f) := by
  have e : (fun x => toAccel (g x) (shift d f x)) =
      shift d (fun x => toAccel (g x) (f x)) := by funext x; simp only [shift, pull_echo hs n]
  rw [labFromStress, e]
  exact Repeat.bass_eq hs n (tv hf)

public lemma ret_echo (hf : Test s.clear f) :
    s.orbit.act (s.orbit.retU (s.labFromStress (ER.shift (-s.L) f))) =
      s.orbit.retU (s.labFromStress f) := by
  simpa only [Int.cast_neg, Int.cast_one, neg_one_mul, neg_neg, zpow_one] using ret_power hs (-1) hf

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.Amp

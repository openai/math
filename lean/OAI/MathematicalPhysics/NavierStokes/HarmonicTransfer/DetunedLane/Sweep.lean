module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.DetunedLane.Price
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ConstantHarmonicPackets
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Tactic

/-!
# Hamilton--Jacobi sweeps and material coordinates in a slow lane

Completion of the solve given a suitable shadow.

Use momentum scale `p`, potential source scale `p²`. In rectified
coordinates we use two gains from the retarded sweep followed by gradient:

* The detuned estimate directly applicable to small terms (price Tσ).
* If spatial derivatives are cheap we can instead use derivative
  estimates with price just the sweep duration. We use this both
  for the large but slowly varying part of the source, and as a
  multiplier estimate for a possible distant wake.
-/

open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.DetunedLane

open Analysis.AsymptoticField Packet HamiltonJacobi
open scoped FastPack

variable [Scale]

/-! ## The two sweeps -/

section

/-- A vector multiplier attenuated by spatial differentiation. -/
def Damp (f : V) : Prop :=
  ∀ x : V, VGood .narrow x → ‖grad (dot f x)‖ ≤ (rectErr * ‖emissionTimescale‖⁻¹) * ‖x‖

/-- A base transport field as a packet vector. -/
def wind (d : TrigonometricField qSlab) := axial (Pack.single 0 d)

def Rock.sweep (b : Rock) (d : TrigonometricField qSlab) : Sweep :=
  ⟨b.p, d, b.q • wind d⟩

/-- Readiness for both sweeps.
* `r` is the axial transport speed we actually sweep at — the design
  speed with nonnegative drift.
* `b.v + m` captures the transport speed for our rectified problems,
  with small relative error. Here `m` represents drift plus wake.
* The difference is damped. -/
structure Shadow.Prepared {b : Rock} (s : Shadow b)
    (r : TrigonometricField qSlab) (m : V) : Prop where
  regular : s.Regular
  bounds : s.Bounds m
  ok : ∃ c, InverseSweeps.OK c r ∧ Pack.single 0 c = b.p
  macroWind : VMacro .narrow (wind r)
  good : VGood .narrow m
  damp : Damp (b.v + m - wind r)

namespace Shadow
variable {b : Rock}

def theta (s : Shadow b) (r : TrigonometricField qSlab) :=
    (b.sweep r).potential s.drift s.quadratic s.rhs

def psi (s : Shadow b) (r : TrigonometricField qSlab) (θ : Qpkt) : V :=
  let u := s.carried θ
  let a := s.anchorRHS θ
  ((b.sweep r).potential u 0 a.1, (b.sweep r).potential u 0 a.2)

namespace Prepared

variable {s : Shadow b} {r : TrigonometricField qSlab} {m : V} (h : s.Prepared r m)
include h

theorem sound : (b.sweep r).Sound where
  p := h.regular.reference.p
  ok := h.ok
  base := h.regular.rock.cancel _

theorem grad_inv {x} (hx : Silent x) :
    ‖grad (InverseSweeps.op r x)‖ ≤ ‖emissionTimescale‖ * ‖grad x‖ := by
  obtain ⟨_, ok, _⟩ := h.ok
  refine max_le ?_ ?_
  · exact (ok.law.dz_bound hx).trans (mul_le_mul_of_nonneg_left
      (norm_fst_le (grad x)) (norm_nonneg _))
  · rw [grad_snd, InverseSweeps.da_op]
    exact (ok.law.norm _).trans (mul_le_mul_of_nonneg_left
      (norm_snd_le (grad x)) (norm_nonneg _))

/-- Sweep gain for a large but slowly varying source.
We are bounding p∇ after sweeping; the p meets and cancels the q. -/
theorem divided {x} (hx : Good .narrow x) :
    ‖(b.sweep r).N (b.q * x)‖ ≤ ‖emissionTimescale‖ * ‖grad x‖ := by
  obtain ⟨c, ok, hc⟩ := h.ok
  have e := ok.law.mul c ok.dt ok.dz (hx.silent.mul_left b.q)
  rw [hc, h.regular.rock.pq] at e
  have g := h.grad_inv hx.silent
  rw [e, grad_mul_const h.regular.rock.grad] at g
  exact g

theorem multiplier : (b.sweep r).Mult (b.q • (b.v + m - wind r)) := by
  have hu := (h.regular.bed_v.add h.good.rm).sub h.macroWind
  refine ⟨h.regular.reference.q.vmul hu, fun {x} hx => ?_⟩
  rw [smul_dot]
  refine (h.divided (hu.dot_good hx)).trans ?_
  refine (mul_le_mul_of_nonneg_left (h.damp _ hx) (norm_nonneg _)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by tfast) (norm_nonneg _)

/-- An acceptable speed (in units p) for either solve. Split the
discrepancy to the sweep speed into a small part (affordable even
after Tσ) and the damped multiplier. -/
theorem gap {u} (hu : VMacro .narrow u)
    (he : ‖u - b.q • (b.v + m)‖ ≤ stepErr) :
    (b.sweep r).Mult ((b.sweep r).gap u) := by
  have e : (b.sweep r).gap u = (u - b.q • (b.v + m)) + b.q • (b.v + m - wind r) := by
    rw [smul_sub, sub_add_sub_cancel]
    rfl
  rw [e]
  apply Sweep.Mult.add _ h.multiplier
  refine h.sound.mult (hu.sub
    (h.regular.reference.q.vmul (h.regular.bed_v.add h.good.rm))) ?_
  exact (mul_le_mul_of_nonneg_left he (by positivity)).trans (by tfast)

theorem source {a lead} {e : ℝ} (ha : Good .narrow a) (hl : Good .narrow lead)
    (he : ‖a - b.q * -lead‖ ≤ e)
    (hd : ‖grad lead‖ ≤ rectErr * ‖emissionTimescale‖⁻¹) :
    ‖(b.sweep r).N a‖ ≤ max ((‖emissionTimescale‖ * ‖sig‖) * e) rectErr := by
  rw [← sub_add_cancel a (b.q * -lead), map_add]
  apply um_add'
  · refine (h.sound.bound (ha.sub (h.regular.reference.q.mul_good hl.neg))).trans ?_
    exact mul_le_mul_of_nonneg_left he (by positivity)
  · refine (h.divided hl.neg).trans ?_
    rw [map_neg, norm_neg]
    exact (mul_le_mul_of_nonneg_left hd (norm_nonneg _)).trans (by tfast)

/-- Hamilton–Jacobi prices. -/
theorem hj : (b.sweep r).Ready s.drift s.quadratic s.rhs stepErr where
  mult := h.gap h.regular.drift_match.rm (h.bounds.drift_gap.trans (by tfast))
  mat := h.regular.quad
  quad := by cost_le [h.bounds.norm_quadratic]
  good := h.regular.rhs
  bound := (h.source h.regular.rhs (h.good.dot_rm h.regular.reference.R)
    h.bounds.rhs h.bounds.slow).trans (by tfast)

theorem theta_result :
    Good .narrow (s.theta r) ∧ ‖pgrad b.p (s.theta r)‖ ≤ stepErr ∧ s.HJ (s.theta r) :=
  h.hj.result h.sound

section Labels

variable {θ : Qpkt} (hg : Good .narrow θ) (hθ : ‖pgrad b.p θ‖ ≤ stepErr)
include hg hθ

theorem mult : (b.sweep r).Mult ((b.sweep r).gap (s.carried θ)) :=
  h.gap (h.regular.carried_match hg).rm (h.bounds.carried_gap hθ)

theorem label {x lead}
    (hx : Good .narrow x) (hl : Good .narrow lead)
    (he : ‖x - b.q * -lead‖ ≤ stepErr)
    (hd : ‖grad lead‖ ≤ rectErr * ‖emissionTimescale‖⁻¹) :
    (b.sweep r).Ready (s.carried θ) 0 x slopeErr := by
  apply (h.mult hg hθ).ready hx
  exact (h.source hx hl he hd).trans (by tfast)

theorem left : (b.sweep r).Ready (s.carried θ) 0 (s.anchorRHS θ).1 slopeErr :=
  h.label hg hθ (h.regular.anchor_good hg).1 h.good.1
    ((norm_fst_le (s.anchorRHS θ - b.q • -m)).trans (h.bounds.anchor_gap hθ))
    ((norm_fst_le (vgrad m)).trans h.bounds.slopeM)

theorem right : (b.sweep r).Ready (s.carried θ) 0 (s.anchorRHS θ).2 slopeErr :=
  h.label hg hθ (h.regular.anchor_good hg).2 h.good.2
    ((norm_snd_le (s.anchorRHS θ - b.q • -m)).trans (h.bounds.anchor_gap hθ))
    ((norm_snd_le (vgrad m)).trans h.bounds.slopeM)

/-- Solution to material label equation. -/
theorem psi_result :
    VGood .narrow (s.psi r θ) ∧ ‖b.p • vgrad (s.psi r θ)‖ ≤ slopeErr ∧ s.Anchor θ (s.psi r θ) := by
  obtain ⟨hg₁, hb₁, e₁⟩ := (h.left hg hθ).result h.sound
  obtain ⟨hg₂, hb₂, e₂⟩ := (h.right hg hθ).result h.sound
  rw [quad_zero] at e₁ e₂
  exact ⟨⟨hg₁, hg₂⟩, max_le hb₁ hb₂, Prod.ext e₁ e₂⟩

/-- Scalar transport surjectivity in original coordinates. -/
theorem surjective {x} (hx : Good .narrow x) :
    ∃ y, Good .narrow y ∧ along (s.velocity θ) y = x := by
  have source := h.regular.tiny.undo_good h.regular.β hx
  have hr := (h.mult hg hθ).ready source le_rfl
  obtain ⟨g, -, e⟩ := hr.result h.sound
  refine ⟨_, h.regular.tiny.pull_good h.regular.β g, ?_⟩
  rw [h.regular.tiny.along_pull (h.regular.pushed θ),
    along_apply, dot_comm, dot_smul, ← smul_dot, ← pgrad_apply, ← quad_zero]
  exact (congrArg (pull _) e).trans (h.regular.tiny.pull_undo _)

end Labels
end Prepared
end Shadow

/-- Result of the canonical and material solves. -/
structure Actual (b : Rock) (Y π : Qpkt) (k δ : V) : Prop where
  canonical : Canonical Y π k
  material : Material (vel Y k) δ
  match_k : VMatch k b.k
  match_δ : VMatch δ b.δ
  onto : ∀ x, Good .narrow x → ∃ y, Good .narrow y ∧ along (vel Y k) y = x
  bound : ‖vel Y k‖ ≤ 1
  slope : ‖vgrad δ‖ ≤ slopeErr

theorem Shadow.Prepared.solved {b : Rock}
    {s : Shadow b} {r : TrigonometricField qSlab} {m : V} (h : s.Prepared r m) :
    ∃ k δ, Actual b s.Y s.π k δ ∧
      ‖b.q • (vel s.Y k - b.v - (s.nearFree - b.freeV))‖ ≤ stepErr := by
  obtain ⟨hg, hb, he⟩ := h.theta_result
  obtain ⟨jg, jb, je⟩ := h.psi_result hg hb
  refine ⟨s.momentum (s.theta r), s.labelShift (s.psi r (s.theta r)), ?_, h.bounds.v_gap hb⟩
  exact {
    canonical := h.regular.canonical he
    material := h.regular.material je
    match_k := h.regular.momentum_match hg
    match_δ := h.regular.shift_match jg
    onto := fun _ hx => h.surjective hg hb hx
    bound := h.bounds.norm_velocity hb
    slope := h.bounds.slope_labelShift jb
  }

end

/-!
## Far-wake multiplier attenuation

A narrow macro packet supported out past B has only its constant
coefficient. Its spatial derivative is globally cheap when its size
is small with one local z-rate gained. This is true also after
multiplication by any narrow macro packet (of cost one).
-/

section

open HarmonicTransfer.Frame

structure Remote (f : Qpkt) (a : ℝ) : Prop where
  nonneg : 0 ≤ a
  sym : Macro .narrow f
  inner : ∀ x ∈ qSlab.dom, ‖z x‖ ≤ ‖B‖ → ev x f = 0
  weight : ∀ x ∈ qSlab.dom, ‖ev x f‖ ≤ a / zRate .narrow (z x)

variable {f g : Qpkt} {a : ℝ}

namespace Remote
variable (h : Remote f a)
include h

theorem mul (hg : Macro .narrow g) : Remote (f * g) (a * ‖g‖) where
  nonneg := mul_nonneg h.nonneg (norm_nonneg _)
  sym := h.sym.mul hg
  inner x hx hz := by simp only [RingHom.map_mul, h.inner x hx hz, zero_mul]
  weight x hx := by
    rw [RingHom.map_mul, mul_div_right_comm]
    exact norm_mul_le_of_le (h.weight _ hx) (norm_ev_le x g)

private theorem sole : Sole f := by
  intro i hi
  refine TrigonometricField.ext fun x hx => ?_
  rcases le_or_gt ‖z x‖ ‖B‖ with hz|hz
  · exact congrArg (· i) (h.inner x hx hz)
  exact h.sym.core.outer hi hx hz

theorem axial : ‖dz f‖ ≤ a := by
  rw [h.sole.dz.norm]
  refine TrigonometricField.norm_le fun x hx => ?_
  change ‖TrigonometricField.dz (f 0) x‖ ≤ a
  have hp (z' : 𝓡) (hz : ZNear .narrow (z x) z') :
      ‖f 0 (setZ x z')‖ ≤ a / zRate .narrow (z x) := by
    apply (Pack.norm_apply_le (ev _ f) 0).trans
    simpa only [z_setZ, hz.rate] using h.weight (setZ x z') (Panel.setZ_dom hx)
  simpa [mul_div_cancel₀ _ (zRate_pos ..).ne'] using (h.sym.z 0).dz_sub hx hp

theorem gradient : ‖grad f‖ ≤ a :=
  max_le h.axial (show ‖da f‖ ≤ a by simpa only [h.sole.da_eq, norm_zero] using h.nonneg)

end Remote

variable {v u : V}

theorem Damp.tiny (hv : ‖v‖ ≤ Real.exp (-2)) : Damp v := by
  intro x _
  spend2? [hv]
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by tfast) (norm_nonneg _)

theorem Damp.add (hv : Damp v) (hu : Damp u) : Damp (v + u) := by
  intro x hx
  simp only [add_dot, map_add]
  exact um_add (hv x hx) (hu x hx)

theorem Damp.remote (left : Remote v.1 (rectErr * ‖emissionTimescale‖⁻¹))
    (right : Remote v.2 (rectErr * ‖emissionTimescale‖⁻¹)) : Damp v := by
  intro x hx
  simp only [dot, map_add]
  apply (um_add' (left.mul hx.1.macro).gradient (right.mul hx.2.macro).gradient).trans
  exact max_le (mul_le_mul_of_nonneg_left (norm_fst_le _) left.nonneg)
    (mul_le_mul_of_nonneg_left (norm_snd_le _) left.nonneg)

theorem Remote.zero (ha : 0 ≤ a) : Remote 0 a where
  nonneg := ha
  sym := .zero
  inner _ _ _ := RingHom.map_zero _
  weight _ _ := by
    rw [RingHom.map_zero, norm_zero]
    exact div_nonneg ha (zRate_pos ..).le

end

/-!
## Prerequisites for a slow lane

View the lane as a shadow of a graph moving almost like the vacuum
(Paper II A15.6). We ask for:

* An approximate potential flow on that graph, playing the role
  of the vacuum motion, around speed U.
* The specialized estimates `Wave` (produced from pilot signals)
  on its velocity.
* Ordinary quiet estimates on the bed.

No estimates on density need to enter.
-/

section

/-- Rectifier `β` for wave `v`. Its leading effect on transport is
to replace `v` by `m`, the retained drift plus wake. This `m` varies
slowly; its discrepancy to the desired plate drift `j` is affordable
in multiplier norm. -/
structure Rectifier (v : V) (j : TrigonometricField qSlab) (β m : V) : Prop where
  drift : InverseSweeps.Drift j
  macro_j : RMacro .narrow (Pack.single 0 j : Qpkt)
  good_β : VGood .narrow β
  good_m : VGood .narrow m
  size_β : ‖β‖ ≤ Real.exp (-0.4)
  size_m : ‖m‖ ≤ 1
  slope : ‖vgrad m‖ ≤ rectErr * ‖emissionTimescale‖⁻¹
  damp : Damp (m - wind j)
  rect : ‖push β (free + v) - free - m‖ ≤ rectErr * ‖U‖

/-- Specialized velocity estimates, including the rectifying chart. -/
structure Wave (v : V) : Prop where
  size : ‖v‖ ≤ Real.exp (-0.41)
  outer : ∀ x ∈ qSlab.dom, ‖B‖ < ‖Frame.z x‖ →
    ‖ev x v.1‖ < ‖Frame.z x‖ / ‖emissionTimescale‖
  rect : ∃ j β m, Rectifier v j β m

structure Rock.Known (b : Rock) (p : TrigonometricField qSlab) : Prop where
  speed : InverseSweeps.Speed p
  speed_eq : Pack.single 0 p = b.p
  valid : b.Valid
  regular : b.Regular
  bounds : b.Bounds
  gap : ‖b.freeV - free‖ ≤ Real.exp (-4)
  energy : ‖ham b.Y free - halfQ * dot free free‖ ≤ Real.exp (-4)
  damp : Damp (b.v - axial b.p)

/-- Approximate substitute for the free flow; for the inner block from
the vacuum, elsewhere a trivial wave. -/
structure ModelFlow (b : Rock) (Y π φ χ : Qpkt) (v : V) : Prop where
  wave : Wave v
  near : Near Y
  metric : ‖mat Y - idMat‖ ≤ rectErr
  match_Y : Match Y b.Y
  good_φ : Good .narrow φ
  good_χ : Good .narrow χ
  pressure : π = b.π - (dt φ + red χ)
  energy : ‖ham Y (free + gpred φ) - halfQ * dot free free - χ‖ ≤ Real.exp (-4)
  gap : ‖vel Y (free + gpred φ) - (free + v)‖ ≤ Real.exp (-4)

theorem norm_free : ‖free‖ ≤ ‖U‖ := by
  unfold free axial
  spend2

abbrev constant : TrigonometricField qSlab := TrigonometricField.const U

theorem free_axial : free.1 = Pack.single 0 constant := by
  simp only [free, axial, ← Pack.single_zero_one, ← Pack.single_smul]
  congr 1

theorem grad_free : grad free.1 = 0 := by
  apply Prod.ext <;> simp [free_axial, constant, pd_single, dz, da_single]

theorem Wave.zero : Wave 0 where
  size := by spend2
  outer _ _ hx := by
    simp only [Prod.fst_zero, RingHom.map_zero, norm_zero]
    exact div_pos ((norm_nonneg _).trans_lt hx) (by tfast)
  rect := by
    refine ⟨0, 0, 0, InverseSweeps.Drift.zero, ?_, .zero, .zero, ?_, ?_, ?_, ?_, ?_⟩
    · simpa using (show RMacro .narrow (0 : Qpkt) from .zero)
    · spend2
    · spend2
    · spend2
    · exact .tiny (by simp [wind, axial]; positivity)
    · simp [push_eq]; spend2 [norm_free]

variable {b : Rock} {p : TrigonometricField qSlab} {Y π φ χ : Qpkt} {v : V}

theorem Rock.Known.trivial (hb : b.Known p) :
    ModelFlow b b.Y b.π 0 0 0 where
  wave := .zero
  near := hb.valid.near
  metric := hb.bounds.metric
  match_Y := .rfl hb.regular.Y
  good_φ := .zero
  good_χ := .zero
  pressure := by simp
  energy := by simpa using hb.energy
  gap := by simpa [Rock.freeV] using hb.gap

/-- Obtaining the solution from bed and model. Take the rectifier for
the model velocity and verify the shadow prices (which allowed even
for a large leading price, through the effect of this rectifier). -/
theorem ModelFlow.solve (h : ModelFlow b Y π φ χ v) (hb : b.Known p) :
    ∃ k δ, Actual b Y π k δ ∧ ‖b.q • (vel Y k - b.v - v)‖ ≤ stepErr := by
  obtain ⟨j, β, m, w⟩ := h.wave.rect
  let s : Shadow b := ⟨Y, π, φ, χ, β⟩
  let r := p + j
  have vk : ‖s.nearFree - (free + v)‖ ≤ Real.exp (-4) := h.gap
  have cost : ‖s.cost‖ ≤ Real.exp (-4) := by
    change ‖ham Y (free + gpred φ) - ham b.Y free - χ‖ ≤ _
    rw [← sub_sub_sub_cancel_right _ (ham b.Y free) (halfQ * dot free free), sub_right_comm]
    spend2 [h.energy, hb.energy]
  have nv : ‖s.nearFree‖ ≤ 1 := by
    rw [← sub_add_cancel s.nearFree (free + v)]
    spend2 [norm_free, vk, h.wave.size]
  have rectified : ‖push β s.nearFree - b.freeV - m‖ ≤ rectErr * ‖U‖ := by
    rw [← add_sub_cancel (free + v) s.nearFree, push_step, Jac,
      ← add_sub_cancel free b.freeV, add_sub_add_comm, add_sub_right_comm]
    spend2 [w.rect, vk, w.size_β, hb.gap]
  have valid : s.Valid := ⟨hb.valid, h.near, h.pressure,
    (mul_le_mul_of_nonneg_right w.size_β (norm_nonneg K)).trans_lt (by tfast)⟩
  have wind : wind r = axial b.p + wind j := by
    simp [wind, r, Pack.single_add, hb.speed_eq, axial]
  have sw : VMacro .narrow (DetunedLane.wind r) := by
    rw [wind]
    exact VMacro.add ⟨hb.regular.p, .zero⟩ ⟨w.macro_j, .zero⟩
  have hp : s.Prepared r m :=
    ⟨⟨valid, hb.regular, w.good_β, h.match_Y, h.good_φ, h.good_χ⟩,
     ⟨valid, hb.bounds, cost, w.size_β, nv, h.metric, rectified, w.size_m, w.slope⟩,
     ⟨_, hb.speed.make w.drift, hb.speed_eq⟩, sw, w.good_m,
     by simpa only [wind, add_sub_add_comm] using hb.damp.add w.damp⟩
  obtain ⟨k, δ, a, e⟩ := hp.solved
  change ‖b.q • (vel Y k - _ - _)‖ ≤ _ at e
  refine ⟨_, _, a, ?_⟩
  rw [← sub_add_sub_cancel _ (s.nearFree - b.freeV), smul_add,
      show s.nearFree - b.freeV - v = (s.nearFree - (free + v)) - (b.freeV - free) by abel]
  spend2 [e, vk, hb.gap, hb.bounds.q]

end

end HarmonicTransfer.DetunedLane

end

end OAI.MathematicalPhysics.NavierStokes

module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PBH.Rig
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Steer.Tangent
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcTapeJets
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.SecondTailArbor
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondSourceWeight
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondAugMeasures
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.Frozen.WaveEinsteinSuperposition
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Play.SecondKernelDynamics

/-!
# Steering an affine lift (V H4 Jordan)

Two applications of regular-part matching:

* to `spray` and `smoke`: steering targets are their lower jets,
  hence twisted by the exact echo of those fields;
* after steering, to propagate vanishing in the gauge, first among
  lower jets, then into the strip.

We progress through

1. `Cargo.obtain` (in `Rig`): affine lift, with `Taut` at this stage;
2. `Cargo.moor`: regular jet equations also solved;
3. metric-only update, using remaining high order and shrinking;
4. `Cargo.laden`: after propagation.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PBH

set_option autoImplicit false

open scoped ContDiff
open Filter Topology

open scoped Accelerate FastAdditive

open Set Wedge Deckside Aug ER

variable {c : Source.Config} {s : Station c} {D : Drum}
variable {A B : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup B] [NormedSpace ℝ B]
variable {f g : X 4 → A} {L : ℝ} {z : ℂ}

local notation "𝕡" => s.orbit
local notation "g₀" => s.orbit.g
local notation "Φ" => s.orbit.phi
local notation "Ψ" => s.orbit.psi
local notation "γ₀" => s.orbit.ray
local notation "β₀" => s.orbit.par.base
local notation "tub" => Cyl.tube 1
open Tail (order)
local notation "m₀" => Source.m s.v

/-! ## Reading the regular jets -/

open Steer (jet Hue Key Along)

lemma Fine.along (hf : Fine D f) : Along D.o f := hf.tip

lemma Under.jet_eq (he : Under D f g) (hd : D.Sound)
    (hf : Along D.o f) (hg : Along D.o g) (k) :
    jet D.o k f = jet D.o k g :=
  funext fun t => (he.jets (t := t) hd (hf _) (hg _)).jets k.word le_top

private lemma jet_spin {v : Bool → X 4 → A} (ha : ∀ j, Along D.o (v j)) (k) (i) (t) :
    jet D.o k (spin z v i) t = spin z (fun j => jet D.o k (v j) t) i :=
  congrFun (Steer.tape_spin (n := k.word.length)
    (fun j => (ha j t).lower le_top) z i) ⟨k.word, le_rfl⟩

/-- The twist law induced on lower jets. -/
lemma Echo.hue {u v : Bool → X 4 → A} (he : Echo D L z u)
    (hv : ∀ i, Berth D (u i) (v i)) (hd : D.Sound) (k) :
    Hue L z (fun i => jet D.o k (v i)) := by
  have ha i := (hv i).fine.along
  refine ⟨fun i => (ha i).cd_jet _, ?_⟩
  intro i t
  have hu : Under D (shift L (v i)) (spin z v i) := by
    intro t
    filter_upwards [inlet_good hd t, (inlet_shift D t L).eventually ((hv i).under _),
      (hv false).under t, (hv true).under t] with x hx hi hf ht
    refine hi.symm.trans ((he x hx i).trans ?_)
    simp only [spin, Pi.add_apply, Pi.smul_apply, hf, ht]
  rw [← Steer.jet_shift, ← jet_spin ha]
  apply congrFun (hu.jet_eq hd ?_ ?_ k)
  · intro t
    have hb : CAt ⊤ (v i) (X.cons t D.o + X.cons L 0) := by
      rw [← X.cons_add_time]
      exact ha i _
    exact hb.comp (f := fun x => x + X.cons L 0) _ (contDiffAt_id.add contDiffAt_const)
  · intro t
    exact ((ha false t).const_smul _).add ((ha true t).const_smul _)

lemma axis_read (hd : D.Sound) (k) :
    Steer.read 𝕡 k f = jet D.o k (f ∘ Φ) := by rw [hd.center]; rfl

lemma Dips.read_eq (h : Dips D (f ∘ Φ)) (hd : D.Sound) (k) :
    Steer.read 𝕡 k f = 0 := by
  rw [axis_read hd]
  exact funext fun t => h _ t

lemma Fine.dips (hf : Fine D (f ∘ Φ)) (hd : D.Sound) (hz : ∀ k, Steer.read 𝕡 k f = 0) :
    Dips D (f ∘ Φ) := by
  intro w t
  have ha : Along D.o (0 : X 4 → A) := fun _ => contDiffAt_const
  have hj := Steer.jeq_of_jets (n := ⊤) hf.along ha (fun k _ => by
    rw [← axis_read hd, hz, Steer.jet_zero]) t
  exact (hj.jets w le_top).trans (pds_zero w)

/-! ## Regular targets -/

section
variable (s)

/-- The lower jet and slot equations for the representative field. -/
structure Moored (gs : TenF) (k : Bool → TenF) (a : Bool → ℝ → Source.Slots c) : Prop where
  reads (i w) : Steer.read 𝕡 w ((β₀).linF gs (k i)) = 0
  listens (i) (w : Key) (hw : w.a ≤ 1) : Steer.read 𝕡 w ((β₀).linC gs (k i)) = 0
  slot (i t) : HasDerivAt (a i) (Steer.respond 𝕡 gs (k i) 0 t (a i t)) t

def Cruising (v : Run c ℝ) : Prop :=
  ∀ t, HasDerivAt v.slots ((𝕡).linVelocity 0 v t) t

end

variable {b : Bool → s.U} {v : Bool → Run c ℝ} {k : Bool → TenF}

lemma Pan.deck_reg (p : Pan s D z b v) (h : s.Deck D) (i) :
    (s.deckPlay D).Reg univ c.W (v i) where
  g _ hx := p.reg i _ (interior_subset (landing_lab h hx))
  slots x _ := (show CAt ⊤ (v i).slots x from (p.slots i).contDiffAt).lower le_top

variable {gs : TenF}

abbrev aimed (v : Bool → Run c ℝ) := fun i => (v i).slots

variable [c.Ready]

lemma Quay.model (h : Quay s D gs) : Steer.Model 𝕡 gs where
  periodic := h.per
  smooth _ := h.smooth.contDiffAt
  jets w hw t := by
    have hw' : w.length ≤ c.W + 1 := by omega
    exact ((h.profile t).jets w (by exact_mod_cast hw')).symm

lemma Quay.tangent (h : Quay s D gs) : Steer.Tangent 𝕡 gs :=
  Steer.AtStation.tangent h.deck.good h.model

lemma Cargo.hue_F (p : Cargo s D z b v k) (h : Quay s D gs) (w) :
    Hue s.L z (fun i => Steer.read 𝕡 w ((β₀).linF gs (k i))) := by
  simp only [axis_read h.deck.sound]
  exact (p.pan.spray_echo h.deck).hue
    (fun i => (h.facing_spray (p.vessel i).metric).toBerth) h.deck.sound w

lemma Cargo.hue_C (p : Cargo s D z b v k) (h : Quay s D gs) (w) :
    Hue s.L z (fun i => Steer.read 𝕡 w ((β₀).linC gs (k i))) := by
  simp only [axis_read h.deck.sound]
  exact (p.pan.smoke_echo h.deck).hue
    (fun i => (h.facing_smoke (p.vessel i).metric).toBerth) h.deck.sound w

open Steer (respond)

variable (s) in
/-- Slot residual of the representative. -/
def slip (gs k : TenF) (a : ℝ → Source.Slots c) t :=
  deriv a t - respond 𝕡 gs k 0 t (a t)

lemma Vessel.jets {u j} (p : Vessel s D u j) (h : s.Deck D) (t) :
    JEq (γ₀ t) (c.arity+1) u.g j :=
  p.metric.toBerth.lab_jet h
    ((p.reg _ (interior_subset (axis_interior h t))).lower c.arity_one_W)

namespace Cargo

variable (p : Cargo s D z b v k) (h : Quay s D gs)
include p h

lemma cruise (hm : Moored s gs k (aimed v)) (i) : Cruising s (v i) := by
  intro t
  rw [h.tangent.velocity_actual 0 (v i) ((p.vessel i).jets h.deck t).symm]
  exact hm.slot i t

/-! For the slot forcing to have a pure echo:
after one period the replies as well as the slots combine under the same
affine twist, and the defect solution has zero residual. -/

local notation "ride" => (s.orbit.continued)

omit p in
private lemma cont (a : s.U) (t) :
    CAt c.arity (ride a).g (γ₀ t) ∧
    HasDerivAt (ride a).slots (respond 𝕡 gs (ride a).g 0 t ((ride a).slots t)) t := by
  have hs := h.deck.good
  have hr := (continued_reg hs a _ (interior_subset (axis_interior h.deck t))).lower c.arity_one_W
  have hv := (hs.host.dynamics.continued a).lin.slots t trivial
  rw [h.tangent.velocity_actual 0 _ (.refl hr)] at hv
  exact ⟨hr.lower le_self_add, hv⟩

private lemma tape_turn (i t) :
    tape c.arity (k i) (γ₀ (t+s.L)) =
      spin z (fun j => tape _ (k j) (γ₀ t)) i + tape _ (ride (b i)).g (γ₀ t) := by
  have hr : γ₀ (t+s.L) = γ₀ t + X.cons s.L 0 := h.tangent.toScene.ray_shift_one _
  have ht j t := ((p.vessel j).jets h.deck t).tape le_self_add
  simp only [← ht]
  rw [hr, ← tape_comp_add_right]
  have he : (fun x => (v i).g (x + X.cons s.L 0)) =ᶠ[𝓝 (γ₀ t)]
      fun y => spin z (fun j => (v j).g y) i + (ride (b i)).g y := by
    filter_upwards [isOpen_interior.eventually_mem (axis_interior h.deck t)] with x hx
    exact (p.turn i).g (by rw [h.deck.good.lab_univ]; exact interior_subset hx)
  have hd j : CAt c.arity (v j).g (γ₀ t) := ((p.vessel j).jets h.deck t).left.lower le_self_add
  have hs : CAt c.arity (fun y => spin z (fun j => (v j).g y) i) (γ₀ t) :=
    ((hd false).const_smul _).add ((hd true).const_smul _)
  rw [tape_congr he, tape_add hs (cont h (b i) t).1, Steer.tape_spin hd]

omit h [c.Ready] in
private lemma slots_turn (i t) :
    (v i).slots (t+s.L) = spin z (fun j => (v j).slots t) i + (ride (b i)).slots t :=
  (p.turn i).slots trivial

private lemma response_turn (i t) :
    respond 𝕡 gs (k i) 0 (t+s.L) ((v i).slots (t+s.L)) =
      spin z (fun j => respond 𝕡 gs (k j) 0 t ((v j).slots t)) i +
      respond 𝕡 gs (ride (b i)).g 0 t ((ride (b i)).slots t) := by
  have hp : Steer.jacobian 𝕡 gs (t+s.L) = _ := h.tangent.jac_per t
  simp only [respond, hp, p.tape_turn h, p.slots_turn, spin, ← map_smul, ← map_add,
    Prod.smul_mk, Prod.mk_add_mk, smul_zero, add_zero]

lemma hue_slip : Hue s.L z (fun i => slip s gs (k i) (v i).slots) := by
  constructor
  · intro i
    have hk := h.tangent.toScene.tape_cd c.arity ((p.vessel i).metric.fine.lab_tip h.deck)
    exact (((p.pan.slots i).fderiv_right le_rfl).clm_apply contDiff_const).sub
      (h.tangent.jac_cd.clm_apply (contDiff_const.prodMk
        (hk.prodMk (contDiff_const.prodMk (contDiff_const.prodMk (p.pan.slots i))))))
  · intro i t
    have hd j := ((p.pan.slots j).differentiable (by simp) t).hasDerivAt
    have he := ((Steer.spin_der hd z i).add (cont h (b i) t).2).deriv
    unfold slip
    have eqn : (fun t => (v i).slots (t+s.L)) =
        spin z (fun j => (v j).slots) i + (ride (b i)).slots :=
      funext (p.slots_turn i)
    rw [p.response_turn h, ← deriv_comp_add_const, eqn, he, add_sub_add_right_eq_sub, spin_sub]

end Cargo

/-! ## Steering -/

private theorem negative {u : Bool → ℝ → A} (hu : Hue L z u) :
    Hue L z (fun i t => -u i t) := by
  simpa using Hue.zero.sub hu

private theorem read_cancel (hd : s.Deck D) {op : TenF → X 4 → A} {f g : TenF}
    (hf : Fine D (f ∘ Φ)) (hg : Fine D (g ∘ Φ))
    (hf' : Fine D (op f ∘ Φ)) (hg' : Fine D (op g ∘ Φ))
    (add : ∀ x, CAt 2 f x → CAt 2 g x → op (f+g) x = op f x + op g x)
    {w} (he : Steer.read 𝕡 w (op g) = -Steer.read 𝕡 w (op f)) : Steer.read 𝕡 w (op (f+g)) = 0 := by
  have hu t : op (f+g) ∘ Φ =ᶠ[𝓝 (X.cons t D.o)] op f ∘ Φ + op g ∘ Φ := by
    filter_upwards [hf t, hg t] with x hf hg
    exact add _ ((ashore hd hf).lower le_top) ((ashore hd hg).lower le_top)
  rw [axis_read hd.sound, axis_read hd.sound] at he
  rw [axis_read hd.sound, Steer.jet_of_eq _ hu, Steer.jet_add hf'.along hg'.along, he,
    add_neg_cancel]

namespace Quay

open Steer (ten desk vec part Dye)

variable (h : Quay s D gs)
include h

omit h [c.Ready] in
private theorem extract [SMul ℂ A] (d : Dye A B) {u : X 4 → A} {v : Bool → X 4 → B}
    (hu : Along Cyl.focus (u ∘ Φ)) {w} {f : Bool → ℝ → B}
    (he : Steer.read 𝕡 w u = fun t => d.both fun i => -f i t)
    (hv : ∀ i t, v i ∘ Φ =ᶠ[𝓝 (X.cons t Cyl.focus)] (d.part i ∘ (u ∘ Φ)))
    (i) : Steer.read 𝕡 w (v i) = -(f i) := by
  unfold Steer.read
  rw [Steer.jet_of_eq w (hv i)]
  funext t
  exact (congrFun (Steer.jet_clm hu (d.part i) w) t).trans
    ((congrArg (d.part i) (congrFun he t)).trans (d.read ..))

private lemma fill {f : TenF} {a : ℝ → Source.Slots c}
    (hf : Steer.AtRay 𝕡 f) {t} (ha : DifferentiableAt ℝ a t)
    (y : Run c ℝ) (hy : Steer.AtRay 𝕡 y.g)
    (hv : HasDerivAt y.slots
      ((𝕡).linVelocity 0 y t + -slip s gs f a t) t) :
    HasDerivAt (a + y.slots) (respond 𝕡 gs (f + y.g) 0 t (a t + y.slots t)) t := by
  rw [Steer.Tangent.respond_add hf hy]
  have he : (𝕡).linVelocity 0 y t = respond 𝕡 gs y.g 0 t (y.slots t) :=
    h.tangent.velocity_actual 0 y (.refl ((hy t).lower le_top))
  rw [he, slip] at hv
  have hd := ha.hasDerivAt.add hv
  rw [neg_sub, ← add_assoc, add_comm (deriv _ _), add_assoc,
    add_sub_cancel, add_comm (respond ..)] at hd
  exact hd

/-- Correct to meet the targets, at the level of the representatives. -/
theorem chart (p : Cargo s D z b v k) (hz : 1 ≤ ‖z‖) (hs : Steer.Strong 𝕡) :
    ∃ y : Bool → Run c ℝ, (∀ i, Rig.Fair (y i)) ∧
      (∀ i, (y i).shift s.L = spin z y i) ∧
      Moored s gs (k + fun i => (y i).g) (aimed v + aimed y) := by
  obtain ⟨x, hx, hf, hv, hc⟩ := hs h.model hz
    (fun w => (negative (p.hue_F h w)).both ten)
    ((negative (p.hue_slip h)).both (desk c))
    (fun w => (negative (p.hue_C h w)).both vec)
  -- Extract real and imaginary parts.
  have hh := h.tangent.toNull
  have hg : Hue (X.cons s.L 0) z (fun i => (part i x).g) := hx.metric.hue ten
  have hd : Hue s.L z (fun i => (part i x).slots) := hx.slots.hue (desk c)
  have h₀ i := (p.vessel i).metric
  have h₁ i : Fine D ((part i x).g ∘ Φ) :=
    fun _ => Eventually.of_forall fun _ => aboard h.deck (hg.cd i).contDiffAt
  refine ⟨fun i => part i x, fun i => ⟨hd.cd i, hg.cd i⟩, ?_, ?_, ?_, ?_⟩
  · intro i
    exact Prod.ext (funext (hg.shift i)) (funext (hd.shift i))
  · intro i w
    apply read_cancel h.deck (h₀ i).fine (h₁ i) (h.facing_F (h₀ i)).fine
      (h.facing_F ((h₁ i).facing _)).fine (fun _ => Frozen.linF_apply_add _ _)
    refine extract ten (Steer.wave_local.along hh hx.metric.atRay) (hf w)
      (v := fun i => (β₀).linF gs (part i x).g) ?_ i
    intro j t
    have ht : ∀ᶠ y in 𝓝 (Φ (X.cons t Cyl.focus)), Temporal (unpack (gs y)) :=
      hh.tem_ev t
    filter_upwards [hh.phi.continuous.continuousAt.eventually ht] with y hy
    exact (Steer.wave_part 𝕡 hy (CAt.lower (k := ⊤) hx.metric.cd.contDiffAt le_top) j).symm
  · intro i w hw
    apply read_cancel h.deck (h₀ i).fine (h₁ i) (h.facing_C (h₀ i)).fine
      (h.facing_C ((h₁ i).facing _)).fine (fun _ => linC_add _ _)
    refine extract vec (Steer.lorenz_local.along hh hx.metric.atRay) (hc w hw)
      (v := fun i => (β₀).linC gs (part i x).g) ?_ i
    exact fun j _ => Eventually.of_forall fun y =>
      (congrFun (Steer.lorenz_part 𝕡 gs x.g j) (Φ y)).symm
  · intro i t
    apply h.fill ((h₀ i).fine.lab_tip h.deck) ((p.pan.slots i).differentiable (by simp) t)
      (part i x) ((h₁ i).lab_tip h.deck)
    have ht := (Steer.dye_der (desk c)).mp (hv t) i
    rw [map_add, Steer.velocity_part, (desk c).read] at ht
    exact ht

end Quay

/-- Lift an arbitrary affine defect with matched regular part
solving the steering equations, and with high accuracy in the tail. -/
theorem Cargo.moor (h : Quay s D gs) (hz : 1 ≤ ‖z‖) (b) (hs : Steer.Strong 𝕡) :
    ∃ v k, Cargo s D z b v k ∧ Moored s gs k (aimed v) ∧ ∀ i, Taut s D (v i) := by
  obtain ⟨v, k, p, ht⟩ := Cargo.obtain h.deck hz b
  obtain ⟨y, hy, he, hm⟩ := h.chart p hz hs
  have hf i := h.pack (hy i)
  let w := fun i => Rig.rig s gs (y i)
  refine ⟨v+w, k + (fun i => (y i).g), ?_, ?_, fun i => (ht i).add (hf i).2.2⟩
  · exact p.append (fun i => ⟨(hf i).1, (hf i).2.1⟩) (fun i => Rig.rig_echo h (he i))
  · rw [show aimed (v+w) = aimed v + aimed w from rfl, show aimed w = aimed y from rfl]
    exact hm

/-! ## The strip (analytic interface) -/

section
variable (s)
variable (D : Drum) (z : ℂ) (b : Bool → s.U) (v : Bool → Run c ℝ)

/-- What we require of the lift for going into the flux construction. -/
structure Laden : Prop extends Pan s D z b v where
  cruise (i) : Cruising s (v i)
  sewn (i) : Sewn s (v i)
  salt_level (i) : Level D (salt s (v i) ∘ Φ)
  smoke_level (i) : Level D (smoke s (v i) ∘ Φ)

end

/-! ## High accuracy, via the wedge upgrade

The Loft local estimate uses a particular regular representative of the
background, and calculates residuals after including advection. We can
use *any* regular representatives: changing them only changes the
comparison by flat errors (`Facing.retarget`).
-/

private lemma ground {E : Drum} (r : Station.Roof s D E) : Quay s D (s.ground E) := by
  have h := r.toDeck
  refine ⟨h, Quay.face h ⟨?_, ?_⟩, r.smooth, r.periodic⟩
  · exact fun _ => Eventually.of_forall fun _ => aboard h r.smooth.contDiffAt
  · intro t
    filter_upwards [inlet_good h.sound t, show bay D ∈ inlet D t from self_mem_nhdsWithin]
      with x hx hb
    exact (r.core_eq hx (le_of_lt hb)).symm

lemma Quay.obtain (h : s.Deck D) : ∃ gs, Quay s D gs := by
  obtain ⟨_, r⟩ := h.roof
  exact ⟨_, ground r⟩

section
open Tail.Loft (carry)
variable {u : Run c ℝ} {j : TenF} (p : Vessel s D u j) (h : Quay s D gs)
include p h

/-- Removing a regular representative (including advection) from
the tail leaves a high-depth error. -/
lemma Taut.accurate (ht : Taut s D u) : Facing D (order c) (Rig.trail s u) (carry 𝕡 u gs j) := by
  have hb := Rig.carry_facing h.deck p.slots (by linarith only [h.roomy])
    (by linarith only) h.bank p.metric
  have hc : Under D (Rig.trail s u) (carry 𝕡 u g₀ u.g) := by
    intro t
    filter_upwards [Rig.cut_under h.deck u t] with x hx
    rw [Rig.trail, Rig.roll_eq, hx, Pi.zero_apply, sub_zero]
  obtain ⟨_, hf⟩ := ht
  exact hf.retarget h.deck.sound ⟨hb.fine, hc.trans hb.under⟩

/-- Similarly for the equation variation; first just the regular
representative. This representative will be the roof credit. -/
private lemma bill_berth :
    Berth D ((β₀).linF g₀ u.g ∘ Φ) (carry 𝕡 u ((β₀).F gs) ((β₀).linF gs j)) := by
  have he (f : TenF) : f ∘ Φ = carry 𝕡 u 0 f := by
    funext x
    simp [carry]
  rw [he]
  exact (Rig.carry_facing h.deck p.slots (g := 0) (by linarith only [h.roomy])
    (by linarith only) h.facing_equation (h.facing_F p.metric)).toBerth

/-- With the correct leading cusp and slot evolution, the wave
residual is matched to two orders below the accuracy of the tail. -/
lemma Taut.wave (ht : Taut s D u) (hc : Cruising s u) :
    Facing D (order c - 2) (spray s u ∘ Φ) ((β₀).linF gs j ∘ Φ) := by
  obtain ⟨E, r⟩ := h.deck.roof
  have hh := ground r
  have hb := bill_berth p hh
  have ha := Taut.accurate p hh ht
  have hd : Deep D (order c) (s.changeTail E u j) := by
    have he : Rig.trail s u = carry 𝕡 u g₀ u.g - Tail.Loft.dcusp 𝕡 0 u := by
      funext x
      rw [Rig.trail, Rig.roll_eq, Rig.cut_eq]
      rfl
    rw [he] at ha
    exact ha.error.deep h.deck.sound
  have he := r.local_est (p.jets h.deck) hc p.slots (p.metric.fine.lab_tip h.deck) hd
  have hf := (hb.face he).retarget h.deck.sound (h.facing_F p.metric).toBerth
  exact hf.germ (spray_germ h.deck u) (fun _ => .rfl)

end

namespace Cargo

variable (p : Cargo s D z b v k) (h : Quay s D gs)
  (hm : Moored s gs k (aimed v))
include p h hm

section
variable (ht : ∀ i, Taut s D (v i))
include ht

-- Wave residual starts already deep, thanks to the matching of the cusp.

lemma draft (i) : Draft D (order c - 2) (spray s (v i) ∘ Φ) := by
  have hb := Taut.wave (p.vessel i) h (ht i) (p.cruise h hm i)
  have hz := hb.fine.dips h.deck.sound (hm.reads i)
  exact ⟨hb.depth hz, p.pan.spray_polite h.deck i, _, hb.toBerth, hz⟩

/-- Find a correction, to be subtracted, that would leave a flat wave
residual. This is in the strip; by narrowing we can actually extend it. -/
theorem vent (hz : 1 ≤ ‖z‖) :
    ∃ w, Echo D s.L z w ∧ ∀ i,
      Polite D (w i) ∧ Under D (w i) 0 ∧ Depth D (order c - 3) (w i) ∧
      Level D (spray s (v i) ∘ Φ - wave s (w i)) :=
  borel_level h.deck hz (p.pan.spray_echo h.deck) (p.draft h hm ht)

end

variable (hs : ∀ i, Level D (spray s (v i) ∘ s.orbit.phi))
include hs

-- Gauge residual: first recover full lower vanishing, using the homogeneous
-- triangular subsidiary equation with the data `listens` ("free" jets).

lemma smolder (i) : Draft D (m₀-5) (smoke s (v i) ∘ Φ) := by
  have hd := h.deck.sound
  have hc := h.facing_smoke (p.vessel i).metric
  have hb := (h.facing_gauge hc).toBerth
  have hp := h.smoke_propagates (p.pan.reg3 i) (hs i)
  have hz := hc.fine.dips hd
    (h.tangent.toNull.constraint _ (hc.fine.lab_tip h.deck)
      ((hb.dips_of_level hd hp).read_eq hd) (hm.listens i))
  exact ⟨(hc.depth hz).lower (by linarith only), p.pan.smoke_polite h.deck i, _, hc.toBerth, hz⟩

/-- Propagate: a flat wave residual also forces constraint flatness. -/
theorem laden (hz : 1 ≤ ‖z‖) : Laden s D z b v := by
  have hl := damp_out h hz (p.pan.smoke_echo h.deck) (p.smolder h hm hs) fun i => by
    rw [gauge, round_trip h.deck]
    exact h.smoke_propagates (p.pan.reg3 i) (hs i)
  exact ⟨p.pan, p.cruise h hm, p.sewn,
    fun i => h.salt_level (p.pan.reg3 i) (hs i) (hl i), hl⟩

end Cargo

/-! ## The pure metric update (after extending the Borel correction) -/

lemma headroom (h : s.Good) :
    m₀ ≤ order c - 3 ∧ seamOrder c + (5 : ℝ) ≤ order c - 3 := by
  have hr : |s.v.s - (c.r + 1/2)| < 1/10 := h.geometry.rates
  unfold order seamOrder work
  push_cast
  have hv := h.source
  constructor <;> linarith only [hv.m_bounds.2, (abs_lt.mp hr).2, hv.deep_α]

section
variable (s)

/-- A vent available as an actual ambient field. -/
structure Cotter (D : Drum) (z : ℂ) (v : Bool → Run c ℝ) (w : Bool → TenF) : Prop where
  reg (i) : COn (seamOrder c) (w i) univ
  polite (i) : Polite D (w i)
  under (i) : Under D (w i) 0
  depth (i) : Depth D (order c - 3) (w i)
  turn (i) : shift s.L (w i) = spin z w i
  level (i) : Level D (spray s (v i) ∘ Φ - wave s (w i))

def aft (f : TenF) : Run c ℝ := (-(f ∘ Ψ), 0)

end

namespace Cotter
open scoped Source.Config

variable {w : Bool → TenF} (hc : Cotter s D z v w) (hd : s.Deck D)
include hc hd

lemma field (i) : COn c.W (w i ∘ Ψ) tub := by
  have hn : (c.W : ℕ∞) ≤ seamOrder c := by budget c [] [seamOrder]
  exact fun _ _ => ((hc.reg i _ trivial).lower hn).comp _
    ((hd.psi _ trivial).lower le_top)

open Rig

lemma sew (i) : Vessel s D (aft s (w i)) 0 ∧ Sewn s (aft s (w i)) := by
  have hf : Facing D (m₀-2) (w i) 0 := by
    refine ⟨⟨.of_cd contDiff_const, hc.under i⟩, ?_⟩
    rw [sub_zero]
    exact (hc.depth i).lower (by linarith only [(headroom hd.good).1])
  have he : (aft s (w i)).g ∘ Φ = -w i := congrArg Neg.neg (trip_round hd (w i))
  have hv : Vessel s D (aft s (w i)) 0 := {
    slots := contDiff_const
    reg := fun _ hx => (hc.field hd i _ hx).neg
    clear := by rw [he]; exact fun _ hx => (hc.polite i _ hx).neg
    metric := by rw [he]; change Facing D _ _ 0; simpa using Facing.zero.sub hf
  }
  refine ⟨hv, ?_⟩
  have ht : trail s (aft s (w i)) = -w i := by
    funext x
    have hz := (hv.metric.toBerth.lab_jet hd
      (hv.reg _ (interior_subset (axis_interior hd (x 0))))).value
    rw [trail_no_cut rfl hz]
    exact congrFun he x
  unfold Sewn
  rw [ht]
  exact fun _ _ => (hc.reg i _ trivial).neg

omit [c.Ready] in
lemma aft_turn (i) :
    (aft s (w i)).shift s.L = spin z (fun j => aft s (w j)) i := by
  refine Prod.ext (funext fun x => ?_) ?_
  · change -(w i (Ψ (x + X.cons s.L 0))) =
      row z i false • -(w false (Ψ x)) + row z i true • -(w true (Ψ x))
    rw [warp_psi hd.good, smul_neg, smul_neg, ← neg_add]
    exact congrArg Neg.neg (congrFun (hc.turn i) _)
  · change (0 : ℝ → Source.Slots c) = row z i false • 0 + row z i true • 0
    simp

local notation "target" => (v + (fun i => aft s (w i)))

lemma append (p : Cargo s D z b v k) : Cargo s D z b target k := by
  rw [← add_zero k]
  exact p.append (hc.sew hd) (hc.aft_turn hd)

variable (p : Cargo s D z b v k)
include p

lemma spray_level (i) : Level D (spray s (target i) ∘ Φ) := by
  refine (hc.level i).germ fun t => (near_tip hd t).mono fun x hx => ?_
  change spray s (target i) (Φ x) = spray s (v i) (Φ x) -
    (β₀).linF g₀ (w i ∘ Ψ) (Φ x)
  have hy := interior_subset hx.1
  rw [spray_mist hx.2, spray_mist hx.2, eq_sub_iff_add_eq,
    ← Frozen.linF_apply_add _ _ (((hc.append hd p).pan.reg i _ hy).lower c.two_W)
      ((hc.field hd i _ hy).lower c.two_W),
    show (target i).g + _ = (v i).g from neg_add_cancel_right _ _]

omit hd in
theorem laden (h : Quay s D gs) (hm : Moored s gs k (aimed v))
    (hz : 1 ≤ ‖z‖) :
    Laden s D z b target := by
  have he : aimed target = aimed v := add_zero _
  exact (hc.append h.deck p).laden h (he.symm ▸ hm) (hc.spray_level h.deck p) hz

end Cotter

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PBH

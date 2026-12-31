module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.HamiltonJacobi.WideInvRay
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Mechanics
public import OAI.Analysis.AsymptoticField.Taylor
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.PacketCoefficientBounds
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Macro
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.CostPatch
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Tactic
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Derivative

/-!
# Local bounds for horizontal lanes

Use the plain (evaluation) packet norm on subsets of the q slab.
On subsets stable under looking back, scalar and Lie transport
can be estimated in that norm.

* Transverse regularity for material coordinates (`Horizon`). This is
  part of the sweep geometry needed to solve the wide transport problem.

* Charge control with startup weight (`Toll`): the weight is monotone,
  so apply local estimates on all weight sublevels.
-/

open OAI.Analysis.AsymptoticField.AnalyticDisc
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.HamiltonJacobi

open Analysis.AsymptoticField Packet HamiltonJacobi
open scoped FastPack

variable [Scale]

section

open Set HarmonicTransfer.Frame

/-- Local bound on a scalar packet. -/
structure Here (S : Set StripPoint) (f : Qpkt) (A : ℝ) : Prop where
  nonneg : 0 ≤ A
  ev : ∀ x ∈ qSlab.dom, x ∈ S → ‖Packet.ev x f‖ ≤ A

def VHere (S : Set StripPoint) (v : V) (A : ℝ) :=
  Here S v.1 A ∧ Here S v.2 A

variable {S : Set StripPoint} {f g : Qpkt} {v w : V} {A B : ℝ}

namespace Here

theorem mono (h : Here S f A) (le : A ≤ B) : Here S f B :=
  ⟨h.nonneg.trans le, fun x hx hS => (h.ev x hx hS).trans le⟩

theorem norm (h : Here univ f A) : ‖f‖ ≤ A :=
  norm_le_ev (fun x hx => h.ev x hx trivial)

theorem of_norm (h : ‖f‖ ≤ A) : Here S f A :=
  ⟨(norm_nonneg _).trans h, fun x _ _ => (norm_ev_le x f).trans h⟩

theorem zero (h : 0 ≤ A) : Here S 0 A :=
  of_norm ((norm_zero.le).trans h)

theorem add (h : Here S f A) (g' : Here S g B) : Here S (f + g) (max A B) :=
  ⟨le_max_of_le_left h.nonneg, fun x hx hr => by
    rw [map_add]
    exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le_max (h.ev x hx hr) (g'.ev x hx hr))⟩

theorem neg (h : Here S f A) : Here S (-f) A :=
  ⟨h.nonneg, fun x hx hr => by rw [map_neg, norm_neg]; exact h.ev x hx hr⟩

theorem sub (h : Here S f A) (g' : Here S g B) : Here S (f - g) (max A B) := by
  rw [sub_eq_add_neg]
  exact h.add g'.neg

theorem mul (h : Here S f A) (g' : Here S g B) : Here S (f * g) (A * B) :=
  ⟨mul_nonneg h.nonneg g'.nonneg, fun x hx hr => by
    rw [map_mul]; exact norm_mul_le_of_le (h.ev x hx hr) (g'.ev x hx hr)⟩

theorem add_same (h : Here S f A) (g' : Here S g A) : Here S (f + g) A :=
  (h.add g').mono (max_self _).le

theorem coeff (h : Here S f A) {x} (hx : x ∈ qSlab.dom) (hr : x ∈ S) (i) : ‖f i x‖ ≤ A :=
  ((Packet.ev x f).norm_apply_le i).trans (h.ev x hx hr)

theorem da (h : Here S f A) : Here S (Packet.da f) A :=
  ⟨h.nonneg, fun x hx hr => Pack.norm_le fun i =>
    (Label.norm_im_smul_le i (f i x)).trans (h.coeff hx hr i)⟩

theorem smul (h : Here S f A) (s : 𝓡) : Here S (s • f) (‖s‖ * A) :=
  ⟨mul_nonneg (norm_nonneg _) h.nonneg, fun x hx hr => Pack.norm_le fun i =>
    (norm_smul_le s (f i x)).trans (mul_le_mul_of_nonneg_left (h.coeff hx hr i) (norm_nonneg _))⟩

theorem pd (h : Here S f A) (hS : JetThick S qSlab.cap) {v} (hv : v ∈ qSlab.cap) :
    Here S (Packet.pd v f) A := by
  have thick : JetThick (qSlab.dom ∩ S) qSlab.cap :=
    fun _ hx _ hw _ ht => ⟨qSlab.step hx.1 hw ht.le, hS _ hx.2 _ hw _ ht⟩
  refine ⟨h.nonneg, fun x hx hr => Pack.norm_le fun i => ?_⟩
  have jet := (f i).reg.interp qSlab.isOpen inter_subset_left thick.step
    (fun _ hy => (f i).jet hy.1) (fun _ hy => h.coeff hy.1 hy.2 i) x ⟨hx, hr⟩
  rw [ev_apply, pd_apply, TrigonometricField.pd_apply _ _ hx]
  exact jet.bound [v] (by simpa)

theorem pd_scaled (h : Here S f A) (hS : JetThick S qSlab.cap) {v}
    (hv : K⁻¹ • v ∈ qSlab.cap) : Here S (Packet.pd v f) (‖K‖ * A) := by
  simpa only [pd_smul_dir, smul_inv_smul₀ (cpowN_pos _).ne'] using (h.pd hS hv).smul K

theorem dt (h : Here S f A) (hS : JetThick S qSlab.cap) : Here S (Packet.dt f) (‖K‖ * A) :=
  h.pd_scaled hS (Panel.et_cap (norm_inv _).le)

theorem dz (h : Here S f A) (hS : JetThick S qSlab.cap) : Here S (Packet.dz f) (‖K‖ * A) :=
  h.pd_scaled hS (Panel.ez_cap (norm_inv _).le)

theorem grad (h : Here S f A) (hS : JetThick S qSlab.cap) :
    VHere S (HamiltonJacobi.grad f) (‖K‖ * A) :=
  ⟨h.dz hS, h.da.mono (by cost_le [h.nonneg])⟩

theorem smulV (h : Here S f A) (hv : VHere S v B) : VHere S (f • v) (A * B) :=
  ⟨h.mul hv.1, h.mul hv.2⟩

end Here

namespace VHere

theorem nonneg (h : VHere S v A) : 0 ≤ A := h.1.nonneg

theorem mono (h : VHere S v A) (le : A ≤ B) : VHere S v B :=
  ⟨h.1.mono le, h.2.mono le⟩

theorem norm (h : VHere univ v A) : ‖v‖ ≤ A :=
  max_le h.1.norm h.2.norm

theorem of_norm (h : ‖v‖ ≤ A) : VHere S v A :=
  ⟨.of_norm ((norm_fst_le v).trans h), .of_norm ((norm_snd_le v).trans h)⟩

theorem add (h : VHere S v A) (hw : VHere S w B) : VHere S (v + w) (max A B) :=
  ⟨h.1.add hw.1, h.2.add hw.2⟩

theorem neg (h : VHere S v A) : VHere S (-v) A :=
  ⟨h.1.neg, h.2.neg⟩

theorem sub (h : VHere S v A) (hw : VHere S w B) : VHere S (v - w) (max A B) :=
  ⟨h.1.sub hw.1, h.2.sub hw.2⟩

theorem dot (h : VHere S v A) (hw : VHere S w B) : Here S (HamiltonJacobi.dot v w) (A * B) :=
  (h.1.mul hw.1).add_same (h.2.mul hw.2)

theorem mv (h : VHere S v A) {M : M} (hM : ‖M‖ ≤ 1) : VHere S (HamiltonJacobi.mv M v) A :=
  ⟨((of_norm ((norm_fst_le M).trans hM)).dot h).mono (one_mul _).le,
    ((of_norm ((norm_snd_le M).trans hM)).dot h).mono (one_mul _).le⟩

theorem least (S : Set StripPoint) (v) : ∃ a, VHere S v a ∧ ∀ b, VHere S v b → a ≤ b := by
  let E := {a | VHere S v a}
  have he : E.Nonempty := ⟨‖v‖, of_norm le_rfl⟩
  have he' : ∀ b ∈ E, 0 ≤ b := fun _ hb => VHere.nonneg hb
  have nn := le_csInf he he'
  exact ⟨_, ⟨⟨nn, fun x hx hr => le_csInf he fun _ hb => hb.1.ev x hx hr⟩,
    ⟨nn, fun x hx hr => le_csInf he fun _ hb => hb.2.ev x hx hr⟩⟩,
    fun _ hb => csInf_le ⟨0, fun _ => he' _⟩ hb⟩

end VHere

def lip (S : Set StripPoint) := { x ∈ S | t x ≤ Time.start }

theorem Here.start (h : Here S g A) (hs : Silent (f - g)) : Here (lip S) f A :=
  ⟨h.nonneg, fun x hx hr => Pack.norm_le fun i => by
    have e : f i x = g i x := sub_eq_zero.mp (hs i x hx (early_start.mono hr.2))
    rw [ev_apply, e]
    exact h.coeff hx hr.1 i⟩

theorem VHere.start (h : VHere S w A) (hs : VSilent (v - w)) : VHere (lip S) v A :=
  ⟨h.1.start hs.1, h.2.start hs.2⟩

/-! ## Local sweeping -/

/-- Region sufficiently backwards-stable for sweeping the scalar transport.
We need two applications:

* Regions closed under all earlier points of the same lane
  (`Charted.through`).
* Regions adapted to positive fast wind (in the fast solver).
-/
structure Through (S : Set StripPoint) (v : V) : Prop where
  charted : Charted v
  sweep {A B : ℝ} {f} :
    Here (lip S) f A → Here S (along v f) B → Here S f (max A (‖emissionTimescale‖ * B))

theorem Charted.through (h : Charted v)
    (hs : ∀ x ∈ S, ∀ y, Behind x y → y ∈ S) : Through S v := by
  refine ⟨h, fun {A B f} h₀ hg => ?_⟩

  have nn : 0 ≤ max A (‖emissionTimescale‖ * B) := le_max_of_le_left h₀.nonneg
  exact ⟨nn, fun x hx hr => h.back hx
    (fun y hy ht => le_max_of_le_left (h₀.ev y hy.mem ⟨hs x hr y hy, ht⟩))
    (fun y hy => le_max_of_le_right (mul_le_mul_of_nonneg_left
      (hg.ev y hy.mem (hs x hr y hy)) (norm_nonneg _)))⟩

theorem Charted.full (h : Charted v) : Through univ v :=
  h.through (fun _ _ _ _ => trivial)

theorem Through.back_vhere (h : Through S v)
    (h₀ : VHere (lip S) w A) (hg : VHere S (valong v w) B) :
    VHere S w (max A (‖emissionTimescale‖ * B)) :=
  ⟨h.sweep h₀.1 hg.1, h.sweep h₀.2 hg.2⟩

theorem Through.back_lie (h : Through S v)
    (h₀ : VHere (lip S) w A) (hg : VHere S (lie v w) B) :
    VHere S w (max A (‖emissionTimescale‖ * B)) := by
  obtain ⟨δ, -, hm, hj⟩ := h.charted.2
  have ht : NearId (transp (Jac δ)) := NearId.transpose hj
  rw [← mv_mi ht.unit w]
  refine VHere.mv (h.back_vhere (h₀.mv ht.norm_mi) ?_) ht.norm
  rw [hm.valong_mi (NearId.unit hj)]
  exact hg.mv ht.norm_mi

theorem Charted.cost_lie (h : Charted v) (hw : VSilent w) :
    ‖w‖ ≤ ‖emissionTimescale‖ * ‖lie v w‖ := by
  let A := ‖emissionTimescale‖ * ‖lie v w‖
  have z : VHere univ 0 A := .of_norm (by unfold A; rw [norm_zero]; positivity)
  have start : VHere (lip univ) w A := z.start (by rwa [sub_zero])
  exact (h.full.back_lie start (.of_norm le_rfl)).norm.trans (max_self _).le

end

/-!
## Linearized transport estimates

On a reachable region (thick enough for the ordinary derivative bounds),
use a given near-identity material chart to propagate linearized lane
estimates, with polynomial losses. If the base momentum isn't closed, we
use the smallness of its curl to absorb a term in the linearized relation.
-/

def curl (k : V) : Qpkt := dz k.2 - da k.1

open Set

variable {S : Set StripPoint} {f : Qpkt} {v : V} {A C : ℝ}

theorem Here.along (hf : Here S f A) (hs : JetThick S qSlab.cap)
    (hv : VHere S v C) (hc : 1 ≤ C) : Here S (HamiltonJacobi.along v f) (C * ‖K‖ * A) := by
  rw [along_apply]
  exact ((hf.dt hs).add (hv.dot (hf.grad hs))).mono (by cost_le [hc, hf.nonneg])

variable {Y : Qpkt}

theorem Near.radial_here (hn : Near Y) (hv : VHere S v C) (hc : 1 ≤ C) :
    Here S (radial Y v) C := by
  have ht : Here S (dt Y) 1 := .of_norm hn.t_lt.le
  have hg : VHere S (grad Y) 1 := .of_norm hn.b_lt.le
  have hi : Here S (Ring.inverse (2 * Y)) 1 := .of_norm hn.gi_le
  rw [radial, along_apply]
  exact ((ht.add (hv.dot hg)).mul hi).mono (by cost_le [hc])

theorem Near.trace_here (hn : Near Y) (hs : JetThick S qSlab.cap)
    (hv : VHere S v C) (hc : 1 ≤ C) (hf : Here S f A) :
    Here S (traceY Y v f) (C ^ 2 * ‖K‖ * A) := by
  have r := hn.radial_here hv hc
  have y := (r.mul (hf.along hs hv hc)).neg
  have z := ((r.mul r).sub (hv.2.mul hv.2)).mul hf
  rw [traceY, sq, sq]
  exact (y.add z).mono (by cost_le [hc, hf.nonneg])

theorem Near.drift_here (hn : Near Y) (hs : JetThick S qSlab.cap)
    (hv : VHere S v C) (hc : 1 ≤ C) (hf : Here S f A) :
    VHere S (driftY Y v f) (C * ‖K‖ * A) := by
  have hg : VHere S (grad Y) 1 := .of_norm hn.b_lt.le
  have hi : Here S (Ring.inverse (2 * Y)) 1 := .of_norm hn.gi_le
  have r := hn.radial_here hv hc
  have a : Here S (2 * f) A := (two_mul f).symm ▸ hf.add_same hf
  have x : VHere S (0, 2 * f * v.2) (A * C) := ⟨.zero (a.mul hv.2).nonneg, a.mul hv.2⟩
  have y := (hi.mul ((hf.along hs hv hc).sub (a.mul r))).smulV hg
  have z := r.smulV (hf.grad hs)
  exact ((x.add y).add z).mono (by cost_le [hc, hf.nonneg])

namespace Differential

variable {d : Qpkt →L[𝓒] Qpkt} (hd : Differential d) {k δ : V}
include hd

/-- Estimate for both momentum and velocity differentials. -/
theorem momentum {D : ℝ} (hs : JetThick S qSlab.cap)
    (hn : Near Y) (hv : HamiltonJacobi.vel Y k = v) (hc : Through S v)
    (hv' : VHere S v C) (hC : 1 ≤ C)
    (hcurl : Here S (curl k) (Real.exp (-2)))
    (hY : Here S (d Y) A) (hA : C ^ 2 * ‖K‖ ^ 2 * A ≤ D)
    (h₀ : VHere (lip S) (vmap d k) D)
    (hg : VHere S (vmap d (HamiltonJacobi.resid Y k)) D) :
    VHere S (vmap d k) (‖emissionTimescale‖ * D) ∧ VHere S (vmap d v) (‖emissionTimescale‖ * D) := by
  have hdY : VHere S (driftY Y v (d Y)) (‖emissionTimescale‖ * D) :=
    (hn.drift_here hs hv' hC hY).mono (by cost_le [hC, hA, hY.nonneg, hg.nonneg])
  have htY : VHere S (grad (traceY Y v (d Y))) D :=
    ((hn.trace_here hs hv' hC hY).grad hs).mono (by cost_le [hC, hA, hY.nonneg, hg.nonneg])
  have velocity {r} (hr : ‖emissionTimescale‖ * D ≤ r) (hk : VHere S (vmap d k) r) :
      VHere S (vmap d v) r := by
    rw [hd.vel hn hv]
    exact ((hk.sub hdY).mono (max_le le_rfl hr)).mv hn.norm_mat
  suffices hk : VHere S (vmap d k) (‖emissionTimescale‖ * D) from ⟨hk, velocity le_rfl hk⟩
  obtain ⟨r, hk, hmin⟩ := VHere.least S (vmap d k)
  apply hk.mono
  by_contra! hr'
  have hdv := velocity hr'.le hk
  have ec : VHere S (curlAct (vmap d v) k) (Real.exp (-2) * r) :=
    hcurl.smulV ⟨hdv.2.neg, hdv.1⟩
  have estimate := (hg.sub ec).sub htY
  rw [hd.resid hn hv, add_sub_cancel_right, add_sub_cancel_right] at estimate
  refine (hmin _ (hc.back_lie h₀ estimate)).not_gt ?_
  cost_le [hr', hg.nonneg, hk.nonneg]

theorem material_var (h : Material v δ) :
    valong v (vmap d δ) = -mv (Jac δ) (vmap d v) := by
  have aux {f g} (e : along v f = -g) :
      along v (d f) = -(d g + dot (grad f) (vmap d v)) := by
    rw [neg_add, ← sub_eq_add_neg, eq_sub_iff_add_eq, dot_comm, ← hd.along_var, e, map_neg]
  rw [Jac, add_mv, id_mv]
  exact Prod.ext (aux h.fst) (aux h.snd)

omit hd in
theorem start (hs : ∀ f : Qpkt, Silent f → Silent (d f))
    (h : VSilent (v - k)) (hk : VHere S (vmap d k) A) :
    VHere (lip S) (vmap d v) A := by
  apply hk.start
  rw [← map_sub]
  exact ⟨hs _ h.1, hs _ h.2⟩

end Differential

/-! ## Scalar transports -/

/-- Spin transport. -/
def turnOp (v : V) (x : Qpkt) :=
  along v x - (dz v.1 + da v.2) * x

theorem Material.along_det_mul {δ} (h : Material v δ) (f) :
    along v (det (Jac δ) * f) = det (Jac δ) * turnOp v f := by
  rw [along_mul, turnOp, mul_sub, ← mul_assoc, sub_eq_neg_add, ← neg_mul,
    ← eq_neg_of_add_eq_zero_left (by rw [← cont_eq, h.cont_det])]

/-- The three scalar transports. -/
inductive Twist where
  | plain | density | spin

namespace Twist
variable (τ : Twist)

def op (v : V) (f : Qpkt) : Qpkt :=
  match τ with
  | .plain => along v f
  | .density => cont v f
  | .spin => turnOp v f

def coeff (v : V) : Qpkt :=
  match τ with
  | .plain => 0
  | .density => dz v.1 + da v.2
  | .spin => -(dz v.1 + da v.2)

theorem op_eq (v f) : τ.op v f = along v f + f * τ.coeff v := by
  cases τ with
  | plain => rw [coeff, mul_zero, add_zero]; rfl
  | density => exact cont_eq ..
  | spin => rw [op, turnOp, coeff, mul_neg, sub_eq_add_neg, mul_comm f]

theorem coeff_here (hs : JetThick S qSlab.cap) (hv : VHere S v C) :
    Here S (τ.coeff v) (‖K‖ * C) := by
  have h := (hv.1.dz hs).add_same (hv.2.da.mono (by cost_le [hv.nonneg]))
  cases τ with
  | plain => exact .zero h.nonneg
  | density => exact h
  | spin => exact h.neg

theorem variation {d} (hd : Differential d) (v f) :
    d (τ.op v f) = τ.op v (d f) +
      (dot (vmap d v) (grad f) + f * τ.coeff (vmap d v)) := by
  have co : d (τ.coeff v) = τ.coeff (vmap d v) := by
    cases τ <;> simp only [coeff, vmap_fst, vmap_snd, map_zero, map_neg, map_add, hd.z, hd.a]
  rw [op_eq, op_eq, map_add, hd.along_var, hd.mul, co, add_add_add_comm]

private theorem mul_u {u} (hu : ‖u‖ ≤ 1) (hf : Here S f A) : Here S (u * f) A :=
  ((Here.of_norm hu).mul hf).mono (one_mul _).le

theorem back (hc : Through S v)
    (h₀ : Here (lip S) f A) (hg : Here S (τ.op v f) C) :
    Here S f (max A (‖emissionTimescale‖ * C)) := by
  obtain ⟨δ, -, hm, hj⟩ := hc.charted.2
  change NearId (Jac δ) at hj
  have h : ‖det (Jac δ)‖ ≤ 1 :=
    hj.norm_det_le
  have hi := norm_inverse_le hj.det_near
  cases τ with
  | plain => exact hc.sweep h₀ hg
  | density =>
    rw [← one_mul f, ← Ring.mul_inverse_cancel _ hj.unit, mul_assoc]
    refine mul_u h (hc.sweep (mul_u hi h₀) ?_)
    rw [hm.along_det_inverse_mul hj.unit]
    exact mul_u hi hg
  | spin =>
    rw [← one_mul f, ← Ring.inverse_mul_cancel _ hj.unit, mul_assoc]
    refine mul_u hi (hc.sweep (mul_u h h₀) ?_)
    rw [hm.along_det_mul]
    exact mul_u h hg

end Twist
end HarmonicTransfer.HamiltonJacobi

/-!
## Charge as a derivation

For charged estimates (Paper II, A7). In a packet amplitude estimate
with a startup weight, we can express the extra demand on charged waves
as a single bound on the charge derivative. This reduces commutators
to the product rule; useful e.g. for transport.
-/

namespace HarmonicTransfer.Packet

open Analysis.AsymptoticField
open scoped FastPack

variable [Scale] {X : Type} {X₀ : ℕ → Type}
  [Model X X₀] [NormedAddCommGroup X] [NormedSpace 𝓡 X] {b : Tile X}

/-- Derivation multiplying by the integer charge on labels. -/
def dCharge : Packet b →L[𝓒] Packet b :=
  Pack.scale ((Int.castAddHom _).comp Label.charge)
    (fun _ => IsUltrametricDist.norm_intCast_le_one ..)

theorem dCharge_apply (f : Packet b) (i) : dCharge f i = (Label.charge i : 𝓒) • f i := rfl

theorem dCharge_single (i) (f : TrigonometricField b) :
    dCharge (Pack.single i f) = Pack.single i ((Label.charge i : 𝓒) • f) :=
  Pack.scale_single ..

theorem dCharge_mul (f g : Packet b) : dCharge (f * g) = dCharge f * g + f * dCharge g :=
  Pack.scale_mul ..

theorem dCharge_pd (v : X) (f : Packet b) :
    dCharge (pd v f) = pd v (dCharge f) :=
  (pd_scale v f _).symm

theorem dCharge_da (f : Packet b) : dCharge (da f) = da (dCharge f) :=
  Pack.ext fun i => smul_comm (Label.charge i : 𝓒) (Label.im i) _

variable {w : Wt} {f : Packet b} {x : X} {c : ℝ}

theorem norm_dCharge_eq {i} (hi : Label.charge i ≠ 0) :
    ‖dCharge f i x‖ = ‖f i x‖ := by
  rw [dCharge_apply, TrigonometricField.smul_apply, norm_smul, norm_intCast_col hi, one_mul]

theorem WAt.ev_dCharge (hf : WAt f w x (.const c)) :
    ‖ev x (dCharge f)‖ ≤ w * c := by
  refine Pack.norm_le fun i => ?_
  rw [ev_apply]
  by_cases hi : Label.charge i = 0
  · rw [dCharge_apply, hi, Int.cast_zero, TrigonometricField.smul_apply, zero_smul, norm_zero]
    exact mul_nonneg w.property.1 hf.nonneg.1
  rw [norm_dCharge_eq hi, ← w.charged hi]
  simpa only [Cost.eval_const] using hf i

theorem WAt.of_ev (h : ‖ev x f‖ ≤ c) (h' : ‖ev x (dCharge f)‖ ≤ w * c) :
    WAt f w x (.const c) := by
  intro i
  rw [Cost.eval_const]
  by_cases hi : Label.charge i = 0
  · rw [w.neutral hi, one_mul]
    exact ((ev x f).norm_apply_le i).trans h
  rw [w.charged hi, ← norm_dCharge_eq hi]
  exact ((ev x (dCharge f)).norm_apply_le i).trans h'

variable [Frame X]

theorem Silent.dCharge (hf : Silent f) : Silent (dCharge f) := by
  intro i x hx ht
  rw [dCharge_apply, TrigonometricField.smul_apply, hf i x hx ht, smul_zero]

theorem dCharge_dt (f : Packet b) : dCharge (dt f) = dt (dCharge f) := dCharge_pd ..
theorem dCharge_dz (f : Packet b) : dCharge (dz f) = dz (dCharge f) := dCharge_pd ..

end HarmonicTransfer.Packet

namespace HarmonicTransfer.HamiltonJacobi

open Analysis.AsymptoticField Packet
open scoped FastPack

variable [Scale]

/-!
## Sweep conditions

The transverse cap derivative of the material coordinates, and the
absence of exterior swirl.
-/

open Set HarmonicTransfer.Frame

/-- Size under a scaled transverse derivative. -/
def CapSmall (f : Qpkt) (a : ℝ) : Prop :=
  ∀ r ∈ qSlab.cap, t r = 0 → z r = 0 → ‖pd r f‖ ≤ a

def CapSmallV (v : V) (a : ℝ) : Prop :=
  ∀ r ∈ qSlab.cap, t r = 0 → z r = 0 → ‖(pd r v.1, pd r v.2)‖ ≤ a

namespace Horizon

private theorem charted_zero : Charted 0 :=
  ⟨star_zero _, 0, star_zero _, by rw [Material, map_zero, neg_zero], by simp [Jac]⟩

private theorem gone_mean {f : Qpkt} (hs : Silent f) (h : mean (dt f) = 0) : mean f = 0 := by
  have e := charted_zero.bound hs.mean
  rw [along_apply, zero_dot, add_zero, dt, pd_mean] at e
  rwa [show mean (pd et f) = 0 from h, norm_zero, mul_zero, norm_le_zero_iff] at e

theorem swirl {Y k v} (hn : Near Y) (hv : vel Y k = v)
    (hY : RMacro .narrow Y) (hk : VMacro .narrow k)
    (hs : Silent k.2) (ht : mean (dt k.2) = 0)
    (x) (hx : x ∈ qSlab.dom) (he : ‖B‖ < ‖z x‖) : ev x v.2 = 0 := by
  have h := hk.2.macro.core.zero_far (gone_mean hs ht) hx he
  rw [(phase_point hn hv).mom₂, grad_snd, map_add, map_mul, map_mul _ _ (da Y),
    hY.macro.core.da_far hx he, mul_zero, add_zero] at h
  have u : IsUnit (2 * Y) := near_unit hn.g_lt
  exact (u.map (ev x)).mul_right_eq_zero.mp h

theorem transverse {Y k δ v k₀ δ₀} :
    Near Y → vel Y k = v → star v = v → ‖v‖ ≤ ‖P‖^2 →
    Material v δ → star δ = δ → ‖Jac δ - idMat‖ < 1 →
    Closed k → CapSmall Y (‖P‖⁻¹ ^ 5) → CapSmallV (resid Y k) (Real.exp (-5)) →
    VSilent (k - k₀) → CapSmallV k₀ (Real.exp (-5)) →
    VSilent (δ - δ₀) → CapSmallV δ₀ (Real.exp (-5)) →
    CapSmallV δ 1 := by
  intro hn hv hs hb hm he hj hcl hY hg hk hk₀ hd hd₀ r hr ht hz
  have hc : Charted v := ⟨hs, _, he, hm, hj⟩
  have di := Differential.pd r
  have cur : Here univ (curl k) (Real.exp (-2)) := by
    rw [curl, show dz k.2 = _ from hcl, sub_self]
    exact .zero (Real.exp_pos _).le
  have dv := (di.momentum (S := univ) (fun _ _ _ _ _ _ => trivial) hn hv hc.full (.of_norm hb)
    (by cost_le) cur (.of_norm (hY r hr ht hz)) (by cost_le)
    (Differential.start (d := Packet.pd r) (fun _ h => h.pd r) hk (.of_norm (hk₀ r hr ht hz)))
    (.of_norm (hg r hr ht hz))).2
  have src := (dv.mv (NearId.norm hj)).neg
  rw [← di.material_var hm] at src
  have d := hc.full.back_vhere
    (Differential.start (d := Packet.pd r) (fun _ h => h.pd r) hd (.of_norm (hd₀ r hr ht hz))) src
  exact d.norm.trans (by cost_le)

end Horizon

/-!
## Startup expense for detuned lanes

The t-only weight on charged waves (see A7) behaves well on these
lanes: besides geometric transport we want the nonlinear momentum
and continuity solves to respect it. We use such results with generous
polynomial losses. The argument is an a priori derivative estimate
in the direction of charge (acted on as a derivation in packet space),
using monotonicity of the weight.

No need here to assume silence of the whole lane — only its difference
from given early data. The latter is often a sole field.
-/

abbrev Tagged (x : Qpkt) (C : ℝ) :=
  WOver x tWeight Set.univ (.const C)

abbrev VTagged (x : V) (C : ℝ) :=
  Tagged x.1 C ∧ Tagged x.2 C

namespace Toll

theorem diff : Differential dCharge where
  mul := dCharge_mul
  t := dCharge_dt
  z := dCharge_dz
  a := dCharge_da

def zone (r : Wt) : Set StripPoint := {x | tWeight x ≤ r}

theorem through {v} (hc : Charted v) (r) : Through (zone r) v :=
  hc.through fun _ hx _ hy => (rampWeight_mono hy.time).trans hx

theorem thick (r) : JetThick (zone r) qSlab.cap :=
  fun x hx _ hv _ ht => (tWeight_cap x hv ht).trans_le hx

variable {f : Qpkt} {v : V} {C : ℝ}

theorem here (hf : Tagged f C) (r) : Here (zone r) (dCharge f) (r * C) := by
  have nn := (norm_nonneg _).trans hf.norm_const
  refine ⟨mul_nonneg r.2.1 nn, fun x hx hr => ?_⟩
  exact (hf x hx trivial).ev_dCharge.trans (mul_le_mul_of_nonneg_right hr nn)

theorem tagged (hn : ‖f‖ ≤ C) (hd : ∀ r, Here (zone r) (dCharge f) (r * C)) :
    Tagged f C :=
  fun x hx _ => .of_ev ((norm_ev_le x f).trans hn)
    ((hd (tWeight x)).ev x hx (le_refl (tWeight x)))

theorem vhere (hv : VTagged v C) (r) : VHere (zone r) (vmap dCharge v) (r * C) :=
  ⟨here hv.1 r, here hv.2 r⟩

theorem vtagged (hn : ‖v‖ ≤ C) (hd : ∀ r, VHere (zone r) (vmap dCharge v) (r * C)) :
    VTagged v C :=
  ⟨tagged ((norm_fst_le v).trans hn) (fun r => (hd r).1),
   tagged ((norm_snd_le v).trans hn) (fun r => (hd r).2)⟩

theorem twist (τ : Twist) {f₀ r}
    (hC : Real.exp 2 ≤ C) (hc : Charted v) (hv : VTagged v C)
    (hs : Silent (f - f₀)) (h₀ : Tagged f₀ r)
    (hg : Tagged (τ.op v f) r) : Tagged f (C^6 * r) := by
  have hr := (norm_nonneg _).trans hg.norm_const
  have nf : ‖f‖ ≤ C * r := by
    have est := τ.back hc.full ((Here.of_norm h₀.norm_const).start hs) (.of_norm hg.norm_const)
    exact est.norm.trans (by cost_le [hC, hr])
  refine tagged (nf.trans (by cost_le [hC, hr])) fun u => ?_
  have hu := u.2.1
  have start := (here h₀ u).start (by rw [← map_sub dCharge f]; exact hs.dCharge)
  have dv := vhere hv u
  have ff := Here.of_norm (S := zone u) nf
  have terms := (dv.dot (ff.grad (thick u))).add (ff.mul (τ.coeff_here (thick u) dv))
  have src := (here hg u).sub terms
  rw [τ.variation diff, add_sub_cancel_right] at src
  exact (τ.back (through hc u) start src).mono (by cost_le [hC, hr, hu])

theorem momentum {Y k k₀} (hC : Real.exp 2 ≤ C)
    (hn : Near Y) (hv : vel Y k = v) (hc : Charted v)
    (hcurl : ‖curl k‖ ≤ Real.exp (-2)) (hk : ‖k‖ ≤ C)
    (hY : Tagged Y C) (hg : VTagged (resid Y k) C)
    (hs : VSilent (k - k₀)) (h₀ : VTagged k₀ C) :
    VTagged k (C^10) ∧ VTagged v (C^10) := by
  have h1 : 1 ≤ C := by cost_le [hC]
  have nv := hv ▸ hn.norm_vel h1 hk
  have both (u) :
      VHere (zone u) (vmap dCharge k) (u * C^10) ∧
      VHere (zone u) (vmap dCharge v) (u * C^10) := by
    have hu := u.2.1
    have h : (u : ℝ) * C ≤ u * C^6 := by cost_le [hC, hu]
    have start := Differential.start (d := dCharge) (fun _ h => h.dCharge) hs (vhere h₀ u)
    obtain ⟨ak, av⟩ := diff.momentum (thick u) hn hv (through hc u)
      (.of_norm nv) h1 (.of_norm hcurl) (here hY u) (by cost_le [hC, hu])
      (start.mono h) ((vhere hg u).mono h)
    have c : ‖emissionTimescale‖ * (u * C^6) ≤ u * C^10 := by cost_le [hC, hu]
    exact ⟨ak.mono c, av.mono c⟩
  have p : C ≤ C^10 := by cost_le [hC]
  exact ⟨vtagged (hk.trans p) (fun u => (both u).1), vtagged (nv.trans p) (fun u => (both u).2)⟩

end Toll
end HarmonicTransfer.HamiltonJacobi

end

end OAI.MathematicalPhysics.NavierStokes

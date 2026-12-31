module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Price
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Wake.Fare
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.InverseSweeps.SweepConstruction
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Back
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Iterate
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.RetardedTransport

/-!
# Scalar transport: ingredients

## Compact scalar solve

Solve nominal advection by iteration of the free retarded inverse,
with a downstream guard on perturbations for wide packets. This is
enough to propagate the startup weights on the front and gives global
solvability for the narrow case. For the broad case we use a wake solve
to handle any downstream residual.
-/

open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace HarmonicTransfer.Wake.Launch
open InverseSweeps (Still Plain)
open Analysis.AsymptoticField Set Packet Compact HarmonicTransfer.Frame Ride Gate
open scoped FastPack

variable [Scale]

/-! ### Two free inverses (silent sources) -/

def free (d : Bool) (f : Qpkt) :=
  travel f + if d then damp * f else 0

def back : Bool → (Qpkt →L[𝓒] Qpkt)
  | false => ret
  | true => dret

abbrev Paid (u : Coord → Wt) (a) (f : Qpkt) :=
  ∀ x ∈ qSlab.dom, WAt f (u x) x (.const (a / charge (z x)))

abbrev Bound (u) (a) (f : Qpkt) := WOver f u univ (.const a)

variable {w : Width} {f g : Qpkt} {u : Coord → Wt} {a : ℝ}

structure Rescue (w : Width) (d : Bool) (u) (a) (f : Qpkt) : Prop where
  compact : CompactSym w (back d f)
  silent : Silent (back d f)
  eq : free d (back d f) = f
  bound : Bound u a (back d f)

lemma rescue [Weight u]
    (d) (hf : CompactSym w f) (hs : Silent f) (hp : Paid u a f) :
    Rescue w d u a f where
  compact := by
    cases d
    · exact hf.ret hs
    · exact hf.dret hs
  silent := by
    cases d
    · exact hs.ret
    · exact hs.dret
  eq := by
    cases d
    · exact (add_zero _).trans (ret_right hs)
    · exact dret_right hs
  bound := by
    intro x hx _ i
    rw [Cost.eval_const]
    have h y (hy : y ∈ qSlab.dom) :
        min ‖emissionTimescale‖ ‖z y‖ * ‖f i y‖ ≤ (u y).eval i * a := by
      rw [mul_comm]
      have hh := hp y hy i
      rw [Cost.eval_const, ← mul_div_assoc, le_div_iff₀ (charge_pos _)] at hh
      exact le_trans (mul_le_mul_of_nonneg_left (le_max_of_le_right
        (min_le_min_left _ (le_max_right ..))) (norm_nonneg _)) hh
    cases d
    · exact CompactSym.ret_weight hf hs hx fun y hy _ _ _ => h y hy
    · exact CompactSym.dret_weight hf hs hx fun y hy _ _ _ => h y hy

lemma bound_norm : Bound 1 ‖g‖ g := by
  intro x _ _
  exact WAt.one_iff.mpr fun i => by rw [Cost.eval_const]; exact norm_at_le g i x

/-! ### The perturbation -/

def drift (r : Reference) := r.kit.adv r.run

def slip (r : Reference) (w : Width) (f : Qpkt) :=
  mask (flag w) span * drift r f

variable {r : Reference} (hr : r.Good)

lemma drift_zero {S} (hu : Agree S r.run.du 0) (hv : Agree S r.run.dv 0) :
    Agree S (drift r f) 0 := by
  simpa only [drift, Kit.adv, zero_mul, add_zero] using (hu.mul_right (Qz f)).add
    (hv.mul_right (Qa f))

lemma slip_sub : slip r w (f - g) = slip r w f - slip r w g := by
  unfold slip
  rw [← mul_sub]
  congr 1
  simp only [drift, Kit.adv_expand, map_sub, mul_sub]
  abel

include hr

lemma drift_silent : Silent (drift r f) := by
  obtain ⟨_, h⟩ := hr.solution
  exact (h.silent.du.mul_right _).add (h.silent.dv.mul_right _)

lemma drift_compact (hf : CompactSym w f) :
    CompactSym w (drift r f) := by
  obtain ⟨_, h⟩ := hr.solution
  obtain ⟨hu, hv⟩ : CompactSym w r.run.du ∧ CompactSym w r.run.dv := by
    cases w
    · exact ⟨h.sym.du, h.sym.dv⟩
    · exact ⟨h.sym.du.wide, h.sym.dv.wide⟩
  rw [drift, Kit.adv_expand]
  exact ((hu.mul hf.dz).add (hv.mul hf.da)).add
    ((compact_damp.mul (hu.add ((compact_speed.mul compact_pitch).mul hv))).mul hf.dq)

lemma drift_eq : drift r f = r.kit.D r.run f - travel f := by
  rw [hr.free.D_eq, add_sub_cancel_left]; rfl

lemma slip_bound [Weight u] (hf : CompactSym w f) (ha : 0 ≤ a)
    (hb : Bound u a f) :
    Paid u (cutback * a) (slip r w f) := by
  obtain ⟨_, h⟩ := hr.solution
  intro x hx i
  rw [slip, long.mul _ _ hx, drift_eq hr]
  by_cases hz : value (flag w) span (z x) = 0
  · rw [hz, zero_mul, norm_zero, Cost.eval_const]
    exact mul_nonneg ((u x).nonneg_eval _) (div_nonneg (mul_nonneg (Real.exp_pos _).le ha)
      (charge_pos _).le)
  rw [norm_mul, ← div_mul_eq_mul_div]
  apply le_trans (mul_le_of_le_one_left (norm_nonneg _) (long.norm_value _ _))
  exact h.slip (admissible hz) hf ha (fun y hy _ => hb y hy trivial)
    x hx (mem_qPatch_self x) i

lemma slip_rescue [Weight u] (d) (hf : CompactSym w f) (ha : 0 ≤ a)
    (hb : Bound u a f) :
    Rescue w d u (cutback * a) (slip r w f) := by
  exact rescue d (long.compact.mul (drift_compact hr hf)) ((drift_silent hr).mul_left _)
    (slip_bound hr hf ha hb)

/-! ### Solve by contraction -/

/-- The main perturbative estimate. `f` is already a solution with
free transport, so say we want

    wind g = free f
      ↔ free (f - g) = drift g.

Here we mask the RHS (`slip` instead of `drift`), accepting the
corresponding downstream residual. The correction is silent; this works
even if `f` is not, because `drift` is silent as an operator.

This single contraction solves on the compact-source space, with or
without drag, in both regimes, and even with startup weights. We just
need the corresponding bound on `f`. -/
lemma repair [Weight u] (d) (hf : CompactSym w f) (ha : 0 ≤ a) (hb : Bound u a f) :
    ∃ g, CompactSym w g ∧ Bound u a g ∧ Silent (f - g) ∧
      wind r d g.playQ =
        (free d f).playQ + (drift r g - slip r w g).playQ := by
  let s := {g | CompactSym w g ∧ Bound u a g}
  let F (g) := f - back d (slip r w g)
  have hc : IsClosed s := CompactSym.closed.inter (isClosed_wOver ..)
  have hm : MapsTo F s s := by
    intro g hg
    have h := slip_rescue hr d hg.1 ha hg.2
    have l : cutback * a ≤ a := mul_le_of_le_one_left ha (by tfast)
    exact ⟨hf.sub h.compact, hb.sub_same (h.bound.mono ⟨l, l, l⟩)⟩
  -- For contraction, restart with trivial weights on the difference.
  have lip (x) (hx : x ∈ s) (y) (hy : y ∈ s) : ‖F x - F y‖ ≤ cutback * ‖x - y‖ := by
    unfold F
    rw [norm_sub_rev (f - _), sub_sub_sub_cancel_left, ← map_sub, ← slip_sub]
    simpa using (slip_rescue hr d (hx.1.sub hy.1) (norm_nonneg _) bound_norm).bound.norm
  obtain ⟨g, hg, e, _⟩ := exists_fix_norm hc.isComplete ⟨hf, hb⟩ hm (by tfast) lip
  have raw := slip_rescue hr d hg.1 ha hg.2
  have corr : f - g = back d (slip r w g) := sub_eq_iff_eq_add'.mpr (sub_eq_iff_eq_add.mp e)
  refine ⟨g, hg.1, hg.2, corr.symm ▸ raw.silent, ?_⟩
  have diff : free d f - free d g = free d (f - g) := by
    unfold free
    rw [map_sub, add_sub_add_comm]
    split
    · rw [mul_sub]
    · rw [sub_zero]
  have kit : free d f + (drift r g - slip r w g) =
      r.kit.D r.run g + (if d then damp * g else 0) := by
    rw [corr, raw.eq] at diff
    rw [← diff, drift_eq hr]
    unfold free
    abel
  rw [← map_add, kit, map_add, Kit.play_D, wind]
  split
  · rw [Kit.playQ_mul]
    rfl
  · rw [map_zero]
    rfl

/-! ### Applications -/

/-- A compact solution with the right startup bound and equation
on the front. In particular solves in the narrow case. -/
public lemma front (drag) [Weight u] {f} (hf : TrigonometricField.Silent f) (hp : Fare w f u a) :
    ∃ g, CompactSym w g ∧ TrigonometricField.Silent g.playQ ∧ WOver g u univ (.const a) ∧
      ∀ p ∈ physQ.dom, Train.front w (z p) → wind r drag g.playQ p = f p := by
  obtain ⟨k, hk, he⟩ := focus hp.train
  have hs : Silent k := (silent_playQ_iff hk.compact.t).mp (he.symm ▸ hf.mul_left _)
  have hb : Paid u a k := by
    refine overGeneral (fun z => a / charge z) hp hk fun x hx => ?_
    rw [he, TrigonometricField.mul_apply, near.play hx, norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (near.norm_value _ _)
  have h := rescue drag hk.compact hs hb
  obtain ⟨g, hg, hw, s, e⟩ := repair hr drag h.compact hp.nonneg h.bound
  have sg : Silent g := sub_sub_cancel (back drag k) g ▸ fun i => (h.silent i).sub (s i)
  refine ⟨g, hg, sg.playQ, hw, fun p hp hz => ?_⟩
  rw [e, h.eq, TrigonometricField.add_apply, hk.eq _ hp hz, slip, map_sub, Kit.playQ_mul,
    TrigonometricField.sub_apply, TrigonometricField.mul_apply,
      long.play hp, long.on_front hz, one_mul, sub_self, add_zero]

/-- Solve even for broad compact packets up to a downstream residual. -/
public lemma launch (hf : CompactSym .wide f)
    (hs : ∀ i, Still (f i)) :
    ∃ g e, Train .wide g ∧ Still g ∧ r.motion.D g = f.playQ + e.playQ ∧
      CompactSym .wide e ∧
      (∀ i x, x ∈ qSlab.dom → e i x ≠ 0 → ¬ Plain (t x) ∧ Late (z x)) := by
  let f₀ := ret f
  have h₀ : CompactSym .wide f₀ := fun i => Sweep.kept (hf i) (hs i)
  have e₀ : free false f₀ = f := by
    rw [free, ite_eq_right (by decide), add_zero]
    ext i : 1
    rw [travel_coeff]
    exact Sweep.flat.solves.adv_apply (hs i)
  obtain ⟨g, hg, _, sg, e⟩ := repair hr false h₀ (norm_nonneg _) bound_norm
  rw [wind, ite_eq_right (by decide), add_zero, e₀] at e
  refine ⟨g.playQ, _, hg.train, ?_, e, ?_, ?_⟩
  · intro p hp he
    apply deckQ.play_apply_eq_zero hp
    intro i
    have a : InverseSweeps.Still (f₀ i) := Sweep.flat.solves.still (hs i)
    exact sub_sub_cancel f₀ g ▸ a.sub (g := (f₀ - g) i) (sg i).still
      _ (deckQ.dom hp) he
  · have hd := drift_compact hr hg
    exact hd.sub (long.compact.mul hd)
  · intro i x hx h
    rw [slip, Pack.sub_apply, TrigonometricField.sub_apply, long.mul _ _ hx] at h
    have hd : drift r g i x ≠ 0 := fun he => h (by rw [he, mul_zero, sub_self])
    refine ⟨fun he => hd (drift_silent hr _ _ hx (Plain.early he)), ?_, ?_⟩
    · by_contra hz
      exact h (by rw [long.left _ (by tfast) hz, one_mul, sub_self])
    · by_contra! hz
      exact hd (drift_zero (f := g) hr.short_u hr.short_v i x hx hz)

end HarmonicTransfer.Wake.Launch

end

/-!
## Retarded estimate for nominal transport

This is on physical fields, with or without drag. It uses the true
characteristics of the narrow solution. To deduce damped solvability
we also conjugate by the free integrating factor; this leaves a strictly
smaller potential (a small multiple of the drag coefficient).
-/

@[expose] public noncomputable section

namespace HarmonicTransfer.Wake
open InverseSweeps (Still Plain)
open Analysis.AsymptoticField Set Ride HarmonicTransfer.Frame
open scoped FastPack

variable [Scale] {r : Reference} {d : Bool} {f g : PhysQ}

def windMap (r : Reference) (d : Bool) : PhysQ →L[𝓒] PhysQ :=
  ((((TrigonometricField.dt + (mul r.motion.u).comp TrigonometricField.dz) +
    (mul r.motion.v).comp PhysQ.da) +
    (mul r.motion.w).comp PhysQ.dq) + if d then mul Grid.damp else 0)
  where mul := ContinuousLinearMap.mul 𝓒 PhysQ

lemma windMap_apply : windMap r d f = wind r d f := by cases d <;> rfl

lemma wind_sub : wind r d (f - g) = wind r d f - wind r d g := by
  simp only [← windMap_apply, map_sub]

lemma wind_plain : wind r false f = r.motion.D f := add_zero _

section
variable (hr : r.Good)
include hr

namespace Reference.Good

private lemma causal
    (hf : Still f) {A : ℝ} (ha : 0 ≤ A) {x} (hx : x ∈ physQ.dom)
    (hb : ∀ y ∈ physQ.dom, t y ≤ t x → z y ≤ z x →
      ‖wind r d f y‖ ≤ A / charge (z y)) :
    ‖f x‖ ≤ A := by
  by_cases h : Plain (t x)
  · rwa [hf x hx h, norm_zero]
  have ht : Time.start ≤ t x :=
    (show Time.start < _ from InverseSweeps.plain_start).le.trans (not_lt.mp h)
  obtain ⟨p, hp, hl⟩ := hr.cruise.route hx Time.start_mem
  rw [uIcc_comm] at hl
  have hz : f (p Time.start) = 0 :=
    hf _ (hl.maps left_mem_uIcc) (by rw [hl.time _ left_mem_uIcc]; exact InverseSweeps.plain_start)
  let c : PhysQ := if d then Grid.damp else 0
  have hc : ∀ y ∈ physQ.dom, 0 ≤ cre (c y) := by
    unfold c
    split
    · exact damp_nonneg
    · simp
  rw [← hp]
  refine (hl.drag hr.forward hc ht (R := A) ?_).trans (by rwa [hz, norm_zero, max_le_iff,
    and_iff_left le_rfl])
  intro u hu
  have e : r.motion.D f + c * f = wind r d f := by
    unfold c wind
    split
    · rfl
    · rw [zero_mul]
  have hi : u ≤ t x := (uIcc_of_le ht ▸ hu : u ∈ Icc Time.start (t x)).2
  have hsub := hl.mono (uIcc_subset_uIcc hu right_mem_uIcc)
  rw [e]
  refine (hb _ (hl.maps hu) (by rwa [hl.time _ hu])
    (hp ▸ (hsub.advance hr.forward).1 hi)).trans ?_
  exact div_le_div_of_nonneg_left ha (zSpan_pos _) (le_max_right ..)

lemma toll (hf : Still f) {A : ℝ} (ha : 0 ≤ A)
    (hb : ∀ y ∈ physQ.dom, ‖wind r d f y‖ ≤ A / charge (z y)) :
    ‖f‖ ≤ A :=
  TrigonometricField.norm_le fun _ hx =>
    hr.causal hf ha hx fun y hy _ _ => hb y hy

lemma local_zero (hf : Still f) {x} (hx : x ∈ physQ.dom)
    (h : ∀ y ∈ physQ.dom, t y ≤ t x → z y ≤ z x → wind r d f y = 0) :
    f x = 0 :=
  norm_le_zero_iff.mp (hr.causal hf le_rfl hx fun y hy ht hz => by
    rw [h y hy ht hz, norm_zero, zero_div])

lemma silent (hf : Still f) (hs : TrigonometricField.Silent (wind r d f)) :
    TrigonometricField.Silent f :=
  fun _ hx he => hr.local_zero (d := d) hf hx fun y hy ht _ => hs y hy (he.mono ht)

lemma ret_norm (hf : Still f) (d) : ‖f‖ ≤ ‖wind r d f‖ * ‖emissionTimescale‖ :=
  hr.toll hf (mul_nonneg (norm_nonneg _) (norm_nonneg _)) fun y _ =>
    (le_div_iff₀ (charge_pos _)).mpr (mul_le_mul
      ((wind r d f).norm_apply_le y) (charge_emissionTimescale _) (charge_pos _).le (norm_nonneg _))

lemma unique (hf : Still f) (hg : Still g) (he : wind r d f = wind r d g) : f = g := by
  have := hr.ret_norm (hf.sub hg) d
  rwa [wind_sub, he, sub_self, norm_zero, zero_mul, norm_le_zero_iff, sub_eq_zero] at this

end Reference.Good

end

/-! ## Conjugation -/

open Compact

private abbrev ampP := amp.playQ
private abbrev invP := recipAmp.playQ

private lemma amp_ab : ampP * invP = 1 := by
  rw [ampP, invP, ← Kit.playQ_mul, amp_recip]
  exact deckQ.play_one

private lemma amp_dz : Grid.speed * TrigonometricField.dz ampP = Grid.damp * ampP := by
  rw [ampP, ← Packet.playQ_dz, Grid.speed_PhysQ, ← Kit.playQ_mul, dz_amp, Kit.playQ_mul]
  rfl

private def err (r : Reference) :=
  r.y.du * (TrigonometricField.dz ampP * invP) + r.motion.w * (PhysQ.dq ampP * invP)

variable (hr : r.Good)
include hr

private lemma amp_D : r.motion.D ampP = (Grid.damp + err r) * ampP := by
  have ha : Motion.da ampP = 0 := by
    change PhysQ.da _ = _
    rw [ampP, ← Packet.playQ_da, da_amp, map_zero]
  have ht : TrigonometricField.dt ampP = 0 := by rw [ampP, ← Packet.playQ_dt, dt_amp, map_zero]
  rw [Motion.D, ht, zero_add, ha, mul_zero, add_zero, hr.u, add_mul, amp_dz,
    add_mul, add_assoc]
  congr 1
  rw [err, add_mul]
  simp only [mul_assoc, mul_comm invP ampP, amp_ab, mul_one]
  rfl

private lemma err_train (w) : Train w (err r) :=
  ((hr.du w).train.mul (compact_amp.train.dz.mul compact_recipAmp.train)).add
    ((hr.motion_w w).train.mul (compact_amp.train.dq.mul compact_recipAmp.train))

local notation "γ" => (Grid.damp : PhysQ)

private lemma err_small {x} (hx : x ∈ physQ.dom) :
    ‖err r x‖ ≤ cutback * ‖γ x‖ := by
  have eq : Grid.speed * (TrigonometricField.dz ampP * invP) = γ := by
    rw [← mul_assoc, amp_dz, mul_assoc, amp_ab, mul_one]
  have hz : ‖(TrigonometricField.dz ampP * invP) x‖ = ‖γ x‖ := by
    rw [← eq, TrigonometricField.mul_apply Grid.speed, norm_mul, speed_eq hx]
    simp [norm_of_mem_qBand hx.2]
  have hq : ‖PhysQ.dq ampP * invP‖ ≤ ‖B‖ := by
    have dq : PhysQ.dq ampP = Packet.playQ (HarmonicTransfer.dq amp) := (Kit.play_Grid_dq amp).symm
    rw [dq, invP, ← Kit.playQ_mul]
    exact (deckQ.norm_play_le _).trans dq_amp
  rw [err, TrigonometricField.add_apply]
  refine (IsUltrametricDist.norm_add_le_max ..).trans (max_le ?_ ?_)
  · rw [TrigonometricField.mul_apply, norm_mul, hz]
    exact mul_le_mul_of_nonneg_right (((hr.du .narrow).bound x hx).trans (by tfast))
      (norm_nonneg _)
  · have hc : Bound .narrow (Real.exp (-0.28)) (r.y.du + Grid.speed * Grid.pitch * r.y.dv) :=
      (hr.du _).add_same ((((Facts.speed _).mul (Facts.pitch _)).mul (hr.dv _)).mono (by simp))
    rw [show r.motion.w = γ * _ from rfl, mul_assoc, TrigonometricField.mul_apply, norm_mul, mul_comm]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    rw [TrigonometricField.mul_apply, norm_mul]
    exact (mul_le_mul (hc.bound x hx) ((TrigonometricField.norm_apply_le _ x).trans hq)
      (norm_nonneg _) hc.nonneg).trans (by tfast)

private lemma err_bound {x} (hx : x ∈ physQ.dom) :
    ‖err r x‖ ≤ cutback / charge (z x) := by
  have hd : ‖γ x‖ ≤ 1 / charge (z x) := (damp_fare .narrow).bound x hx
  refine (err_small hr hx).trans ((mul_le_mul_of_nonneg_left hd (Real.exp_pos _).le).trans ?_)
  rw [← mul_div_assoc, mul_one]

lemma damped {w}
    (plain : ∀ h ∈ Quiet w, ∃ g ∈ Quiet w, wind r false g = h) (hf : f ∈ Quiet w) :
    ∃ g ∈ Quiet w, wind r true g = f := by
  let F (x) := Classical.epsilon fun g => g ∈ Quiet w ∧
    wind r false g = ampP * f + err r * x
  have hp {x} (hx : x ∈ Quiet w) :
      F x ∈ Quiet w ∧ wind r false (F x) = ampP * f + err r * x :=
    Classical.epsilon_spec (p := fun g => g ∈ Quiet w ∧ wind r false g = ampP * f + err r * x)
      (plain _ (Quiet.add (Quiet.mul compact_amp.train hf) (Quiet.mul (err_train hr w) hx)))
  have lip : ∀ x ∈ Quiet w, ∀ y ∈ Quiet w, ‖F x - F y‖ ≤ cutback * ‖x - y‖ := by
    intro x hx y hy
    refine hr.toll (d := false) ((hp hx).1.2.sub (hp hy).1.2).still
      (mul_nonneg (Real.exp_pos _).le (norm_nonneg _)) ?_
    intro z hz
    rw [wind_sub, (hp hx).2, (hp hy).2, add_sub_add_left_eq_sub,
      ← mul_sub, TrigonometricField.mul_apply, norm_mul, ← div_mul_eq_mul_div]
    exact mul_le_mul (err_bound hr hz) (TrigonometricField.norm_apply_le (x - y) z) (norm_nonneg _)
      (div_nonneg (Real.exp_pos _).le (charge_pos _).le)

  obtain ⟨g, hg, eq, _⟩ := exists_fix_norm (Quiet.closed w).isComplete Quiet.zero
    (fun _ hx => (hp hx).1) (by tfast) lip
  refine ⟨_, Quiet.mul compact_recipAmp.train hg, ?_⟩
  have h := (hp hg).2
  have conj (v) : r.motion.D (ampP * v) = ampP * wind r true v + err r * (ampP * v) := by
    rw [wind, ite_eq_left rfl, Motion.D_mul, amp_D hr]
    ring
  have h' := conj (invP * g)
  rw [eq, wind_plain] at h
  rw [← mul_assoc, amp_ab, one_mul, h] at h'
  have e := add_right_cancel h'.symm
  simpa only [← mul_assoc, mul_comm invP ampP, amp_ab, one_mul] using congrArg (invP * ·) e

end HarmonicTransfer.Wake

end

end OAI.MathematicalPhysics.NavierStokes

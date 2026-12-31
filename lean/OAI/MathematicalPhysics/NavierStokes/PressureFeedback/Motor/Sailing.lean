module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Motor.PicardRelabeling
public import OAI.Analysis.PotentialTheory.BiotSavart.NearlyInternal.NearlyInternalCalculus
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.MovingDomain.Definition
public import OAI.Analysis.AsymptoticField.MovingDomain.ArcContinuation
import OAI.Analysis.AsymptoticField.Integral
import OAI.Analysis.AsymptoticField.Signature.Sig.Panel
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.MovingDomain.ColorAlgebra
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Near
import OAI.Analysis.AsymptoticField.SpacetimeFrames
import OAI.Analysis.AsymptoticField.AnalyticDisc.DiscParam
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.MovingDomain.Sheet
import OAI.Analysis.AsymptoticField.Tropical.Trop.Tactic
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import OAI.Analysis.AsymptoticField.IncidentVelocity
import OAI.Analysis.AsymptoticField.LaunchDerivative
import OAI.Analysis.AsymptoticField.CauchyInvariants


open OAI.Analysis.AsymptoticField AnalyticDisc
open Signature SmoothRepresentative
open OAI.Analysis.PotentialTheory.BiotSavart
open scoped MovingDomain OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

namespace PressureFeedback.Motor

open Analysis.AsymptoticField MovingDomain Set Filter Topology
open scoped FastCol FastMatrix Matrix Matrix.Norms.Elementwise

noncomputable section

variable [Scale]

local notation "ST" => 𝓡 × AsymptoticVector3
local notation "Vec" => ST → AsymptoticVector3

/-! ## Picard infrastructure -/

section
open Sig

structure Stow (L : MovingDomain.Ledger AsymptoticVector3) (a : 𝓡)
    (T : Set (Sky AsymptoticVector3)) (k : ℝ) (f : Vec) : Prop where
  loan : MovingDomain.LineExtensionBound L (L.cap a ∘ f) k
  lit : ∀ s ∈ T, Lit s f

/-- The criterion: map the k-ball to the strictly smaller r-ball and
preserve plots. `F` maps relabeling to displacement. -/
structure Picard (L : MovingDomain.Ledger AsymptoticVector3)
    (a : 𝓡) (T : Set (Sky AsymptoticVector3)) (r k : ℝ)
    (F : Vec → Vec) : Prop where
  ok : L.OK
  start : a ∈ L.clock.dom
  fit : ∀ s ∈ T, s.Fit L
  nn : 0 ≤ r
  lt : r < k
  map ⦃Q⦄ : Stow L a T k (Q - Prod.snd) → Stow L a T r (F Q)
  plot : ∀ u, Pulse L.dom u → (∀ z, ‖z‖ < 1 → Stow L a T k (u z - Prod.snd)) →
    Pulse L.dom (F ∘ u)

variable {L : MovingDomain.Ledger AsymptoticVector3} {a : 𝓡}
  {r k : ℝ} {T : Set (Sky AsymptoticVector3)} {F : Vec → Vec}

namespace Picard
open Panel

variable (h : Picard L a T r k F)
include h

theorem smul {x : Vec} {d u : ℝ} (hx : Stow L a T d x) {c : 𝓡}
    (hc : ‖c‖ * d ≤ u) : Stow L a T u (c • x) :=
  ⟨(((LineExtensionBound.const _ c).smul hx.loan).mono hc).congr
      (fun _ _ => (h.ok.linear h.start).map_smul _ _),
    fun _ hs => Lit.smul_base (.const _) (hx.lit _ hs)⟩

theorem box {d} (hd : 0 ≤ d) : (field L.dom AsymptoticVector3).Box (Stow L a T d) where
  zero := ⟨((LineExtensionBound.zero _).mono hd).congr
    (fun _ _ => (h.ok.linear h.start).map_zero),
    fun _ _ => Lit.const _⟩
  add _ _ hx hy := ⟨(hx.loan.add_same hy.loan).congr
    (fun _ _ => (h.ok.linear h.start).map_add _ _),
    fun _ hs => (hx.lit _ hs).add (hy.lit _ hs)⟩
  smul _ _ hc hx := h.smul hx (mul_le_of_le_one_left hd hc)
  bound := by
    let M := h.ok.capEquiv h.start
    let N := M.symm.toLinearMap.toContinuousLinearMap
    refine ⟨‖N‖ * d, fun x hx => field_small.mpr fun p hp => ?_⟩
    rw [← M.symm_apply_apply (x p)]
    exact (N.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hx.loan.bound hp) (norm_nonneg _))
  closed u x hu un := by
    let M := (h.ok.capEquiv h.start).toLinearMap.toContinuousLinearMap
    refine ⟨LineExtensionBound.close (Eventually.of_forall fun n => (hu n).loan)
      (M.uniformContinuous.comp_tendstoUniformlyOn (field_unif.mp un)) tendsto_const_nhds, ?_⟩
    intro s hs
    refine Lit.approx (h.fit s hs).stable fun ε he => ?_
    obtain ⟨n, hn⟩ := (un ε he).exists
    exact ⟨_, (hu n).lit s hs, fun p hp => (norm_sub_rev ..).trans_le
      (field_small.mp hn p ((h.fit _ hs).sub hp))⟩

local notation "P" => (field L.dom AsymptoticVector3)
local notation "step" => fun q => F (Prod.snd + q)

theorem strict : (P).Strict (Stow L a T k) (r / k) step := by
  have pos := h.nn.trans_lt h.lt
  have nn := div_nonneg h.nn pos.le
  have b := h.box pos.le
  refine b.strict ?_ ((div_lt_one pos).mpr h.lt) b.zero ?_
  · intro u hu p
    exact field_plot.mpr (h.plot _ (field_plot.mp (((P).plot_const Prod.snd).add p))
      (fun z hz => by rw [add_sub_cancel_left]; exact hu z hz))
  · intro x hx
    rw [sub_zero]
    refine ⟨nn, fun c hc => h.smul (h.map (by rwa [add_sub_cancel_left])) ?_⟩
    rw [norm_inv, inv_mul_le_iff₀ (nn.trans_lt hc)]
    exact (div_le_iff₀ pos).mp hc.le

omit h in
theorem shift : solveShift F - Prod.snd = (P).fp step :=
  add_sub_cancel_left ..

theorem eqn {p} (hp : p ∈ L.dom) : solveShift F p - p.2 = F (solveShift F) p :=
  (congrFun (shift (L := L)) p).trans (field_same.mp h.strict.fp_eq hp)

theorem limit : Stow L a T r (solveShift F - Prod.snd) := by
  rw [shift (L := L)]
  exact (h.box h.nn).congr (h.map (by rw [add_sub_cancel_left]; exact h.strict.fp_mem))
    h.strict.fp_eq.symm

theorem unique {Q} (b : Stow L a T k (Q - Prod.snd))
    (e : ∀ p ∈ L.dom, Q p - p.2 = F Q p) : EqOn (solveShift F) Q L.dom := by
  have u : (P).same (solveShift F - Prod.snd) (Q - Prod.snd) := by
    rw [shift (L := L)]
    exact h.strict.unique h.strict.fp_mem h.strict.fp_eq b
      (by rw [add_sub_cancel]; exact field_same.mpr e)
  exact fun _ hp => sub_left_inj.mp (field_same.mp u hp)

theorem congr {G}
    (e : ∀ X Y, Stow L a T k (Y - Prod.snd) → EqOn X Y L.dom → EqOn (G X) (F Y) L.dom) :
    EqOn (solveShift G) (solveShift F) L.dom := by
  have u (n : ℕ) : EqOn ((fun q => G (Prod.snd + q))^[n] 0) ((step)^[n] 0) L.dom := by
    induction n with
    | zero => exact fun _ _ => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact e _ _ (by rw [add_sub_cancel_left]; exact h.strict.iterate_mem h.strict.box.zero n)
        (fun p hp => congrArg (p.2 + ·) (ih hp))
  exact fun p hp => congrArg (p.2 + ·) (congrArg (limUnder atTop) (funext fun n => u n hp))

omit h in
theorem pulse {U : 𝓡 → Set (Sky AsymptoticVector3)} {G : 𝓡 → Vec → Vec}
    (b : ∀ z, ‖z‖ < 1 → Picard L a (U z) r k (G z))
    (p : ∀ u, Pulse L.dom u → (∀ z, ‖z‖ < 1 → Near L a (u z) k) →
      Pulse L.dom (fun z => G z (u z))) :
    Pulse L.dom (solveShift ∘ G) := by
  have c := (P).plot_const Prod.snd
  refine field_plot.mp (c.add (plot_fp (fun z hz => (b z hz).strict) ?_))
  intro u hu hu'
  exact field_plot.mpr (p _ (field_plot.mp (c.add hu')) fun z hz =>
    (show Stow L a (U z) k (Prod.snd + u z - Prod.snd) from
      by rw [add_sub_cancel_left]; exact hu z hz).loan)

end Picard

end

section Relabel

variable [EpochAPI] {L : MovingDomain.Ledger AsymptoticVector3} {a b : 𝓡}
  {stars : Set (Sky AsymptoticVector3)} {r k : ℝ}

/-! ## Inversion -/

def reverse (Q : Vec) := solveShift (backStep Q)

section Reverse
variable (e : Epoch L a b stars) (hr : r < 1)
include e

omit [EpochAPI] in
theorem reverse_step {Q P : 𝓡 → Vec}
    (hQ : ∀ z, ‖z‖ < 1 → Near L a (Q z) r)
    (hP : ∀ z, ‖z‖ < 1 → Near L a (P z) k) (hk : k < 1)
    (hq : Pulse L.dom Q) (hp : Pulse L.dom P) :
    Pulse L.dom (fun z => backStep (Q z) (P z)) := by
  have hm : Pulse L.dom (fun z => Q z - Prod.snd) := fun _ h =>
    (hq _ h).sub (Disc.const _)
  exact fun _ h => (hp.near e hk hP hm (fun z hz => (hQ z hz).filed e) _ h).neg

variable {Q : Vec} {T : Set (Sky AsymptoticVector3)}

theorem reverse_picard (rk : r < k) (hk : k < 1)
    (h : Stow L a T r (Q - Prod.snd)) (hs : ∀ s ∈ T, s.Fit L) :
    Picard L a T r k (backStep Q) := by
  have hq : Near L a Q r := h.loan
  refine ⟨e.ok, e.start, hs, h.loan.nonneg, rk, ?_,
    fun _ hp hb => reverse_step e (fun _ _ => hq) (fun z hz => (hb z hz).loan) hk
      (fun _ _ => Disc.const _) hp⟩
  intro P b
  have hp : Near L a P k := b.loan
  exact ⟨((hp.carries e hk).pull h.loan).neg.congr
      (fun _ _ => (e.ok.linear e.start).map_neg _),
    fun _ ht => (hp.lit e hk (hs _ ht) (b.lit _ ht) (hq.filed e) (h.lit _ ht)).neg⟩

variable (h : Near L a Q r)
include h hr

theorem reversed : Near L a (reverse Q) r ∧
    EqOn (fun p => Q (MovingDomain.along (reverse Q) p)) Prod.snd L.dom := by
  obtain ⟨_, rk, hk⟩ := exists_between hr
  have i := reverse_picard (T := ∅) e rk hk ⟨h, by simp⟩ (by simp)
  refine ⟨i.limit.loan, fun p hp => ?_⟩
  have eq : reverse Q p - p.2 = -(Q (MovingDomain.along (reverse Q) p) - reverse Q p) := i.eqn hp
  exact sub_right_inj.mp ((neg_sub ..).symm.trans eq.symm)

theorem left_reverse : EqOn (fun p => reverse Q (MovingDomain.along Q p)) Prod.snd L.dom := by
  -- QP and PR are identity.
  let P := reverse Q
  let R := reverse P
  have hp := (reversed e hr h).1
  intro p hp'
  have eq : P (MovingDomain.along R p) = p.2 := (reversed e hr hp).2 hp'
  have eq' : MovingDomain.along P (MovingDomain.along R p) = p := Prod.ext rfl eq
  have q : Q (MovingDomain.along P (MovingDomain.along R p)) = R p :=
    (reversed e hr h).2 ((((reversed e hr hp).1).carries e hr).maps hp')
  rw [eq'] at q
  exact (congrArg P (show MovingDomain.along Q p =
    MovingDomain.along R p from Prod.ext rfl q)).trans eq

theorem travel_of_near (op : OpenRep L.dom) : MovingDomain.Travel L.dom Q where
  op := op
  reg := h.reg e
  inj t x hx y hy eq :=
    (left_reverse e hr h (x := (t, x)) hx).symm.trans
      ((congrArg (reverse Q) (show MovingDomain.along Q (t, x) =
        MovingDomain.along Q (t, y) from Prod.ext rfl eq)).trans
        (left_reverse e hr h hy))
  det p hp := by
    have hp' := (h.carries e hr).maps hp
    have atp := op.isOpen.mem_nhds hp
    have eq := MovingDomain.frame_congr ((left_reverse e hr h).eventuallyEq_of_mem atp)
    rw [MovingDomain.frame_snd, MovingDomain.frame_comp
      ((((reversed e hr h).1).reg e).regAt (op.isOpen.mem_nhds hp'))
        ((h.reg e).regAt atp)] at eq
    exact right_ne_zero_of_mul (by rw [← Matrix.det_mul, eq, Matrix.det_one]; exact one_ne_zero)

end Reverse

/-! ## Primitive -/

section
variable (e : Epoch L a b stars)
include e

omit [EpochAPI] in
theorem star : MovingDomain.TimeStar L.dom a :=
  e.product.symm ▸ TimeStar.prod e.connected e.start _

omit [EpochAPI] in
theorem ni_segment {p} (hp : p ∈ L.dom) {f : Vec} (h : MovingDomain.HasLineExtensionBound L f) :
    NearlyInternalOn (fun s => f (s, p.2)) (uIcc a p.1) :=
  h.loan.ni.comp (NearlyInternalOn.id.prod (.const _)) (fun _ => star e hp _)

theorem primitive (short : ∀ t ∈ L.clock.dom, ‖t - a‖ ≤ 1)
    {f : Vec} (h : MovingDomain.LineExtensionBound L f r) (hl : ∀ s ∈ stars, Lit s f) :
    MovingDomain.LineExtensionBound L.sheet
      (fun p => intervalIntegral a p.1 fun t => f (t, p.2)) r := by
  refine (e.prim_start h.filed hl).1.lineExtensionBound_of_dot e.ok
    (h.congr fun _ hp => MovingDomain.dot_primitive e.ok.open_dom (star e) (h.reg e.ok.sheet) hp)
    h.nonneg ?_ ?_
  · intro p hp
    exact norm_intervalIntegral_le_short (ni_segment e hp h.filed) (short _ (e.ok.time hp))
      (fun _ ht => h.bound (star e hp _ ht))
  intro p hp
  have ht := e.ok.time hp
  exact mul_le_of_le_one_left h.nonneg (e.ok.clock.span_le_of_diam ht
    fun _ hu => um_trans' (short _ hu) (short _ ht))

end

/-! ## Forward -/

abbrev Zenith (L : MovingDomain.Ledger AsymptoticVector3) (a : 𝓡) (Z : Vec) :=
  {s | Above L a s ∧ Lit s Z}

variable {Z : Vec}

theorem step_lineExtensionBound (w : Wind L a Z r)
    (e : Epoch L a b stars) (hl : ∀ s ∈ stars, Lit s Z)
    {T} (sub : stars ⊆ T)
    {Q} (h : Stow L a T k (Q - Prod.snd)) (hk : k < 1)
    (M : AsymptoticVector3 →ₗ[𝓡] AsymptoticVector3) {A}
      (hm : MovingDomain.LineExtensionBound L (M ∘ Z) A) :
    MovingDomain.LineExtensionBound L (M ∘ driftStep a Z Q) A := by
  have near : Near L a Q k := h.loan
  have pull := near.carries e hk
  have filed := hasLineExtensionBound_of_normalized e w.small
  refine (primitive e w.short (pull.pull hm) ?_).congr ?_
  · intro s hs
    exact (near.lit e hk (e.fit hs) (h.lit s (sub hs)) filed (hl _ hs)).linear M
  · intro p hp
    exact (intervalIntegral_lm (ni_segment e hp (pull.pull filed.loan).filed) M).symm

omit [EpochAPI] in
theorem pulse_step {V Q : 𝓡 → Vec} (w : ∀ z, ‖z‖ < 1 → Wind L a (V z) r)
    (pulse : Pulse L.dom V)
    (near : ∀ z, ‖z‖ < 1 → Near L a (Q z) k) (hk : k < 1)
    (hq : Pulse L.dom Q) :
    Pulse L.dom (fun z => driftStep a (V z) (Q z)) := by
  obtain ⟨_, _, e, _⟩ := (w 0 (by simp)).epoch
  have filed z hz := hasLineExtensionBound_of_normalized e (w z hz).small
  exact fun p hp => Disc.ci
    (fun t ht => hq.near e hk near pulse filed _ (star e hp _ ht))
    (fun z hz => ni_segment e hp (((near z hz).carries e hk).pull (filed z hz).loan).filed)

theorem forward (w : Wind L a Z r) (e : Epoch L a b stars)
    {T} (sub : stars ⊆ T) (well : T ⊆ Zenith L a Z) (rk : r < k) (hk : k < 1) :
    Picard L a T r k (driftStep a Z) := by
  refine ⟨e.ok, e.start, (fun _ hs => (well hs).1.fit e), w.small.nonneg, rk, ?_,
    fun _ hp h => pulse_step (fun _ _ => w) (fun _ _ => Disc.const _)
      (fun z hz => (h z hz).loan) hk hp⟩
  intro Q h
  refine ⟨step_lineExtensionBound w e (fun _ hs => (well (sub hs)).2) sub h hk
    (e.ok.capEquiv e.start).toLinearMap w.small, ?_⟩
  intro s hs
  have near : Near L a Q k := h.loan
  have lit := near.lit e hk ((well hs).1.fit e) (h.lit s hs)
    (hasLineExtensionBound_of_normalized e w.small) (well hs).2
  have prim := lit.prim
  rw [(well hs).1.launch] at prim
  exact prim

/-- Analyticity over disc families. -/
public theorem Wind.pulse {V : 𝓡 → Vec} (w : ∀ z, ‖z‖ < 1 → Wind L a (V z) r)
    (hp : Pulse L.dom V) :
    Pulse L.dom (drift a ∘ V) ∧ Pulse L.dom (back a ∘ V) := by
  have w0 := w 0 (by simp)
  obtain ⟨_, _, e, _⟩ := w0.epoch
  obtain ⟨k, rk, hk⟩ := exists_between w0.lt
  have h z (hz : ‖z‖ < 1) : Picard L a (Zenith L a (V z)) r k (driftStep a (V z)) := by
    obtain ⟨_, _, e, l⟩ := (w z hz).epoch
    exact forward (w z hz) e (fun _ hs => ⟨above e hs, l _ hs⟩) Subset.rfl rk hk
  have pulse : Pulse L.dom (drift a ∘ V) :=
    Picard.pulse h (fun _ hq b => pulse_step w hp b hk hq)
  exact ⟨pulse, Picard.pulse
    (fun z hz => reverse_picard e rk hk (h z hz).limit (fun _ hs => hs.1.fit e))
    (fun _ hp b => reverse_step e (fun z hz => (h z hz).limit.loan) b hk pulse hp)⟩

/-- Dynamics characterize drift. This version for rebase (no stars). -/
theorem eq_drift (e : Epoch L a b ∅) (w : Wind L a Z r) {Q} (h : Near L a Q r)
    (he : EqOn (MovingDomain.dot Q) (Z ∘ MovingDomain.along Q) L.dom)
    (ha : ∀ x ∈ MovingDomain.fibre L.dom a, Q (a, x) = x) :
    EqOn (drift a Z) Q L.dom := by
  obtain ⟨_, rk, hk⟩ := exists_between w.lt
  refine (forward w e Subset.rfl (empty_subset _) rk hk).unique
    ⟨LineExtensionBound.mono h rk.le, by simp⟩ ?_
  intro p hp
  have hi := MovingDomain.timeFTC w.op.isOpen (h.reg e) (star e hp)
  rw [ha _ ((star e).base hp), intervalIntegral_congr
    (g := fun t => Z (MovingDomain.along Q (t, p.2)))
    (fun _ ht => he (star e hp _ ht))] at hi
  exact hi.symm

/-- Relabeling theorem. -/
public theorem Wind.drifts (w : Wind L a Z r) : Drifts L a Z r := by
  obtain ⟨_, stars, e, l⟩ := w.epoch
  have sub : stars ⊆ Zenith L a Z := fun _ hs => ⟨above e hs, l _ hs⟩
  obtain ⟨k, rk, hk⟩ := exists_between w.lt
  have fwd := forward w e sub Subset.rfl rk hk
  have rev' := reverse_picard e rk hk fwd.limit (fun _ hs => hs.1.fit e)
  let Q := drift a Z
  let P := reverse Q
  have nq : Near L a Q r := fwd.limit.loan
  have np : Near L a P r := rev'.limit.loan
  have cq := nq.carries e w.lt
  have cp := np.carries e w.lt
  have eq : EqOn (fun p => Q p - p.2) (driftStep a Z Q) L.dom := fun _ hp => fwd.eqn hp
  have right : EqOn (fun p => Q (MovingDomain.along P p)) Prod.snd L.dom := (reversed e w.lt nq).2
  refine ⟨travel_of_near e w.lt nq w.op, travel_of_near e w.lt np w.op, nq, np,
    cq.maps, cp.maps, fun _ hp => left_reverse e w.lt nq hp, fun _ hp => right hp,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    have nh := w.op.isOpen.mem_nhds hp
    have g := MovingDomain.dot_primitive w.op.isOpen (star e)
      ((cq.pull (hasLineExtensionBound_of_normalized e w.small).loan).reg e.ok.sheet) hp
    refine Eq.trans ?_ ((MovingDomain.dot_congr (eq.eventuallyEq_of_mem nh)).trans g)
    have r := (nq.reg e).regAt nh
    exact (r.hasDerivAt_dot.sub_const p.2).unique
      (r.sub (g := Prod.snd) (by fun_prop)).hasDerivAt_dot
  · intro x hx
    exact sub_eq_zero.mp ((eq (show (a, x) ∈ _ from hx)).trans (by simp [driftStep]))
  · intro s hs hz
    rw [← sub_add_cancel (drift a Z) Prod.snd, ← sub_add_cancel (back a Z) Prod.snd]
    exact ⟨(fwd.limit.lit s ⟨hs, hz⟩).add lit_labels, (rev'.limit.lit s ⟨hs, hz⟩).add lit_labels⟩
  · intro M c hM hm
    have u : MovingDomain.LineExtensionBound L.sheet (fun p => M (Q p - p.2)) c :=
      (step_lineExtensionBound w e l sub fwd.limit w.lt hM.mk' hm).congr
        fun _ hp => congrArg M (eq hp)
    refine ⟨u, (cp.pull u).neg.congr fun p hp => ?_⟩
    change M (P p - p.2) = - M (Q (MovingDomain.along P p) - P p)
    rw [show Q (MovingDomain.along P p) = p.2 from right hp, ← hM.map_neg, neg_sub]
  · intro Z' he
    have qeq : EqOn (drift a Z') Q L.dom := by
      refine fwd.congr (G := driftStep a Z') ?_
      intro X Y h h' p hp
      have n : Near L a Y k := h.loan
      refine intervalIntegral_congr fun t ht => ?_
      have m := star e hp _ ht
      rw [show MovingDomain.along X (t, p.2) = MovingDomain.along Y (t, p.2) from Prod.ext rfl (h' m),
        he ((n.carries e hk).maps m)]
    refine ⟨qeq, rev'.congr (G := backStep (drift a Z')) ?_⟩
    intro X Y h h' p hp
    have n : Near L a Y k := h.loan
    change -(drift a Z' (MovingDomain.along X p) - X p) = -(Q (MovingDomain.along Y p) - Y p)
    rw [show MovingDomain.along X p = MovingDomain.along Y p from Prod.ext rfl (h' hp), h' hp,
      qeq ((n.carries e hk).maps hp)]

end Relabel

/-! ## Rebasing nearby motions

Given a placement close to a reference one, express it as a small
change in physical velocity. Picard in the geometric displacement,
before identifying the velocity.
-/

section Rebase

variable {L : MovingDomain.Ledger AsymptoticVector3} {a b : 𝓡}

/-- Spatial linearization error, with timestamp frozen. -/
def resid (Y Q : Vec) (p : ST) :=
  Y (MovingDomain.along Q p) - Y p - MovingDomain.frame Y p *ᵥ (Q p - p.2)

/-- Quadratic shift estimate from disc expansion. -/
theorem quadratic (e : Epoch L a b ∅)
    {Y Q : Vec} {A r : ℝ} (hY : MovingDomain.LineExtensionBound L Y A)
    (hQ : Near L a Q r) (r0 : 0 < r) (r1 : r < 1) :
    MovingDomain.LineExtensionBound L (resid Y Q) (r^2 * A) := by
  obtain ⟨s, hs⟩ := NormSurj.exists_eq (K := 𝓡) r0
  have s0 := norm_pos_iff.mp (hs.symm ▸ r0)
  let d (p : ST) := s⁻¹ • (Q p - p.2)
  let R (z : 𝓡) (p : ST) := p.2 + z • d p
  have pulse : Pulse L.dom R := fun _ _ => (Disc.const _).add (Disc.id.smul (.const _))
  have near z : Near L a (R z) ‖z‖ := by
    have h := (Sheet.laws L.sheet _).smul ((Sheet.laws L.sheet _).smul hQ s⁻¹) z
    rw [norm_inv, hs, inv_mul_cancel₀ r0.ne', mul_one] at h
    exact h.congr fun p _ => by
      simp only [R, d, add_sub_cancel_left, (e.ok.linear e.start).map_smul]; rfl
  let f z := Y ∘ MovingDomain.along (R z)
  have hp : Pulse L.dom f :=
    pulse.petite e.ok (fun z hz _ h => ((near z).bound e h).trans_lt hz)
      (fun _ _ => Disc.const _) (fun _ _ => hY.filed)
  have hd := (Sheet.deriv_loan' (S := L.sheet) hp
    (fun z hz => ((near z).carries e hz).pull hY)).2 s (hs.trans_lt r1)
  rw [hs] at hd
  refine hd.congr fun p h => ?_
  dsimp only
  have hy := (hY.reg e.ok.sheet).regAt (e.ok.open_dom.mem_nhds h)
  have dc : deriv (fun t => f t p) 0 = MovingDomain.frame Y p *ᵥ d p := by
    rw [MovingDomain.frame_mulVec hy, dirDerivWithin_univ,
      show (fun t => f t p) = fun t => Y (p + t • (0, d p)) by
        funext t; exact congrArg Y (by simp [R, Prod.ext_iff])]
    exact HasDerivAt.deriv (hy.diff.hasFDerivAt.hasLineDerivAt _)
  rw [dc, ← Matrix.mulVec_smul, show s • d p = Q p - p.2 from smul_inv_smul₀ s0 _]
  simp [f, R, MovingDomain.along, d, s0, resid, sub_sub]

def step (Y Y' Q : Vec) (p : ST) :=
  (MovingDomain.frame Y p)⁻¹ *ᵥ ((Y' p - Y p) - resid Y Q p)

variable (e : Epoch L a b ∅)
    (short : ∀ t ∈ L.clock.dom, ‖t - a‖ ≤ 1)
    {Y Y' : Vec} (my : MovingDomain.Move L.dom Y)
    {H ε : ℝ} (hH : 1 ≤ H)
    (cap : ∀ x, ‖L.cap a x‖ ≤ H * ‖x‖)
    (hY : MovingDomain.LineExtensionBound L Y H)
    (hV : MovingDomain.LineExtensionBound L (MovingDomain.dot Y) H)
    (hM : MovingDomain.LineExtensionBound L (fun p => (MovingDomain.frame Y p)⁻¹) H)
    (hgap : MovingDomain.LineExtensionBound L (Y' - Y) ε)
    (hVgap : MovingDomain.LineExtensionBound L (MovingDomain.dot Y' - MovingDomain.dot Y) ε)
    (small : ε * H ^ 8 < 1)

include e

include hH cap hM in
theorem mul_bound {x : Vec} {A} (h : MovingDomain.LineExtensionBound L x A) :
    MovingDomain.LineExtensionBound L.sheet
      (fun p => L.cap a ((MovingDomain.frame Y p)⁻¹ *ᵥ x p)) (A * H^2) := by
  rw [pow_two, mul_comm A, mul_assoc]
  exact (hM.mulVec h).linear_of (e.ok.linear e.start)
    (fun v hv => (cap v).trans (mul_le_mul_of_nonneg_left hv (zero_le_one.trans hH)))

include my hH cap hY hM hgap small

theorem align :
    ∃ Q, Near L a Q (ε * H^2) ∧ EqOn Y' (Y ∘ MovingDomain.along Q) L.dom := by
  have hε := hgap.nonneg
  have pic (k : ℝ) (rk : ε * H ^ 2 < k) (kH : k < (H ^ 3)⁻¹) :
      Picard L a ∅ (max ε (k ^ 2 * H) * H ^ 2) k (step Y Y') := by
    have k0 := (mul_nonneg hε (sq_nonneg H)).trans_lt rk
    have k1 : k < 1 := by trop [k0, kH, hH]
    refine ⟨e.ok, e.start, by simp, by positivity, by trop [hε, hH, k0, kH, rk], ?_, ?_⟩
    · intro Q h
      exact ⟨mul_bound e hH cap hM (hgap.sub (quadratic e hY h.loan k0 k1)), by simp⟩
    · intro u up ub p hp
      have mat {f : 𝓡 → AsymptoticVector3} (A : AsymptoticMatrix3)
        (h : Disc f) : Disc (fun z => A *ᵥ f z) :=
        h.map (Matrix.mulVecLin A).toContinuousLinearMap
      have dp := up.near (f := fun _ => Y) e k1 (fun z hz => (ub z hz).loan)
        (fun _ _ => Disc.const _) (fun _ _ => hY.filed) p hp
      exact mat _ ((Disc.const _).sub
        ((dp.sub (Disc.const _)).sub (mat _ ((up p hp).sub (Disc.const _)))))
  have low : ε * H ^ 2 < (H ^ 3)⁻¹ := by trop [hH, hε, small]
  let Q := solveShift (step Y Y')
  refine ⟨Q, LineExtensionBound.of_gt fun r hr => ?_, ?_⟩
  · obtain ⟨_, rk, hk⟩ := exists_between (lt_min hr low)
    have i := pic _ rk (lt_min_iff.mp hk).2
    exact i.limit.loan.mono (i.lt.trans (lt_min_iff.mp hk).1).le
  obtain ⟨_, rk, kh⟩ := exists_between low
  intro p hp
  have eq : Q p - p.2 = (MovingDomain.frame Y p)⁻¹ *ᵥ ((Y' p - Y p) - resid Y Q p) :=
    (pic _ rk kh).eqn hp
  have h := congrArg (MovingDomain.frame Y p *ᵥ ·) eq
  rw [mulVec_inv _ (my.det p hp).isUnit, resid] at h
  rw [sub_sub_eq_add_sub, add_comm (_ - _) _, add_sub_assoc,
    sub_sub_sub_cancel_right] at h
  exact sub_eq_zero.mp (add_left_cancel (h.symm.trans (add_zero _).symm))

include short hV hVgap

/-- Rebase a nearby placement Y' as a small Eulerian velocity change.
Constant cap case. -/
public theorem rebase [EpochAPI]
    (start : EqOn (MovingDomain.freeze Y' a) (MovingDomain.freeze Y a) (MovingDomain.fibre L.dom a)) :
    ∃ v, MovingDomain.LineExtensionBound L v (ε * H ^ 4) ∧ EqOn (sail a Y v) Y' L.dom := by
  obtain ⟨Q, nq, hq⟩ := align e my hH cap hY hM hgap small
  have hε := hgap.nonneg
  have tiny : ε * H^2 < 1 := by trop [hH, hε, small]
  have mv := (nq.carries e tiny).maps
  let v := (MovingDomain.dot Y' -
    MovingDomain.dot Y ∘ MovingDomain.along Q) ∘ MovingDomain.along (reverse Q)
  have hv : MovingDomain.LineExtensionBound L v (ε * H^4) := by
    refine ((reversed e tiny nq).1.carries e tiny).pull ?_
    refine ((hVgap.sub ((nq.offset e tiny).diff hV)).mono ?_).congr ?_
    · trop [hH, hε]
    · exact fun _ _ => (sub_sub_sub_cancel_right _ _ _).symm
  refine ⟨v, hv, ?_⟩
  have w : Wind L a (wind Y v) (ε * H^4 * H^2) :=
    ⟨⟨_, _, e, by simp⟩, my.op, short, mul_bound e hH cap hM hv, by trop [hH, hε, small]⟩
  have dq : EqOn (drift a (wind Y v)) Q L.dom := by
    refine eq_drift e w (LineExtensionBound.mono nq (by trop [hH, hε])) ?_ ?_
    · intro p hp
      have eq : v (MovingDomain.along Q p) = MovingDomain.frame Y
        (MovingDomain.along Q p) *ᵥ MovingDomain.dot Q p := by
        unfold v
        rw [Function.comp_apply,
          show MovingDomain.along (reverse Q) (MovingDomain.along Q p) =
            p from Prod.ext rfl (left_reverse e tiny nq hp),
          Pi.sub_apply, MovingDomain.dot_congr (hq.eventuallyEq_of_mem (my.nhds hp))]
        exact sub_eq_iff_eq_add'.mpr (MovingDomain.dot_comp (my.regAt (mv hp))
          ((nq.reg e).regAt (my.nhds hp)))
      rw [Function.comp_apply, wind, eq, inv_mulVec _ (my.det _ (mv hp)).isUnit]
    · intro x hx
      exact my.inj a (mv hx) hx ((hq hx).symm.trans (start hx))
  intro p hp
  rw [sail, Function.comp_apply,
    show MovingDomain.along (drift a (wind Y v)) p = MovingDomain.along Q p from Prod.ext rfl (dq hp)]
  exact (hq hp).symm

end Rebase

end

/-! ## Changing velocity -/

section

variable [Scale] {L : MovingDomain.Ledger AsymptoticVector3}
  {a : 𝓡} {Y v : 𝓡 × AsymptoticVector3 → AsymptoticVector3} {r : ℝ}
local notation "Q" => (drift a (wind Y v))
local notation "P" => (back a (wind Y v))
local notation "Z" => (sail a Y v)
local notation "S" => L.dom
local notation "Vel" => (fun p => MovingDomain.dot Y p + v p)

/-- Dynamics and geometry of the relabeling in this problem. -/
structure Setting (L : MovingDomain.Ledger AsymptoticVector3) (a : 𝓡)
    (Y v : 𝓡 × AsymptoticVector3 → AsymptoticVector3) (r : ℝ) :
    Prop extends Drifts L a (wind Y v) r where
  y : MovingDomain.Move L.dom Y
  reg : RegularOn v L.dom
  star : MovingDomain.TimeStar L.dom a

variable (h : Setting L a Y v r)
include h

theorem left {p} (hp : p ∈ S) : MovingDomain.along P (MovingDomain.along Q p) = p :=
  Prod.ext rfl (h.leftInv p hp)

theorem right {p} (hp : p ∈ S) : MovingDomain.along Q (MovingDomain.along P p) = p :=
  Prod.ext rfl (h.rightInv p hp)

theorem z : MovingDomain.Travel S Z :=
  h.y.toTravel.comp h.Q h.maps

theorem start : EqOn (MovingDomain.freeze Z a) (MovingDomain.freeze Y a) (MovingDomain.fibre S a) :=
  fun _ hp => congrArg Y (Prod.ext rfl (h.start _ hp))

theorem speed_eq : EqOn (MovingDomain.dot Z) ((Vel) ∘ MovingDomain.along Q) S := by
  intro p hp
  change MovingDomain.dot (fun q => Y (MovingDomain.along Q q)) p =
    MovingDomain.dot Y (MovingDomain.along Q p) + v (MovingDomain.along Q p)
  rw [MovingDomain.dot_comp (h.y.regAt (h.maps hp)) (h.Q.regAt hp), h.dot hp,
    Function.comp_apply, wind, mulVec_inv _ (h.y.det _ (h.maps hp)).isUnit]

theorem div_eq {p} (hp : p ∈ S) : MovingDomain.divY Z (MovingDomain.dot Z) p =
    MovingDomain.divY Y v (MovingDomain.along Q p) := by
  have nh := h.y.nhds (h.maps hp)
  rw [MovingDomain.divY_congr .rfl ((speed_eq h).eventuallyEq_of_mem (h.y.nhds hp)), sail,
    MovingDomain.divY_comp (h.Q.regAt hp) (h.Q.det _ hp) (h.y.regAt (h.maps hp))
      ((h.y.reg_dot.add h.reg).regAt nh),
    MovingDomain.divY_add (h.y.reg_dot.regAt nh) (h.reg.regAt nh), h.y.div_dot (h.maps hp), zero_add]

theorem move (hd : ∀ p ∈ S, MovingDomain.divY Y v p = 0) : MovingDomain.Move S Z where
  toTravel := z h
  vol p hp := by
    refine MovingDomain.eq_of_dot_eq h.y.isOpen (z h).reg_frame.det (.const 1) (h.star hp) ?_ ?_
    · rw [MovingDomain.frame, (h.y.slice a).jacobian_congr (start h) (h.star.base hp)]
      exact h.y.vol (a, p.2) (h.star.base hp)
    · intro t ht
      have hx := h.star hp t ht
      rw [MovingDomain.dot, (z h).dirDerivWithin_det hx, div_eq h hx, hd _ (h.maps hx), mul_zero]
      exact (dirDerivWithin_const ..).symm

theorem mvQ (m : MovingDomain.Move S Z) : MovingDomain.Move S Q where
  toTravel := h.Q
  vol p hp := by
    have e : (MovingDomain.frame (fun p => Y (MovingDomain.along Q p)) p).det = 1 := m.vol p hp
    rwa [MovingDomain.frame_comp (h.y.regAt (h.maps hp)) (h.Q.regAt hp), Matrix.det_mul,
      h.y.vol _ (h.maps hp), one_mul] at e

theorem image_Q : MovingDomain.along Q '' S = S :=
    Subset.antisymm h.maps.image_subset (fun _ hp => ⟨_, h.mapsBack hp, right h hp⟩)

theorem mvP (m : MovingDomain.Move S Z) : MovingDomain.Move S P :=
  image_Q h ▸ (mvQ h m).inverse h.leftInv

theorem z_back : EqOn (Z ∘ MovingDomain.along P) Y S :=
  fun _ hp => congrArg Y (right h hp)

theorem curl_back {f} (hf : RegularOn f S) {p} (hp : p ∈ S) :
    MovingDomain.curlY Y (f ∘ MovingDomain.along P) p =
      MovingDomain.curlY Z f (MovingDomain.along P p) :=
  (MovingDomain.curlY_congr ((z_back h).symm.eventuallyEq_of_mem (h.y.nhds hp)) .rfl).trans
    (MovingDomain.curlY_comp (h.P.regAt hp) (h.P.det _ hp) ((z h).regAt (h.mapsBack hp))
      (hf.regAt (h.y.nhds (h.mapsBack hp))))

theorem sdiv_back {f} (hf : RegularOn f S) :
    EqOn (MovingDomain.sdivY Y (f ∘ MovingDomain.along P))
      (MovingDomain.sdivY Z f ∘ MovingDomain.along P) S :=
  fun _ hp => (MovingDomain.sdivY_congr
    ((z_back h).symm.eventuallyEq_of_mem (h.y.nhds hp)) .rfl).trans
    (MovingDomain.sdivY_comp (h.P.regAt hp) (h.P.det _ hp) ((z h).regAt (h.mapsBack hp))
      (hf.regAt (h.y.nhds (h.mapsBack hp))))

variable {K : Set (𝓡 × AsymptoticVector3)} {H I f : 𝓡 × AsymptoticVector3 → AsymptoticVector3}

theorem accel : EqOn (MovingDomain.dot (MovingDomain.dot Z) ∘ MovingDomain.along P)
    (fun p => MovingDomain.dot (MovingDomain.dot Y) p +
      MovingDomain.recoil Y v p + MovingDomain.jacY Y v p *ᵥ v p) S := by
  intro p hp
  dsimp only
  have nh := h.y.nhds hp
  have Pp := h.mapsBack hp
  have D := h.y.reg_dot.regAt nh
  have V := h.reg.regAt nh
  rw [Function.comp_apply, MovingDomain.dot_congr ((speed_eq h).eventuallyEq_of_mem (h.y.nhds Pp)),
    Function.comp_def, MovingDomain.dot_comp (((h.y.reg_dot.add h.reg).regAt
      (h.y.nhds (h.maps Pp)))) (h.Q.regAt Pp), h.dot Pp, Function.comp_apply, right h hp,
    wind, Matrix.mulVec_mulVec]
  change MovingDomain.dot (fun q => MovingDomain.dot Y q + v q) p +
    MovingDomain.jacY Y (fun q => MovingDomain.dot Y q + v q) p *ᵥ v p = _
  rw [MovingDomain.jacY_add D V, Matrix.add_mulVec, MovingDomain.recoil,
    MovingDomain.dot, D.cdr.dirDerivWithin_add V.cdr]
  change MovingDomain.dot (MovingDomain.dot Y) p + MovingDomain.dot v p +
    (MovingDomain.strainY Y p *ᵥ v p + MovingDomain.jacY Y v p *ᵥ v p) = _
  simp only [add_assoc]

/-- The billing identity for a velocity change: nonlinear acceleration at
new motion, or recoil with a vortex charge. -/
theorem accel_iff (e : MovingDomain.Euler S K Y H 0) (hf : RegularOn f S) {p} (hp : p ∈ S) :
    MovingDomain.curlY Y (MovingDomain.recoil Y v) p =
      MovingDomain.curlY Y (vortex Y v + f ∘ MovingDomain.along P) p ↔
      MovingDomain.curlY Z (MovingDomain.dot (MovingDomain.dot Z))
        (MovingDomain.along P p) = MovingDomain.curlY Z f (MovingDomain.along P p) := by
  have nh := h.y.nhds hp
  have a1 := (h.y.reg_dot.timeDot h.y.isOpen).regAt nh
  have a2 := (h.y.reg_recoil h.reg).regAt nh
  have zero := (e.eqn p hp).trans (MovingDomain.curlY_const 0)
  change _ = MovingDomain.curlY Y
    (fun q => v q ⨯₃ MovingDomain.curlY Y v q + (f ∘ MovingDomain.along P) q) p ↔ _
  rw [MovingDomain.curlY_add ((h.y.reg_vortex h.reg).regAt nh)
    (show RegularAt (f ∘ MovingDomain.along P) p from
      (hf.comp h.P.reg_along h.mapsBack).regAt nh),
    h.y.curl_vortex h.reg hp, ← curl_back h hf hp,
    ← curl_back h ((z h).reg_dot.timeDot h.y.isOpen) hp,
    MovingDomain.curlY_congr .rfl ((accel h).eventuallyEq_of_mem nh),
    MovingDomain.curlY_add (a1.add a2) (((h.y.reg_jacY h.reg).mulVec h.reg).regAt nh),
    MovingDomain.curlY_add a1 a2, zero, zero_add]
  exact eq_neg_add_iff_add_eq.trans (by rw [add_comm])

omit h in
/-- Reparameterize a current with the same physical incident field,
using a right inverse that preserves the marker. -/
theorem transport {A B u w g i}
    (c : MovingDomain.Current S K A u (H ∘ MovingDomain.along A))
    (m : MovingDomain.Move S g) (d : MapsTo (MovingDomain.along g) S S)
    (hi : MapsTo (MovingDomain.along i) K K)
    (e : ∀ p ∈ S, g (MovingDomain.along i p) = p.2)
    (hB : EqOn B (A ∘ MovingDomain.along g) S)
    (hw : EqOn w (u ∘ MovingDomain.along g) S) :
    MovingDomain.Current S K B w (H ∘ MovingDomain.along B) :=
  (c.comp m d c.inset (fun t _ x hx => ⟨i (t, x), hi hx, e (t, x) (c.sub_core hx)⟩)).congr
    hB hw (fun _ hp => congrArg H (Prod.ext rfl (hB hp)))

variable [NearlyInternal.ColKernelTheory]

/-- Currents relabel, add and cancel. -/
theorem current_iff (hs : Holds a Y v K)
    (e : MovingDomain.Current S K Y (MovingDomain.dot Y) (H ∘ MovingDomain.along Y)) :
    MovingDomain.Current S K Y v (I ∘ MovingDomain.along Y) ↔
      MovingDomain.Current S K Z (MovingDomain.dot Z) ((H + I) ∘ MovingDomain.along Z) := by
  constructor
  · intro c
    exact transport (u := Vel) (e.add c) (mvQ h (move h c.div)) h.maps
      hs.here h.rightInv (fun _ _ => rfl) (speed_eq h)
  · intro c
    have total : MovingDomain.Current S K Y Vel ((H + I) ∘ MovingDomain.along Y) :=
      transport c (mvP h c.move) h.mapsBack hs.there h.leftInv (z_back h).symm
        (fun _ hp => ((speed_eq h (h.mapsBack hp)).trans (congrArg Vel (right h hp))).symm)
    exact (total.sub e).congr (fun _ _ => rfl)
      (fun _ _ => (add_sub_cancel_left ..).symm)
      (fun _ _ => (add_sub_cancel_left ..).symm)

/-- Exterior field follows total, hence adds as well. Does not
require marker preservation. -/
theorem glow_eq (e : MovingDomain.Current S K Y (MovingDomain.dot Y) H)
    (c : MovingDomain.Current S K Y v I) :
    MovingDomain.glow S Z (MovingDomain.dot Z) = MovingDomain.glow S Y
      (MovingDomain.dot Y) + MovingDomain.glow S Y v := by
  have mz := move h c.div
  rw [← e.glow_add c, ← mz.glow_congr (fun _ _ => rfl) (speed_eq h).symm]
  funext ⟨t, x⟩
  exact congrFun ((h.y.place t).glow_comp ((mvQ h mz).place t) (fun _ hx => h.maps hx)
    ((e.add c).reg.freeze t)
    (fun y hy _ => ⟨P (t, y), h.mapsBack hy, h.rightInv (t, y) hy⟩)) x

omit [NearlyInternal.ColKernelTheory] in
theorem launch_iff {m n} (g : MovingDomain.Starts S Y (MovingDomain.dot Y) a m) :
    MovingDomain.Starts S Y v a n ↔ MovingDomain.Starts S Z (MovingDomain.dot Z) a (m + n) := by
  have eq : EqOn (MovingDomain.freeze (MovingDomain.dot Z) a)
    (MovingDomain.freeze Vel a) (MovingDomain.fibre S a) :=
    fun x hx => (speed_eq h hx).trans
      (congrArg Vel (Prod.ext rfl (h.start _ hx)))
  constructor
  · exact fun j => (g.add j).congr (start h) eq (fun _ _ => rfl)
  · intro j
    exact ((j.congr (start h).symm eq.symm (fun _ _ => rfl)).sub g).congr
      (fun _ _ => rfl) (fun _ _ => (add_sub_cancel_left ..).symm)
      (fun _ _ => (add_sub_cancel_left ..).symm)

theorem sails : Sails a Y v S where
  dot := speed_eq h
  move := move h
  start := start h
  image := by rw [show MovingDomain.along Z =
    MovingDomain.along Y ∘ MovingDomain.along Q from rfl, image_comp, image_Q h]
  relabel := mvQ h
  glow := glow_eq h
  sdiv := sdiv_back h
  iff hs e g rf := by
    rw [launch_iff h g]
    refine and_congr ?_ Iff.rfl
    constructor
    · intro d
      refine ⟨(current_iff h hs e.toCurrent).mp d.toCurrent, rf, fun p hp => ?_⟩
      rw [← left h hp]
      exact (accel_iff h e rf (h.maps hp)).mp (d.eqn _ (h.maps hp))
    · intro u
      exact ⟨(current_iff h hs e.toCurrent).mpr u.toCurrent,
        (h.y.reg_vortex h.reg).add (rf.comp h.P.reg_along h.mapsBack),
        fun _ hp => (accel_iff h e rf hp).mpr (u.eqn _ (h.mapsBack hp))⟩

omit h in
/-- Change-of-velocity laws. -/
public theorem Wind.sails [EpochAPI] (w : Wind L a (wind Y v) r)
    (m : MovingDomain.Move S Y) (hv : RegularOn v S) :
    Sails a Y v S := by
  obtain ⟨_, _, e, _⟩ := w.epoch
  exact Motor.sails ⟨w.drifts, m, hv, star e⟩

end

end PressureFeedback.Motor

end OAI.MathematicalPhysics.NavierStokes

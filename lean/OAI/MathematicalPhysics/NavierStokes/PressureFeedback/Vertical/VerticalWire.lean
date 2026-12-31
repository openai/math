module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Vertical.CertificateAndEstimatesOfRR
public import OAI.Analysis.PotentialTheory.BiotSavart.NearlyInternal.NearlyInternalCalculus
public import OAI.MathematicalPhysics.NavierStokes.Singularities.Assembly.Notation
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Vertical.Sound.RRStabilityAtFixedPoint
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Principal.Proof
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.NonlinearStack.Flight.Single
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Vertical.Shannon.Restore.ConstraintRestoration
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Vertical.Tests.Step
import OAI.Analysis.AsymptoticField.Integral
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Vertical.Shannon.Restore.Sweep
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.NonlinearStack.Fare

/-! # RR theorem: remaining pivots, and assembly

Under the RR certification hypotheses in Sail, given a cast through
one of the two watches, we have

* ordinary frozen velocity test inputs sought in Sail for deriving
  low reads (solo, weak);
* the rough extension of a low read (given also the cheap vertical
  rate on the imposed pulse);

and we also have, for a cast through the whole watch,

* high mode stability.

First the keys on the floor: flat skew for the ordinary single-angle
pivots; stability by a weak encounter for the two-angle ordinary
pivot (there's no carrier shift here). The same Warp data is used as
in Ballast for the actual rough stability: the floor's frozen flight
with agreement of its frames with the checked panel, near-comparison
of actual coefficients to the final node.

The rest is assembly. Extract all estimates on either watch by
feeding the pointwise estimates of Ballast into the packet tests and
Shannon reconstruction results. See `UnderWay`, `Ayes`, `RRTheory`
in Sail; main conclusion here is the wiring step `rr`, which installs
that theory.

## Single-angle pivots
-/

open OAI.Analysis.AsymptoticField.GaugeSpace OAI.Analysis.AsymptoticField.PlanarIsometry
open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.PotentialTheory.BiotSavart
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace PressureFeedback.Vertical

open Analysis.AsymptoticField Set PressureFeedback FinalInsertion Master Relay Wrapper Principal
open Matrix
open Real (exp)
open scoped FastCol Matrix Matrix.Norms.Elementwise Principal.Fast ShearAmplifier.Estimates
open NonlinearStack

namespace Sound

variable [Scale] [p : Params]
variable {g : Deck} {w : World Index} {r : RateParameters}

section

variable {s : Score w 16} {f : Flight w 16} {e : Ship}
variable [Separated p]

namespace Warp

variable (z : Warp g w r)

private def test (u v : AsymptoticVector3) : AsymptoticMatrix3 →L[𝓡] 𝓡 :=
  LinearMap.toContinuousLinearMap {
    toFun := fun M => u ⬝ᵥ M *ᵥ v
    map_add' := fun _ _ => by rw [add_mulVec, dotProduct_add]
    map_smul' := fun _ _ => by rw [smul_mulVec, dotProduct_smul]; rfl }

/-- All nodes have vorticity on the transverse axis. Thus flat for a slot,
even for dormant waves. Continue to the complete symbol interval. -/
lemma flat (j k) : z.f.Flat z.s j k r.x := by
  intro t ht θ u v
  rw [z.wave _ _ ht]
  intro hu hv
  have ne : Master.pitch k • r.grad k ≠ 0 := by
    rw [z.issue.lane, Reed.normal, ← norm_pos_iff, norm_mk3, norm_smul]
    exact lt_max_of_lt_left (mul_pos (norm_pos_iff.mpr (Phrase.gamma_ne _))
      (z.issue.unit.symm ▸ one_pos))
  -- Time collar extends the watch; use extrapolation on this
  -- world to extend vanishing of the contraction.
  let n := j.castSucc
  let M := DifferentialLayer.beta (z.f.F n)
  let q t := test u v (w.pathM (r.x, θ) M t)
  have b : Beat w q :=
    Beat.of_nice ((z.floor.world.nice_mat M).clm (test u v))
      (x := (r.x, θ)) z.label subset_rfl subset_rfl
  refine norm_le_zero_iff.mp (z.floor.board.extrapolate b ht ?_)
  intro y hy _
  rw [norm_le_zero_iff]
  change u ⬝ᵥ ((panel z.f r.x).B n θ y *ᵥ v) = 0
  obtain ⟨a, b⟩ := z.check.axial n θ _ (z.extend hy)
  obtain ⟨_, m⟩ := exists_crossHat_smul a z.issue.transverse_ne b
  rw [← z.B n θ hy, m, crossHat_mulVec]
  refine triple_tangent _ _ _ _ ne hu ?_ hv
  rw [dotProduct_comm, smul_dotProduct, dotProduct_smul, z.issue.orthogonal, smul_zero, smul_zero]

end Warp

omit [Separated p] in
/-- For both key inputs we'll use the warp with vertical
frequency 1, no probe, so the dummy leaf. -/
lemma Aboard.zero (h : Aboard e g s f) (x) (hx : x ∈ g.lanes) :
    ∃ z : Warp g w ⟨e, x, 0, 1⟩, z.s = s ∧ z.f = f :=
  h.warp x hx 0 (zero_mem _) (by rw [norm_zero]; exact norm_nonneg _) 1 (fun _ => one_ne_zero)

lemma Aboard.solo (h : Aboard e g s f) : SoloKey g s f := by
  intro x hx k _ _
  obtain ⟨z, rfl, rfl⟩ := h.zero x hx
  exact z.flat _ _

end

/-! ## Two-angle pivot, freezing all faster angles

One of the principal encounters also gives the weak-slot pivots for
the ordinary velocity tests, in a slot that can't use a single-angle
solver. No aperture/probe restrictions on these tests are needed;
we let all passive angles through and freeze the faster ones.
-/

namespace Ferry

variable {z : Warp g w r} {d : Trip g} {R : Realm g.span Index}

/-- Through weak slot q = 3 keep all variables, and the probe is at
level zero and is also kept. Set faster-slot angles to fixed parameters
so read gives symbols free above this slot. -/
def clamp (η θ : Relay.Ang) := keep 4 θ + (η - keep 4 η)

section

omit [Params] in
lemma keep_axis (q i) : keep q (axis i) = if level i < q then axis i else 0 := by
  funext j
  rw [keep_apply]
  by_cases e : j = i
  · subst j; split <;> rfl
  split_ifs <;> simp [axis, e]

/-- Fast-angle clamp preserves eligibility: a diagonal projection plus shift. -/
lemma locked (η) {l} (hl : Rates l) {a} (ha : Eligible g l a) :
    Eligible g l (fun t θ => a t (clamp η θ)) where
  ni := ha.ni.comp (.prod (.fst .id) (.add ((NearlyInternalOn.id.snd).clm _) (.const _)))
    (fun _ h => ⟨h.1, trivial⟩)
  reg t ht := (ha.reg t ht).comp (.add (.clm .id _) (.const _)) (mapsTo_univ ..)
  jet := by
    have o i := inv_nonneg.mpr (zero_le_one.trans (hl.one i))
    refine ha.jet.imp fun _ j t ht θ => (j _ ht _).comp
      (PositiveOrderJetBound.affine _ _ (fun i => by simpa using o (level i)) ?_)
    intro v hv i
    rw [keep_apply]; split
    · exact hv i
    · simpa using o (level i)
  periodic t ht i θ := by
    dsimp only [clamp]
    rw [map_add, add_right_comm, keep_axis]
    split
    · exact ha.periodic t ht i _
    · rw [add_zero]

end

variable (h : Ferry z d R) (η : Relay.Ang)
open SymbolAlgebra

def spike (a : w.Sym) := (h.write _ (locked η h.rates (z.eligible h.rates a))).choose

private lemma spike_eval (a : w.Sym) {t} (ht : t ∈ g.span) (θ) :
    R.eval (d.clip t) θ (h.spike η a) = path w r a t (clamp η θ) :=
  (h.write _ (locked η h.rates (z.eligible h.rates a))).choose_spec t ht θ

include h in
lemma ext {a b : R.A} (eq : ∀ t ∈ g.span, ∀ θ,
    R.eval (d.clip t) θ a = R.eval (d.clip t) θ b) : a = b :=
  h.base.ext fun _ => eq

/-- Locked reading of apron symbols. A ring hom by pointwise
evaluation and real-base extensionality. -/
def lock : w.Sym →+* R.A where
  toFun := h.spike η
  map_zero' := h.ext fun _ ht θ => by rw [spike_eval _ _ _ ht, map_zero]; simp [path]
  map_one' := h.ext fun _ ht θ => by rw [spike_eval _ _ _ ht, map_one]; simp [path]
  map_add' a b := h.ext fun _ ht θ => by simp only [map_add, h.spike_eval η _ ht, path, A.add_apply]
  map_mul' a b := h.ext fun _ ht θ => by simp only [map_mul, h.spike_eval η _ ht, path, A.mul_apply]

lemma eval (a : w.Sym) {t} (ht : t ∈ g.span) (θ) :
    R.eval (d.clip t) θ (h.lock η a) = path w r a t (clamp η θ) :=
  h.spike_eval η a ht θ

lemma free (a) : R.free 4 (h.lock η a) := by
  intro x θ β eq
  have keep_eq : keep 4 θ = keep 4 β := by
    funext i; rw [keep_apply, keep_apply]
    split
    · next hi => exact eq i (h.lev.symm ▸ hi)
    · rfl
  rw [← d.clip_coe x, h.eval _ _ x.prop, h.eval _ _ x.prop, clamp, clamp, keep_eq]

variable [Separated p]

/-- Commutes with angle derivative if the angle isn't clamped. -/
lemma angle {i} (hi : level i < 4) (a) :
    R.d i (h.lock η a) = h.lock η (w.daAngle i a) := by
  -- Compare ordinary emission, evaluated at the clamped angles
  have old : h.bridge.Reads (h.emit a) a := fun _ _ ht => h.eval_emit _ ht
  refine h.ext fun t ht θ => ?_
  rw [h.eval _ _ ht]
  refine Eq.trans ?_ (h.ok.angle_read old i () t ht (clamp η θ))
  have e := R.deriv_axis i (d.clip t) θ (h.lock η a) 0
  have l := R.deriv_axis i (d.clip t) (clamp η θ) (h.emit a) 0
  simp only [zero_smul, add_zero] at e l
  refine e.unique (l.congr_of_eventuallyEq (.of_forall fun x => ?_))
  dsimp only
  rw [h.eval _ _ ht, h.eval_emit _ ht, clamp, clamp, map_add, map_smul,
    keep_axis, ite_eq_left hi, add_right_comm]

/-- At q = 3 packet frequencies are unrenormalized; slot derivative
(here without carrier shift) commutes too. -/
lemma D_lock (c a) :
    (r.packet R).D₀ 3 c (h.lock η a) = h.lock η (z.s.fast 1 c a) := by
  have slots : R.slot 3 = z.s.angles 1 := by
    ext i
    rw [R.mem_slot, Score.mem_angles, z.floor.slot, h.lev, level_three]
  rw [Packet.D₀_apply, Score.fast_apply, map_sum, ← slots]
  refine Finset.sum_congr rfl fun i hi => ?_
  have k := h.lev ▸ R.mem_slot.mp hi
  rw [map_mul, h.angle η (by omega)]
  refine congrArg (· * _) (h.ext fun t ht θ => ?_)
  rw [h.eval _ _ ht, ← Realm.ve_apply, r.ve_k, cVec_apply]
  congr 1
  have e := z.wave i (clamp η θ) (z.floor.board.span ht)
  have m := r.pay i
  rw [level_three.mp k, RateParameters.scale, ite_eq_right (fun h => h.1 rfl), one_smul] at m
  exact congrFun (m.trans e.symm) c

omit [Separated p] in
lemma P_lock (plain : d.δ = fun _ _ => 1) (a) :
    R.P (h.lock η a) = h.lock η (A.prim a) := by
  refine h.ext fun t ht θ => (R.eval_P _ h.trip ht θ).trans ?_
  have sub := ordConnected_Icc.uIcc_subset d.start ht
  rw [h.eval _ _ ht, path, z.floor.world.prim a (z.site ht _), z.floor.start,
    Tube.prim, ← intervalIntegral_ofReal]
  · simp only [Trip.tube, plain, map_one, mul_one, one_mul]
    exact intervalIntegral_congr fun _ hu => h.eval η a (sub hu) θ
  · exact (z.floor.world.reg a).ni.comp (NearlyInternalOn.id.prod (.const _))
      (fun _ hu => z.site (sub hu) _)

/-! ## Two-angle pivot, applying the principal weak encounter

The locked symbols are free of faster levels. On a plain trip the
fast principal equation agrees exactly with the apron momentum
equation modulo curl-free terms; the slot stability price applies
to a pure velocity test.
-/

lemma framed : (r.packet R).Framed 4 (h.stack.N 4) :=
  h.ok.node h.paid (by decide)

omit [Separated p] in
/-- Clamping doesn't change the child frame symbols (or other
symbols already independent of faster slots). -/
lemma fixed {B A} (rd : h.bridge.ReadsM B A) (fr : R.freeM 4 B) :
    A.map (h.lock η) = B :=
  Matrix.ext fun i j => h.ext fun t ht θ => by
    rw [map_apply, h.eval _ _ ht]
    refine (rd i j () _ ht _).symm.trans (fr i j _ _ _ ?_)
    intro k hk
    simp [clamp, keep_apply, h.lev ▸ hk]

/-- Zero slot-mean gives zero projection below q.
Under lock we have commutation not necessarily with every projection
(faster angles are clamped!), but with each angle derivative in this slot;
write differences-to-mean by primitives. -/
lemma mean {a} (ha : (z.s.cell 1).avg a = 0) :
    R.cut 3 (h.lock η a) = 0 := by
  suffices R.cut 3 (h.lock η a) = R.cut 3 (h.lock η ((z.s.cell 1).avg a)) by
    rw [this, ha, map_zero, map_zero]
  refine Score.avg_induction (P := fun b => _ = R.cut 3 (h.lock η b)) ?_ rfl
  intro i hi b ih
  rw [z.floor.slot] at hi
  have e : level i = 3 := level_three.mpr hi
  rw [ih, ← sub_eq_zero, ← map_sub, ← map_sub, ← A.osc_eq,
    ← z.floor.world.da_anti, ← h.angle η (by omega), R.cut_kill]
  rw [h.lev, e]

variable (plain : d.δ = fun _ _ => 1)
include plain

/-- So lock commutes with the response operator (on this child). -/
lemma act (a) :
    (h.stack.N 4).act (h.lock η ∘ a) = h.lock η ∘ NonlinearStack.sail (z.f.F 2) a := by
  have b : (DifferentialLayer.beta (z.f.F 2)).map (h.lock η) = (h.stack.N 4).B :=
    h.fixed η (h.rdB 2) h.framed.freeB
  have f : (z.f.F 2).1.map (h.lock η) = (h.stack.N 4).F :=
    h.fixed η (h.rdF 2) h.framed.freeF
  have g : (DifferentialLayer.gram (z.f.F 2)).map (h.lock η) = (h.stack.N 4).G := by
    rw [DifferentialLayer.gram, Matrix.map_mul, Frame.G, ← f]; rfl
  have p : vec R.P (h.lock η ∘ a) = h.lock η ∘ (A.prim ∘ a) :=
    funext fun _ => h.P_lock η plain _
  funext i
  rw [Function.comp_apply, Frame.act_apply, NonlinearStack.sail, Pi.add_apply, Pi.add_apply,
    map_add, RingHom.map_mulVec, RingHom.map_mulVec, b, g, p]

variable {a b : DifferentialLayer.Vec w.Sym} {φ : w.Sym}

/-- Thus a momentum identity modulo gradients and slot-slow errors
yields a closed form as required by weak stability. -/
lemma closed
    (mom : (z.s.cell 1).Slow
      (NonlinearStack.sail (z.f.F 2) a - DifferentialLayer.grad (z.s.fast 1) φ - b)) :
    ClosedFor ((r.packet R).D₀ 3) (h.lock η ∘ b - (h.stack.N 4).act (h.lock η ∘ a)) := by
  rw [h.act η plain]
  have e i j : z.s.fast 1 i (b j - NonlinearStack.sail (z.f.F 2) a j) =
      -z.s.fast 1 i (z.s.fast 1 j φ) := by
    have k := Score.fast_slow (mom j) i
    rw [Pi.sub_apply, Pi.sub_apply, sub_right_comm, map_sub, sub_eq_zero] at k
    rw [← neg_sub, map_neg, k]
    rfl
  intro i j
  simp only [Pi.sub_apply, Function.comp_apply, ← map_sub, h.D_lock, e]
  rw [z.floor.ready.solo.ok.fast_comm]

/-- Locked pure slot test with residual b. Invoke the principal weak
encounter estimate: all times & angles, arbitrary increasing weight. -/
lemma encounter (fast : (r.packet R).b < 3)
    (zero : ∀ i, (z.s.cell 1).avg (a i) = 0)
    (div : z.s.rapidDiv 1 a = 0)
    (mom : (z.s.cell 1).Slow
      (NonlinearStack.sail (z.f.F 2) a - DifferentialLayer.grad (z.s.fast 1) φ - b))
    {v : d.tube.Weight} {M} (hb : v.Cost (h.lock η ∘ b) M) :
    v.Cost (h.lock η ∘ a) ((r.packet R).price * M) := by
  have up : 3 < R.n := by rw [h.n]; decide
  have here : (r.packet R).Here 3 := ⟨h.ready.valid, fast.le, up⟩
  refine (r.packet R).weak here.valid ⟨fast, up⟩ h.framed
    h.trip h.weak_slot v (h.lock η ∘ a) (h.lock η ∘ b)
    (fun _ => h.free η _) (fun _ => h.free η _)
    (funext fun i => h.mean η (zero i)) ?_ ?_ M hb
  · rw [here.fast fast]
    simp only [Principal.div_apply, Function.comp_apply, h.D_lock, ← map_sum]
    rw [Score.rapidDiv] at div
    rw [div, map_zero]
  · rw [here.fast fast]
    exact h.closed η plain mom

omit plain [Separated p] in
lemma norm {t} (ht : t ∈ g.span) (θ a) :
    ‖R.ve (d.tube.path t) θ (h.lock η ∘ a)‖ =
      ‖w.pathV (r.x, clamp η θ) a t‖ := by
  conv => rhs; rw [← norm_cVec]
  exact congrArg _ (funext fun _ => h.eval η _ ht θ)

include h in
/-- Prefix estimate via a weight that jumps up at the end of the test. -/
lemma through (fast : (r.packet R).b < 3)
    (zero : ∀ i, (z.s.cell 1).avg (a i) = 0)
    (div : z.s.rapidDiv 1 a = 0)
    (mom : (z.s.cell 1).Slow
      (NonlinearStack.sail (z.f.F 2) a - DifferentialLayer.grad (z.s.fast 1) φ - b))
    {t} (ht : t ∈ g.span) {M} (pos : 0 < M)
    (hb : ∀ u ∈ Icc g.start t, ∀ θ, ‖w.pathV (r.x, θ) b u‖ ≤ M) :
    ‖w.pathV (r.x, η) a t‖ ≤ exp (p.B 812.88) * M := by
  -- We want to isolate this t and angle η, with data only on [start,t].
  -- Lock to faster angles of η, then the remaining equation has a bound
  -- at all angles. Give infinity-like allowance after t.
  let B := ‖h.lock η ∘ b‖
  let v : d.tube.Weight :=
    ⟨fun u => if u ≤ t then 1 else max 1 (B / M),
      fun _ _ => by split; exact one_pos; exact lt_max_of_lt_left one_pos,
      fun x _ y _ le => by
        dsimp only; split_ifs with k _ u
        · exact le_rfl
        · exact le_max_left ..
        · exact (k (le.trans u)).elim
        · exact le_rfl⟩
  have cost : v.Cost (h.lock η ∘ b) M := by
    intro u hu θ
    change u ∈ g.span at hu
    dsimp only [v]
    split
    next le =>
      rw [mul_one, h.norm η hu]
      exact hb u ⟨hu.1, le⟩ _
    exact (R.norm_ve_le ..).trans ((div_le_iff₀' pos).mp (le_max_right ..))
  have e := h.encounter η plain fast zero div mom cost t ht η
  rw [h.norm η ht, clamp, add_sub_cancel, show v.w t = 1 from ite_eq_left le_rfl, mul_one] at e
  refine e.trans (mul_le_mul_of_nonneg_right ?_ pos.le)
  change RateParameters.cost ^ 1000000000 ≤ _
  tfast

end Ferry

/-! ## Unlocking the two-angle velocity tests -/

variable [Separated p]
variable {s : Score w 16} {f : Flight w 16} {e : Ship}

/-- With weak slot fast (dummy leaf), the pure test follows. -/
lemma Ferry.test {z : Warp g w r} {d : Trip g}
    {R : Principal.Realm g.span Index}
    (h : Ferry z d R)
    (dummy : r.route.b = 1) (plain : d.δ = fun _ _ => 1) :
    z.f.PureTest z.s probe 1 r.x g.stop := by
  intro a b φ mean div mom _ t ht M pos hb u hu η
  unfold Flight.Throughout at hb
  rw [z.floor.start] at ht hu hb
  have fast : (r.packet R).b < 3 := dummy.trans_lt (by decide)
  exact h.through η plain fast mean div mom ⟨hu.1, hu.2.trans ht.2⟩ pos
    (fun v hv => hb v ⟨hv.1, hv.2.trans hu.2⟩)

/-- Thus also the ordinary test by the Lag adapter. -/
lemma Aboard.weak (h : Aboard e g s f) : WeakKey g g.stop s f := by
  intro x hx
  obtain ⟨z, rfl, rfl⟩ := h.zero x hx
  let r : RateParameters := ⟨e, x, 0, 1⟩
  let d := h.plain (fun _ => 1) (fun _ _ => one_pos) (fun _ _ _ _ _ => le_rfl)
  obtain ⟨R, tr⟩ := d.terrain r.rates
  have ferry : Ferry z d R := ⟨tr, fun _ ne => (ne rfl).elim⟩
  refine z.floor.ready.adapter z.label z.floor.stop_mem
    (ferry.test (r.dummy rfl rfl) rfl) ?_
  rw [z.floor.slot]
  exact fun h => ((by decide : FinalInsertion.Master.slot probe ≠ 1) h).elim

/-! ## Assembly through either watch -/

/-- Truncate to a watch; we won't need properties of the new delta. -/
abbrev trim (g : Deck) (s : 𝓡) (Δ : Relay.Tx → ℝ) : Deck := { g with stop := s, delta := Δ }

omit [Separated p] in
private lemma floor {e b stop} {s : Score w 16} {f}
    (h : Floor e g b stop s f) (Δ) : Floor e (trim g stop Δ) b stop s f :=
  { h with board := { h.board with } }

variable {b : ℝ}

/-- Extract the warp data and blank estimate, for either watch. -/
lemma aboard {w₀ : World Index} {s₀ : Score w₀ 16} {f₀ turn}
    (rg : Range e g b) (round : Round e g turn f₀)
    (paint : Paint g b f₀)
    {t} (ht : t ∈ g.span)
    {s : Score w 16} {f} (h : Cast e g b t s₀ f₀ s f)
    (Δ) : Aboard e (trim g t Δ) s f := by
  have sub : (trim g t Δ).span ⊆ g.span := Icc_subset_Icc_right ht.2
  refine ⟨⟨le_rfl, ht.1⟩, fun _ hu => rg.short_span (sub hu), ?_, ?_⟩
  · intro x hx
    refine ⟨hx.2, fun u hu θ => ?_⟩
    have m : (u, x, θ) ∈ g.labels b := ⟨g.span_subset_sea b (sub hu), hx.1, trivial⟩
    obtain ⟨a, c, d⟩ := paint.off u (sub hu) x hx θ
    rw [Real.exp_neg] at d
    refine ⟨rg.det _ m, a, ?_, c, d⟩
    let q := (u, x, θ)
    change (g.B q)ᵀ = -g.B q
    have skew : g.B q = crossHat (e.flux q.2) := Matrix.mulVec_injective <| funext fun _ => by
      rw [rg.flux q m, crossHat_mulVec, cross_anticomm]
    rw [skew, transpose_crossHat]
  · intro x hx m int mode ξ ne
    have label := h.lanes hx
    refine ⟨⟨s, f, b, g.stop, turn, panel f₀ x, ?_, hx, ht.2, h.loc hx,
      floor h.floor Δ, h.ready.center, round x hx,
      fun n θ => (h.F (x, θ) hx n).symm.mono h.board.span,
      fun n θ => (h.B (x, θ) hx n).symm.mono h.board.span,
      fun u hu => paint.near u (sub hu) x hx⟩, rfl, rfl⟩
    exact ⟨rg.reed, rg.radius x label, rg.toYard.normal (Phrase.works rg.reed) hx,
      int, mode, ne⟩

/-- The package for either watch. Here we combine pointwise
stability, packet testing and Shannon, for rough. -/
lemma Aboard.underWay [NearlyInternal.ColKernelTheory] [Master.Law] {b}
    (h : Aboard e g s f)
    (rg : Range e g b) (link : Tests.Linked e g) (full : g.full b) :
    UnderWay g b s f where
  solo := h.solo
  weak := h.weak
  rough vc low _ hh :=
    Shannon.Restore.rough rg full (Tests.tails rg link fun _ hx => h.std hx) vc low hh

end Sound

public theorem rr [NearlyInternal.ColKernelTheory] :
    WStep (Master.Law) (: RRTheory) := by
  filter_upwards [eventually_isSeparated] with p sep
  intro sc master
  constructor
  intro w e g turn s f ready round b pose paint
  have mem : e.early ∈ g.span := ⟨ready.start.le, ready.early⟩
  have last : g.stop ∈ g.span := ⟨mem.1.trans mem.2, le_rfl⟩
  have rg := Range.make ready round pose paint
  constructor
  · intro _ _ _ cast
    have h := Sound.aboard rg round paint last cast g.delta
    refine ⟨h.underWay rg (Tests.linked ready.toGrows) cast.board.full, ?_⟩
    -- For high similarly. This one doesn't need low reads
    -- (instead of estimating just a tail, we have all slices).
    have t := Tests.tested ready rg fun _ hx => h.high hx
    exact fun _ => Shannon.Restore.Hear.high ready.toYard t
  · intro _ _ _ cast
    have h := Sound.aboard rg round paint mem cast (fun _ => 1)
    exact h.underWay (rg.skim mem) (Tests.linked_skim ready.toGrows) cast.board.full

end PressureFeedback.Vertical

end

end OAI.MathematicalPhysics.NavierStokes

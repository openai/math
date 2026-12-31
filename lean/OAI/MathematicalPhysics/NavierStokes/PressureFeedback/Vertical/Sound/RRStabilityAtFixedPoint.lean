module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Vertical.Sound.Freeze
public import OAI.Analysis.AsymptoticField.JetScale
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Vertical.Sound.Proof
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ShearAmplifier.Cell.Amplification.PrioriEstimates

/-! # RR stability at a fixed point; the strong encounters

It remains to analyze a strong **leaf** encounter, on the given fiber.
See Ray and Freeze for the packet setup. We must supply either the
one-dimensional ticket or (in addition to criteria like early-time
or planar, handled in Freeze) shift dominance (`Fiber.Large`) or
precise tilt control and gauging (`Fiber.Moderate`).

This file:

* Spark (for moderate shifts): exponentiating the gauge phase.
* Preliminaries towards Moderate and Large for such a normalized
  pitch.
* The tilt estimates themselves, in two cases: clocked, or final
  focused. These finish except in one case, where we're covered by
  ticket.
* Putting it together: (1) RR certificate at this ray and for
  the given discount and weight; hence `Loaded`, so Trip hands
  us stability; (2) applying this for the desired modes and
  weights (`Standard`, `Large` in Sound).

In particular, the remaining tilt tests are only geometric:
dominance or tilt **after frame transport**. We don't need additional
inputs on e.g. velocities or phase price. See Principal.Criteria
for background and reductions.

## Igniting the gauge

Writing the oscillation requires room in the symbol algebra.
All panel frames on our watch are symbols at ordinary rates. For the
purely vertical moderate shifts of interest here, the gauge
phase (a scaled ramp of relative frame) thus admits ordinary-rate
jet bounds. Interpolate at any fixed time, narrow the jet to
elevated rates, and use independence of the faster angles, where
rates need not be elevated. Here "ordinary" is relative: `cap 800`
already suffices to control every inherited apron rate.
-/

open OAI.Analysis AsymptoticField.PlanarIsometry
open AsymptoticField.SeparatedParameters
open scoped NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.Vertical.Sound

open AsymptoticField Set PressureFeedback FinalInsertion Master Relay Wrapper Principal Matrix
open Real (exp)
open scoped FastCol Matrix Matrix.Norms.Elementwise Principal.Fast ShearAmplifier.Estimates
open NonlinearStack

variable [Scale] [p : Params]
variable {g : Deck} {w : World Index} {r : RateParameters}

section

variable {z : Warp g w r} {d : Trip g} {R : Realm g.span Relay.Index}

/-- Keep only coordinates below a given level. -/
def keep (q : ℕ) : Relay.Ang →L[𝓡] Relay.Ang :=
  .pi fun i => if level i < q then .proj i else 0

omit [Params] in
lemma keep_apply (q θ i) : keep q θ i = if level i < q then θ i else 0 := by
  simp only [keep, ContinuousLinearMap.pi_apply]
  split <;> rfl

namespace RateParameters.Warm

lemma rate (w : r.Warm) {q} (hq : q ≤ r.route.b) :
    r.rate q = ShearAmplifier.cap 811.85 := by
  have : r.Widen q := hq.lt_or_eq.elim Or.inl (fun eq => .inr ⟨eq, w⟩)
  rw [RateParameters.rate, ite_eq_left this]

lemma ρ [Separated p] (w : r.Warm) : ‖r.ρ‖ ≤ ShearAmplifier.cap 801 :=
  w.low.trans (RateParameters.threshold_cost _)

end RateParameters.Warm

lemma RateParameters.vertical_ve (mode : r.m = 0) (x θ) :
    R.ve x θ ((r.packet R).ξ (r.packet R).b) = (r.ρ : 𝓒) • up := by
  refine ((r.ve_xi R ..).trans (congrArg cVec (r.vertical mode))).trans ?_
  rw [map_smulₛₗ, up_asymptoticUnitVec]

/-- At a strong encounter we will have one angle in the leaf,
with normalized wave vector. -/
structure RateParameters.Normal (r : RateParameters) (j : Fin 17) : Prop where
  leaf : r.route.b = j.val + 2
  single : j ≠ 1
  one : r.k (lead j) 2 = 1

namespace Ferry

variable [Separated p]
variable (h : Ferry z d R)

section

/-- Cost in all angles at ordinary rates (throughout, with
no time-derivative cost). -/
private def Kindles (a : R.A) (B : ℝ) :=
  ∀ x θ, JetBound {v | ‖v‖ ≤ (ShearAmplifier.cap 800)⁻¹} (fun β => R.eval x β a) θ B

/-- For symbols coming from the apron, interpolate to get
ordinary rate jet bounds with cost only their amplitude. -/
private lemma kindles {a : R.A} {b : w.Sym} (read : h.bridge.Reads a b)
    {B : ℝ} (bound : ∀ x θ, ‖R.eval x θ a‖ ≤ B) :
    Kindles a B := by
  have l : Rates (fun _ => ShearAmplifier.cap 800) := by
    refine ⟨fun _ => ?_, fun i => ?_⟩
    · tfast
    · unfold Deck.angleRate; split <;> tfast
  obtain ⟨C, j⟩ := (z.eligible l b).jet
  intro x θ
  refine (R.regular_eval x a).interp isOpen_univ Subset.rfl
    (JetThick.step fun _ _ _ _ _ _ => trivial)
    (B := C) ?_ (fun β _ => bound x β) θ trivial
  rw [← d.clip_coe x]
  intro β _
  exact ((j _ x.prop β).mono_set (fun v hv i => (norm_le_pi_norm v i).trans hv)).congr
    (.of_forall fun _ => read () _ x.prop _)

/-- Frame change entry is priced using the stronger panel budget
(not the packet's ceiling cost, which might be too expensive for
ignition: we'd need to widen rates beyond that ceiling). -/
private lemma boundH (q x θ) :
    ‖R.eval x θ (h.stack.H q 2 2)‖ ≤ ShearAmplifier.cap 811.81 := by
  have low n : ‖R.me x θ (h.bridge.F n)‖ ≤ ShearAmplifier.cap 811.8 := by
    rw [h.frameF, norm_cMat]
    exact (z.check.cost _ _ _ (z.extend x.prop)).1
  rw [← Realm.me_apply]
  refine (norm_entry_le_entrywise_sup_norm _).trans ?_
  change ‖R.me x θ (h.bridge.leap _ _ - 1)‖ ≤ _
  rw [map_sub, map_one, PhaseCrossingData.leap, map_mul, Realm.me_adjugate]
  trop [low (index 16 q), low (index 16 (q + 1)),
    norm_adjugate_le (R.me x θ (h.bridge.F (index 16 q)))]

variable (wide : r.Warm)

include wide in
/-- The input to the phase ramp is a relative frame change entry
scaled by −ρ here, so has a favorable bound at ordinary rates. -/
private lemma input {j : Fin 17} (eq : (r.packet R).b = j.val + 2) :
    Kindles (factor (r.packet R) * h.stack.H (r.packet R).b 2 2) (ShearAmplifier.cap 811.82) := by
  rw [eq]
  have k := h.kindles (h.ok.readH j 2 2) (h.boundH _)
  intro x θ
  have e β : R.eval x β (factor (r.packet R)) = -(r.ρ : 𝓒) := by
    rw [factor, map_neg, ← Realm.ve_apply, RateParameters.vertical_ve wide.probe]
    simp [up]
  simp only [map_mul, e]
  exact ((JetBound.const _).mul (k x θ)).mono (by trop [wide.ρ])

omit [Separated p] in
/-- Ramping preserves it. -/
private lemma ramp {i} {a b : R.A} (hb : Saw i a b) {B} (ha : Kindles a B) :
    Kindles b B := by
  intro x θ
  simp only [hb.eval]
  have n : 0 ≤ B := (ha x θ).nonneg
  refine (JetBound.ci ?_ isOpen_univ trivial (A := B) ?_).mono (by simp)
  · exact RegularOn.id.snd.smul ((R.regular_eval x a).comp
      (RegularOn.id.fst.add (RegularOn.id.snd.smul (.const _))) (mapsTo_univ ..))
  · intro t ht
    have j := (ha x _).comp (PositiveOrderJetBound.affine (x := θ) (.id ..) (t • axis i)
      (by simp [ShearAmplifier.cap, Real.exp_nonneg]) (fun _ => id))
    exact ((JetBound.const t).smul j).mono
      (mul_le_of_le_one_left n (by simpa using dc_norm_step ht))

include wide h

/-- The exponential needn't have ordinary rates. But it has
the widened ones. We use also that the input ignores faster
angles. -/
private lemma torch {a : R.A} (free : R.free (r.route.b + 1) a)
    (ha : Kindles a (ShearAmplifier.cap 811.82)) (x θ) :
    JetBound (Principal.dirs level r.rate)
      (fun β => AsymptoticField.wave (cre (R.eval x β a))) θ 1 := by
  let rad := (ShearAmplifier.cap 811.85)⁻¹
  have pos : 0 < rad := by unfold rad; tfast
  -- Narrow the phase jet so all positive-order derivatives are small;
  -- then exponentiate (on the real line).
  have narrow β :=
    (cjet_wave _).comp ((ha x β).cre.map.narrow pos (by unfold rad; tfast) (by unfold rad; tfast))
  -- Widened rates only apply through the leaf; so map all other
  -- coordinates to zero. This lands in the narrow jet box.
  let L := keep (r.route.b + 1)
  have map : MapsTo L (Principal.dirs level r.rate) {v | ‖v‖ ≤ rad} := by
    intro v hv
    refine (pi_norm_le_iff_of_nonneg pos.le).mpr fun i => ?_
    rw [keep_apply]
    split
    · exact (hv i).trans_eq (by rw [wide.rate (by omega)])
    · simpa using pos.le
  refine ((narrow _).comp (PositiveOrderJetBound.affine L 0 (by simpa using pos.le) map)).congr ?_
  refine .of_forall fun β => ?_
  dsimp only
  rw [add_zero, free x β (L β)]
  intro i hi
  rw [keep_apply, ite_eq_left (h.lev ▸ hi)]

/-- Thus the exponential can be written into the algebra. -/
private lemma spark {a : R.A} (free : R.free (r.route.b + 1) a)
    (ha : Kindles a (ShearAmplifier.cap 811.82)) :
    ∃ b, h.base.Spark a b := by
  have e : Eligible g r.rate (fun t β => AsymptoticField.wave (cre (R.eval (d.clip t) β a))) := by
    refine ⟨(h.base.ni () _ (Realm.eval_mem a)).cre.wave,
      fun t _ => (R.regular_eval _ a).cre.wave, ⟨1, fun _ _ => h.torch wide free ha _⟩, ?_⟩
    intro t _ i β
    exact congrArg _ (congrArg _ (R.periodic _ (Realm.eval_mem a) _ i β))
  obtain ⟨b, hb⟩ := h.write _ e
  refine ⟨b, Realm.norm_le zero_le_one (fun x θ => ?_), fun _ => hb⟩
  rw [← d.clip_coe x, hb _ x.prop, norm_wave]

/-- So in warm conditions the phase and phase rate do give a
principal gauge `(U,V,α)`, with log derivative α given by i
times phase rate. -/
lemma ignite {j : Fin 17} (eq : (r.packet R).b = j.val + 2) {i φ ψ}
    (tone : Tone h.base (r.packet R) h.stack i φ ψ) :
    ∃ g : Principal.Gauge (r.packet R) h.stack, g.α = cI • ψ := by
  have fr := tone.phase.free
  rw [tone.slot] at fr
  have k := ramp tone.phase (h.input wide eq)
  obtain ⟨_, u⟩ := h.spark wide fr k
  have neg : Kindles (-φ)
    (ShearAmplifier.cap 811.82) := by intro x θ; simp only [map_neg]; exact (k x θ).neg
  obtain ⟨_, v⟩ := h.spark wide (by simpa using! Realm.free_zero.sub fr) neg
  exact tone.gauge u v

end

/-! ## Normalized single-angle slot. Passing to the moderate criterion -/

section

/-- Child node of leaf. -/
abbrev child := h.stack.N ((r.packet R).b + 1)

/-- Effective slope, for such a normalized leaf. -/
abbrev knot (_h : Ferry z d R) (j : Fin 17) := cVec (r.k (lead j))

include h in
omit [Separated p] in
lemma trip : d.tube ∈ R.tubes := by rw [h.tube]; rfl

lemma layer : (r.packet R).Layer h.stack (r.packet R).b :=
  h.stage.layer ⟨le_rfl, h.ready.valid.b_lt⟩

variable {j : Fin 17} (n : r.Normal j)
include n

/-- The normalized leaf is pitched *even on weak fibers*. -/
lemma pitch (f : h.Leaf) : Principal.Pitch f h.stack (lead j) (h.knot j) :=
  h.ok.pitch n.leaf (h.line f n.leaf n.single) n.one
    (fun _ _ => h.lead_mask n.single _)

lemma sight (f : h.Leaf) :
    Sight f h.stack (lead j) (h.knot j) z.late RateParameters.wind :=
  ⟨h.layer, h.pitch n f, by tfast, h.breeze f _, h.breeze f _⟩

variable (wide : r.Warm)
include wide

/-- If also warm: purely vertical moderate shift. Thus our
whole packet (which may include weak fibers) is `Tunable`, so
there will be a single phase and phase rate, globally across fibers. -/
lemma tune : Tunable h.base (r.packet R) h.stack (lead j) := by
  refine h.ok.tunable n.leaf (h.alone n.single) h.layer (fun _ => r.ρ)
    (RateParameters.vertical_ve wide.probe) (fun _ _ => rfl) ?_ ?_
  · intro _
    change _ ≤ RateParameters.cost
    trop [wide.ρ]
  · intro T hT
    rw [h.tube] at hT
    have : T = d.tube := hT
    subst T
    exact fun f => ⟨_, h.pitch n f⟩

/-- Which means we only need, on the *one fiber*, geometric
tilt control (`See`) with a suitable approximation factor η.
Then the packet-global gauge (thanks to ignition) is favorable
on this fiber, winning the moderate criterion. -/
lemma moderate (f : h.Leaf) {η : 𝓒} (le : ‖η‖ ≤ ‖(r.ρ : 𝓒)‖)
    (see : See f h.stack (h.knot j) z.late RateParameters.wind η) :
    ∃ g : Principal.Gauge (r.packet R) h.stack, f.Moderate g z.late RateParameters.wind := by
  obtain ⟨_, _, tone⟩ := (h.tune n wide).tone
  obtain ⟨_, g⟩ := h.ignite wide n.leaf tone
  have ok : ‖η‖ ≤ RateParameters.cost := by trop [le, wide.ρ]
  exact ⟨_, tone.moderate h.trip (h.sight n f) (h.planar f) ok see g⟩

omit n wide

/-- Strong encounter (no specialized ticket). -/
abbrev Strong (f : h.Leaf) :=
  f.Large h.child z.late RateParameters.wind ∨
  ∃ g : Principal.Gauge (r.packet R) h.stack, f.Moderate g z.late RateParameters.wind

include h in
/-- Outside moderate shifts we're not using the gauge, so the rates
chosen have room for dominance. -/
lemma rate_large (large : RateParameters.threshold r.route.b < ‖r.ρ‖) :
    RateParameters.wind ^ 100 * R.rate (r.packet R).b ≤ ‖(r.ρ : 𝓒)‖ := by
  rw [h.rate]
  simpa using! r.rate_large large

end

variable (f : h.Leaf)

/-! ## Leaf tilt estimates

### Clocked

In Clocked geometry: not final so probe mode zero; normalized slope,
almost vertical; column anisotropy control. Split on normalized shift
size: by the column lemmas in Principal.Criteria the transported shift
is either dominant at child or very near a multiple of the transported
slope at parent (see there: wedge projection incurs no height loss;
submotion allows one fixed multiple). In the latter regime we have
room for the gauge. Note clocked need hold on just this fiber.
-/

section Clocked

variable {j : Fin 17} (eq : r.route.b = j.val + 2)
  (c : z.P.Clocked j z.hot f.center r.slope)
include eq c

lemma columns {a} (adj : index 16 a ∈ ({j.castSucc, j.succ} : Set _))
    {t} (ht : t ∈ g.span ∩ z.late) {θ} (he : θ ∈ f.circle) :
    Columns (f.me t θ (h.stack.N a).F) (f.me t θ (h.stack.N a).C)
      RateParameters.wind (exp (Expo.κ * 0.9)) := by
  rw [on_tube f, h.nodeF a ht.1, h.nodeC a ht.1]
  obtain ⟨short, low, high⟩ := c.columns _ adj _ (h.circle f eq he) _ (z.heat ht)
  exact columns_real (fun i hi => (short i hi).trans (by tfast)) high (by tfast) (by trop [low])

lemma clocked : h.Strong f := by
  obtain ⟨one, near⟩ := z.issue.clocked c
  let n : r.Normal j := ⟨eq, c.single.1, one⟩
  have s := h.sight n f
  have ne : r.route.b ≠ 18 := by have := c.single.2; omega
  have mode : r.m = 0 := not_ne_iff.mp (mt z.issue.terminal ne)
  have xi : f.xi = (r.ρ : 𝓒) • up := RateParameters.vertical_ve mode _ _
  have tilt : ‖h.knot j - up‖ ≤ ‖ShearAmplifier.α‖ := by
    rwa [← up_asymptoticUnitVec, knot, ← map_sub, norm_cVec]
  have close : RateParameters.wind ^ 2 * exp (Expo.κ * 0.9) * ‖h.knot j - up‖ < 1 := by trop [tilt]
  have b : (r.packet R).b = _ := eq
  rcases lt_or_ge (RateParameters.threshold r.route.b) ‖r.ρ‖ with high | low
  · exact .inl (s.large_columns xi close (h.plan f _) (h.rate_large high)
      fun _ ht _ he => h.columns f eq c (by rw [b, index_next]; simp) ht he)
  · have wide : r.Warm := ⟨by have := c.single.1; omega, mode, low⟩
    rw [RateParameters.threshold, ite_eq_right ne] at low
    obtain ⟨_, le, see⟩ := s.see_columns xi close
      (fun t ht => h.columns f eq c (by rw [b, index_prev]; simp) ht f.mem)
      (by trop [low, tilt])
    exact .inr (h.moderate n wide f le see)

end Clocked

/-! ### Focused

In focused geometry: final shear with its own row bounds.
Write shift as ρ times slope plus horizontal error. Through either
adjacent node (late), the transported error is bounded relative
to transported slope by a cost for the probe mode plus an inexpensive
fraction of ‖ρ‖.
Thus

* When ρ large it dominates the probe cost, so through child
  we have shift dominance (large-shift criterion).
* When ρ moderate and probe mode zero we get small transported
  error through parent; use ρ itself as approximation factor.
* When ρ moderate but probe mode nonzero **neither** estimate
  is needed: we'll have ticket.
-/

section Focused

variable (eq : (r.packet R).b = 18)
  (s : z.P.Focused z.watch r.dir (r.e.focus (r.x 2)) z.hot f.center)
include eq

omit [Separated p] in
lemma xi_last : f.xi = cVec (twist r.dir r.m r.ρ) :=
  (shift f).trans (congrArg _ (z.issue.final_shift eq))

omit eq [Separated p] in
lemma knot_last : h.knot 16 = cVec (Vertical.wave r.dir) :=
  congrArg _ z.issue.last

include s

omit [Separated p] in
/-- Tilt error with any bound A paying both costs. -/
lemma error {A : ℝ} (cost : ShearAmplifier.cap 795 * ‖r.m‖ ≤ A)
    (cost' : ShearAmplifier.cap 795 * ‖r.ρ‖ ≤ A * ‖ShearAmplifier.theta‖)
    {a} (adj : index 16 a ∈ ({16, 17} : Set _))
    {t} (ht : t ∈ g.span ∩ z.late) {θ} (he : θ ∈ f.circle) :
    let C := f.me t θ (h.stack.N a).C
    ‖C *ᵥ (f.xi - (r.ρ : 𝓒) • h.knot 16)‖ ≤ ‖C *ᵥ h.knot 16‖ * A := by
  dsimp only
  rw [on_tube f, h.nodeC a ht.1, h.xi_last f eq, h.knot_last, ← map_smulₛₗ, ← map_sub,
    ← cVec_mulVec, ← cVec_mulVec, norm_cVec, norm_cVec]
  have ratio := s.rows _ adj _ (h.circle (j := 16) f eq he) _ (z.heat ht)
  have diff : twist r.dir r.m r.ρ - r.ρ • Vertical.wave r.dir =
      (r.m * ShearAmplifier.mu - r.ρ * (-ShearAmplifier.α₂)) • mk3 r.dir 0 := by
    rw [twist, Vertical.wave, ← mk3_smul, ← mk3_smul, ← mk3_sub,
      smul_smul, mul_one, sub_self, mul_zero, sub_smul]
  rw [diff, mulVec_smul, norm_smul, ShearAmplifier.mu, ShearAmplifier.α₂]
  trop [cost, cost', ratio]

/-- Either we win as in Clocked, or ticket situation. -/
lemma special : h.Strong f ∨ (r.m ≠ 0 ∧ ‖r.ρ‖ ≤ ShearAmplifier.cap 796.75) := by
  have th : RateParameters.threshold r.route.b = ShearAmplifier.cap 796.75 := ite_eq_left eq
  have n : r.Normal 16 := ⟨eq, by decide, by rw [z.issue.last]; rfl⟩
  rcases le_or_gt ‖r.ρ‖ (ShearAmplifier.cap 796.75) with low | high
  · by_cases mode : r.m = 0
    · have wide : r.Warm :=
        ⟨by rw [n.leaf]; decide, mode, th.symm ▸ low⟩
      refine .inl (.inr (h.moderate n wide f le_rfl ?_))
      intro t ht θ he
      dsimp only
      rw [div_eq_mul_inv]
      exact h.error f eq s (by rw [mode, norm_zero]; tfast) (by trop [low])
        (a := (r.packet R).b) (by rw [eq]; decide) ht he
    · exact .inr ⟨mode, low⟩
  refine .inl (.inl ((h.sight n f).large (h.plan f _) ?_))
  intro t ht θ he C
  have k := h.error f eq s (A := ‖r.ρ‖ / RateParameters.wind)
    (by trop [high, z.issue.mode]) (by trop)
    (a := (r.packet R).b + 1) (by rw [eq]; decide) ht he
  -- Cost ‖ρ‖ / wind was enough, so shift covers the full ρ
  -- multiple, winning even against angular derivative cost.
  let v := (r.ρ : 𝓒) • h.knot 16
  have id : (r.ρ : 𝓒) • (C *ᵥ h.knot 16) = C *ᵥ f.xi - C *ᵥ (f.xi - v) := by
    rw [mulVec_sub, sub_sub_cancel, ← mulVec_smul]
  have k' : ‖C *ᵥ (f.xi - v)‖ ≤ ‖C *ᵥ h.knot 16‖ * _ := k
  trop [congrArg norm id, k', high, h.rate_large (th.trans_lt high)]

end Focused

/-! ## RR certificate on a trip -/

/-- Last shear with probe, at moderate vertical shift: tuned.
With label point, all passive angles, probe angle fixed,
as a function of the final shear angle the node coefficients
are precisely those in the focus condition. And we're on a
trip admitting that ticket (including time interval, discount,
weight). -/
lemma ticket (eq : (r.packet R).b = 18)
    (s : z.P.Focused z.watch r.dir (r.e.focus (r.x 2)) z.hot f.center)
    (probe : r.m ≠ 0) (low : ‖r.ρ‖ ≤ ShearAmplifier.cap 796.75) :
    f.HasTicket d.weight h.child := by
  refine ⟨_, h.knot 16, h.line f (j := 16) eq (by decide), f.center 17, ?_⟩
  dsimp only
  rw [h.xi_last f eq, h.knot_last]
  intro a q r' φ ha hq hr hp prim div curl M bound t ht y
  have tine := h.sail s.tuned probe _ low
  refine (tine a q r' φ ha hq hr hp ?_ div ?_ M bound t ht y).trans ?_
  · intro t ht y
    rw [prim t ht y]
    simp only [Trip.tube, mul_one, IsScalarTower.algebraMap_smul]
  · intro t ht y
    have k := curl t ht y
    dsimp only [child] at k
    rw [on_tube f, h.nodeG _ ht, h.nodeB _ ht, Realm.smul_axis,
      show index 16 ((r.packet R).b + 1) = 17 by rw [eq]; rfl] at k
    exact k
  · change ShearAmplifier.cap 811.82 * M * d.w t ≤ RateParameters.cost * M * d.w t
    have nn : 0 ≤ M * d.w t := (norm_nonneg _).trans (bound t ht y)
    rw [mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_right (by tfast) nn

/-- This covers every fiber of the leaf. -/
private lemma leaf :
    f.HasTicket d.weight h.child ∨ f.Weak h.child ∨ h.Strong f := by
  have lt : (r.packet R).b < 19 := h.ready.valid.b_lt.trans_eq h.n
  rcases slot_cases (m := 16) r.route.leaf lt with one | ⟨j, eq⟩
  · exact .inr (.inl (h.dummy f one))
  rcases z.check.slots j f.center with low | clock | ⟨rfl, last⟩
  · exact .inr (.inl (h.light f eq low))
  · exact .inr (.inr (h.clocked f eq clock))
  · rcases h.special f eq last with strong | ⟨probe, low⟩
    · exact .inr (.inr strong)
    · exact .inl (h.ticket f eq last probe low)

lemma rr : (r.packet R).RR h.stack d.weight where
  leaf f := (h.leaf f).imp_right (Or.imp_right fun strong =>
    ⟨_, h.early f _, _, wind, strong⟩)
  fast _ hq f := h.fast f hq

/-- Thus loaded: all frequency/geometry inputs for Trip
on this particular ray. Nothing about apertures or geometry
remains to check. -/
lemma loaded {f : ℝ} (floor : f ≤ r.route.ν) :
    Loaded d r.e r.x r.m r.ξ f (r.chart R) h.stack where
  ready := h.ready
  cost := rfl
  floor_le := max_le floor r.carrier_freq
  shift _ _ := RateParameters.ve_constant ..
  normal i hi t θ := by rw [h.lev]; exact r.normal_k R hi t θ
  mist hq i hi mode := z.issue.mist hq i (h.lev ▸ hi) mode
  stage := h.stage
  rr := h.rr
  near _ ht θ := h.near ht θ

end Ferry
end

/-! ## Rough stability

We still have to match Tuned in the requested cases; for stability
it's enough to meet that condition on nonnegative modes. Also for
some requests we need to include points outside lanes.
-/

variable {s : Score w 16} {f : Flight w 16} {e : Ship}

/-- Ready (on this deck and cast) for tests on every lane,
all angles, all shifts. See Wire for extraction. -/
structure Aboard (e : Ship) (g : Deck) (s : Score w 16) (f : Flight w 16) : Prop where
  start : g.start ∈ g.span
  short (t) : t ∈ g.span → ‖t - g.start‖ ≤ 1
  off : ∀ x ∈ g.W \ g.lanes, Blank g x
  warp : ∀ x ∈ g.lanes, ∀ m ∈ cInt, ‖m‖ ≤ ‖ShearAmplifier.sp 1.28‖ →
    ∀ ξ, (m = 0 → ξ ≠ 0) → ∃ z : Warp g w ⟨e, x, m, ξ⟩, z.s = s ∧ z.f = f

namespace Aboard

variable (h : Aboard e g s f)

/-- Arbitrary price weight on an undiscounted trip. -/
def plain (w : 𝓡 → ℝ) (p : ∀ t ∈ g.span, 0 < w t) (m : MonotoneOn w g.span) :
    Trip g where
  δ _ _ := 1
  w := w
  start := h.start
  short := h.short
  pos := p
  mono := m
  δ_ni := NearlyInternalOn.const _
  cost _ := norm_one.le
  chain _ _ := one_mul _

/-- Discount for high modes instead of weight. -/
def steep (x : AsymptoticVector3) (m : 𝓡) (lo : 2 ≤ m) : Trip g where
  δ := discount m (e.focus (x 2))
  w _ := 1
  start := h.start
  short := h.short
  pos _ _ := one_pos
  mono _ _ _ _ _ := le_rfl
  δ_ni := (ShearAmplifier.Cell.Amplification.discount_high lo _).ni_discount
  cost le := (ShearAmplifier.Cell.Amplification.discount_high lo _).discount le
  chain l k := ((ShearAmplifier.Cell.Amplification.discount_high lo _).chain k l).symm

variable [Separated p]
variable {x : AsymptoticVector3} {m : 𝓡}
include h

/-- We have stability as soon as the trip works for tickets.
Includes a frequency floor in the stability estimate ("cost", to
measure div/curl errors; positive also permits zero-frequency
testing); allowed if nonzero probe mode, when our ray will have
high ν at any vertical frequency. -/
lemma stable (d : Trip g) (hx : x ∈ g.lanes)
    (hi : m ∈ cInt) (cap : ‖m‖ ≤ ‖ShearAmplifier.sp 1.28‖)
    {cost : ℝ} (fee : cost ≤ ShearAmplifier.cap 812) (free : m = 0 → cost = 0)
    (sail : ∀ ξ, ∀ z : Warp g w ⟨e, x, m, ξ⟩, Sail z d) :
    Stable e g x m d.δ d.w cost := by
  apply d.stability
  intro ξ pos
  obtain ⟨z, _, _⟩ := h.warp x hx m hi cap ξ (by rintro hm rfl; simp [free hm] at pos)
  let r : RateParameters := ⟨e, x, m, ξ⟩
  obtain ⟨R, tr⟩ := d.terrain r.rates
  have ferry : Ferry z d R := ⟨tr, sail ξ z⟩
  refine ⟨_, R, tr, _, _, ferry.loaded ?_⟩
  by_cases mode : m = 0
  · rw [free mode]; exact (norm_nonneg _).trans r.carrier_freq
  · exact fee.trans (RateParameters.carrier_price.trans (r.probe_freq mode))

/-- For high modes, with floor, using the discount. Conjugate
back for negative modes. -/
lemma high (hx : x ∈ g.lanes) : Large e g x := by
  intro m int lo hi
  let d := h.steep x |m| lo
  have k : |m| ∈ cInt := by rcases abs_choice m with p | p <;> simp [p, int]
  have a : |m| ≠ 0 := (zero_lt_two.trans_le lo).ne'
  have t := h.stable d hx k (norm_mono (abs_nonneg m) hi) le_rfl (fun k => (a k).elim) (by
    intro ξ z G B tune _ ρ le
    exact tune.high g.stop ⟨h.start.2, z.end_le⟩ _ k lo hi ρ le)
  rcases abs_choice m with p | p
  · exact (congrArg (Stable e g x · d.δ d.w _) p).mp t
  · have eq : -|m| = m := by rw [p, neg_neg]
    exact (congrArg (Stable e g x · d.δ d.w _) eq).mp (t.neg d)

/-- Standard natural-number modes, no frequency floor. Also
off lanes, where we have blank geometry. -/
lemma costless (d : Trip g) (hx : x ∈ g.W)
    (n : ℕ) (rise : 1 ≤ n → d.w = fun t => ‖ShearAmplifier.rise (e.focus (x 2)) t‖)
    (free : d.δ = fun _ _ => 1) :
    Stable e g x n d.δ d.w 0 := by
  by_cases lane : x ∈ g.lanes
  · refine h.stable d lane (natCast_mem _ _) (by trop) (by tfast) (fun _ => rfl) ?_
    intro ξ z G B tune probe ρ le
    have pos : 1 ≤ n := Nat.pos_of_ne_zero (by exact_mod_cast (show (n : 𝓡) ≠ 0 from probe))
    rw [free, rise pos]
    exact tune.std g.stop ⟨h.start.2, z.end_le⟩ n pos ρ le
  · exact (h.off x ⟨hx, lane⟩).stable d

/-- Therefore the standard stability as well. -/
lemma std (hx : x ∈ g.W) : Standard e g x where
  mean w p m := by
    have := h.costless (h.plain w p m) hx 0 (by simp) rfl
    rw [Nat.cast_zero] at this
    exact this
  osc m := by
    have pos t := one_pos.trans_le (ShearAmplifier.one_le_norm_rise (e.focus (x 2)) t)
    let d := h.plain _ (fun t _ => pos t) ((ShearAmplifier.monotone_norm_rise _).monotoneOn _)
    have eq : (fun t => exp (e.rise t x)) = d.w := funext fun t => Real.exp_log (pos t)
    rw [eq]
    cases m with
    | ofNat n => exact h.costless d hx n (fun _ => rfl) rfl
    | negSucc n =>
      rw [Int.cast_negSucc]
      exact (h.costless d hx (n + 1) (fun _ => rfl) rfl).neg d

end Aboard

end PressureFeedback.Vertical.Sound

end

end OAI.MathematicalPhysics.NavierStokes

module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ShearAmplifier.Cell.TunedStability

/-!
# Play the velocity response

With Ports and the geometry/prices of Tuning, synthesize the first or
higher harmonic, *including pressure*, from a given contour trajectory
(`Script`). In particular synthesize the controlled response on a live
stage; see `Scene.Live.sounding`, `fixed`, `works`. Also records
linearity.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.ShearAmplifier.Cell

open Analysis.AsymptoticField SeedResponse Set
open scoped Matrix Matrix.Norms.Elementwise FastCol
open Velocity
open scoped Estimates Prices Sharp.Rules

variable [Scale]

/-!
## Linearity at one desk

With the NI and periodicity hypotheses needed for the explicit
operators. Also records reductions at zero input.
-/

namespace Velocity
section
variable (a c : 𝓒)

lemma combine_rows (T : Row → Row)
    (add : ∀ {f g}, Loop f → Loop g → T (f + g) = T f + T g)
    (smul : ∀ {f}, Loop f → ∀ z : 𝓒, T (z • f) = z • T f)
    {f g} (lf : Loop f) (lg : Loop g) :
    T (a • f + c • g) = a • T f + c • T g := by
  rw [add, smul lf, smul lg]
  · exact (Loop.const a).mul lf
  · exact (Loop.const c).mul lg

lemma charge_smul (b : Bed) (f) : b.charge (a • f) = a • b.charge f := by
  ext y; exact smul_comm (b.edge y) a (f y)

lemma charge_linear (b : Bed) (f g) :
    b.charge (a • f + c • g) = a • b.charge f + c • b.charge g := by
  rw [← charge_smul, ← charge_smul]
  ext; exact smul_add ..

lemma amplitudes_linear (u v w z) :
    amplitudes (a * u + c * w) (a * v + c * z)
      = a • amplitudes u v + c • amplitudes w z := by
  ext <;> simp only [amplitudes, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul] <;> ring

lemma velocity_linear (l : Leg) (r v b r' v' b') :
    l.velocity (a * r + c * r') (a * v + c * v') (a • b + c • b') =
      a • l.velocity r v b + c • l.velocity r' v' b' := by
  simp only [Leg.velocity, dot_add, dot_mul, Algebra.smul_def (R := 𝓡) (A := 𝓒)]
  module

end

namespace Desk

lemma message_linear (d : Desk) (a c : 𝓒) (b h b' h' σ) :
    d.message (a • b + c • b') (a • h + c • h') σ =
      a • d.message b h σ + c • d.message b' h' σ := by
  ext
  simp only [message, M, N, Pi.add_apply, Pi.smul_apply, Prod.fst_add,
    Prod.snd_add, Prod.smul_fst, Prod.smul_snd, dot_add, dot_mul, smul_eq_mul]
  ring

namespace Valid
variable {d : Desk} (hd : d.Valid) (a c : 𝓒)
include hd

lemma res_linear {σ f g} (s : sign σ) (lf : Loop f) (lg : Loop g) :
    d.res σ (a • f + c • g) = a • d.res σ f + c • d.res σ g :=
  combine_rows a c _ (hd.law s).add (hd.law s).smul lf lg

variable {b b' : Ink} {h h' : Row} (lb : Loop b) (lb' : Loop b') (lh : Loop h) (lh' : Loop h')

section
include lb lb' lh lh'

lemma direct_linear {σ} (s : sign σ) :
    d.direct (a • b + c • b') (a • h + c • h') σ =
      a • d.direct b h σ + c • d.direct b' h' σ := by
  rw [direct, message_linear]
  exact hd.res_linear a c s (hd.message lb lh σ) (hd.message lb' lh' σ)

lemma source_linear :
    d.source (a • b + c • b') (a • h + c • h') =
      a • d.source b h + c • d.source b' h' := by
  ext
  simp only [source, hd.direct_linear a c lb lb' lh lh' (.inl rfl),
    hd.direct_linear a c lb lb' lh lh' (.inr rfl), Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    amplitudes_linear, Prod.snd_add, Prod.smul_snd, Algebra.smul_def (R := 𝓡)]
  ring

variable {f f' : Row} (lf : Loop f) (lf' : Loop f')
include lf lf'

lemma mix_linear (y) :
    d.mix (a • b + c • b') (a • h + c • h') (a • f + c • f') y =
      a • d.mix b h f y + c • d.mix b' h' f' y := by
  have P (σ) (s : sign σ) :
      d.port (a • b + c • b') (a • h + c • h') (a • f + c • f') σ =
        a • d.port b h f σ + c • d.port b' h' f' σ := by
    unfold port
    rw [hd.direct_linear a c lb lb' lh lh' s, charge_linear,
      hd.res_linear a c s (hd.charge lf) (hd.charge lf')]
    module
  rw [mix, P _ (.inl rfl), P _ (.inr rfl)]
  exact amplitudes_linear ..

/-- The reconstruction is complex linear in forcing, contour, launch and seat data. -/
lemma output_linear [Params] (g m g' m' y) :
    let z b h f g m := (d.vel b h f y, d.press b h f g m y)
    z (a • b + c • b') (a • h + c • h') (a • f + c • f')
        (a • g + c • g') (a • m + c • m') =
      a • z b h f g m + c • z b' h' f' g' m' := by
  simp only [Desk.vel, press, hd.mix_linear a c lb lb' lh lh' lf lf']
  refine Prod.ext (velocity_linear ..) ?_
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

end

lemma direct_zero {σ} (s : sign σ) : d.direct 0 0 σ = 0 := by
  simpa using hd.direct_linear 0 0 (b := 0) (b' := 0) (h := 0) (h' := 0)
    (.const _) (.const _) (.const _) (.const _) s

lemma source_zero : d.source 0 0 = 0 := by
  simpa using hd.source_linear 0 0 (b := 0) (b' := 0) (h := 0) (h' := 0)
    (.const _) (.const _) (.const _) (.const _)

end Valid
end Desk
end Velocity

lemma fundamental [Params] : (harmonic 1).j = Stage.j := by
  simp [Pitch.j, harmonic, Stage.j]

/-!
## Feeding scalar responses

The source formula produces a suitable scalar input;
pricing, through the controlled scalar response, remains
linear even when preparing a seat at the first harmonic.
-/

namespace Scene

lemma noDiv_wrap {I g} (wg : Wrap I g) : Wrap I (noDiv g) :=
  wg.prod (.const 0)

lemma noDiv_within {I g M} (w : Within I g M) : Within I (noDiv g) M :=
  fun t ht y => by simpa [noDiv] using w t ht y

lemma noDiv_bdd {I g} (w : Bdd I g) : Bdd I (noDiv g) :=
  w.imp fun _ => noDiv_within

variable {s : Scene}

lemma no_memory {b : Lag} (e : ∀ t y, (b t y).2 = 0) : s.memory b = 0 := by
  ext
  simp [memory, e, intervalIntegral_const]

lemma noDiv_memory (g) : s.memory (noDiv g) = 0 :=
  no_memory (fun _ _ => rfl)

lemma zero_memory : s.memory 0 = 0 :=
  no_memory (fun _ _ => rfl)

variable [p : Params]

namespace Ready
variable {I} (h : s.Ready I) {b b' u : Lag} {C : ℝ} {k : Pitch} {a c : 𝓒}
include h

lemma memory_wrap (w : Wrap I b) : Wrap I (s.memory b) :=
  w.snd.prim h.start h.ord

lemma memory_fee (w : Wrap I b) (cb : Within I b C) : Within I (s.memory b) C := by
  intro t ht y
  have sub := h.ord.uIcc_subset h.start ht
  exact norm_intervalIntegral_le_short ((w.snd.time y).mono sub)
    (h.short t ht _ h.start) fun u hu => by
    trop [cb u (sub hu) y]

lemma nonneg (cb : Within I b C) : 0 ≤ C :=
  (norm_nonneg _).trans (cb _ h.start 0)

lemma memory_linear (w : Wrap I b) (w' : Wrap I b') (e : EqOn u (a • b + c • b') I) :
    EqOn (s.memory u) (a • s.memory b + c • s.memory b') I := by
  intro t ht
  ext y
  have sub := h.ord.uIcc_subset h.start ht
  have n := (w.snd.time y).mono sub
  have n' := (w'.snd.time y).mono sub
  simp only [Pi.add_apply, Pi.smul_apply, memory, smul_eq_mul]
  rw [← intervalIntegral_const_mul n a, ← intervalIntegral_const_mul n' c,
    ← intervalIntegral_add ((NearlyInternalOn.const a).mul n) ((NearlyInternalOn.const c).mul n')]
  exact intervalIntegral_congr fun _ hx => by rw [e (sub hx)]; rfl

variable {f f' g : Cloth 𝓒}

lemma start_charge (wf : Wrap I f) : Loop (s.charge (f s.start)) :=
  h.loopEdge.smul (wf.loop h.start)

lemma source_wrap (hp : 0 < k.ν) (w : Wrap I b) : Wrap I (s.source k b) :=
  (h.rack_good hp).source w (h.memory_wrap w)

lemma source_zero (hp : 0 < k.ν) {t} (ht : t ∈ I) : s.source k 0 t = 0 := by
  rw [source, zero_memory]
  exact (h.desk_valid hp ht).source_zero

lemma source_linear (hp : 0 < k.ν)
    (w : Wrap I b) (w' : Wrap I b') (e : EqOn u (a • b + c • b') I) :
    EqOn (s.source k u) (a • s.source k b + c • s.source k b') I := by
  intro t ht
  rw [source, e ht, h.memory_linear w w' e ht]
  exact (h.desk_valid hp ht).source_linear a c (w.loop ht) (w'.loop ht)
    ((h.memory_wrap w).loop ht) ((h.memory_wrap w').loop ht)

variable [Separated p]

lemma seat_smul (wf : Wrap I f) (e : g s.start = a • f s.start) :
    s.seat g = a • s.seat f := by
  rw [seat, e, charge_smul]
  exact verticalLaw.smul (h.start_charge wf) a

lemma seat_zero (e : g s.start = 0) : s.seat g = 0 :=
  (h.seat_smul (a := 0) (f := 0) (.const _) (by rw [e, zero_smul])).trans (zero_smul ..)

lemma seat_linear (wf : Wrap I f) (wf' : Wrap I f')
    (e : EqOn g (a • f + c • f') I) :
    s.seat g = a • s.seat f + c • s.seat f' := by
  rw [seat, e h.start, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, charge_linear]
  exact combine_rows a c _ verticalLaw.add verticalLaw.smul
    (h.start_charge wf) (h.start_charge wf')

lemma seat_fee (wf : Wrap I f) (cf : ∀ y, ‖f s.start y‖ ≤ C) (y) :
    ‖s.seat f y‖ ≤ cap 801 * C := by
  have charge x : ‖s.charge (f s.start) x‖ ≤ cap 742 * C := by
    unfold Bed.charge
    trop [h.edge_fee x, cf x]
  exact (verticalLaw.bound (h.start_charge wf) charge y).trans (by trop [cf y])

lemma source_fee (hp : Audible k) (w : Wrap I b) (cb : Within I b C) :
    Within I (s.source k b) (startFee * C) :=
  fun t ht => (h.tariff hp ht).source_fee (cb t ht) (h.memory_fee w cb t ht)
    (w.loop ht) ((h.memory_wrap w).loop ht)

lemma source_bdd (hp : Audible k) (w : Wrap I b) (bb : Bdd I b) : Bdd I (s.source k b) := by
  obtain ⟨_, cb⟩ := bb
  exact ⟨_, h.source_fee hp w cb⟩

end Ready

/-!
## Playing one harmonic after solving for the contour

Verify all the equations of the probe reading. The momentum seat
uses the actual launch value, so tuning is included in this
verification.
-/

section
variable (s)

/-- A contour driven as needed for velocity synthesis. -/
structure Script (I : Set 𝓡) (n : ℕ) (b : Lag) (f : Cloth 𝓒) : Prop where
  ready : s.Ready I
  hn : 1 ≤ n
  ink : Wrap I b
  wrap : Wrap I f
  launch : n ≠ 1 → f s.start = 0
  eqn : ∀ t ∈ I, ∀ y, f t y = f s.start y +
    intervalIntegral s.start t (fun u => s.drive (harmonic n) f u y + s.source (harmonic n) b u y)

/-- Seat as a momentum launch, vertical. -/
def impulse (f : Cloth 𝓒) : Coast :=
  fun y => Pi.single 2 (s.seat f y)

lemma zeta {n t} : (s.desk (harmonic n) t).ζ = 0 := by
  simp [Desk.ζ, desk, harmonic]

namespace Script
variable {s} {I} {n} {b} {f} (g : s.Script I n b f)
variable {t : 𝓡}

-- Use short names for quantities throughout the verification; `g` selects the data.
abbrev d (_g : s.Script I n b f) := s.desk (harmonic n)

/-- Velocity, pressure pair. -/
abbrev z (_g : s.Script I n b f) := s.play (harmonic n) b f

abbrev a (g : s.Script I n b f) (t y : 𝓡) := (g.z t y).1

/-- Velocity memory. -/
abbrev q (g : s.Script I n b f) (t y : 𝓡) := intervalIntegral s.start t fun u => g.a u y

include g

lemma seatX (y) : (g.d t).seatX (s.impulse f) y = α₂ * s.seat f y := by
  simp [Desk.seatX, impulse, SeedResponse.dot, cVec_apply, desk, tri, Loom.mount_x]

lemma seatY (y) : (g.d t).seatY (s.impulse f) y = s.seat f y := by
  simp [Desk.seatY, impulse, SeedResponse.dot, cVec_apply, desk, tri, Loom.mount_y, asymptoticUnitVec]

lemma flat : (g.d t).Flat (s.impulse f) := by
  intro y
  simp [impulse, SeedResponse.dot, cVec_apply, desk, tri, Loom.mount_d]

lemma memory (ht : t ∈ I) : Loop (s.memory b t) :=
  (g.ready.memory_wrap g.ink).loop ht

variable [Separated p]

lemma valid (ht : t ∈ I) : (g.d t).Valid :=
  g.ready.desk_valid (harmonic_audible g.hn).pitch ht

lemma motion (ht : t ∈ I) (y) :
    SeedResponse.dot s.tri.ky (g.a t y) = s.drive (harmonic n) f t y + s.source (harmonic n) b t y :=
  (g.valid ht).motion ..

lemma contour (ht : t ∈ I) (y) :
    f t y = f s.start y + intervalIntegral s.start t (fun u => SeedResponse.dot s.tri.ky (g.a u y)) :=
  (g.eqn t ht y).trans (congrArg _ (intervalIntegral_congr fun _ hu =>
    (g.motion (g.ready.ord.uIcc_subset g.ready.start ht hu) y).symm))

lemma voice_wrap : Wrap I g.a :=
  (g.ready.rack_good (harmonic_audible g.hn).pitch).vel g.ink
    (g.ready.memory_wrap g.ink) g.wrap

lemma Y (ht : t ∈ I) (y) : (g.d t).Y (g.q t) y = f t y - f s.start y := by
  rw [g.contour ht, add_sub_cancel_left, dot_intervalIntegral _
    ((g.voice_wrap.time y).mono (g.ready.ord.uIcc_subset g.ready.start ht))]
  rfl

/-- No seed needed on higher harmonics. -/
lemma primary (ne : n ≠ 1) : s.seat f = 0 :=
  g.ready.seat_zero (g.launch ne)

private lemma seat_curl (y) : HasDerivAt (fun y => α₂ * s.seat f y)
    ((harmonic n).j * s.seat f y - s.edge y * f s.start y) y := by
  by_cases hn : n = 1
  · rw [seat, hn, fundamental]
    have m := verticalLaw.solves (g.ready.start_charge g.wrap) y
    have nz : (α₂ : 𝓒) ≠ 0 := by simpa using α₂_pos.ne'
    simpa only [mul_div_cancel₀ _ nz, Bed.charge, Algebra.smul_def, Stage.j] using
      m.const_mul (α₂ : 𝓒)
  · rw [g.primary hn, g.launch hn]
    simpa using hasDerivAt_const y (0 : 𝓒)

/-- The launch curl encodes launch displacement (current contour minus memory y-component). -/
lemma seated (ht : t ∈ I) : (g.d t).Launch (g.q t) (s.impulse f) (f t) := by
  refine ⟨g.flat, fun y => ?_⟩
  rw [Dz, zeta, zero_mul, sub_zero, funext g.seatX, g.seatY, g.Y ht, sub_sub_cancel]
  exact g.seat_curl y

lemma div_raw (ht : t ∈ I) : (g.d t).Div (g.a t) (fun y => (b t y).2) :=
  (g.valid ht).solve_div (g.ink.loop ht) (g.memory ht) (g.wrap.loop ht)

lemma div_memory (ht : t ∈ I) : (g.d t).Div (g.q t) (s.memory b t) := by
  have sub := g.ready.ord.uIcc_subset g.ready.start ht
  exact (g.d t).mem_div (g.voice_wrap.mono sub) (g.ink.snd.mono sub)
    (fun u hu => g.div_raw (t := u) (sub hu))

lemma pressure (ht : t ∈ I) :
    (g.d t).Pressure (g.q t) (s.impulse f) (fun y => (g.z t y).2)
      ((g.d t).rWave (b t) (s.memory b t) (f t)) := by
  intro y
  rw [g.seatX, g.Y ht]
  exact mul_div_cancel₀ _ (g.valid ht).j

lemma momentum (ht : t ∈ I) :
    (g.d t).Momentum (s.film.B t) (b t) (g.a t) (g.q t) (s.impulse f)
      (fun y => (g.z t y).2) :=
  (g.valid ht).solve_momentum (g.ink.loop ht) (g.memory ht) (g.wrap.loop ht)
    (g.ready.skew t) (g.div_memory ht) (g.seated ht) (g.pressure ht)

lemma beat (ht : t ∈ I) (y) :
    s.film.Beat s.start t y g.z ((b t y).1 + s.impulse f y) (b t y).2 (harmonic n).j where
  ni := (g.voice_wrap.time y).mono (g.ready.ord.uIcc_subset g.ready.start ht)
  div := by
    have h := g.div_raw ht y
    rw [Dz, zeta, zero_mul, sub_zero] at h
    exact h
  eqn := by
    obtain ⟨dy, der, eq⟩ := g.momentum ht y
    rw [Dz, zeta, zero_mul, sub_zero] at der
    exact ⟨dy, der, eq⟩

lemma play_fee (ht : t ∈ I) {C}
    (cb : ∀ y, ‖b t y‖ ≤ C)
    (cm : ∀ y, ‖s.memory b t y‖ ≤ C)
    (cf : ∀ y, ‖f t y‖ ≤ C)
    (start : ∀ y, ‖f s.start y‖ ≤ C) (y) :
    ‖g.z t y‖ ≤ startFee * C := by
  have v := g.ready.tariff (harmonic_audible g.hn) ht
  have B := g.ink.loop ht
  have M := g.memory ht
  have F := g.wrap.loop ht
  exact max_le (v.velocity_fee cb cm B M F cf y)
    (v.pressure_fee cb cm B M F cf _ _ y (start y) (g.ready.seat_fee g.wrap start y))

end Script
end

/-!
## Sounding and controlled correction

Play the controlled scalar response in positive harmonics.
Only the fundamental harmonic uses a momentum seed; it is the
plus ray seed times gain times the tuning coefficient, with minus sign.
-/

variable [Separated p]

/-- Ready scene with scalar theory for amplified modes and controlled solve. -/
structure Live (s : Scene) (I : Set 𝓡) : Prop extends ready : s.Ready I where
  primed : s.toRig.Primed I

namespace Live
variable {I} (l : s.Live I)
include l

section
variable {C : ℝ} {n : ℕ} (hn : 1 ≤ n) {b : Lag} (w : Wrap I b)
include hn w

lemma feed (bb : Bdd I b) :
    s.Played I n (s.source (harmonic n) b) :=
  l.primed.plays hn (l.source_wrap (harmonic_audible hn).pitch w)
    (l.source_bdd (harmonic_audible hn) w bb)

lemma start_contour (bb : Bdd I b) (y) :
    s.contour n b s.start y =
      -(gain * s.coeff n (s.source (harmonic n) b)) * s.mode true s.start y := by
  simpa only [contour, intervalIntegral_same, add_zero] using (l.feed hn w bb).eqn _ l.start y

lemma contour_wrap (bb : Bdd I b) : Wrap I (s.contour n b) :=
  (l.feed hn w bb).wrap

lemma feed_fee (cb : Within I b C) :
    ‖s.coeff n (s.source (harmonic n) b)‖ ≤ cap 811.82 * C ∧
    Within I (s.contour n b) (cap 811.82 * C) := by
  obtain ⟨c, f⟩ := (l.feed hn w ⟨_, cb⟩).bound (l.source_fee (harmonic_audible hn) w cb)
  have le : cap 811.72 * (startFee * C) ≤ cap 811.82 * C := by trop [l.nonneg cb]
  exact ⟨c.trans le, fun t ht y => (f t ht y).trans le⟩

variable (bb : Bdd I b)
include bb

lemma controlled : s.Script I n b (s.contour n b) := by
  refine ⟨l.ready, hn, w, l.contour_wrap hn w bb, ?_, ?_⟩
  · intro ne
    ext
    rw [l.start_contour hn w bb, Rig.coeff, ite_eq_right ne]
    simp
  · intro t ht y
    rw [l.start_contour hn w bb]
    exact (l.feed hn w bb).eqn t ht y

/-- Complex linearity on the stage (allows arbitrary differences off the stage). -/
lemma take_linear {a c : 𝓒} {b' u : Lag} (w' : Wrap I b') (bb' : Bdd I b')
    (e : EqOn u (a • b + c • b') I) :
    EqOn (s.take n u) (a • s.take n b + c • s.take n b') I := by
  have k := harmonic_audible hn
  obtain ⟨tune, ef⟩ :=
    l.primed.linear a c hn (l.source_wrap k.pitch w) (l.source_bdd k w bb)
      (l.source_wrap k.pitch w') (l.source_bdd k w' bb')
      (l.source_linear k.pitch w w' e)
  change EqOn (s.contour n u) (a • s.contour n b + c • s.contour n b') I at ef
  have wf := l.contour_wrap hn w bb
  have wf' := l.contour_wrap hn w' bb'
  have m := l.seat_linear wf wf' ef
  intro t ht
  funext y
  refine Prod.ext ?_ (Prod.ext (congrFun m y) tune)
  dsimp only [Pi.add_apply, Pi.smul_apply, take, beat, play]
  rw [e ht, l.memory_linear w w' e ht, ef ht, ef l.start, m]
  exact (l.desk_valid k.pitch ht).output_linear a c (w.loop ht) (w'.loop ht)
    ((l.memory_wrap w).loop ht) ((l.memory_wrap w').loop ht)
    (wf.loop ht) (wf'.loop ht) _ _ _ _ y

/-- Sound at any positive harmonic, including divergence forcing. -/
lemma sounding : s.Sounding I n b (s.beat n b).1 (s.beat n b).2 := by
  have c := l.controlled hn w bb
  refine ⟨fun _ ht => c.beat ht, c.primary, ?_⟩
  intro M cb
  have m := l.nonneg cb
  have le : M ≤ cap 811.82 * M := by trop [m]
  have cf := (l.feed_fee hn w cb).2
  constructor
  · intro t ht y
    exact (c.play_fee ht (fun x => (cb t ht x).trans le)
      (fun x => (l.memory_fee w cb t ht x).trans le)
      (cf t ht) (cf _ l.start) y).trans (by trop [m])
  · intro y
    exact (l.seat_fee c.wrap (cf _ l.start) y).trans (by trop [m])

end

variable {g : Source} (w : Wrap I g) (bg : Bdd I g)
include w bg

lemma tuned_seed :
    s.seat (s.contour 1 (noDiv g)) =
      (-(gain * (s.response g).coeff)) • (s.ray true).m :=
  l.seat_smul (l.primed.wrap true) (funext
    (l.start_contour le_rfl (noDiv_wrap w) (noDiv_bdd bg)))

lemma fixed :
    s.film.Sol I s.start (s.response g).z
      (fun t y => g t y - (gain * (s.response g).coeff) • Stage.launch (s.ray true) y) := by
  intro t ht y
  have k := (l.controlled le_rfl (noDiv_wrap w) (noDiv_bdd bg)).beat ht y
  rw [impulse, l.tuned_seed w bg, Pi.smul_apply, Pi.single_smul, neg_smul,
    ← sub_eq_add_neg, fundamental] at k
  exact k

/-- Controlled response for the echo problem. -/
lemma works : (s.response g).Works s.film I s.start s.duo g (cap 812.91) := by
  refine ⟨l.fixed w bg, ?_⟩
  intro D hd
  have b := noDiv_within hd
  have d := l.nonneg b
  have z := (l.sounding le_rfl (noDiv_wrap w) (noDiv_bdd bg)).price b
  refine ⟨(l.feed_fee le_rfl (noDiv_wrap w) b).1.trans (by trop [d]),
    fun t ht y => (z.1 t ht y).trans (by trop [d])⟩

end Live
end Scene

end PressureFeedback.ShearAmplifier.Cell

end

end OAI.MathematicalPhysics.NavierStokes

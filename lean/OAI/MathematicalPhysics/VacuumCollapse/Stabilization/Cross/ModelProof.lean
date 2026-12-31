module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Cross.ModelTools
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Cross.Demix
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Cross.PairProfile
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.CoreWave
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Rings
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Beam.Basic
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Cross

open scoped Names

open_stabilization_methods

open Stabilization

/-!
# Crossing model and triple test

## Reader's guide: the crossing model

This is the local geometric-optics part of the four-wave calculation,
especially the mechanism of the manuscript's `iv:Mc3` as used for the
test in `iv:Mc4`. We operate at a **fixed** background shift of order
the wavelength; taking variations in this shift, or forming differences
of responses, is not part of this module. The model computes a term
`tested` which will give the leading slot response after multiplication
of the latter by the wavelength.

**Approach difference.** We don't aim here for an outgoing stress limit
theorem. Instead of building and propagating outgoing triple solutions
then taking mean stress, we propagate an *adjoint* test beam back and
pair it against a triple **source**. So in this module there is neither
a triple solution nor any averaging over families of crossings. Even
the line integral stops at finite cutoff time (on the hyperreal scale).
The resulting test still has the crucial form: a common coefficient,
times a phase factor responding to the shift, times a sum of ray
integrals. Normalizations of these quantities are internal (including
using a cubic **source** symbol for the equation in acceleration form;
see `pitch`, `gain`, `radialY`, `radialZ`).

**Interface.** See `makeModel`. Assume the
incident beams with their geometry, shift compatibility and adjoint
availability (`Sounding`, in particular `Sweep.Prepared`). Also assumed
here are cell and operator bounds and compatibility (`Tune`,
`WaveBoard`) and, to test, adjoint-test data (`Tracks`, `Emitter`).
The slot argument later uses `Emitter` to encode, already transposed,
the differential expression coupling a single with the complementary
triple solution; `tested` uses **minus** the sum of pairings, for
reading in residual sign. Wave pairings are bilinear. Complex waves
are computational devices; physical incident fields have both them
and their conjugates (giving twice the real part).

**Proof map** (relative files in this directory):

* `ModelTools`: reduction `Off.of_diagonal` to four legs at a single
  crossing, by pasting with exact supports. Also the two error regimes:
  `Dust` (smaller than all powers of wavelength `r`) and fixed-precision
  `Leads` (bounds with subpower losses).
* `Focus`: index by signed slots (positive sign for a complex incident
  wave, negative for its conjugate); each has a phase sum
  (negative = minus conjugate phase). Prove `Sounding.focused`. Two or
  more legs give imaginary-part decay by transverse Gaussian separation;
  total all-plus phase is stationary, even its real Hessian vanishes.
  Also the mass bounds (no exact determinant calculation needed).
* `Play`: integrate localized interactions using the signed expansions.
  In particular `Plays.pair`: first field localized (dust off the event
  ball modulo period lattice), scaling it by `r²` gives an expansion;
  second field needs no scaling and uses complementary legs. In the
  pairing only all-plus and all-minus survive to leading order. Cut at
  radius `r^0.49`; estimate by moments (Taylor in the stationary term,
  nonstationary phase for the others), allowing final error `r^0.2`
  with subpower loss. Proper multi-leg slots can instead give weak
  negligibility (`faint`).
* `Sings`: conjugate away oscillatory carriers through second order,
  scaling derivatives by powers of wavelength. Then realize amplitude
  systems in periodic fields; singles from
  beam packets, pairs via local synthesis and extension
  (`Soft.realize`). Exact expansion on event ball; for pairs, periodic
  extension works because reconstructed wave is negligible at edge.
  `solve_twins` handles the local equations by off-shell inversion
  (symbol division iterated; saturation for residuals smaller than
  all powers).
* `Demix`: `interaction_plays` reassembles a scaled slot interaction
  exactly on event ball from its amplitudes, with smooth bounds there.
  `Snapshot.cubic` computes its leading triple amplitude at the event
  by plane-wave scattering (total differential degree two survives).
* This file: `Live.fill` builds singles and pairs. Support geometry
  gives localization, thus pair accuracy **globally** up to tiny
  residual and all contact estimates. For the echo:
  * `Live.back` requests the adjoint beam. Check forcing to leading
    order through `Emitter.symbol`; get `Trace` at event by transport
    (`pair_profile`), a pairing identity against Lorenz tests.
  * `Filled.test_one` uses the integral and cubic calculations
    to reduce to testing this returned profile against the cubic
    output.
  * `read_traces` sums the leading terms. The cubic output works as a
    Lorenz test. Its TT pairing with incident polarization becomes
    independent of leg by reciprocity; remove gauge pieces and factor
    out rotations (incoming phase shifts). Real waves read the real
    part; the backward integration sign combines with the minus on
    `tested`.
  * `Filled.echo`, `Filled.model`, `makeModel` put it together.
-/

set_option autoImplicit false
set_option genInjectivity false
set_option genSizeOf false

noncomputable section

open SmoothBranching
open scoped VacuumCollapse.Extensions.Matrix SmoothBranching.Ultra.Grow
open Stabilization.Branching

open Set Filter MeasureTheory
open SmoothBranching.Ultra SmoothBranching.Rig Stabilization.Branching.Rig SmoothBranching.Rig.Zoom
open SmoothBranching.Ha Stabilization.Branching.Ha SmoothBranching.EAlg Stabilization.Branching.EAlg Stabilization.Branching.EAlg.Reduced SmoothBranching.WJ Stabilization.Branching.WJ Stabilization.Beam Stabilization.Sweep
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise Stabilization.Fixed
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

local notation "G" => Ten ℝ
local notation "H" => Ten ℂ
local notation "U" => Ground (Ten ℝ)
local notation "X" => V 4

/-!
### Single and pair slot model

For one quartet, at one shift. Start with singles from the beam
construction. Fill in pair slots by solving in signed amplitudes;
we leave higher slots zero. Verify residuals, supports and all contact
estimates. This leaves for the model the adjoint beam test, which
will let us do without triple slot solutions.
-/

section

open Stabilization.Branching.Ha.Reactor SmoothBranching.Ha.Reactor Stabilization.Slots

/-- Inputs plus beams at one shift. -/
structure Gig (n : ℕ) where
  b : BackgroundE
  γ : ℕ
  P : ℝ
  base : Cell
  z : Cell
  c : Choir n
  Δ : X → Mat 4 4
  τ : Board SymIx
  A : Fin 4 → Rig.Probe.Gaussian.CField
  v : Fin 4 → U

variable {n : ℕ}

def Gig.l (g : Gig n) : Op := op g.γ g.z

variable [Zoom]

structure Live (a : Fin n) (g : Hy (Gig n)) : Prop where
  sound : Sounding g.b g.P g.c
  tune : Tune g.b g.γ g.P g.base g.z g.Δ
  wave : WaveBoard g.P g.z g.τ
  fired (i : Fin 4) :
    Fired g.b g.P g.c.stage i a (g.c.k i a) (g.c.φ i a) g.l g.Δ (g.A i) (g.v i)
  early (i : Fin 4) : Ev (∀ t x, torRadF x < 0.130 → g.v i t x = g.c.w i a t x)

/-- A system through pairs; we leave higher slots zero. -/
structure Filled (a : Fin n) (g : Hy (Gig n))
    (p : Hy (Slot → U)) (α : Hy (Slot → Amps H)) : Prop extends Live a g where
  sings (S : Slot) : Sings g.P (g.c.lens a) S (p S) (α S)
  single (i : Fin 4) [UIdx] : p {i} = g.v i
  solo_eq (i : Fin 4) [UIdx] : α {i} = solo i (g.A i)
  confined (S : Slot) : S.card = 2 → Confined g.P (g.c.lens a) (p S)
  answers (S : Slot) : S.card = 2 →
    Answers (g.c.lens a) g.l.uncurry S (demix r (g.c.lens a) g.τ α S) (α S)
  zero (S : Slot) (h₁ : S.card ≠ 1) (h₂ : S.card ≠ 2) [UIdx] : p S = 0

variable {a : Fin n} {g : Hy (Gig n)} {p : Hy (Slot → U)} {α : Hy (Slot → Amps H)}

local notation "ℓ" => g.c.lens a

namespace Live

variable (h : Live a g)
include h

theorem base (i : Fin 4) : Base g.b (g.c.stage.lane i a) :=
  h.sound.active.base i a

variable [Early]

theorem scope : Scope g.P ℓ :=
  ⟨h.sound.active.time.mono mac_subp, h.sound.active.pos, h.sound.focused a⟩

theorem snapshot : Snapshot ℓ g.l.uncurry g.τ (g.c.u g.b a) :=
  h.sound.snapshot a h.tune h.wave

theorem smooth {i : Fin 4} {B : Hy (X → H)} (hB : Decays (g.c.stage.lane i a) B) :
    SmoothBox (ℓ).y 1 B :=
  fun _ hx => hB.slow (h.base i).toTiming (h.sound.tube a i hx)

theorem lead_voice (i : Fin 4) :
    Sings g.P ℓ {i} (g.v i) (solo i (g.A i)) :=
  sings_packet (h.fired i).packet (h.smooth (h.fired i).incident.amp)

/-- Start with just singles (all that matters for the source of a pair). -/
private theorem seed (S : Slot) : ∃ (f : Hy U) (B : Hy (Amps H)),
    Sings g.P ℓ S f B ∧
    (∀ i : Fin 4, S = {i} → ∀ [UIdx], f = g.v i ∧ B = solo i (g.A i)) ∧
    (S.card ≠ 1 → ∀ [UIdx], f = 0) := by
  by_cases hS : S.card = 1
  · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hS
    refine ⟨_, _, h.lead_voice i, ?_, fun h' => (h' hS).elim⟩
    intro j he _
    obtain rfl := Finset.singleton_inj.mp he
    exact ⟨rfl, rfl⟩
  · refine ⟨0, 0, .zero, ?_, fun _ _ => rfl⟩
    rintro i rfl
    exact (hS (Finset.card_singleton _)).elim

theorem fill : ∃ p α, Filled a g p α := by
  choose v A hs using h.seed
  let src : Hy (Slot → Amps H) := demix r ℓ g.τ (fun S => A S)
  have step (S : Slot) (he : S.card = 2) : ∃ (f : Hy U) (B : Hy (Amps H)),
      Sings g.P ℓ S f B ∧ Confined g.P ℓ f ∧ Answers ℓ g.l.uncurry S (src S) B := by
    have hf : Soft ℓ S (src S) :=
      demix_soft h.scope.focused h.wave.toMildBoard (fun R => (hs R).1.toSoft) S
    obtain ⟨B, hB⟩ := solve_twins (Finset.card_pos.mp (by omega)) hf (h.snapshot.off he)
    obtain ⟨f, hf, hc⟩ := hB.realize h.scope he.ge
    exact ⟨f, B, hf, hc, hB⟩
  choose! w B hp using step
  let p : Hy (Slot → U) := fun S => if S.card = 2 then w S else v S
  let α : Hy (Slot → Amps H) := fun S => if S.card = 2 then B S else A S
  refine ⟨p, α, h, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro S
    by_cases he : S.card = 2
    · simpa only [p, α, ite_eq_left he] using (hp S he).1
    · simpa only [p, α, ite_eq_right he] using (hs S).1
  · intro i _
    simpa [p] using ((hs {i}).2.1 i rfl).1
  · intro i _
    simpa [α] using ((hs {i}).2.1 i rfl).2
  · intro S he
    simpa only [p, ite_eq_left he] using (hp S he).2.1
  · intro S he
    have e [UIdx] : demix r ℓ g.τ α S = src S := by
      refine demix_congr _ _ _ fun R _ hR => ite_eq_right ?_
      exact ((Finset.card_lt_card hR).trans_eq he).ne
    simp only [e]
    simpa only [α, ite_eq_left he] using (hp S he).2.2
  · intro S h₁ h₂ _
    simpa only [p, ite_eq_right h₂] using (hs S).2.2 h₁

/-- Residual shifts are tiny globally. Away from the physical region
the residual itself need not be tiny, but there is exact early agreement. -/
theorem residual (i : Fin 4) :
    Tiny g.P (LC.run g.l (g.v i) - LC.run (op g.γ g.base) (g.c.w i a)) := by
  have hs := h.sound.prepared i a
  have hf := h.fired i
  refine Tiny.of_fast ((run_fast h.tune.drift.op.fast hf.packet.faint.fast).sub
    (run_fast h.tune.before.mild_lc.fast hs.faint.fast)) fun x => ?_
  change Dust ((LC.run g.l (g.v i)).uncurry x - (LC.run (op g.γ g.base) (g.c.w i a)).uncurry x)
  by_cases hx : Ev (0.1275 ≤ torRadF (sp x))
  · apply Dust.add (hf.residual hx).tiny_val
    refine Dust.neg (Dust.congr (hs.residual hx).tiny_val ?_)
    filter_upwards [h.tune.frozen] with _ he
    change (LC.run (Ground.curry g.b.L) _).uncurry x = _
    rw [← he, Ground.curry_uncurry]
  · refine Dust.zero.congr ?_
    filter_upwards [ev_not.mpr hx, h.tune.frozen, h.tune.early, h.early i,
      hs.hard, h.sound.active.arranged] with _ hx hbase he hv hw ha
    symm
    apply sub_eq_zero.mpr
    have hu : torRadF (sp x) < 0.130 :=
      (lt_of_not_ge hx).trans (by norm_num)
    have hjet : (g.v i).uncurry =ᶠ[𝓝 x] (g.c.w i a).uncurry :=
      (((continuous_torRadF.comp continuous_sp).tendsto x).eventually
        (eventually_lt_nhds hu)).mono fun y hy => hv _ _ hy
    rw [run_at, run_at, j2_congr hjet, hbase]
    by_cases hard : x ∈ g.c.stage.hard i a
    · rw [← he x (ha.hard _ _ _ hard) hu]
      rfl
    · rw [j2_congr (hw _ hard), Stab.Laser.j2_zero, map_zero, map_zero]

end Live

omit [Zoom] in
private theorem near_mono {P v v' : ℝ} {x y : X} (h : Sweep.Near P y v x) (h' : v ≤ v') :
    Sweep.Near P y v' x := by
  obtain ⟨n, k, h⟩ := h
  exact ⟨n, k, h.trans_le h'⟩

namespace Filled

variable [Early] (h : Filled a g p α)
include h

theorem hard (S : Slot) (i : Fin 4) (hi : i ∈ S) :
    Ev (∀ x ∉ g.c.stage.hard i a, (p S).uncurry =ᶠ[𝓝 x] 0) := by
  by_cases h₁ : S.card = 1
  · obtain ⟨j, rfl⟩ := Finset.card_eq_one.mp h₁
    obtain rfl := Finset.mem_singleton.mp hi
    simpa only [h.single] using (h.fired i).packet.hard
  by_cases h₂ : S.card = 2
  · filter_upwards [(h.confined S h₂).hard, h.sound.active.arranged, margin]
      with _ hs ha hw x hx
    exact hs x fun hn => hx (ha.near _ _ _ (near_mono hn hw.le))
  · refine .of_forall fun _ _ => ?_
    rw [h.zero S h₁ h₂]
    exact .refl ..

theorem safe (S : Slot) :
    Ev (∀ t, g.z.shop.Safe t ((p S - one (g.c.waves (fun _ => a)) S) t)) := by
  by_cases h₁ : S.card = 1
  · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp h₁
    filter_upwards [h.early i, h.tune.inner] with _ he hm t x hx
    rw [hm] at hx
    rw [Pi.sub_apply, Pi.sub_apply, sub_eq_zero, h.single, he t x hx]
    simp [one, Choir.waves, -Finset.sum_apply]
  have ho [UIdx] : one (g.c.waves (fun _ => a)) S = 0 :=
    Finset.sum_eq_zero fun i _ => ite_eq_right fun he => h₁ (by rw [he, Finset.card_singleton])
  simp only [ho, sub_zero]
  by_cases h₂ : S.card = 2
  · obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp h₂.ge
    filter_upwards [h.hard S i hi, h.hard S j hj, h.tune.inner, h.sound.active.arranged]
      with _ hi hj hm ha t x hx
    rw [hm] at hx
    rw [← Ground.uncurry_tx (p S)]
    by_cases hf : tx t x ∈ g.c.stage.hard i a
    · refine (hj _ fun hf' => ?_).eq_of_nhds
      have hb := (ha.clash hij hf hf').2
      rw [sp_tx] at hb
      exact lt_asymm hb ((show torRadF x < _ from hx).trans (by norm_num))
    · exact (hi _ hf).eq_of_nhds
  · refine .of_forall fun t x _ => ?_
    rw [h.zero S h₁ h₂]
    rfl

omit [Zoom.Early] in
/-- If we are away from the crossing, and away from the thin core of
a beam, all slot waves involving that beam are quiet. -/
theorem drop (S : Slot) {i : Fin 4} (hi : i ∈ S) {x : Hy X}
    (hx : Ev (¬Sweep.Near g.P (ℓ).y (width r) x))
    (ho : Ev (x ∉ g.c.stage.core i a)) :
    NullJet (p S).uncurry x := by
  by_cases h₁ : S.card = 1
  · obtain ⟨j, rfl⟩ := Finset.card_eq_one.mp h₁
    obtain rfl := Finset.mem_singleton.mp hi
    simp only [h.single]
    exact (h.fired i).packet.core ho
  by_cases h₂ : S.card = 2
  · exact (h.confined S h₂).quiet hx
  · refine NullJet.of_zero (.of_forall ?_)
    intro _
    rw [h.zero S h₁ h₂]
    exact .refl ..

section
variable {J : Type} [Fintype J] {τ : Hy (Board J)}

theorem localized (hw : MildBoard g.P τ) {S : Slot} (hS : 2 ≤ S.card) :
    Localized g.P ℓ (interaction τ p S) := by
  intro x hx
  suffices ∃ i ∈ S, Ev (x ∉ g.c.stage.core i a) by
    obtain ⟨i, hi, ho⟩ := this
    exact interaction_dust hw (fun R => (h.sings R).fast) hi
      fun R hi _ => jet_dust (h.drop R hi hx ho)
  obtain ⟨i, hi, j, hj, hn⟩ := Finset.one_lt_card.mp hS
  by_cases ho : Ev (x ∈ g.c.stage.core i a)
  · refine ⟨j, hj, ?_⟩
    filter_upwards [hx, h.sound.active.arranged, ho, r_pos, r_lt] with _ hx ha ho hp hl hj
    exact hx (near_mono (ha.focus hn ho hj) (Real.rpow_le_rpow_of_exponent_ge hp hl.le
      (by norm_num)))
  · exact ⟨i, hi, ev_not.mpr ho⟩

theorem mix (hw : MildBoard g.P τ) (S : Slot) :
    Plays g.P ℓ S (r ^ 2) (interaction τ p S) (demix r ℓ τ α S) :=
  interaction_plays h.scope.focused hw h.sings S

theorem contact (hw : MildBoard g.P τ) :
    Contact g.P (fun _ => a) p τ where
  faint S h₂ h₃ := by
    refine (h.mix hw S).faint (h.localized hw h₂) h.scope (Fixed.pow 2) h₂ ?_
    rintro rfl
    simp at h₃
  off h := (h fun _ => rfl).elim
  full hz := by
    have hb := (h.mix hw _).bound (h.localized hw (by simp)) h.scope hz
    ugrow [hb, Fixed.tick]

end

theorem faint (S : Slot) : Faint g.P (p S) := by
  by_cases h₁ : S.card = 1
  · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp h₁
    simp only [h.single]
    exact (h.fired i).packet.faint
  by_cases h₂ : S.card = 2
  · refine (h.sings S).plays.faint (h.confined S h₂).localized h.scope (.refl _) h₂.ge ?_
    rintro rfl
    simp at h₂
  · exact Faint.zero.congr (.of_forall (h.zero S h₁ h₂).symm)

theorem pair (S : Slot) (hS : S.card = 2) :
    Tiny g.P (LC.run g.l (p S) - interaction g.τ p S) :=
  (h.answers S hS).residual h.scope.focused h.tune.drift.op.fast
    (h.sings S) (h.confined S hS) (h.mix h.wave.toMildBoard S)
    (h.localized h.wave.toMildBoard hS.ge)

end Filled

end

/-! ### Echo profile calculation -/

open Stabilization.Branching.Stab.Laser (cVec cmul lorOK)

variable {n : ℕ}

/-- Leading amplitudes at the crossing (from outgoing and returning
profiles), and what they read. -/
structure Trace (a : Fin n) (g : Gig n) (i : Fin 4) (Z : U) (stop : ℝ)
    (k b : H) : Prop where
  lor : lorOK (g.c.u g.b a) (g.c.ξ a i) k
  event : ∃ v, k =
    Complex.exp (Complex.I * radialY g.b (g.c.stage.lane i a) g.Δ) • g.c.k i a +
    cmul (sJ (g.c.u g.b a) (g.c.ξ a i)) v
  pair (x : H) : lorOK (g.c.u g.b a) (g.c.ξ a i) x →
    b ⬝ᵥ x = -Complex.I * (flux (g.c.u g.b a) : ℂ) ^ 2 *
      ttPair (g.c.u g.b a) k x *
      radialZ g.b (g.c.stage.lane i a) Z.uncurry stop

section
variable {a : Fin n} {g : Gig n} {Z : U} {stop : ℝ} {k b : Fin 4 → H}

local notation "u" => g.c.u g.b a
local notation "ξ" => g.c.ξ a

theorem read_traces
    (law : Law u ξ)
    (target : OneWay u ξ (fun i => g.c.k i a))
    (tr : ∀ i, Trace a g i Z stop (k i) (b i)) (r : ℝ) :
    -∑ i, 2 * (g.c.lens a).weight r * (M u ξ k i ⬝ᵥ b i).re =
      g.c.gain r g.b a *
      (Complex.I * g.c.pitch g.b a * Complex.exp (Complex.I * g.c.Y g.b g.Δ a)).re *
      g.c.Z g.b Z stop a := by
  have hk : OneWay u ξ k := fun i => (tr i).lor
  let rot (i : Fin 4) := Complex.exp (Complex.I * radialY g.b (g.c.stage.lane i a) g.Δ)
  have ht : OneWay u ξ (fun i => rot i • g.c.k i a) := fun i => (target i).smul _
  have m_eval : m u ξ k = Complex.exp (Complex.I * g.c.Y g.b g.Δ a) * g.c.pitch g.b a := by
    rw [law.gauge ht hk (fun i => (tr i).event),
      m_smul _ _ rot (fun i => g.c.k i a)]
    simp only [rot, Choir.Y, Choir.pitch, Complex.ofReal_sum, Finset.mul_sum, Complex.exp_sum]
  rw [gain_weight, Choir.Z, Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [dotProduct_comm, (tr i).pair _ (law.lorenz hk i), law.reciprocity hk, m_eval]
  have scalar (w f z : ℝ) (p e : ℂ) :
      -(w * (-Complex.I * (f : ℂ) ^ 2 * (e * p) * z).re) = w * f ^ 2 * (Complex.I * p * e).re * z := by
    rw [← Complex.ofReal_pow, show -Complex.I * (↑(f ^ 2) : ℂ) * (e * p) =
      (f ^ 2 : ℝ) * -(Complex.I * p * e) by ring,
      Complex.re_mul_ofReal, Complex.re_ofReal_mul, Complex.neg_re]
    ring
  exact scalar ..

end

section
variable [Zoom]

theorem Leads.dot {δ : Hy ℝ} {x y v w : Hy H}
    (h : Leads δ x y) (g : Leads δ v w) :
    Leads δ (x ⬝ᵥ v) (y ⬝ᵥ w) :=
  Leads.sum fun i _ => (h.apply i).mul (g.apply i)

open SmoothBranching.Cc in
theorem compare_source {u u' : Hy G} {x y v w : Hy H} {ξ : Hy X}
    (ht : Leads r (topTable Reduced.form u 2) (topTable Reduced.form u' 2))
    (hf : ‖ξ‖ ≲[subp] 1)
    (h : Leads r x y) (g : Leads r v w) :
    Leads r (Bsource u ξ x v) (Bsource u' ξ y w) := by
  let t : Hy (JetTable SymIx) := topTable Reduced.form u
  let t' : Hy (JetTable SymIx) := topTable Reduced.form u'
  have coeff (i j) : Leads r (Cc.tick t 2 i j) (Cc.tick t' 2 i j) := by
    by_cases e : jetDegree i = 2
    · simp only [Cc.tick, ite_eq_left e]
      exact (((ht.apply i).map cVec).apply j)
    · simp only [Cc.tick, ite_eq_right e]
      exact .const 0
  have half {ξ ζ : Hy X} {x y v w : Hy H}
      (h : Leads r (fourier ξ x) (fourier ξ y))
      (g : Leads r (fourier ζ v) (fourier ζ w)) :
      Leads r (halfBin t ξ ζ x v) (halfBin t' ξ ζ y w) := by
    apply Leads.pi; intro j
    simp only [halfBin, LinearMap.mk₂_apply]
    exact Leads.sum fun i _ => (coeff i j).mul ((h.apply _).mul (g.apply _))
  refine Leads.pi fun j => ?_
  let c : H := Pi.single j 1
  have hξ : Leads r ξ ξ := .refl hf
  have hh := h.fourier_signal (fun i => (hξ.apply i).left)
  have hc : Leads r (fourier (-ξ) c) (fourier (-ξ) c) :=
    (Leads.const c).fourier_signal fun i => by simpa using (hξ.apply i).left
  have bin : Leads r (binary t ξ (-ξ) x c) (binary t' ξ (-ξ) y c) := by
    simp only [binary_def]
    exact (half hh hc).add (half hc hh)
  exact g.dot bin

variable [Early]

theorem Leads.from_left {x y : Hy H} (hx : ‖x‖ ≲[subp] 1)
    (e : ‖x - y‖ ≲[subp] r) : Leads r x y :=
  (Leads.of_error (by simpa only [norm_sub_rev] using e) hx Fixed.small.bound).symm

open Stabilization.Branching.Ha.Reactor SmoothBranching.Ha.Reactor Stabilization.Slots in
theorem Emitter.primary {P : Hy ℝ} {c : Hy Cell} {z : Hy U} {d : Hy Diff2}
    (h : Emitter P c z d) {x : Hy X}
    {φ : Hy (X → ℂ)} (hp : AllJetAt subp 1 φ x)
    {A : Hy (X → H)} (ha : AllJetAt subp 1 A x)
    {ξ : Hy X} (he : Ev (∀ i, pd i φ x = ξ i)) :
    Leads r (emitter r φ d A x)
      (Bsource (c.u.uncurry x) ξ (A x) (cVec (z.uncurry x))) := by
  have hd := h.mild.jet x
  have hh := Leads.from_left (envelope_bound hd hp ha).val
    (y := principalC (d.uncurry x) (j1 φ x).2 (A x))
    (by simpa only [mul_one] using (envelope_error hd hp ha).val)
  refine (hh.congr_left ?_).congr_right ?_
  · filter_upwards [(hp 2).cd, (ha 2).cd] with _ hp ha
    simp only [Nat.cast_ofNat] at hp ha
    exact (emitter_eq _ _ hp ha).symm
  · filter_upwards [he, h.symbol] with _ he hs
    have : (j1 φ x).2 = fun i => (ξ i : ℂ) := funext he
    rw [this, principalC_real]
    exact hs _ _ _ _

/-- Data obtained from one return. -/
structure Back (a : Fin n) (g : Hy (Gig n)) (i : Fin 4) (Z : Hy U)
    (d : Hy Diff2) (q : Hy U) (k b : Hy H) : Prop where
  quiet : Quiet g.P g.c.stage i a q
  adjoint (x : Hy X) : Ev (0.1275 ≤ torRadF (sp x)) →
    ‖(LC.run (LC.formal g.l) q).uncurry x - r • apply2 d (g.v i).uncurry x‖ ≺₀[poly] 1
  plays : ∃ B : Hy (Amps H), Plays g.P (g.c.lens a) {i} 1 q B ∧
    Leads r (B plus (g.c.lens a).y) b
  forward : Leads r (g.A i (g.c.lens a).y) k
  trace : Ev (Trace a g i Z (2 * T) k b)

theorem back_error {x : Hy X} {f g : Hy (X → G)}
    (h : NullJet (r • f - r ^ 2 • g) x) :
    ‖f x - r • g x‖ ≺₀[poly] 1 := by
  have hh : ‖r • (f x - r • g x)‖ ≺[poly] 1 := by
    simpa only [smul_sub, smul_smul, Pow.pow, sq, Pi.sub_apply, Pi.smul_apply] using h.tiny_val
  vgrow [hh, Fixed.polynomial]

variable {a : Fin n} {g : Hy (Gig n)} {Z z : Hy U} {d : Hy Diff2}

local notation "ℓ" => g.c.lens a

namespace Live
open scoped SmoothBranching.FilterAll

variable (h : Live a g)
include h

omit [Zoom.Early] in
theorem target : Ev (OneWay (g.c.u g.b a) (g.c.ξ a) (fun i => g.c.k i a)) := by
  refine eventually_all.mpr fun i => ?_
  filter_upwards [(h.sound.target i a).lorenz, h.sound.active.arranged] with _ ht ha
  rw [Choir.u, ← ha.at_event i a]
  exact ht

variable {i : Fin 4}

local notation "l" => g.c.stage.lane i a
local notation "φ" => g.c.φ i a
local notation "s" => Lane.event l

omit [Zoom.Early] in
theorem phase (i : Fin 4) : Phase g.b (g.c.stage.lane i a) (g.c.φ i a) :=
  (h.sound.prepared i a).phase

theorem source (ht : Tracks g.P Z z) (hd : Emitter g.P g.z z d)
    {α : Hy (ℝ → H)} (ha : Profile g.b l (g.c.k i a) φ g.Δ α)
    (he : ∀ ⦃t : Hy ℝ⦄, Ev (t ∈ Ico s (l).hi) → ‖g.A i ((l).z t) - α t‖ ≲[subp] r) :
    Source l (emitter r φ d (g.A i)) (forcing g.b l α Z.uncurry) := by
  have hb := h.base i
  refine ⟨forcing_cont hb ha ((ht.reference.contDiff 0).mono fun h => h.continuous), ?_⟩
  intro t htime
  have ht' : Ev (t ∈ Ico s (l).hi) := by
    filter_upwards [hb.times, htime] with _ hb ht
    exact ⟨ht.1, ht.2.trans_lt hb.2.2.2.2.2.2⟩
  have hint : Ev (t ∈ (l).interval) := by
    filter_upwards [hb.event_mem, ht'] with _ hb ht
    exact ⟨hb.1.trans_le ht.1, ht.2⟩
  let x : Hy X := (l).z t
  have hx := hb.mem hint
  have hall' : Ev (x ∈ hall) := filter_all _j => (¡h.sound.active.arranged).hall i a (¡hx)
  have hp := h.phase i
  have hamp := (h.fired i).incident.amp.slow hb.toTiming hx
  have hz : Leads r (z.uncurry x) (Z.uncurry x) :=
    ⟨ht.now.bound x, ht.reference.bound x, ht.close x⟩
  have hc := compare_source (table_compare (hb.kept_u hx) (h.tune.close hall') 2)
    (hb.freq hint).1 (Leads.from_left hamp.val (he ht')) (hz.map cVec)
  refine ((hd.primary (hp.slow hx) hamp ?_).trans hc).error
  exact filter_all _j => ((¡hp.ray) _ (¡hint)).2

theorem compare_event {B : Hy (X → H)} (hb : Decays l B)
    {b : Hy H} (he : ‖B ((l).z s) - b‖ ≲[subp] r) :
    Leads r (B (ℓ).y) b := by
  have ht := h.base i
  refine (Leads.from_left (hb.slow ht.toTiming (ht.mem ht.event_mem)).val he).congr_left ?_
  exact filter_all _j => congrArg _ ((¡h.sound.active.arranged).at_event i a)

variable (i)

theorem back [RateAPI] [ReducedAPI] (ht : Tracks g.P Z z) (hd : Emitter g.P g.z z d) :
    ∃ (q : Hy U) (k b : Hy H), Back a g i Z d q k b := by
  have hb := h.base i
  have hp := h.phase i
  have hf := h.fired i
  have hi := hf.incident
  have decays : Decays l (emitter r φ d (g.A i)) :=
    fun x hx => emitter_bound (hd.mild.jet x) (hp.slow hx) (hi.amp hx)
  obtain ⟨B, q, hr, hq, herr⟩ := hf.return_beam hd.mild decays
  obtain ⟨α, ha, he⟩ := hi.profile
  obtain ⟨β, hβ, he'⟩ := hr.profile (h.source ht hd ha he)
  have hm : Ev (s ∈ Ico s (l).hi) :=
    hb.event_mem.mono fun h => ⟨le_rfl, h.2⟩
  refine ⟨q, α s, β s, hq.toQuiet, fun x hx => back_error (herr hx), ?_,
    h.compare_event hi.amp (he hm), ?_⟩
  · refine ⟨_, (sings_packet hq (h.smooth hr.amp)).plays, ?_⟩
    simp only [solo_plus]
    exact h.compare_event hr.amp he'
  · have hz : Ev (Continuous Z.uncurry) :=
      (ht.reference.contDiff 0).mono fun h => h.continuous
    filter_upwards [pair_profile hb hp hf.shift ha hz hβ, h.sound.active.arranged,
      ha.event, ha.lorenz, hm] with _ hpair harr hevent hlor hm
    constructor <;> rw [Choir.u, ← harr.at_event i a]
    · exact hlor _ hm
    · exact hevent
    · exact hpair

end Live

namespace Filled

variable {p : Hy (Slot → U)} {α : Hy (Slot → Amps H)}
  {q : Hy (Fin 4 → U)} {k b : Hy (Fin 4 → H)}
  (h : Filled a g p α)
include h

theorem test_one (hq : ∀ i, Back a g i Z d (q i) (k i) (b i)) (i : Fin 4) :
    Leads (r ^ (0.2 : ℝ))
      (brickPair 0 g.P (interaction g.τ p (Finset.univ.erase i)) (q i))
      (2 * (ℓ).weight r * (M (g.c.u g.b a) (g.c.ξ a) k i ⬝ᵥ b i).re) := by
  have hw := h.wave.toMildBoard
  have hc : ∀ j, Leads r (α {j} plus (ℓ).y) (k j) := fun j => by
    simp only [h.solo_eq, solo_plus]
    exact (hq j).forward
  have cubic := h.snapshot.cubic (fun S => (h.sings S).toSoft) h.answers hc i
  obtain ⟨B, hB, hb⟩ := (hq i).plays
  refine ((h.mix hw _).pair (h.localized hw ?_) h.scope ?_ ?_ hB).trans ?_
  · simp [Finset.card_erase_of_mem]
  · simp
  · rw [Finset.union_comm, Finset.singleton_union, Finset.insert_erase (Finset.mem_univ _)]
  · have mass' : ‖(ℓ).weight r‖ ≲[subp] 1 := by ugrow [h.scope.focused.weight]
    exact (((Leads.const 2).mul (.refl mass')).mul ((cubic.dot hb).map Complex.reCLM)).mono
      (by ugrow [Fixed.tick])

theorem echo (hq : ∀ i, Back a g i Z d (q i) (k i) (b i)) :
    BackTest g.b g.γ g.P g.z g.c g.Δ Z (fun _ => a) g.τ p d q where
  faint i := (hq i).quiet.faint
  hard i := (hq i).quiet.hard
  adjoint i x hx := by simp only [h.single]; exact (hq i).adjoint x hx
  off hh := (hh (fun _ => rfl)).elim
  diag a' he := by
    obtain rfl := he 0
    have ht : Ev (∀ i, Trace a g i Z (2 * T) (k i) (b i)) :=
      eventually_all.mpr fun i => (hq i).trace
    have hs := Leads.sum (s := Finset.univ) (fun i _ => h.test_one hq i)
    refine Budget.Bound.trans ?_ hs.error
    refine Budget.Bound.of_abs_le ?_
    filter_upwards [(h.sound.law a).law, h.target, ht] with _ hl ht htr
    rw [← read_traces hl ht htr r, tested, neg_sub_neg, abs_sub_comm]
    simp

theorem model [RateAPI] [ReducedAPI] :
    Model g.b g.γ g.P g.base g.z g.c g.Δ (fun _ => a) g.τ p where
  faint := h.faint
  hard := h.hard
  zero S hS := .of_forall (h.zero S (by omega) (by omega))
  safe := h.safe
  single i := by simp only [h.single]; exact h.residual i
  pair := h.pair
  contact hw := h.contact hw
  echo ht hd := by
    choose q' k' b' hq using fun i => h.back i ht hd
    exact ⟨fun i => q' i, h.echo (k := fun i => k' i) (b := fun i => b' i) hq⟩

end Filled

end

open Stabilization.Branching.Ha.Reactor SmoothBranching.Ha.Reactor Stabilization.Slots

/-- Crossing model theorem (see file guide). -/
public theorem makeModel [RateAPI] [ReducedAPI] [Zoom] [Early]
    {n : ℕ} {b : Hy BackgroundE} {γ : Hy ℕ} {P : Hy ℝ}
    {c : Hy (Choir n)} {base z : Hy Cell} {Δ : Hy (X → Mat 4 4)}
    (j : Fin 4 → Fin n) {τ : Hy (Board SymIx)}
    (hs : Sounding b P c) (ht : Tune b γ P base z Δ) (hw : WaveBoard P z τ) :
    ∃ p : Hy (Slot → U), Model b γ P base z c Δ j τ p := by
  refine Off.of_diagonal hs.active (fun a => ?_)
  choose A v h using fun i => (hs.prepared i a).shift ht.drift
  let g : Hy (Gig n) :=
    ⟨b, γ, P, base, z, c, Δ, τ, fun i => A i, fun i => v i⟩
  have hl : Live a g :=
    ⟨hs, ht, hw, fun i => (h i).1, fun i => (h i).2⟩
  obtain ⟨p, α, hp⟩ := hl.fill
  exact ⟨p, hp.model⟩

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Cross

module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Axis
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.SecondTailMast
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Conductor.Lead
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Shell.SecondTailIndicial
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Shell.LocalProof
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Radio.Rotate
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.CoordsBounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections

/-!
# The leading axial lift at the pedal

Estimates to turn `WaveTest` into a sharp bound for fast waves,
as needed in [V] K2. The regular (trimmed) metric induces a leading
TT column for the high-frequency amplitude, matching the geometric
lift used for slow cusps. We need its indicial cancellation even with
plot parameters; trim ensures the exact axial equation.

* Follow one echo: use actual time to read the chord, but echo-relative
  time for depth and spin factors. Tables `col` (true aligned
  components) and `lab` have size like this echo depth to power `m`.
* On the mast at small depth: assume this cost affordable (`Pays`).
  Use the axial evolution of the lab column, and the local wave theory
  (in particular `Indicial`), to bound the linear wave on the column
  times a weight with good comoving time derivative. There's also a
  change in components off the axis; this costs a perturbation with
  a mild rate gain.
* Consequently `fast`: given amplitude inputs with this structure
  (`Live`), the wave minus background wave has size like depth to
  power `m+β−1` (`β` = small positive bonus), not just `m−1`.

The structure for the actual amplitude plot will come from working
on an incoming beam and approximating its coefficients through the
current tick by their axial leads.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus

set_option autoImplicit false

@[expose] public section
noncomputable section

open Wedge Band Stem Veil ER Cyl Gauge Filter Topology Set Tail
open scoped Accelerate

variable {G : Gauge} {c : Source.Config} {j : Job c} {I : Set ℝ}

local notation "𝔓" => ℝ × ℝ
local notation "β" => Job.Venue.bonus c

namespace Jack
variable (j)

/-- Depth factor for actual time, echo offset. -/
def factor (n : ℤ) (τ : ℝ) :=
  depth j.root.v 0 (τ - n * j.root.L) ^ j.m

def spin (k : Fin 2) (t : ℝ) : X 2 :=
  Source.rot (2 * j.root.v.ω * t) (Pi.single k 1)

/-- Axis column as a function of actual time. -/
def col (n : ℤ) (k : Fin 2) (q : Chord c) (τ : ℝ) :=
  (q.pitch τ).cols j (τ - n * j.root.L) k

/-- Corresponding column in lab components. -/
def lab (n : ℤ) (k : Fin 2) (q : Chord c) (τ : ℝ) :=
  factor j n τ •
    ∑ i, spin j k (τ - n * j.root.L) i • (q.pitch τ).column (Source.root c) i

lemma col_act (n k q τ) :
    col j n k q τ = pullSym ((q.pitch τ).J focus) (lab j n k q τ) := by
  unfold lab
  rw [map_smul]
  rfl

variable {j} [c.Ready] {q : ℋ (𝔓 → Chord c)}
    (h : Concert j G I q) {τ : ℋ ℝ} (ht : Ev (τ ∈ I)) (n : ℋ ℤ)
include h ht

lemma lab_bound (k) :
    G.Sym ⊤ (fun z => lab j n k (q z.1) z.2) (0, τ) 1 (factor j n τ) := by
  let x : ℋ (𝔓 × ℝ) := (0, τ)
  have d := (driftOne G x).snd.sub (Drift.const (n * j.root.L))
  have dc : G.Sym ⊤ (fun z => factor j n z.2) x 1 (factor j n τ) :=
    d.fits_one.postSym (sym_depth ..)
  have hs : G.Sym ⊤ (fun z => spin j k (z.2 - n * j.root.L)) x 1 1 := by
    have v := Source.Radio.sym_rotate (d.smul_const (Dom.const (2 * j.root.v.ω)))
    simp only [spin, ← Source.Radio.rotate_eq]
    exact v.clm (ContinuousLinearMap.apply ℝ (X 2) _)
  have u : COn ⊤ Pitch.column {p : Pitch c | p.Ready} := fun _ h => Pitch.Ready.reg_column h
  have a := (h.pitch .zero ht).smooth u (h.safe_pitch .zero ht G)
  unfold lab
  refine (dc.smul (Sym.sum _ fun i _ =>
    (hs.apply i).prefixed ((a.apply _).apply i))).mono ?_
  simp only [mul_one]
  exact .refl

/-- Basic bound in true aligned components (axis). At zero
parameters in a regular plot. -/
lemma col_bound (k) :
    G.Sym ⊤ (fun z => col j n k (q z.1) z.2) (0, τ) 1 (factor j n τ) := by
  have u : COn ⊤ (fun p : Pitch c => p.J focus) {p | p.Ready} := fun _ h =>
    (Pitch.reg_J h.1 focus).left
  simp only [col_act]
  exact Petal.carry (lab_bound h ht n k) ((h.pitch .zero ht).smooth u (h.safe_pitch .zero ht G))

end Jack

variable [c.Ready] {z : Center j G} {b : ℋ (Logbook c)} {tick : Tick}

/-! ### Columns on the shell -/

/-- Depth cost affordable for this echo. -/
def Center.Pays (z : Center j G) (n : ℋ ℤ) := G.Dom (Jack.factor j n z.t) (z.d ^ j.m)

namespace Logbook
open Jack
variable (b : Logbook c) (j : Job c) (n : ℤ) (k : Fin 2)

/-- Column, pulled at the axis, as a spatially constant tensor
in true aligned components. -/
def wire : Lane (Ten ℝ) := fun p x =>
  col j n k (b.high j p) (x 0)

/-- Underlying lab column, in shell parameter convention. -/
def stringer (p : X 2) (t : ℝ) := lab j n k (b.cross j p) t

/-- Same lab column pulled at the current point. -/
def spindle : Lane (Ten ℝ) := fun p x =>
  let q := b.high j p
  (q.desk j).reclad x (lab j n k q (x 0))

omit [c.Ready] in
lemma wire_eq {p : X 2} {x : Pt} (ha : (b.cross j p).Audible (x 0)) :
    b.wire j n k (pair p) x = b.spindle j n k (pair p) (X.cons (x 0) focus) := by
  change col _ _ _ (b.cross j p) _ = _
  rw [col_act, ha.pitch_J ha.valid]
  rfl

/-- Axial transport generator for the indicial equation, lab components. -/
abbrev ind (p : X 2) (t : ℝ) :=
  Source.indicialL j.root.v ((b.desk j p).eAxis (b.mast j p) t)

end Logbook

local notation "D" => z.d
local notation "charge" => j.m + β

namespace Mast
open StableAttractors.Extensions
open scoped Dominance
open Jack

variable (h : Mast z I b tick)
include h

lemma audible :
    Ev (∀ᶠ s : X 2 × ℝ in 𝓝 (0, z.t), (b.cross j s.1).Audible s.2) := by
  evt [h.toScore.high.germ .zero h.time] with ha
  have ht : ContinuousAt (fun s : X 2 × ℝ => (pair s.1, s.2)) (0, z.t) := by fun_prop
  exact ht.eventually ha

section
open scoped EvRW
variable {n : ℋ ℤ} (hn : z.Pays n) (k : Fin 2)
include hn

lemma stringer {y : ℋ Pt} (hy : Ev (y 0 = z.t)) :
    G.Sym ⊤ (fun s => b.stringer j n k s.1 (s.2 0)) (0, y) 1 (D ^ j.m) := by
  have u := (lab_bound h.toScore.high h.time n k).mono hn
  evrw [← hy] at u
  have d := driftOne G ((0 : X 2), y)
  exact (d.fst.prodMk (d.snd.apply 0)).fits_one.postSym (pair_one u)

lemma spindle : z.hoop.Regular 1 (b.spindle j n k ∘ pair) (D ^ j.m) := by
  refine Shell.regular_of_sym z.ok 1 .refl .refl (s := D ^ j.m) ?_ ?_
  · intro y hy
    have hr : Petal.Ride G 0 ⊤ (fun q => (b.desk j q).pose) (y 0) := by
      evrw [hy.time]
      exact h.calyx.ride
    change G.Sym _ _ _ (Sum.elim 1 1) _ _
    rw [Sum.elim_one_one]
    exact (Petal.carry (h.stringer hn k hy.time) hr.jac_phi).lower le_top
  · simp only [one_pow, mul_one]
    exact .refl

/-- Error from extending a column as spatially constant in
aligned instead of lab components. Gain via a regular derivative
and small spatial displacement (`advance`). -/
lemma off : z.glass.Hit (b.wire j n k - b.spindle j n k) (D ^ charge) := by
  refine z.scope.mpr (Sym.congr (((h.spindle hn k).advance z.ok).neg.mono ?_) ?_)
  · change G.Dom (D^j.m * D^(αs j.root.v 0)) _
    have s := (Center.budgets z.g).1
    unfold shellGain at s
    have v : β ≤ αs j.root.v 0 := by linarith only [s, z.room.early]
    dominance only [z.pos, z.small, v]
  evt [h.audible] with au
  filter_upwards [(fiber_time _).eventually au] with s ha
  change b.wire j n k (pair s.1) (z.hoop.map s.2) - _ = -(_ - _)
  rw [neg_sub, Logbook.wire_eq (x := z.hoop.map _) _ _ _ _ ha]
  rfl

end

/-! ### Axial evolution of the lab column

The same derivative as for unplotted columns,
with the plotted conductor and echo-relative depth/rotation. -/

open Source.Conductor

lemma stringer_derivative (n : ℋ ℤ) (k : Fin 2) :
    Ev (∀ᶠ s : X 2 × ℝ in 𝓝 (0, z.t),
      HasDerivAt (b.stringer j n k s.1)
        (b.ind j s.1 s.2 (b.stringer j n k s.1 s.2)) s.2) := by
  evt [h.audible, h.cribs.wand_germ z.cradle, h.cribs.wand_metric z.cradle] with ha hp hm
  filter_upwards [((ha.and hp).and hm).eventually_nhds] with ⟨p, t⟩ hc
  have hg := (continuousAt_const.prodMk continuousAt_id).eventually hc
  let r := Shell.wand j.root.v (b.desk j p) (b.mast j p)
  have hw : ∀ᶠ s in 𝓝 t, r.Plays s := hg.mono fun _ hs => hs.1.2.1
  have e : b.stringer j n k p =ᶠ[𝓝 t] fun s =>
      factor j n s • r.liftTT s (Jack.spin j k (s - n * j.root.L)) := by
    filter_upwards [hg] with s hs
    have value : r.metric s = ((b.cross j p).pitch s).value :=
      hs.2.trans (hs.1.1.pitch_value hs.1.1.valid).symm
    rw [liftTT, value]
    rfl
  rw [e.self_of_nhds]
  have hμ : r.mu t * 1 = 0 := hw.self_of_nhds.amp.unique (hasDerivAt_const ..)
  rw [mul_one] at hμ
  exact (column_derivative hw hμ _ _).congr_of_eventuallyEq e

/-! ### Charge the linear part of the wave -/

/-- Trade smallness of `(∂t - ind) u` (comoving) at order
`m+β` for smallness of the wave at order `m+β−1`. Indeed:
take a vertical derivative `d` (still small), use the mismatch
bound `e` for scaled wave minus `d`, and undo the scaling
(costing one inverse depth). -/
lemma via_drop {u : ℋ (X 2 → TenF)}
    (hu : z.hoop.At ⊤ u (D ^ j.m))
    (hd : z.hoop.FieldSym (fun p x =>
      pd 0 (u p ∘ z.hoop.map) x -
        b.ind j p (x 0) (u p (z.hoop.map x))) (D ^ charge)) :
    z.hoop.At ⊤ (fun p => (b.desk j p).linF (b.mast j p) (u p)) (D ^ (charge - 1)) := by
  have d := Sym.pd_fiber (c := 1) (d := 1) hd 1 (show (⊤ : ℕ∞)+1 ≤ ⊤ from le_top)
  simp only [Pi.one_apply, mul_one] at d
  have e := h.cribs.linF_mismatch z.cradle (.const _) .refl hu
  have v : G.Dom (D ^ j.m * z.hoop.gain) (D ^ charge) := by
    change G.Dom (D ^ j.m * D ^ shellGain j.root.v) _
    dominance only [z.small, z.pos, (Center.budgets z.g).1]
  have w := h.cribs.eWave z.cradle .refl
  have c := (w.cross z.ok).field z.ok
  have i : z.hoop.FieldSym (fun _ x => depth j.root.v z.τ (x 0) ^ (-1 : ℝ)) (D ^ (-1 : ℝ)) :=
    z.ok.sym_depth _
  refine Sym.congr (Sym.mono ((i.mul c).smul ((e.mono v).add d))
    (by dominance only [z.pos])) ?_
  evt [c.uc 0 le_top, (w.positive z.ok).1] with c hp
  filter_upwards [c.continuousAt.eventually (eventually_ne_nhds hp.1.ne')] with x hx
  simp only [Function.uncurry, Shell.mismatch, Real.rpow_neg_one]
  have undo (d c : ℝ) (hd : d ≠ 0) (hc : c ≠ 0) (u v : Ten ℝ) :
      u = (d⁻¹ * c) • ((d/c) • u - v + v) := by
    rw [sub_add_cancel, smul_smul, mul_assoc, mul_div_cancel₀ _ hc, inv_mul_cancel₀ hd, one_smul]
  exact undo _ _ (depth_pos ..).ne' hx _ _

/-- Stable under perturbations: we can just use the basic wave
estimate on the difference. -/
lemma via_diff {f g : ℋ (Lane (Ten ℝ))}
    (hg : Charged z b charge g) (hd : z.glass.Hit (f - g) (D^charge)) :
    Charged z b charge f := by
  simpa using (h.basic z.room.early hd).add hg

variable {n : ℋ ℤ} (hn : z.Pays n)
include hn

/-- Charge a single column extended as spatially constant in lab. -/
lemma spins {a : ℋ (Lane ℝ)} (ha : z.pulse a) (k : Fin 2) :
    Charged z b charge (fun p x => a p x • b.spindle j n k p x) := by
  have va : z.hoop.FieldSym (fun p x => b.stringer j n k p (x 0)) (D ^ j.m) := by
    change G.Sym _ _ _ (Sum.elim 1 1) _ _
    rw [Sum.elim_one_one]
    exact h.stringer hn k (Ev.all rfl)
  have v : z.hoop.At ⊤ (fun p x => a (pair p) x • b.stringer j n k p (x 0)) (D ^ j.m) :=
    ha.all.prefixed va
  refine h.dress v ?_ (h.via_drop v ?_)
  · exact Ev.all (Eventually.of_forall fun _ => (map_smul _ _ _).symm)
  -- Remaining bound is for the indicial defect: by the axial
  -- equation only the derivative hitting the weight survives.
  refine ((ha.time.smul va).mono (by dominance only [z.pos])).congr ?_
  evt [ha.all.uc 1 le_top, va.uc 1 le_top, h.stringer_derivative n k] with aw vw hw
  filter_upwards [aw.ev_nat, vw.ev_nat, (fiber_time _).eventually hw] with u aw vw hw
  simp only [Function.uncurry]
  rw [map_smul]
  have f := (Petal.slice_c vw).diff1
  have ax := f.along_path (X.hasDerivAt_time (u.2 0) _) (X.cons_tail _)
  refine sub_eq_iff_eq_add.mpr ((pd_smul 0 (Petal.slice_c aw).diff1 f).trans ?_)
  exact congrArg (fun v => _ + _ • v) (ax.unique hw)

/-- ... hence also as spatially constant in aligned components. -/
lemma live {a : ℋ (Lane ℝ)} (ha : z.pulse a) (k : Fin 2) :
    Charged z b charge (fun p x => a p x • b.wire j n k p x) := by
  refine h.via_diff (h.spins hn ha k) (((z.phase_unit ha).prefixed (h.off hn k)).congr ?_)
  exact Ev.all (Eventually.of_forall fun _ => (smul_sub ..).symm)

end Mast

/-! ### Sharp fast wave bound -/

omit [c.Ready] in
lemma Center.pulse_mul {f g : ℋ (Lane ℝ)} (hf : z.pulse f) (hg : z.pulse g) :
    z.pulse (f*g) := by
  refine ⟨hf.all.prefixed hg.all, ?_⟩
  refine (((hf.time.mul hg.all).mono ?_).add (hf.all.prefixed hg.time)).congr ?_
  · simp only [mul_one]
    exact .refl
  evt [hf.all.uc 1 le_top, hg.all.uc 1 le_top] with a b
  filter_upwards [a.ev_nat, b.ev_nat] with u a b
  exact pd_smul 0 (Petal.slice_c a).diff1 (Petal.slice_c b).diff1

/-- The two TT degrees of freedom. -/
def Logbook.tt (b : Logbook c) (j : Job c) (n : ℤ) (a : Fin 2 → Lane ℝ) : Lane (Ten ℝ) :=
  fun p x => ∑ k, a k p x • b.wire j n k p x

/-- A leading lift plus remainder gaining a bonus. -/
def Live (z : Center j G) (b : ℋ (Logbook c)) (n : ℋ ℤ)
    (f : ℋ (Lane (Ten ℝ))) : Prop :=
  ∃ a : ℋ (Fin 2 → Lane ℝ),
    (∀ k : Fin 2, z.pulse (a k)) ∧
    z.glass.Hit (f - b.tt j n a) (z.d ^ (j.m + β))

variable {n : ℋ ℤ} {f : ℋ (Lane (Ten ℝ))} {φ : ℋ (Lane ℝ)}

/-- The structure is stable under multiplication by another
such weight, in particular by the phase. -/
lemma Live.scale (hf : Live z b n f) (hp : z.pulse φ) :
    Live z b n (fun p x => φ p x • f p x) := by
  obtain ⟨a, ha, u⟩ := hf
  refine ⟨fun k => φ * a k, fun k => Center.pulse_mul hp (ha k), ?_⟩
  refine ((z.phase_unit hp).prefixed u).congr ?_
  evt []
  filter_upwards with x
  simp [Logbook.tt, smul_sub, smul_smul]

namespace Mast
variable (h : Mast z I b tick) (hn : z.Pays n)
include h hn

lemma charged (hf : Live z b n f) : Charged z b charge f := by
  obtain ⟨a, ha, u⟩ := hf
  refine h.via_diff ?_ u
  unfold Logbook.tt
  simp only [Fin.sum_univ_two]
  exact (h.live hn (ha 0) 0).add (h.live hn (ha 1) 1)

/-- Fast wave estimate. Because we can charge both an amplitude
and its product with phase, we control the transport commutator. -/
lemma fast {a : ℋ (ℕ → ℝ → Lane (Ten ℝ))}
    (hp : z.pulse φ) (ha : ∀ (k : ℕ) (θ : ℝ), Live z b n (a k θ)) (θ : ℝ) :
    z.glass.Hit ((b.flag j tick φ a).plot.wave θ - (b.pedal j).wave)
      (z.d ^ (j.m + β - 1)) := by
  have v k θ := h.charged hn (ha k θ)
  have u := h.charged hn ((ha 1 θ).scale hp)
  refine (h.test (z.phase_unit hp) (fun k θ => (v k θ).size)).fast θ
    (z.room.fast.trans z.room.late) z.room.tiny
    (h.swell.wave.mono (z.power z.room.fast)) ?_
  exact ((periodSym.prefixed (v 0 θ).wave).add u.wave).sub
    ((z.phase_unit hp).prefixed (v 1 θ).wave)

end Mast

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus

module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.E5.Stability
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveRecipeCompiler
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.CauchyPath
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.FIRMonoDefs
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvIntegral
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ev
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.EO
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcHigher
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CAt
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.SecondERegBase
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.Ports
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinInputCalc

/-!
# Low extension: correction rig

The starting point of the nonlinear stability argument (V E5, Stow).

Put a quasilinear difference problem (`recipe`) on the torus, for both
interior and exterior. Work on a single fixed slab. The problem is
parametrized by a field, the **payload**, subject to smallness and other
hypotheses (`Allows`). The reference choice defines an equilibrium:
solution zero. The linearization at this equilibrium agrees with the given
wave block on the ball (`match_block`).

This packaging lets us separate:
* producing payloads, and patching solutions back, in physical settings
  (`Scene`);
* estimating many periods (`Secant`, `Contraction`);
* actually solving for one period (`Flight`).

Also here: sensor estimates, coefficient estimates, flux, quantitative
helpers. For now just take a rig as given; see `Scene` for construction.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.E5

set_option autoImplicit false
set_option synthInstance.maxSize 512
open scoped Accelerate

@[expose] public section
noncomputable section

open Set Filter Topology ER Wave Cyl Cyl.Stow
open SecondJet ER.Ports

/-- Stable reference plus radii.

* `wide` for the projection of sampling locations; may exceed R because of
  smooth continuation across R.
* `ρ ≤ R` for the core where we can add corrections, `tight` to taper off.
* In exterior, `ρ < tight < R`, and we get strict inflow at `ρ` as well as at
  `R`. The torus equation should be specially rigged off the core, so as to
  keep support on the core.
* In interior, `ρ = R` and we use `tight = wide` (no support condition). -/
structure Rig (m : ℕ) (bc : Boundary) (R a L : ℝ) (s₀ : Settings) (g₀ : TenF) where
  order : 300 ≤ m
  cycle : Cycle (m+30 : ℕ) bc R a L s₀ g₀
  stable : (s₀.eBlock g₀).Stable m bc (ball R) a (a+L)
  wide : ℝ
  proj : Taper R wide
  ok : BlockOK (m+30 : ℕ) (box wide a L) s₀ g₀
  ρ : ℝ
  le : ρ ≤ R
  full : bc = .out → ρ = R
  d : ℝ
  step : 0 < d
  channels : s₀.Channels ⊤ (interior (box ρ a L)) d
  tight : ℝ
  small : bc = .supp → tight < R
  tap : Taper ρ tight
  strict : bc = .supp → ∀ x ∈ box R a L, rad x = ρ → Strict .supp x (g₀ x)

/-! ## Payload and local symbol

The payload gives a sample and a source at each point. A sample represents
a trial metric's second jet and the base data. Fixed sensors measure the
change in readings from baseline. The packet adds a sampling location and
a shade factor (to scale those increments).

The score computes the desired lower term for the correction, given the
sample, first jet of correction, and reading. At zero correction it is the
negative residual on those inputs. We take as low term on the torus:

```
score(sample, correction jet, baseline + shade • reading increment)
  − score(sample, 0, baseline)
  + source.
```

In particular, `source` gives all the forcing at zero correction. The shade
keeps feedback off the exterior of the core (modulo the lattice) in the
supported case. See also `Scene` for motivation, e.g., for providing
`source` separately.
-/

abbrev Sample := SecondJet × Data ℝ
abbrev Packet := (X 4 × ℝ) × Sample × Ten ℝ
abbrev Payload := X 4 → Sample × Ten ℝ

def sample (s : Settings) (v : TenF) (x : X 4) : Sample :=
  (atPoint v x, s.base.data x)

def source (p : Payload) (x : X 4) : Ten ℝ := (p x).2

def score (s : Settings) (x : X 4) (b : Sample) (j : FirstJet) {n : ℕ} (f : Reads n) :=
  b.1.drive (merge b.2 (Ports.gain s x f)) j

def Packet.center (c : Packet) := c.2.1.1.value

def Packet.Safe (c : Packet) (u : Ten ℝ) : Prop :=
  Temporal (unpack c.center) ∧ Temporal (unpack (c.center + u))

namespace Rig
open scoped EO

variable {m : ℕ} {bc : Boundary} {R a L : ℝ} {s₀ : Settings} {g₀ : TenF}
  (r : Rig m bc R a L s₀ g₀)

abbrev core := box r.ρ a L
abbrev Keys (s : Settings) := Fin s.portCount
abbrev Bus (s : Settings) := Keys s → ℝ

-- Here and below in the low-extension argument:
-- * W: slab; I: time interval.
-- * R₀: compilation at reference; r₀: baseline readings.

local notation "W" => (strip a (a+L))
local notation "I" => (Icc a (a+L))
local notation "R₀" => (s₀.recipe s₀.portCount)
local notation "r₀" => (Recipe.read R₀ g₀)

/-- Local symbol depending only on the reference settings and metric. -/
def sym (_ : Rig m bc R a L s₀ g₀) : QSym IdS (Packet × Bus s₀) where
  wp z := wp (z.1.1.center + z.2)
  low z :=
    let c := z.1.1
    score s₀ c.1.1 c.2.1 z.2 (r₀ + c.1.2 • z.1.2) - score s₀ c.1.1 c.2.1 0 r₀ + c.2.2

def pack (p : Payload) (x : X 4) : Packet :=
  ((r.proj.move x, r.tap.gain x), p x)

def ref : Payload := fun x => (sample s₀ g₀ (r.proj.move x), 0)

/-- The centered sensors. -/
def listen (_ : Rig m bc R a L s₀ g₀) (z : X 4 × FirstJet) : Bus s₀ :=
  let j := (atPoint g₀ z.1).lo
  (R₀).sensor (z.1, j + z.2) - (R₀).sensor (z.1, j)

/-- The torus equation: `sym` on the packet and readings, with the readings
using the centered sensors. -/
def recipe (p : Payload) : Recipe IdS (Keys s₀) where
  wp z := wp ((r.pack p z.1).center + z.2)
  low z := r.sym.low ((r.pack p z.1.1, z.2), z.1.2)
  sensor := r.listen

/-- Perturbation assumption in the torus problem. -/
structure Allows (ε : ℝ) (p : Payload) : Prop where
  per : ∀ x z, p (hop x z) = p x
  bd : JetsBd (m+10 : ℕ) (p - r.ref) W ε
  supp : bc = .supp → Keeps r.ρ I (source p)

theorem freeze (p e) : (r.recipe p).freeze e =
    r.sym.rebase (fun x => (r.pack p x, e)) := rfl

def read (w : TenF) : Bus s₀ := (r.recipe r.ref).read w

-- Keep sameness of readings propositional; changing the recipe behind
-- a reading by definitional equality can be very expensive.

private theorem read_congr {χ : Type} {U V : Recipe IdS χ}
    (he : U.sensor = V.sensor) (w) : U.read w = V.read w := by
  funext i
  simp only [Recipe.read, Recipe.readJet, he]

theorem read_eq (p w) : (r.recipe p).read w = r.read w :=
  read_congr (U := r.recipe p) (V := r.recipe r.ref) rfl w

variable {k : ℕ∞} {x : X 4} {ε μ : ℝ}

/-! ## Geometry -/

include r in
theorem lt : a < a+L := lt_add_of_pos_right _ r.cycle.period

include r in
theorem left : a ∈ I := left_mem_Icc.mpr r.lt.le

include r in
theorem right : a+L ∈ I := right_mem_Icc.mpr r.lt.le

theorem core_box : r.core ⊆ box R a L := box_mono r.le

theorem box_wide : box R a L ⊆ box r.wide a L := box_mono r.proj.sep.2.le

theorem off_core (hx : x ∈ box R a L) (ho : x ∉ r.core) : bc = .supp ∧ r.ρ < rad x := by
  refine ⟨?_, lt_of_not_ge fun h => ho ⟨hx.1, h⟩⟩
  cases bc
  · exact (ho ⟨hx.1, (r.full rfl).symm ▸ hx.2⟩).elim
  · rfl

/-- If at or near an active taper point, projection samples inside the box,
just at the representative. -/
theorem active (hs : bc = .supp) (hx : x ∈ W) (he : ¬ r.tap.gain =ᶠ[𝓝 x] 0) :
    r.proj.move x ∈ box R a L ∧ (r.proj.move x ∈ r.core → x.tail ∈ islands r.ρ) := by
  obtain ⟨z, hz⟩ := hop_cube x
  have ht : rad (hop x z) < r.tight := by
    by_contra! h
    apply he
    have hc : ContinuousAt (fun y => hop y z) x := continuousAt_id.add continuousAt_const
    filter_upwards [hc.eventually (r.tap.gain_zero hz h)] with y hy
    rw [← r.tap.gain_hop y z]
    exact hy
  have hR := (ht.trans (r.small hs)).le
  rw [← r.proj.move_hop x z, (r.proj.move_id hR).self_of_nhds]
  exact ⟨⟨hop_slab hx z, hR⟩, fun h =>
    (hop_islands ..).mp ((r.tap.small.mem_islands hz).mpr h.2)⟩

theorem moved_off (hs : bc = .supp) (hx : x ∈ W)
    (ho : x.tail ∉ islands r.ρ) (he : r.tap.gain x ≠ 0) :
    r.proj.move x ∈ box R a L \ r.core := by
  obtain ⟨h, hm⟩ := r.active hs hx fun eq => he eq.self_of_nhds
  exact ⟨h, fun hx => ho (hm hx)⟩

/-! ## Program properties -/

include r in
@[elab_without_expected_type]
theorem score_smooth {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → X 4} {g : E → Sample} {j : E → FirstJet} {b : E → Bus s₀} {z : E}
    (hf : CAt k f z) (hg : CAt k g z) (hj : CAt k j z) (hb : CAt k b z)
    (ht : Temporal (unpack ((g z).1.value + j z none))) :
    CAt k (fun y => score s₀ (f y) (g y) (j y) (b y)) z :=
  drive_cAt hg.fst (merge_cAt hg.snd (CAt.thenPost (hf.prodMk hb)
    (gain_cAt (r.channels.lower le_top) _ _))) hj ht

theorem sym_reg {c : Packet} {u} (h : c.Safe u) (e : Bus s₀) :
    r.sym.Reg k (c, e) u := by
  constructor
  · have hi : CAt k id ((c, e), u) := contDiffAt_id
    exact CAt.thenPost ((value_cAt hi.fst.fst.snd.fst.fst).add hi.snd)
      ((wp_cAt h.2).lower le_top)
  · rintro j rfl
    have hi : CAt k id ((c, e), j) := contDiffAt_id
    have hc := hi.fst.fst
    exact ((r.score_smooth hc.fst.fst hc.snd.fst hi.snd
      ((CAt.const r₀).add (hc.fst.snd.smul hi.fst.snd)) h.2).sub
      (r.score_smooth hc.fst.fst hc.snd.fst (CAt.const 0) (CAt.const r₀)
        (by simpa [Packet.center] using h.1))).add hc.snd.snd

theorem listen_zero (x) : r.listen (x, 0) = 0 := by simp [listen]

theorem supp_sub (p) (i : Keys s₀) :
    (r.recipe p).supp i ⊆ (R₀).supp i := by
  refine closure_minimal ?_ isClosed_closure
  rintro x ⟨j, hj⟩
  by_contra h
  refine hj ?_
  simp only [recipe, listen, Pi.sub_apply, (R₀).sensor_zero h, sub_self]

theorem placed (p) : (r.recipe p).Placed r.core :=
  have h := Ports.placed r.channels s₀.portCount
  ⟨fun i => (h.compact i).of_isClosed_subset isClosed_closure (r.supp_sub ..),
    fun i => (r.supp_sub p i).trans (h.sub i)⟩

theorem delay (p) : (r.recipe p).Delay univ r.d := by
  intro x _ j e f he
  simp only [recipe, sym, pack, score]
  rw [Ports.gain_delay r.channels r.step.le (x := r.proj.move x)
    (r := r₀ + r.tap.gain x • e) (t := r₀ + r.tap.gain x • f) ?_]
  intro i hi
  rw [r.proj.move_time] at hi
  simp only [Pi.add_apply, Pi.smul_apply, he i (fun y hy =>
    hi y (Ports.supp_sub _ i (r.supp_sub p i hy)))]

theorem listen_off (hx : x ∉ r.core) (j) : r.listen (x, j) = 0 := by
  funext i
  exact (r.recipe r.ref).sensor_zero
    (fun h => hx (interior_subset ((r.placed r.ref).sub i h))) j

include r in
theorem sensor_smooth (hx : x ∈ box R a L) {j : FirstJet}
    (ht : Temporal (unpack (j none))) : CAt 2 (R₀).sensor (x, j) :=
  (reg (r.cycle.base.lower (by enat_omega))
    (r.channels.lower le_top) _).sensor _ ⟨hx.2, ht⟩

theorem listen_smooth {j : FirstJet}
    (ht : x ∈ r.core → Temporal (unpack (g₀ x + j none))) :
    CAt 2 r.listen (x, j) := by
  by_cases hx : x ∈ r.core
  · have hy := r.core_box hx
    have ha := lo_cAt (at_cAt (k := 2)
      ((r.cycle.field _ hy.2).lower (by enat_omega)))
    have hz := ha.comp (x, j) contDiffAt_fst
    exact (CAt.thenPost (contDiffAt_fst.prodMk (hz.add contDiffAt_snd))
      (r.sensor_smooth hy (ht hx))).sub
      (CAt.thenPost (contDiffAt_fst.prodMk hz) (r.sensor_smooth hy (r.cycle.temporal _ hy.2)))
  · refine CAt.congr (CAt.const 0) ?_
    filter_upwards [continuous_fst.continuousAt.eventually
      ((compact_box _ _ _).isClosed.isOpen_compl.eventually_mem hx)] with z hz
    exact r.listen_off hz _

theorem listen_at_zero (x) : CAt 2 r.listen (x, 0) :=
  r.listen_smooth fun hx => by
    simpa using r.cycle.temporal _ (r.core_box hx).2

include r in
theorem cap_port (hs : bc = .supp) {P : Port → Prop}
    (h : ∀ c ∈ s₀.cap, P (cap c)) (hz : P ⟨0, 0, 0⟩) : ∀ j, P (port s₀ j) :=
  port_cases (by simp [(r.cycle.cap hs).gauge]) (by simp [(r.cycle.cap hs).scale]) h
    (by simp [(r.cycle.cap hs).constraint]) hz

theorem cap_merge (hs : bc = .supp) (hx : x ∉ interior r.core) (e : Bus s₀) (v) :
    merge v (Ports.gain s₀ x e) = v :=
  merge_muted r.channels (r.cycle.cap hs).scale hx e v

theorem quiet (hs : bc = .supp) (p) :
    (r.recipe p).Quiet {x | x ∈ W ∧ x.tail ∉ islands r.ρ} := by
  intro x hx j e f
  simp only [recipe, sym, pack, score]
  by_cases he : r.tap.gain x = 0
  · simp only [he, zero_smul]
  · have hn : r.proj.move x ∉ interior r.core := fun h =>
      (r.moved_off hs hx.1 hx.2 he).2 (interior_subset h)
    simp only [r.cap_merge hs hn]

theorem at_base (p x) : (r.recipe p).low ((x, 0), 0) = source p x := by
  simp [recipe, sym, pack, source]

theorem slots_zero (x) : slots (0 : TenF) (pd 0 0) x = 0 := by
  rw [← SecondJet.fst, SecondJet.zero]; rfl

theorem first_zero (x) : jet (0 : TenF) (pd 0 0) x = 0 := by
  rw [← SecondJet.lo_atPoint, SecondJet.zero]; rfl

theorem read_zero : r.read 0 = 0 := by
  funext i
  simp [read, Recipe.read, Recipe.readJet, recipe, first_zero, r.listen_zero]

theorem qacc_zero (Q : QEq IdS) (x) : Q.acc 0 x = Q.low (x, 0) := by
  rw [QSym.acc, ← QSym.rhs_slots, slots_zero]
  unfold QSym.rhs
  rw [show (Slot.lower (0 : Slots)) = 0 from rfl]
  have he (b : WP) : b.rhs (0 : Slots) = 0 := by simpa using b.rhs_smul (0 : Slots) 0
  rw [he, zero_add]

theorem acc_zero (p x) : (r.recipe p).acc 0 x = source p x := by
  rw [Recipe.acc, read_eq, read_zero, qacc_zero]
  exact r.at_base p x

/-! ## Reference linearization

Local coefficients first: they exactly sample the physical ones, since
at zero correction we're differentiating in an increment at the reference.
Here we need exactness even for sampled points off the cylinder but don't
need that the reference be solving there.

Sensor and actuator derivatives: again just translation. For actuators,
this uses that the shade can have no effect within R (need exactness only
there).
-/

def base : LinearBlock IdS := (r.recipe r.ref).block 0

theorem merge₀ (hx : x ∈ box r.wide a L) (e : Bus s₀) :
    merge (s₀.base.data x) (Ports.gain s₀ x e) = Ports.data s₀ x e :=
  (data_merge (k := 0) (r.channels.lower le_top)
    ((base_a r.ok.base hx).diff (by enat_omega)) _).symm

theorem data₀ (hx : x ∈ box r.wide a L) :
    merge (s₀.base.data x) (Ports.gain s₀ x r₀) = (s₀.law.freeze g₀).data x := by
  rw [r.merge₀ hx, ← frozen_eq r.channels (ready r.ok (by enat_omega))]
  rfl

theorem ref_safe (hx : x ∈ W) : (r.pack r.ref x).Safe 0 := by
  have h := r.ok.temporal _ (r.proj.move_in hx)
  exact ⟨h, by rw [add_zero]; exact h⟩

theorem ref_rhs (hx : x ∈ W) :
    let H := atPoint g₀ (r.proj.move x)
    let d := (s₀.law.freeze g₀).data (r.proj.move x)
    ((r.recipe r.ref).freeze 0).rhs x =
      fun u => qsym.rhs d (H.1 + u) - qsym.rhs d H.1 := by
  intro H d
  funext u
  simp only [Recipe.freeze, QSym.rhs, recipe, pack, sym, smul_zero, add_zero, ref, sample, score,
    r.data₀ (r.proj.move_in hx)]
  change (wp (H.value + Slot.lower u none)).rhs u +
    (H.drive d (Slot.lower u) - H.drive d 0) =
    qsym.rhs d (H.1 + u) - qsym.rhs d H.1
  rw [← add_sub_assoc, ← H.rhs_add, H.drive_zero, SecondJet.F]
  abel

private theorem slope_translate {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E → F) (v : E) (c : F) :
    fderiv ℝ (fun z => f (v + z) - c) 0 = fderiv ℝ f v := by
  rw [fderiv_sub_const, fderiv_comp_add_left, add_zero]

theorem ref_eqn (hx : x ∈ W) :
    r.base.eqn x = (s₀.eBlock g₀).eqn (r.proj.move x) := by
  have hy := r.proj.move_in hx
  change ((r.recipe r.ref).linear 0) x = (s₀.law.freeze g₀).eWave g₀ (r.proj.move x)
  rw [Recipe.linear, r.read_eq, r.read_zero,
    ← Frozen.linear_eq _ (r.ok.temporal _ hy) ((r.ok.field _ hy).lower (by enat_omega))]
  simp only [QSym.linear, slots_zero, Frozen.qeq, QSym.coeff_rebase]
  rw [← SecondJet.fst]
  refine Prod.ext ?_ ?_
  · change wp (g₀ _ + 0) = wp (g₀ _)
    rw [add_zero]
  · simp only [QSym.coeff, r.ref_rhs hx, pd, slope_translate]

theorem ref_sensor (i) :
    ((r.recipe r.ref).lf 0 i).sensor = ((R₀).lf g₀ i).sensor := by
  funext x
  simp only [Recipe.lf, first_zero, recipe, listen, lo_atPoint, Pi.sub_apply]
  rw [slope_translate (fun j => (R₀).sensor (x, j) i)]

theorem merge_shade (hx : x ∈ box R a L) (e : Bus s₀) (v) :
    merge v (Ports.gain s₀ x (r₀ + r.tap.gain x • e)) = merge v (Ports.gain s₀ x (r₀ + e)) := by
  by_cases ho : x ∈ r.core
  · rw [(r.tap.gain_one ho.2).self_of_nhds, one_smul]
  have hs := (r.off_core hx ho).1
  have ho : x ∉ interior r.core := fun h => ho (interior_subset h)
  rw [r.cap_merge hs ho, r.cap_merge hs ho]

theorem ref_read_inc (hx : x ∈ box R a L) (e : Bus s₀) :
    let f (t : Bus s₀) := (R₀).low ((x, jet g₀ (pd 0 g₀) x), t)
    (r.recipe r.ref).low ((x, 0), e) = f (r₀ + e) - f r₀ := by
  intro f
  have hy := r.box_wide hx
  simp only [recipe, sym, pack, ref, sample, score, (r.proj.move_id hx.2).self_of_nhds,
    r.merge_shade hx, r.merge₀ hy, add_zero, drive_zero, SecondJet.F]
  rw [SecondJet.fst]
  simp only [QSym.rhs, Slot.lower_slots]
  let F := (wp (g₀ x)).rhs (slots g₀ (pd 0 g₀) x)
  change -(_ - (F + f (r₀ + e))) - -(_ - (F + f r₀)) = _
  abel

theorem ref_act (i) (hx : x ∈ box R a L) :
    ((r.recipe r.ref).lf 0 i).act x = ((R₀).lf g₀ i).act x := by
  simp only [Recipe.lf, first_zero, r.read_eq, r.read_zero, r.ref_read_inc hx]
  rw [slope_translate (fun t => (R₀).low ((x, _), t))]

theorem match_block : BlockMatch (box R a L) (s₀.eBlock g₀) r.base where
  eqn x hx := by rw [r.ref_eqn hx.1, (r.proj.move_id hx.2).self_of_nhds]
  channels := by
    simp only [Settings.eBlock, base, Recipe.block, List.forall₂_map_left_iff,
      List.forall₂_map_right_iff, List.forall₂_same]
    exact fun i _ => ⟨(r.ref_sensor i).symm, fun _ hx => (r.ref_act i hx).symm⟩

/-! ## Estimating readings -/

section
variable {v : TenF}
open MeasureTheory

abbrev first (w : TenF) := jet w (pd 0 w)

/-- Regularity of first jets. -/
theorem first_cAt {w : TenF} (hw : CAt (k+1) w x) :
    CAt k (first w) x :=
  Recipe.jet_cAt hw

theorem sensor_int {n : ℕ} {U : Recipe IdS (Fin n)} {D : Set (X 4)}
    (hp : U.Placed D) {w : TenF} (hw : COn 1 w D)
    (hc : ∀ x ∈ D, ContinuousAt U.sensor (x, first w x))
    (i) : Integrable fun x => U.sensor (x, first w x) i := by
  apply (integrableOn_iff_integrable_of_support_subset (s := U.supp i)
    (fun _ hx => by_contra fun h => hx (U.sensor_zero h _))).mp
  apply ContinuousOn.integrableOn_compact (hp.compact i)
  intro x hx
  have hx := interior_subset (hp.sub i hx)
  have hd := (first_cAt (k := 0) (hw x hx)).continuousAt
  have he := ContinuousAt.comp (f := fun y => (y, first w y)) (hc x hx)
    (continuousAt_id.prodMk hd)
  exact ((continuous_apply i).continuousAt.comp he).continuousWithinAt

theorem listen_int {w : TenF} (hw : COn 1 w r.core)
    (ht : ∀ x ∈ r.core, Temporal (unpack (g₀ x + w x))) (i) :
    Integrable fun x => r.listen (x, first w x) i :=
  sensor_int (r.placed r.ref) hw
    (fun x hx => (r.listen_smooth (j := first w x) (fun _ => ht x hx)).continuousAt) i

variable {w : ℋ TenF} {z : ℋ (X 4)} {η : ℋ ℝ}

theorem first_cv (h : CvJet (k+1) w z v x) :
    CvJet k (first w) z (first v) x :=
  Recipe.cv_jet h

theorem first_pulse (h : Pulse (k+1) η w z v x) :
    Pulse k η (first w) z (first v) x := by
  refine Pulse.pi ?_
  rintro (_ | i)
  · exact h.lower le_self_add
  cases i using Fin.cases <;> exact h.pd _ le_rfl

def heard (w : TenF) (i : Keys s₀) (x : X 4) := r.listen (x, first w x) i

theorem heard_off (w i) (x : X 4) (hx : x ∉ r.core) : r.heard w i x = 0 := by
  simp [heard, r.listen_off hx]

theorem read_apply (w i) : r.read w i = ∫ x, r.heard w i x := rfl

theorem read_dom (ht : Tiny η) (hw : JetDom 1 w W η) :
    ordinary.Dom (r.read w) η := by
  refine Gauge.Dom.pi fun i => ?_
  have hd (x : ℋ (X 4)) (hx : Ev (x ∈ r.core)) : ordinary.Dom (r.heard w i x) η := by
    obtain ⟨y, _, hp⟩ := exists_cv_mem (compact_box ..) hx
    have h : Pulse (0+1) η w x 0 y :=
      ⟨ht, hp, CAt.const 0, by simpa using hw x (hx.mono fun h => h.1)⟩
    have H := ((Pulse.fixed ht hp contDiffAt_id).prod (first_pulse h))
    simp only [id_eq, first, first_zero] at H
    have H' := ((H.post _ ((r.listen_at_zero y).lower (by decide))).diff.apply i).val
    simpa [r.listen_zero, heard, first] using H'
  have hb : ∃ C : ℝ, 1 ≤ C ∧ Ev (∀ x ∈ r.core, ‖r.heard w i x‖ ≤ C * |η|) :=
    of_huge fun _ hc => Ev.forall_imp.mpr fun x hx => hc.bound_abs (hd x hx)
  obtain ⟨C, -, hb⟩ := hb
  refine ⟨C * volume.real r.core, ?_⟩
  evt [hb]
  rw [read_apply, ← setIntegral_eq_integral_of_forall_compl_eq_zero (r.heard_off w i),
    mul_right_comm C]
  exact norm_setIntegral_le_of_norm_le_const (compact_box ..).measure_lt_top hb

theorem read_cv (h : JetsCv 1 W w v)
    (ht : ∀ x ∈ r.core, Temporal (unpack (g₀ x + v x))) :
    Cv (r.read w) (r.read v) := by
  refine tendsto_pi_nhds.mpr fun i => ?_
  simp only [read_apply]
  refine cv_integral_of_cvJet (k := 0) (compact_box ..) ?_
    (Ev.all (r.heard_off _ _)) (r.heard_off _ _)
  intro x hx y hy hp
  have hi := (CvJet.id hp).prodMk (first_cv (k := 0) (h _ (hx.mono fun h => h.1) y hy.1 hp))
  exact (hi.smooth ((r.listen_smooth (j := first v y) (ht y)).lower bot_le)).apply i

end

/-! ## Quantifying estimates (shared helpers for the low extension) -/

/-- Standard smallness and bound constants via infinitesimals. -/
theorem quantify {P : ℝ → ℝ → Prop}
    (h : ∀ ε c : ℋ ℝ, Tiny ε → Huge c → Ev (P ε c)) :
    ∃ δ > 0, ∃ C : ℝ, 1 ≤ C ∧ ∀ ε ∈ Ioc 0 δ, P ε C := by
  have H : ∃ C : ℝ, 1 ≤ C ∧ Ev (∀ ε ∈ Ioc 0 C⁻¹, P ε C) := by
    refine of_huge fun c hc => Ev.forall_imp.mpr fun ε he =>
      h ε c ((huge_inv hc).of_dom (he.mono fun h => h.1) (.of_le ?_)) hc
    evt [he]
    rw [Real.norm_of_nonneg he.1.le]
    exact he.2.trans (le_abs_self _)
  obtain ⟨C, hc, h⟩ := H
  exact ⟨_, inv_pos.mpr (zero_lt_one.trans_le hc), C, hc, h.exists.choose_spec⟩

theorem tiny_le {η : ℋ ℝ} (ht : Tiny η) (hm : 0 < μ) : Ev (η ≤ μ) :=
  ht.cv.eventually (ge_mem_nhds hm)

/-! ## Packet estimates

* Uniform safety at small payloads and corrections.
* Convergence of packets to the reference, for infinitesimal payload size.
* Thus persistence of flux conditions for the principal symbol.
-/

def Margin (μ : ℝ) : Prop :=
  ∀ x ∈ box r.wide a L, ∀ {v z}, ‖v - g₀ x‖ ≤ μ → ‖z‖ ≤ μ → Temporal (unpack (v + z))

theorem margin : ∃ μ > 0, r.Margin μ := by
  have h : IsCompact (g₀ '' box r.wide a L) :=
    (compact_box ..).image_of_continuousOn
      (fun x hx => (r.ok.field x hx).continuousAt.continuousWithinAt)
  have ho : IsOpen {v | Temporal (unpack v)} :=
    isOpen_iff_mem_nhds.mpr (fun _ => temporal_eventually)
  obtain ⟨δ, hd, ht⟩ := h.exists_cthickening_subset_open ho
    (image_subset_iff.mpr (fun _ hx => r.ok.temporal _ hx))
  refine ⟨_, half_pos hd, fun x hx v z hv hz => ht
    (Metric.mem_cthickening_of_dist_le _ _ _ _ (mem_image_of_mem _ hx) ?_)⟩
  rw [dist_eq_norm, add_sub_right_comm]
  exact (norm_add_le ..).trans ((add_le_add hv hz).trans (add_halves _).le)

variable {r} in
theorem Margin.safe_ref (h : r.Margin μ) (hx : x ∈ r.core) {z}
    (hz : ‖z‖ ≤ μ) : Temporal (unpack (g₀ x + z)) :=
  h x (r.box_wide (r.core_box hx)) (by simpa using (norm_nonneg _).trans hz) hz

theorem sample_ref (hx : x ∈ box r.wide a L) :
    CAt (m+10 : ℕ) (sample s₀ g₀) x :=
  (at_cAt ((r.ok.field _ hx).lower (by enat_omega))).prodMk
    (base_data (r.ok.base.lower (by enat_omega)) hx)

theorem ref_reg : COn (m+10 : ℕ) r.ref W :=
  fun _ hx => (CAt.thenPost r.proj.move_cAt (r.sample_ref (r.proj.move_in hx))).prodMk
    contDiffAt_const

variable {w : ℋ TenF} {η : ℋ ℝ} {b : ℝ}

namespace Allows
variable {r} {p : Payload} (h : r.Allows ε p)
include h

theorem mono (he : ε ≤ μ) : r.Allows μ p :=
  ⟨h.per, h.bd.mono he, h.supp⟩

theorem value (hx : x ∈ W) : ‖p x - r.ref x‖ ≤ ε := h.bd.norm_le hx

theorem nonneg : 0 ≤ ε :=
  (norm_nonneg _).trans (h.value (x := X.cons a 0) r.left)

theorem reg : COn (m+10 : ℕ) p W := reg_of_sub r.ref_reg h.bd

theorem packet : COn (m+10 : ℕ) (r.pack p) W :=
  fun _ hx => (r.proj.move_cAt.prodMk r.tap.gain_cAt).prodMk (h.reg _ hx)

theorem pack_hop (x z) : r.pack p (hop x z) = r.pack p x := by simp [pack, h.per]

theorem center (hx : x ∈ W) :
    ‖(r.pack p x).center - g₀ (r.proj.move x)‖ ≤ ε := by
  refine (pi_norm_le_iff_of_nonneg h.nonneg).mpr fun i => ?_
  have h' := h.value hx
  have e := norm_le_pi_norm (p x - r.ref x).1.1.1 (.inl none, i)
  exact e.trans ((norm_fst_le _).trans ((norm_fst_le _).trans ((norm_fst_le _).trans h')))

theorem safe (hm : r.Margin μ) (he : ε ≤ μ) (hx : x ∈ W) {u} (hu : ‖u‖ ≤ μ) :
    (r.pack p x).Safe u := by
  have hy := r.proj.move_in hx
  have hv := (h.center hx).trans he
  exact ⟨by simpa using hm _ hy hv (norm_zero.trans_le ((norm_nonneg _).trans hu)),
    hm _ hy hv hu⟩

theorem source_per : SPer I (source p) :=
  fun _ _ => per_hop (fun x _ z => by simp [source, h.per])

theorem source_bd : JetsBd (m+10 : ℕ) (source p) W ε := by
  refine ⟨fun _ hx => (h.reg _ hx).snd, fun w hw x hx => ?_⟩
  have e : source p = fun x => ((p - r.ref) x).2 := by funext; simp [source, ref]
  rw [e]
  erw [pds_clm (ContinuousLinearMap.snd ℝ _ _) w ((h.bd.smooth _ hx).lower hw)]
  exact (norm_snd_le _).trans (h.bd.bound _ hw _ hx)

end Allows

theorem allows_ref : r.Allows 0 r.ref :=
  ⟨by simp [ref], by rw [sub_self]; exact .zero, fun _ _ _ _ => rfl⟩

theorem pack_cv {p : ℋ Payload} (hc : Cv η 0) (h : Ev (r.Allows η p)) :
    JetsCv (m+10 : ℕ) W (r.pack p) (r.pack r.ref) :=
  have cp := (JetDom.of_bd (h.mono Allows.bd)).cv hc r.ref_reg
  fun x hx y hy hp =>
    (CvJet.fixed (r.proj.move_cAt.prodMk r.tap.gain_cAt) hp).prodMk (cp x hx y hy hp)

theorem pack_flux {p : ℋ Payload} (hc : Cv η 0) (h : Ev (r.Allows η p))
    (hw : JetsCv k W w 0) (hs : b = R ∨ (bc = .supp ∧ b = r.ρ)) :
    Ev (Flux bc b I (fun x => wp ((r.pack p x).center + w x))) := by
  suffices H : Ev (∀ x ∈ W, rad x = b → let G := (r.pack p x).center + w x
      Temporal (unpack G) ∧ Strict bc x G) from
    H.mono fun h => Flux.of_strict fun x hx he => ⟨_, rfl, h x hx he⟩
  refine Ev.forall_imp.mpr fun x hx => Ev.imp_iff.mpr fun he => ?_
  have hb : b ≤ R := hs.elim (fun h => h.le) (fun h => h.2.le.trans r.le)
  obtain ⟨y, hy, hp⟩ := exists_cv_mem (compact_box R a L)
    ((hx.and he).mono fun h => ⟨h.1, h.2.le.trans hb⟩)
  have hyr : rad y = b :=
    tendsto_nhds_unique (continuous_rad.continuousAt.tendsto.comp hp)
      (tendsto_const_nhds.congr' (he.mono fun h => h.symm))
  have ht := r.cycle.temporal y hy.2
  have hj : Strict bc y (g₀ y) := by
    rcases hs with rfl | ⟨hs, rfl⟩
    · exact r.cycle.rim y hyr
    · subst bc; exact r.strict rfl y hy hyr
  have cp := r.pack_cv hc h x hx y hy.1 hp
  have hs : CAt 0 Packet.center (r.pack r.ref y) :=
    value_cAt contDiffAt_snd.fst.fst
  have cg := (cp.val.post hs.continuousAt).add (hw x hx y hy.1 hp).val
  have ce : (r.pack r.ref y).center + (0 : TenF) y = g₀ y := by
    simp [Packet.center, pack, ref, sample, (r.proj.move_id hy.2).self_of_nhds]
  rw [ce] at cg
  exact (cg.eventually (temporal_eventually ht)).and ((hp.prodMk_nhds cg).eventually hj.near)

/-! ## Flights and smallness hypotheses -/

/-- A torus solution, before imposing high Sobolev regularity. -/
structure Flight (p : Payload) (w : TenF) : Prop where
  per : SPer I w
  reg : COn 2 w W
  solves : ∀ x ∈ W, pds [0, 0] w x = (r.recipe p).acc w x
  keeps : bc = .supp → Keeps r.ρ I w

abbrev Datum := YData (Ten ℝ)

section
variable {w v : TenF}
variable {δ t : ℝ} {n : ℕ}

theorem data_sub (hw : COn 2 w W) (hv : COn 2 v W) (ht : t ∈ I) :
    ydata (w-v) t = ydata w t - ydata v t :=
  Prod.ext rfl (funext fun _ => pd_sub _ ((hw _ ht).diff (by norm_num))
    ((hv _ ht).diff (by norm_num)))

/-- Low jets small, and small at the working stability index. -/
structure Light (a L : ℝ) (n : ℕ) (δ : ℝ) (w : TenF) : Prop where
  jets : JetsBd 102 w (strip a (a+L)) δ
  path : YPath n (Icc a (a+L)) (ydata w)
  bound : ∀ t ∈ Icc a (a+L), ynorm n (ydata w t) ≤ δ

theorem Light.reg (h : Light a L n δ w) : COn 2 w W :=
  fun x hx => (h.jets.smooth x hx).lower (by norm_num)

theorem Light.value (h : Light a L n δ w) (hx : x ∈ W) : ‖w x‖ ≤ δ :=
  h.jets.norm_le hx

theorem Light.per (h : Light a L n δ w) : SPer I w :=
  fun t ht => (h.path.has t ht).1.per

theorem Light.mono (h : Light a L n δ w) (hle : δ ≤ μ) : Light a L n μ w :=
  ⟨h.jets.mono hle, h.path, fun t ht => (h.bound t ht).trans hle⟩

theorem data_zero : ydata (0 : TenF) = 0 := by
  unfold ydata
  rw [show pd 0 (0 : TenF) = 0 from funext fun _ => pds_zero [0]]
  rfl

theorem Light.zero (hd : 0 ≤ δ) : Light a L n δ 0 where
  jets := JetsBd.zero.mono hd
  path := data_zero.symm ▸ YPath.zero
  bound := by simpa only [data_zero, Pi.zero_apply, ynorm_zero] using fun _ _ => hd

end

end Rig

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.E5

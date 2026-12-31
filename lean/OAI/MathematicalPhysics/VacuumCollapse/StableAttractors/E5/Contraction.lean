module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.E5.Rig.Secant
import Mathlib.Analysis.Complex.OperatorNorm
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.EO
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierPeriod
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierSupport
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobIntNorm
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobIntTorusBridge
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobRDomainAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.CauchyBridge
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.EvolutionDomain
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HScale.WaveEvolutionTimeAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.FIRCylinder
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.FIR
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.FIRTorus

/-!
# E5: Contraction

Take a sufficiently long product of nonlinear returns. The estimate (`contraction`)
is for chain differences: at the end, a small factor times the input difference.
We need smallness throughout the chain and extra regularity of the second solution.
In the same stroke we estimate single solutions with a payload-induced source.

* `duhamel` realizes the difference at the end of a single slab by the secant's
  torus evolution with a controlled error.
* Track the compressed difference in a complex Banach space. Here we have
  a small-norm product by `squeeze`. Account for the errors to obtain
  `compressed_contract`.
* `contraction`: come back to uncompressed data. From full initial state
  to final **ball data** in the quotient problem, or to final **torus data**
  in the supported problem.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.E5

set_option autoImplicit false
set_option synthInstance.maxSize 512
open scoped Accelerate

@[expose] public section
noncomputable section

open Set Filter ER Wave Cyl Cyl.Stow

/-! ## Restriction to the ball -/

section

variable {D : Set (X 3)} {n : ℕ} {E F ι : Type} {x y z : YData E}

theorem PairOn.refl (D) (x : YData E) : PairOn D x x :=
  ⟨fun _ _ => rfl, fun _ _ => rfl⟩

theorem PairOn.symm (h : PairOn D x y) : PairOn D y x :=
  ⟨h.1.symm, h.2.symm⟩

private theorem PairOn.mapVal {y z : YData (ι → E)} (h : PairOn D y z) (f : E → F) :
    PairOn D (y.mapVal f) (z.mapVal f) :=
  ⟨fun _ hx => congrArg (f ∘ ·) (h.1 hx), fun _ hx => congrArg (f ∘ ·) (h.2 hx)⟩

variable [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

open MeasureTheory in
private theorem YOn.yn_congr (h : YOn n D y) (e : PairOn D y z) : yn n D y = yn n D z := by
  have ha : ∀ᵐ t ∂volIn D, t ∈ D :=
    (ae_restrict_mem isOpen_interior.measurableSet).mono fun _ ht => interior_subset ht
  unfold yn
  rw [h.1.mem.norm_congr (ha.mono fun _ ht => e.1 ht),
      h.2.mem.norm_congr (ha.mono fun _ ht => e.2 ht)]

theorem yOn (hy : YHas n y) (R : ℝ) : YOn n (ball R) y :=
  ⟨hy.1.hOn (ball_compact R).isBounded, hy.2.hOn (ball_compact R).isBounded⟩

variable (E) in
theorem restriction (R : ℝ) (n : ℕ) : ∃ C, 1 ≤ C ∧ ∀ {x : YData E}, YHas n x →
    yn n (ball R) x ≤ C * ynorm n x := by
  obtain ⟨S, hS⟩ := (ball_compact R).isBounded.subset_closedBall 0
  let A (j) := Module.finrank ℝ E * Torus.readCost 3 j S
  have hA (j) : 0 ≤ A j := mul_nonneg (by positivity) (Torus.readCost_nonneg ..)
  refine ⟨max 1 (A n + A (n-1)), le_max_left .., fun {x} hx => ?_⟩
  refine le_trans (add_le_add (hx.1.bd.hNorm_le hS) (hx.2.bd.hNorm_le hS)) ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right ..) (ynorm_nonneg n x))
  rw [add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (le_max_left ..) (hA n))
    (mul_le_mul_of_nonneg_left (le_max_right ..) (hA _))

end

namespace Rig

variable {m : ℕ} {bc : Boundary} {R a L : ℝ} {s₀ : Settings} {g₀ : TenF}
  (r : Rig m bc R a L s₀ g₀)

local notation "W" => (strip a (a+L))
local notation "I" => (Icc a (a+L))
variable {n : ℕ} {δ : ℝ} {p : Payload} {w v : TenF}

section
open scoped EO

open MeasureTheory

/-! ## Exact difference dynamics -/

/-- Either a comparison of two solutions with the same payload (no error), or an estimate
for a single solution with payload-induced source of size `ε`. -/
structure Compare (n : ℕ) (δ ε : ℝ) (p : Payload) (w v : TenF) : Prop
    extends r.Test n δ p w v where
  nonneg : 0 ≤ ε
  flight : r.Flight p w
  against : r.Flight p v ∨ (v = 0 ∧ r.Allows ε p)

variable {ε t : ℝ}

namespace Compare
variable {r} (h : r.Compare n δ ε p w v)
include h

private theorem reg : COn 2 (w-v) W :=
  fun _ hx => (h.light.reg _ hx).sub (h.light'.reg _ hx)

theorem path : YPath n I (ydata (w-v)) :=
  (h.light.path.sub h.light'.path).congr fun _ ht => data_sub h.light.reg h.light'.reg ht

private theorem keeps (hs : bc = .supp) : Keeps R I (w-v) := by
  intro x hx ho
  have ho' : x.tail ∉ islands r.ρ := fun h => ho (islands_mono r.le h)
  rw [Pi.sub_apply, h.flight.keeps hs x hx ho']
  rcases h.against with hv | ⟨rfl, _⟩
  · rw [hv.keeps hs x hx ho', sub_self]
  · exact sub_self _

private theorem error : ∃ d, r.Allows ε d ∧ ∀ x ∈ W,
    pds [0, 0] v x = (r.recipe p).acc v x - source d x := by
  rcases h.against with hv | ⟨rfl, ha⟩
  · exact ⟨_, r.allows_ref.mono h.nonneg, fun x hx => (hv.solves x hx).trans (sub_zero _).symm⟩
  · refine ⟨_, ha, fun x _ => ?_⟩
    rw [acc_zero, sub_self]
    exact pds_zero _

private theorem equation (hp : r.Prepared p w v) : ∃ d, r.Allows ε d ∧ ∀ x ∈ W,
    pds [0, 0] (w-v) x = (r.secant p w v).acc (w-v) x + source d x := by
  obtain ⟨d, ha, hd⟩ := h.error
  refine ⟨d, ha, fun x hx => ?_⟩
  refine (pds_sub [0, 0] (hp.reg x hx) (hp.reg' x hx)).trans ?_
  rw [h.flight.solves x hx, hd x hx, hp.acceleration hx]
  abel

end Compare

/-! ## From classical secant to torus evolution

On a classical field the channel readings and loads are the same in both
formulations. Here we use the exact list from the secant and the support
of sensors. (Compare the realization argument for lifted blocks in FIR.)
-/

private def tracePath (u : TenF) (t : ℝ) := (ydata u t).realState

private theorem load_plus (u : TenF) (l : List (LF IdS)) (ht : t ∈ I)
    (hc : ∀ g ∈ l, ContinuousOn g.act W ∧
      g.reading a (a+L) (tracePath u) = g.read u (pd 0 u)) {f : TenF}
    (hf : ContinuousOn f W) :
    LF.load (f + (l.map fun g => g.force u (pd 0 u)).sum) t =
      LF.load f t + ((l.map fun g =>
        g.reading a (a+L) (tracePath u) • LF.load g.act).sum) t := by
  induction l generalizing f with
  | nil => simp
  | cons g l ih =>
    simp only [List.map_cons, List.sum_cons, Pi.add_apply, ← add_assoc]
    obtain ⟨hg, hr⟩ := hc g List.mem_cons_self
    have h : g.force u (pd 0 u) = g.read u (pd 0 u) • g.act := by
      funext x i; exact mul_comm _ _
    have hcg := hg.const_smul (g.read u (pd 0 u))
    rw [h, ih (fun _ hx => hc _ (List.mem_cons_of_mem _ hx)) (hf.add hcg),
      FIR.load_add hf hcg ht, FIR.load_smul, hr, Pi.smul_apply]

/-- Realization of a classical solution, given the channel-with-reading identity. -/
private theorem solves {u f : TenF} {b : LinearBlock IdS} (hlt : a < a+L)
    (he : ContinuousOn b.eqn W) (hep : SPer I b.eqn)
    (hu : COn 2 u W) (hup : SPer I u) (hf : ContinuousOn f W)
    (hs : ∀ x ∈ W, pds [0, 0] u x = b.acc u x + f x)
    (hc : ∀ g ∈ b.channels, ContinuousOn g.act W ∧
      g.reading a (a+L) (tracePath u) = g.read u (pd 0 u)) :
    b.Solves a (a+L) (tracePath u) (LF.load f) := by
  have hf' (x) (hx : x ∈ W) :
      pds [0, 0] u x = (b.eqn x).acc u x + (f + b.force u (pd 0 u)) x := by
    rw [hs x hx, Pi.add_apply, add_comm (f x), ← add_assoc]
    rfl
  refine (LinearEq.solves_real_of_classical hlt he hep hu hup hf').congr_eqOn ordConnected_Icc
    (fun _ _ => rfl) (fun t ht => ?_)
  exact ((FIR.payload _ _).trans (load_plus u b.channels ht hc hf)).symm

variable {r}

private theorem Prepared.reading (h : r.Prepared p w v)
    {u : TenF} (hu : COn 2 u W) {n} (hp : YPath n I (ydata u))
    (g) (hg : g ∈ (r.secant p w v).channels) :
    g.reading a (a+L) (tracePath u) = g.read u (pd 0 u) := by
  obtain ⟨i, rfl⟩ := r.of_mem hg
  have hb := compact_box r.ρ a L
  let f := r.channel p w v i
  have hs : tsupport f.sensor ⊆ r.core :=
    closure_minimal (fun _ hx => interior_subset (r.sensor_inside hx)) hb.isClosed
  have hc : Continuous f.sensor := by
    refine continuous_iff_continuousAt.mpr fun x => ?_
    by_cases hx : x ∈ tsupport f.sensor
    · exact h.sensor_cont i (hs hx).1
    exact continuousAt_const.congr (notMem_tsupport_iff_eventuallyEq.mp hx).symm
  rw [show tracePath u = fun t => ofRealFields (slice u t) (slice (pd 0 u) t) from rfl]
  exact LF.reading_eq (p := u) (v := pd 0 u) r.lt.le hc
    (hb.of_isClosed_subset (isClosed_tsupport _) hs)
    (fun _ hx => ⟨(hs hx).1, r.tap.small.domain.cube (hs hx).2⟩)
    (fun _ hx => (hu _ hx).lower (by norm_num))
    (fun _ hx => ((hu _ hx).pd 0 (l := 0) (by norm_num)).continuousAt.continuousWithinAt)
    (fun t ht => ⟨(hp.has t ht).1.per, (hp.has t ht).2.per⟩)

variable {C : ℝ}

private theorem Compare.solves (h : r.Compare n δ ε p w v) (hg : r.Guard n C p w v) :
    ∃ d, r.Allows ε d ∧
      (r.secant p w v).Solves a (a+L) (tracePath (w-v)) (LF.load (source d)) := by
  obtain ⟨d, ha, he⟩ := h.equation hg.prepared
  obtain ⟨_, _, hb⟩ := hg.valid.eqn
  have hl := hb.low
  refine ⟨d, ha, Rig.solves r.lt hl.cont (fun t ht => (hl.bd t ht).has.per)
    h.reg (fun t ht => (h.path.has t ht).1.per) ?_ he
    (fun f hf => ⟨(hg.valid.channels f hf).actCont, hg.prepared.reading h.reg h.path f hf⟩)⟩
  exact fun x hx => (ha.source_bd.smooth x hx).continuousAt.continuousWithinAt

/-! ## One-block Duhamel error -/

private def endRun (r : Rig m bc R a L s₀ g₀) (p : Payload) (w v : TenF) (z : State IdS) :=
  (r.secant p w v).run a (a+L) z 0 (a+L)

variable (r) in
private theorem duhamel (hn : 1 ≤ n) (hm : n ≤ m) :
    ∃ D : ℝ, ∀ {δ ε p w v C}, r.Compare n δ ε p w v → r.Guard n C p w v →
      (Y IdS).Bd n
        (tracePath (w-v) (a+L) - r.endRun p w v (tracePath (w-v) a)) (C * (D * ε)) := by
  obtain ⟨D, _, mass⟩ := FIR.payload_mass IdS r.lt n
  refine ⟨D, ?_⟩
  intro δ ε p w v C h hg
  obtain ⟨d, ha, hs⟩ := h.solves hg
  have hc : (Y IdS).ContOn n (tracePath (w-v)) I := h.path.realState hn
  have hv := hg.valid.toTorValid
  have hd := mass ha.source_per (ha.source_bd.lower (by enat_omega))
  rw [hv.unique hc hs hd.intble r.right]
  have hx : (Y IdS).Has n (tracePath (w-v) a) :=
    (h.path.has _ r.left).realState hn
  have he := hv.run_add hx ((Y IdS).intble_zero _ _) ((Y IdS).has_zero _) hd.intble r.right
  rw [add_zero, zero_add] at he
  rw [he, endRun, add_sub_cancel_left]
  simpa only [zero_add] using hg.bound ((Y IdS).bd_zero _) hd

private theorem Guard.endRun (hg : r.Guard n C p w v) {z d} (hz : (Y IdS).Bd n z d) :
    (Y IdS).Bd n (r.endRun p w v z) (C * d) := by
  have hm : (Y IdS).Mass n 0 (volume.restrict I) 0 :=
    ⟨(Y IdS).intble_zero _ _, by simp [HScale.lOne, HScale.norm_zero]⟩
  simpa only [add_zero, Rig.endRun] using hg.bound hz hm

end

/-! ## Classical interpretation of interior equality -/

section

variable {ι : Type} [Fintype ι] {y z : YData (ι → ℂ)}

open Torus in
private theorem state_eqIn (hy : YHas n y) (hz : YHas n z) (D) :
    y.state.EqIn z.state D ↔ PairOn (interior D) y z :=
  and_congr (eqIn_fc_pi_iff hy.1.per hy.1.cont hz.1.per hz.1.cont)
    (eqIn_fc_pi_iff hy.2.per hy.2.cont hz.2.per hz.2.cont)

private theorem state_ball (hy : YHas n y) (hz : YHas n z) (hR : Radius R) :
    y.state.EqIn z.state (ball R) ↔ PairOn (ball R) y z := by
  rw [state_eqIn hy hz]
  refine ⟨fun h => ?_, fun h => ⟨h.1.mono interior_subset, h.2.mono interior_subset⟩⟩
  rw [← (ball_compact R).isClosed.closure_eq, ← hR.domain.lip.closure_interior]
  exact ⟨h.1.closure hy.1.cont hz.1.cont, h.2.closure hy.2.cont hz.2.cont⟩

end

/-! ## Reading data on the seam

Passing to compressed data is bounded, respects seam matches in either
problem, and allows control of the relevant size. In the supported
problem we use here that the actual data are supported.
-/

/-- Working Banach space at seam index `n`. -/
private abbrev Space (n : ℕ) := (Y IdS).Space n

/-- Seam matching for uncompressed data. -/
def Match (bc : Boundary) (R : ℝ) (y z : Datum) : Prop :=
  match bc with
  | .supp => y = z
  | .out => PairOn (ball R) y z

/-- Desired control of uncompressed data. -/
def size (n : ℕ) (bc : Boundary) (R : ℝ) (y : Datum) : ℝ :=
  match bc with
  | .supp => ynorm n y
  | .out => yn n (ball R) y

private def liftData (n : ℕ) (y : Datum) : Space n :=
  (Y IdS).pack n y.realState

private abbrev cut (n : ℕ) (bc : Boundary) (R : ℝ) :=
  bc.cutOp IdS n (ball R)

/-- The compressed seam datum. -/
private def compress (n : ℕ) (bc : Boundary) (R : ℝ) (y : Datum) : Space n :=
  cut n bc R (liftData n y)

private theorem cut_val (hR : Radius R) (x : Space n) :
    (cut n bc R x).val = bc.cut (ball R) x.val :=
  hR.domain.cutOp_val _ _

private theorem cut_twice (hR : Radius R) (x : Space n) :
    cut n bc R (cut n bc R x) = cut n bc R x := by
  apply HScale.Space.ext
  rw [cut_val hR, cut_val hR]
  exact (bc.isProj IdS hR.domain.cover).fixed x.property.reg

section

variable {y z : Datum} (hn : 3 ≤ n) (hR : Radius R)
include hn

private theorem liftData_val (hy : YHas n y) :
    (liftData n y).val = y.realState :=
  (hy.realState (by omega)).pack_val

include hR

private theorem compress_val (hy : YHas n y) :
    (compress n bc R y).val = bc.cut (ball R) y.realState := by
  rw [compress, cut_val hR, liftData_val hn hy]

private theorem compress_eq (hy : YHas n y) (hz : YHas n z) (he : Match bc R y z) :
    compress n bc R y = compress n bc R z := by
  cases bc with
  | supp => rw [show y = z from he]
  | out =>
    apply HScale.Space.ext
    rw [compress_val hn hR hy, compress_val hn hR hz]
    apply (Boundary.out_eq_iff hR.domain.cover
      (hy.realState (by omega)).reg (hz.realState (by omega)).reg).mpr
    change PairOn (ball R) y z at he
    exact (state_ball (hy.mapVal Complex.ofRealCLM) (hz.mapVal Complex.ofRealCLM) hR).mpr
      (he.mapVal _)

private theorem compress_supp (hy : YHas n y) (hk : DataKeeps R y) :
    compress n .supp R y = liftData n y := by
  apply HScale.Space.ext
  rw [compress_val hn hR hy, liftData_val hn hy]
  apply (Boundary.supp_eq_iff hR.domain.cover (hy.realState (by omega)).reg).mpr
  have hz : YHas n (0 : YData (Ten ℂ)) := yHas_zero
  have ez : (0 : YData (Ten ℂ)).state = 0 := by
    simpa only [sub_self] using hz.state_sub hz
  unfold State.SuppIn
  rw [← ez]
  apply (state_eqIn (hy.mapVal Complex.ofRealCLM) hz _).mpr
  have h {x} (hx : x ∈ interior (Torus.outside (ball R))) := hk x (by
    change x ∈ (islands R)ᶜ
    rw [← hR.cell_out]
    exact Torus.interior_subset_cell _ hx)
  refine ⟨fun x hx => funext fun i => ?_, fun x hx => funext fun i => ?_⟩
  · change (y.1 x i : ℂ) = 0
    rw [(h hx).1, Pi.zero_apply, Complex.ofReal_zero]
  · change (y.2 x i : ℂ) = 0
    rw [(h hx).2, Pi.zero_apply, Complex.ofReal_zero]

private theorem compress_out (hy : YHas n y) :
    PairOn (ball R) ((compress n .out R y).val.fields.mapVal Complex.re) y := by
  let x := compress n .out R y
  have he : x.val.EqIn y.realState (ball R) := by
    rw [show x.val = _ from compress_val hn hR hy]
    exact Boundary.eqIn_out hR.domain.cover (hy.realState (by omega)).reg
  apply PairOn.mapVal (z := y.mapVal Complex.ofReal)
  apply (state_ball (State.has_fields x.property hn) (hy.mapVal Complex.ofRealCLM) hR).mp
  rw [State.state_fields x.property hn]
  exact he

omit hR in
private theorem compress_bound (bc : Boundary) (R : ℝ) :
    ∃ C > 0, ∀ {y : Datum}, YHas n y →
      ‖compress n bc R y‖ ≤ C * ynorm n y := by
  obtain ⟨D, _, compare⟩ := ynorm_real_comparison IdS
  refine ⟨max 1 (‖cut n bc R‖ * D), lt_max_of_lt_left one_pos, fun {y} hy => ?_⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right ..) (ynorm_nonneg ..))
  rw [mul_assoc]
  apply (cut n bc R).le_opNorm_of_le
  rw [HScale.Space.norm_def, liftData_val hn hy]
  exact (compare n (by omega) hy).1

private theorem size_bound (bc : Boundary) :
    ∃ C > 0, ∀ {y : Datum}, YHas n y → (bc = .supp → DataKeeps R y) →
      size n bc R y ≤ C * ‖compress n bc R y‖ := by
  cases bc with
  | supp =>
    obtain ⟨C, hC, compare⟩ := ynorm_real_comparison IdS
    refine ⟨C, hC, fun {y} hy hk => ?_⟩
    rw [compress_supp hn hR hy (hk rfl), HScale.Space.norm_def, liftData_val hn hy]
    exact (compare n (by omega) hy).2
  | out =>
    obtain ⟨C, hC, compare⟩ := ynorm_comparison IdS
    obtain ⟨D, hD', restrict⟩ := restriction (Ten ℝ) R n
    have hD := zero_lt_one.trans_le hD'
    refine ⟨D * C, mul_pos hD hC, fun {y} hy _ => ?_⟩
    let x := compress n .out R y
    have hx := State.has_fields x.property hn
    have he := compress_out hn hR hy
    change yn n (ball R) y ≤ _
    rw [(yOn hy R).yn_congr he.symm, mul_assoc]
    apply (restrict (hx.mapVal Complex.reCLM)).trans
    apply mul_le_mul_of_nonneg_left _ hD.le
    apply (hx.ynorm_mapVal _).trans
    rw [Complex.reCLM_norm, one_mul]
    have f := (compare n (by omega) hx).2
    rw [State.state_fields x.property hn] at f
    exact f

end

/-! ## Compression makes the return map act on matching seams

Run the homogeneous linear block on a state and compress. This factors
through input compression in the quotient case; in the supported case,
on already-supported inputs, compression is redundant. Thus the output
can be expressed using the compressed return operator. For a solution with
source we pass the Duhamel error through this operation.
-/

private abbrev returnOp (n : ℕ) (p : Payload) (w v : TenF) : SeamOp IdS n :=
  (r.secant p w v).compressed n bc (ball R) a (a+L)

section

variable {r} {C : ℝ}

private def Guard.transport (g : r.Guard n C p w v) (x : Space n) : Space n :=
  ⟨r.endRun p w v x.val, (g.endRun x.bd).has⟩

private theorem Guard.norm_transport (g : r.Guard n C p w v) (x : Space n) :
    ‖g.transport x‖ ≤ C * ‖x‖ :=
  (g.endRun x.bd).norm_le

private theorem Guard.formula (g : r.Guard n C p w v) (x : Space n) :
    r.returnOp n p w v x = cut n bc R (g.transport (cut n bc R x)) := by
  apply HScale.Space.ext
  rw [cut_val r.cycle.radius, returnOp, g.valid.compressed_val]
  change _ = bc.cut _ (r.endRun p w v (cut n bc R x).val)
  rw [cut_val r.cycle.radius]
  rfl

private theorem Guard.return_bound (g : r.Guard n C p w v) (hC : 0 ≤ C) (x : Space n) :
    ‖r.returnOp n p w v x‖ ≤ (‖cut n bc R‖ * C * ‖cut n bc R‖) * ‖x‖ := by
  rw [g.formula, mul_assoc, mul_assoc]
  apply (cut n bc R).le_opNorm_of_le
  refine (g.norm_transport _).trans (mul_le_mul_of_nonneg_left ?_ hC)
  exact (cut n bc R).le_opNorm _

private theorem Guard.push (g : r.Guard n C p w v) {x : Space n}
    (hk : bc = .supp → cut n bc R x = x) :
    r.returnOp n p w v (cut n bc R x) = cut n bc R (g.transport x) := by
  have hR : Radius R := r.cycle.radius
  rw [g.formula, cut_twice hR]
  cases bc with
  | supp => rw [hk rfl]
  | out =>
    apply HScale.Space.ext
    rw [cut_val hR, cut_val hR]
    let y := cut n .out R x
    have he : Boundary.out.cut (ball R) y.val = Boundary.out.cut (ball R) x.val := by
      rw [← cut_val hR y, ← cut_val hR x, show cut n .out R y = _ from cut_twice hR x]
    exact g.valid.run_cut y.property x.property (HScale.intble_zero ..)
      (HScale.intble_zero ..) he (Eventually.of_forall fun _ => rfl) r.right

private theorem Compare.dataKeeps {δ ε} (h : r.Compare n δ ε p w v) {t} (ht : t ∈ I)
    (hs : bc = .supp) : DataKeeps R (ydata (w-v) t) :=
  (h.keeps hs).data r.lt (fun _ hx => (h.reg _ hx).of_le (by decide)) ht

private theorem Guard.error (g : r.Guard n C p w v) (hn : 3 ≤ n)
    {δ ε} (h : r.Compare n δ ε p w v) {e}
    (hd : (Y IdS).Bd n (tracePath (w-v) (a+L) - r.endRun p w v (tracePath (w-v) a)) e) :
    ‖compress n bc R (ydata (w-v) (a+L)) -
      r.returnOp n p w v (compress n bc R (ydata (w-v) a))‖ ≤ ‖cut n bc R‖ * e := by
  have hk : bc = .supp → compress n bc R (ydata (w-v) a) = liftData n (ydata (w-v) a) := by
    rintro rfl
    exact compress_supp hn r.cycle.radius (h.path.has _ r.left) (h.dataKeeps r.left rfl)
  unfold compress at hk ⊢
  rw [g.push hk, ← ContinuousLinearMap.map_sub]
  apply (cut n bc R).le_opNorm_of_le
  rw [HScale.Space.norm_def, HScale.Space.val_sub]
  change (Y IdS).norm n ((liftData n (ydata (w-v) (a+L))).val -
    r.endRun p w v (liftData n (ydata (w-v) a)).val) ≤ _
  rw [liftData_val hn (h.path.has _ r.right), liftData_val hn (h.path.has _ r.left)]
  exact hd.norm_le

end

/-! ## Multiple returns -/

/-- From step error and product bound to terminal data bound. -/
private theorem recurrence {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {N : ℕ} (hN : 0 < N)
    (T P : ℕ → E →L[ℂ] E) (x y : ℕ → E)
    (h0 : P 0 = 1) (hs : ∀ i, P (i+1) = T i * P i)
    {K : ℝ} (hK : 0 ≤ K) (ht : ∀ i < N, ∀ z, ‖T i z‖ ≤ K * ‖z‖)
    (link : ∀ i, i+1 < N → y i = x (i+1))
    {e : ℝ} (err : ∀ i < N, ‖y i - T i (x i)‖ ≤ e)
    {q : ℝ} (hp : ‖P N‖ ≤ q) :
    ‖y (N-1)‖ ≤ q * ‖x 0‖ + (1+K)^(N-1) * e := by
  have he := (norm_nonneg _).trans (err 0 hN)
  have aux (i : ℕ) (hi : i < N) : ‖y i - P (i+1) (x 0)‖ ≤ (1+K)^i * e := by
    induction i with
    | zero =>
      rw [hs, h0, mul_one, pow_zero, one_mul]
      exact err 0 hi
    | succ i ih =>
      rw [hs, mul_apply_eq_comp, pow_succ', mul_assoc, add_mul, one_mul]
      refine (norm_sub_le_norm_sub_add_norm_sub _ (T (i+1) (x (i+1))) _).trans ?_
      refine add_le_add ((err _ hi).trans ?_) ?_
      · exact le_mul_of_one_le_left he (one_le_pow₀ (by simpa))
      · rw [← ContinuousLinearMap.map_sub, ← link _ hi]
        exact (ht _ hi _).trans (mul_le_mul_of_nonneg_left (ih (by omega)) hK)
  have h := aux (N-1) (by omega)
  rw [Nat.sub_add_cancel hN] at h
  calc
    ‖y (N-1)‖ ≤ ‖y (N-1) - P N (x 0)‖ + ‖P N (x 0)‖ := norm_le_norm_sub_add _ _
    _ ≤ (1+K)^(N-1) * e + q * ‖x 0‖ :=
      add_le_add h ((P N).le_of_opNorm_le hp _)
    _ = _ := add_comm _ _

/-- Sufficiently many returns contract, at compressed level. -/
private theorem compressed_contract (hn : 101 ≤ n) (hm : n ≤ m)
    (hd : Decay R a L s₀ g₀ n) {q : ℝ} (hq : 0 < q) :
    ∃ N : ℕ, 0 < N ∧ ∃ δ > 0, ∃ D : ℝ,
      ∀ {ε} (p : ℕ → Payload) (w v : ℕ → TenF),
        (∀ i < N, r.Compare n δ ε (p i) (w i) (v i)) →
        (∀ i, i+1 < N → Match bc R (ydata (w i - v i) (a+L)) (ydata (w (i+1) - v (i+1)) a)) →
        ‖compress n bc R (ydata (w (N-1) - v (N-1)) (a+L))‖ ≤
          q * ‖compress n bc R (ydata (w 0 - v 0) a)‖ + D * ε := by
  have hR := r.cycle.radius
  have h3 : 3 ≤ n := by omega
  obtain ⟨δ, hδ, C, hC, gd⟩ := r.guard hn hm
  obtain ⟨F, du⟩ := r.duhamel (by omega) hm
  obtain ⟨N, hN, ρ, hρ, sq⟩ := r.squeeze hn hm hd hq
  let K := ‖cut n bc R‖ * C * ‖cut n bc R‖
  let J := ‖cut n bc R‖ * C * F
  have hC₀ := zero_le_one.trans hC
  have hK : 0 ≤ K := mul_nonneg (mul_nonneg (norm_nonneg _) hC₀) (norm_nonneg _)
  refine ⟨N, hN, min δ ρ, lt_min hδ hρ, (1+K)^(N-1) * J, ?_⟩
  intro ε p w v cp meet

  -- Track the input and output in compressed variables.
  let T (i) := r.returnOp n (p i) (w i) (v i)
  let P := LinearBlock.product n bc (ball R) a (a+L)
    (fun i => r.secant (p i) (w i) (v i))
  let u i := ydata (w i - v i)
  let x i := compress n bc R (u i a)
  let y i := compress n bc R (u i (a+L))
  have g i (hi : i < N) := gd ((cp i hi).toTest.mono (min_le_left ..))
  have err i (hi : i < N) : ‖y i - T i (x i)‖ ≤ J * ε := by
    unfold J
    rw [mul_assoc, mul_assoc]
    exact (g i hi).error h3 (cp i hi) (du (cp i hi) (g i hi))
  have link i (hi : i+1 < N) : y i = x (i+1) :=
    compress_eq h3 hR ((cp i (by omega)).path.has _ r.right)
      ((cp _ hi).path.has _ r.left) (meet i hi)
  have hp : ‖P N‖ ≤ q := sq fun i hi => (cp i hi).toTest.mono (min_le_right ..)
  rw [mul_assoc]
  exact recurrence hN T P x y (by simp [P, LinearBlock.product])
    (fun i => by unfold P; rw [LinearBlock.product])
    hK (fun i hi => (g i hi).return_bound hC₀) link err hp

/-! ## Physical size estimate -/

/-- A step to which the estimate applies (a flight, or a difference). -/
def Shift (n : ℕ) (δ ε : ℝ) (u : TenF) : Prop :=
  ∃ p w v, r.Compare n δ ε p w v ∧ u = w - v

variable {r} in
theorem Flight.shift {n : ℕ} {ε δ p w} (h : r.Flight p w) (hle : ε ≤ δ)
    (hp : r.Allows ε p) (hl : Light a L n δ w) : r.Shift n δ ε w :=
  let t := (r.test_ref n).mono (hp.nonneg.trans hle)
  ⟨p, w, 0, ⟨⟨hp.mono hle, hl, t.light', t.smoother⟩, hp.nonneg, h, .inr ⟨rfl, hp⟩⟩,
    (sub_zero _).symm⟩

/-- Contraction estimate for a chain of length `N`. -/
def Contracts (n N : ℕ) (δ q D : ℝ) : Prop :=
  ∀ {ε} (u : ℕ → TenF),
    (∀ i < N, r.Shift n δ ε (u i)) →
    (∀ i, i+1 < N → Match bc R (ydata (u i) (a+L)) (ydata (u (i+1)) a)) →
    size n bc R (ydata (u (N-1)) (a+L)) ≤ q * ynorm n (ydata (u 0) a) + D * ε

/-- Sufficiently many returns contract, for small enough data. Also allows
a source of size ε (comparison against zero instead of homogeneous flight). -/
theorem contraction (hn : 101 ≤ n) (hm : n ≤ m)
    (hd : Decay R a L s₀ g₀ n) {q : ℝ} (hq : 0 < q) :
    ∃ N : ℕ, 0 < N ∧ ∃ δ > 0, ∃ D, 1 ≤ D ∧ r.Contracts n N δ q D := by
  have h3 : 3 ≤ n := by omega
  obtain ⟨A, hA, ab⟩ := compress_bound h3 bc R
  obtain ⟨B, hB, bb⟩ := size_bound h3 r.cycle.radius bc
  let q' := q / (A*B)
  have hq' : 0 < q' := div_pos hq (mul_pos hA hB)
  obtain ⟨N, hN, δ, hδ, F, cc⟩ := r.compressed_contract hn hm hd hq'
  refine ⟨N, hN, δ, hδ, max 1 (B*F), le_max_left .., ?_⟩
  intro ε u hu match_seams
  choose! p w v cp he using hu
  have rb := cc p w v cp (by
    intro i hi
    rw [← he i (by omega), ← he _ hi]
    exact match_seams i hi)
  let x := ydata (w 0 - v 0) a
  let y := ydata (w (N-1) - v (N-1)) (a+L)
  have last := cp (N-1) (by omega)
  rw [he 0 hN, he (N-1) (by omega)]
  calc
    size n bc R y ≤ B * ‖compress n bc R y‖ :=
      bb (last.path.has _ r.right) (last.dataKeeps r.right)
    _ ≤ B * (q' * (A * ynorm n x) + F * ε) := by
      refine mul_le_mul_of_nonneg_left (rb.trans ?_) hB.le
      exact add_le_add (mul_le_mul_of_nonneg_left
        (ab ((cp 0 hN).path.has _ r.left)) hq'.le) le_rfl
    _ = q * ynorm n x + (B*F) * ε := by
      have cost : B * q' * A = q := by unfold q'; field_simp
      rw [mul_add, ← mul_assoc, ← mul_assoc, cost, mul_assoc]
    _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_right (le_max_right ..) last.nonneg)

end Rig

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.E5

module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.E5.Rig
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.FIRRobustDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.QSecant
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDivide
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.EO
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ev
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcParts
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSlopeParam
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondEPiece
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobProductsFields
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.CauchyCalculus
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.CauchySlice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.EvolutionCoeff
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HScale.WaveEvolutionTimeAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.FIRCylinder
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.FIRJets
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.LinearBlock.CylValid.FIRPeriod
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.LinearBlock.FIRRobust
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveRecipeEBlockAPI

/-!
# E5: secants converge even at the working stability index

The secant equation for the difference `w - v` of two corrections uses:
* the principal part at `w` itself;
* lower-order coefficients depending on derivatives through **second** order for `v`,
  but only through **first** order for `w`;
* exactly the original finite channel shape, with strictly delayed actuation.

On solutions small at index `n` (and `v` smoother), this gives a linear block
satisfying the precise robust-convergence hypotheses of the FIR theory.
See `Rig`.

Highlights:
* `Prepared.acceleration` proves exactness of the secant, including its channel term.
* `Stack` tracks strong torus Sobolev convergence on varying slices. The high derivatives
  are essential here: bare uniform convergence through a fixed low order would not control
  the compressed product at the desired index. Composition uses Nemytskii continuity in
  `Torus.Fld`; no derivative loss in the secant's rougher input.
* `Regime.robust` is the final convergence statement for the entire secant block.
  This applies even if the two inputs don't solve.
* `guard` gives a uniform torus estimate in a sufficiently small neighborhood.
* `squeeze` gives contraction for a long product of compressed evolutions
  in a sufficiently small neighborhood (using ray decay and stability).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.E5.Rig

set_option autoImplicit false
set_option synthInstance.maxSize 512
open scoped Accelerate

@[expose] public section
noncomputable section

open scoped EO

open Set Filter Topology ER Wave Cyl Cyl.Stow
open MeasureTheory

/-! ## Slope with parameters -/

section
variable {E F P : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- Two-input divided difference (along x to y). -/
def slope (f : E → F) (x y : E) : E →L[ℝ] F :=
  slopeMap f (x, y-x)

theorem slope_dead {f : E → F} {v : E}
    (h : ∀ (x : E) (t : ℝ), f (x + t • v) = f x)
    (x y) : slope f x y v = 0 := by
  have hv (z) : fderiv ℝ f z v = 0 := Recipe.dirZero (h z)
  rw [slope, slopeMap_def, intervalIntegral.integral_of_le zero_le_one]
  by_cases hi : Integrable (fun t : ℝ => fderiv ℝ f (x + t • (y-x))) (volume.restrict (Ioc 0 1))
  · rw [ContinuousLinearMap.integral_apply hi]
    simp only [hv, integral_zero]
  · rw [integral_undef hi]; rfl

variable [CompleteSpace F]

theorem slope_self (f : E → F) (x : E) : slope f x x = fderiv ℝ f x := by
  rw [slope, sub_self, slopeMap_zero]

theorem segment_point {x y : E} {t : ℝ} (ht : t ∈ uIcc 0 1) :
    x + t • (y-x) ∈ segment ℝ x y := by
  rw [uIcc_of_le zero_le_one] at ht
  rw [segment_eq_image']
  exact ⟨t, ht, rfl⟩

theorem slope_eval {f : E → F} {x y : E} (h : ∀ z ∈ segment ℝ x y, CAt 1 f z) :
    slope f x y (y-x) = f y - f x := by
  rw [slope, slopeMap_apply, add_sub_cancel]
  exact fun _ ht => h _ (segment_point ht)

theorem slope_reg {k : ℕ∞} {f : P → E → F} {x y : E} {p}
    (h : ∀ z ∈ segment ℝ x y, CAt (k+1) (Function.uncurry f) (p, z)) :
    CAt k (fun z => slope (f z.1) z.2.1 z.2.2) (p, x, y) := by
  have hf := contDiffAt_slopeMap_param (f := f) (k := k) (p := p) (x := x) (u := y-x) fun t ht =>
    h _ (segment_point ht)
  exact hf.comp (f := fun z : P × E × E => (z.1, z.2.1, z.2.2-z.2.1)) (p, x, y)
    (contDiffAt_id.fst.prodMk <| contDiffAt_id.snd.fst.prodMk
      (contDiffAt_id.snd.snd.sub contDiffAt_id.snd.fst))

end

/-! ## Definition of the secant block -/

variable {m : ℕ} {bc : Boundary} {R a L : ℝ} {s₀ : Settings} {g₀ : TenF}
  (r : Rig m bc R a L s₀ g₀)

local notation "W" => (strip a (a+L))
local notation "I" => (Icc a (a+L))

/-- Sensor row: divided difference from first jet of v to first jet of w. -/
def lead (i : Keys s₀) (z : X 4 × FirstJet × FirstJet) : FirstJet :=
  Recipe.row (slope (fun t => r.listen (z.1, t) i) z.2.1 z.2.2)

def send (b : Packet × FirstJet) (e : Bus s₀) := r.sym.low ((b.1, e), b.2)

/-- Actuator: column of the divided difference with respect to readings. -/
def gain (i : Keys s₀) (z : (Packet × FirstJet) × Bus s₀ × Bus s₀) :=
  Recipe.column (slope (r.send z.1) z.2.1 z.2.2) i

/-- Keep the enumeration and length, even for channels of zero receptivity or gain. -/
def channel (p : Payload) (w v : TenF) (i : Keys s₀) : LF IdS where
  sensor x := r.lead i (x, first v x, first w x)
  act x := r.gain i ((r.pack p x, first v x), r.read v, r.read w)

/-- Linear block for w-v; reduces to ordinary linearization for w=v. -/
def secant (p : Payload) (w v : TenF) : LinearBlock IdS where
  eqn := ((r.recipe p).freeze (r.read w)).secant w v
  channels := Finset.univ.toList.map (r.channel p w v)

theorem channel_self (p v i) : r.channel p v v i = (r.recipe p).lf v i := by
  unfold Recipe.lf channel lead gain
  simp only [read_eq, slope_self]
  rfl

theorem secant_self (p v) : r.secant p v v = (r.recipe p).block v := by
  unfold Recipe.block secant Recipe.linear
  rw [read_eq, QSym.secant_self, funext (r.channel_self p v)]

theorem secant_ref : r.secant r.ref 0 0 = r.base := r.secant_self _ _

theorem of_mem {p w v} {f} (h : f ∈ (r.secant p w v).channels) :
    ∃ i, r.channel p w v i = f := by
  obtain ⟨i, _, he⟩ := List.mem_map.mp h
  exact ⟨i, he⟩

variable {p : Payload} {w v : TenF} {i : Keys s₀} {x : X 4}

theorem sensor_support (h : (r.channel p w v i).sensor x ≠ 0) : x ∈ (r.recipe p).supp i := by
  by_contra hx
  apply h
  have he j : r.listen (x, j) i = 0 := Recipe.sensor_zero hx _
  funext k j
  apply slope_dead
  intro _ _
  rw [he, he]

theorem sensor_inside (h : (r.channel p w v i).sensor x ≠ 0) : x ∈ interior r.core :=
  (r.placed p).sub i (r.sensor_support h)

theorem channel_delay (h : (r.channel p w v i).sensor x ≠ 0) {y}
    (hy : (r.channel p w v i).act y ≠ 0) : x 0 < y 0 := by
  have hx := r.sensor_support h
  by_contra hxy
  apply hy
  apply slope_dead
  intro z t
  apply r.delay p (mem_univ y) (first v y)
  intro j hj
  have : j ≠ i := by
    rintro rfl
    exact hxy ((lt_add_of_pos_right _ r.step).trans_le (hj _ hx))
  simp [this]

theorem channel_off (hs : bc = .supp) (hx : x ∈ W) (ho : x.tail ∉ islands r.ρ) (p w v i) :
    (r.channel p w v i).act x = 0 := by
  apply slope_dead
  intro z t
  exact r.quiet hs p x ⟨hx, ho⟩ (first v x) _ _

/-! ## Exactness -/

/-- Baseline regularity and safety hypotheses. -/
structure Prepared (p : Payload) (w v : TenF) : Prop where
  packet : COn 1 (r.pack p) W
  reg : COn 2 w W
  reg' : COn 2 v W
  center : ∀ x ∈ W, ∀ z ∈ segment ℝ (v x) (w x), (r.pack p x).Safe z
  hear : ∀ x ∈ r.core, ∀ z ∈ segment ℝ (v x) (w x), Temporal (unpack (g₀ x + z))

theorem send_reg {k : ℕ∞} {c : Packet} {j : FirstJet} (h : c.Safe (j none)) (e) :
    CAt k (Function.uncurry r.send) ((c, j), e) :=
  ((r.sym_reg h e).low j rfl).comp
    (f := fun z : (Packet × FirstJet) × Bus s₀ => ((z.1.1, z.2), z.1.2)) ((c, j), e)
    ((contDiffAt_id.fst.fst.prodMk contDiffAt_id.snd).prodMk contDiffAt_id.fst.snd)

namespace Prepared
variable {r} (h : r.Prepared p w v)
include h

theorem center' (hx : x ∈ W) : (r.pack p x).Safe (first v x none) :=
  h.center x hx _ (left_mem_segment ..)

theorem mic {j} (hj : j ∈ segment ℝ (first v x) (first w x)) (i : Keys s₀) :
    CAt 2 (fun z => r.listen z i) (x, j) := by
  refine contDiffAt_pi.mp (r.listen_smooth fun hx => h.hear x hx _ ?_) i
  obtain ⟨s, t, hs, ht, he, rfl⟩ := hj
  exact ⟨s, t, hs, ht, he, rfl⟩

theorem lead_reg (x i) : CAt 1 (r.lead i) (x, first v x, first w x) := by
  have hj := slope_reg (k := 1) (f := fun y j => r.listen (y, j) i)
    (p := x) fun _ hj => h.mic hj i
  exact Recipe.row_cAt hj

theorem gain_reg {k : ℕ∞} (hx : x ∈ W) (i) :
    CAt k (r.gain i) ((r.pack p x, first v x), r.read v, r.read w) :=
  Recipe.column_cAt (slope_reg fun _ _ => r.send_reg (h.center' hx) _) i

theorem sensed (x i) :
    ∑ k, ∑ j, (r.channel p w v i).sensor x k j • first (w-v) x k j =
      r.heard w i x - r.heard v i x := by
  by_cases hx : x ∈ r.core
  · have hs : x ∈ W := hx.1
    have hd : first (w-v) x = first w x - first v x :=
      congrArg Slot.lower (Slot.slots_pds_sub (h.reg x hs) (h.reg' x hs))
    simp only [hd, channel, lead, Recipe.row_dot]
    exact slope_eval fun _ hj => ((h.mic hj i).lower one_le_two).right
  · have he : (r.channel p w v i).sensor x = 0 :=
      by_contra fun h => hx (interior_subset (r.sensor_inside h))
    rw [he, r.heard_off _ _ _ hx, r.heard_off _ _ _ hx]
    simp

/-- The linear channel readings are exactly the differences of readings. -/
theorem channel_read (i) :
    (r.channel p w v i).read (w-v) (pd 0 (w-v)) = r.read w i - r.read v i := by
  rw [read_apply, read_apply, ← integral_sub]
  · exact integral_congr_ae (.of_forall fun x => h.sensed x i)
  · exact r.listen_int (fun x hx => (h.reg x hx.1).lower (by decide))
      (fun x hx => h.hear _ hx _ (right_mem_segment ..)) _
  · exact r.listen_int (fun x hx => (h.reg' x hx.1).lower (by decide))
      (fun x hx => h.hear _ hx _ (left_mem_segment ..)) _

theorem force (hx : x ∈ W) :
    (r.secant p w v).force (w-v) (pd 0 (w-v)) x =
      ((r.recipe p).freeze (r.read w)).acc v x - ((r.recipe p).freeze (r.read v)).acc v x := by
  simp only [QSym.acc, QSym.vel, Recipe.freeze, add_sub_add_left_eq_sub]
  change _ = r.send (r.pack p x, first v x) (r.read w) - r.send (r.pack p x, first v x) (r.read v)
  let f := r.send (r.pack p x, first v x)
  have he := slope_eval (x := r.read v) (y := r.read w) (f := f)
    (fun z _ => (r.send_reg (h.center' hx) z).right)
  rw [← he, Recipe.force_columns _ (r.channel p w v) (slope f (r.read v) (r.read w))
    rfl (fun _ => rfl)]
  simp only [h.channel_read]
  rfl

/-- Exact difference formula: collect the variation of readings into
a channel force, then use local secant exactness. -/
theorem acceleration (hx : x ∈ W) :
    (r.secant p w v).acc (w-v) x = (r.recipe p).acc w x - (r.recipe p).acc v x := by
  have hs (z) (hz : z ∈ segment ℝ (v x) (w x)) :
      ((r.recipe p).freeze (r.read w)).Reg 1 x z := by
    rw [freeze]
    refine QSym.Reg.rebase ?_ ((h.packet x hx).prodMk contDiffAt_const)
    exact r.sym_reg (h.center x hx z hz) _
  rw [LinearBlock.acc, LinearBlock.vel, h.force hx, ← Coeff.acc]
  simp only [secant, QSym.secant_acc hs (h.reg x hx) (h.reg' x hx), Recipe.acc, read_eq]
  abel

end Prepared

/-! ## High Sobolev norm bookkeeping

We need `H^(n-1)` convergence, not merely `C^100`, for the equation
and the actuator coefficients. Track slices also at varying time.
We can then compose smooth formulas on convergent inputs to get
both hypotheses of validity (via `Stacked`) and hypotheses of
robust convergence.
-/

section
open Torus

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Convergence, through order 100 in jets and in torus Sobolev level s
on varying time slices. We include eventual regularity on the whole
(noncompact) strip. -/
structure Stack (s a L : ℝ) (f : ℋ (X 4 → E)) (g : X 4 → E) : Prop where
  low : JetsCv 100 (strip a (a+L)) f g
  reg : Ev (COn 100 f (strip a (a+L)))
  high : ∀ ⦃t : ℋ ℝ⦄, Ev (t ∈ Icc a (a+L)) → ∀ ⦃b⦄, Cv t b →
    ∃ u : ℋ (Fld 3 s E), ∃ v : Fld 3 s E,
      Cv u v ∧ Ev (u.val = slice f t) ∧ v.val = slice g b

variable {s : ℝ} {f : ℋ (X 4 → E)} {g : X 4 → E}

theorem Stack.bound (h : Stack s a L f g) :
    ∃ C : ℝ, 1 ≤ C ∧ Ev (∀ t ∈ I, Torus.Bd s (slice f t) C) := by
  refine of_huge fun c hc => Ev.forall_imp.mpr fun t ht => ?_
  obtain ⟨b, _, hb⟩ := exists_cv_mem isCompact_Icc ht
  obtain ⟨u, v, huv, he, -⟩ := h.high ht hb
  evt [he, hc.bound_one huv.dom] with he hu
  rw [← he]
  exact u.bd.mono hu

def Stacked (s a L : ℝ) (f : X 4 → E) : Prop :=
  COn 100 f (strip a (a+L)) ∧ ∃ C : ℝ, ∀ t ∈ Icc a (a+L), Torus.Bd s (slice f t) C

theorem Stack.stacked (h : Stack s a L f g) : Ev (Stacked s a L f) :=
  let ⟨_, _, hb⟩ := h.bound
  h.reg.and (hb.mono fun h => ⟨_, h⟩)

theorem Stack.at_time (h : Stack s a L f g) {t : ℋ ℝ} {b}
    (ht : Ev (t ∈ I)) (hb : Cv t b) {ε : ℝ} (he : 0 < ε) :
    Ev (Torus.Bd s (slice f t - slice g b) ε) := by
  obtain ⟨u, v, huv, hu, hv⟩ := h.high ht hb
  evt [hu, huv.ev (Metric.closedBall_mem_nhds _ he)] with hu hd
  rw [← hu, ← hv]
  exact (u - v).bd.mono (dist_eq_norm u v ▸ hd)

theorem Stack.uniform (h : Stack s a L f g) (hg : Stack s a L g g) {ε : ℝ} (he : 0 < ε) :
    Ev (∀ t ∈ I, Torus.Bd s (slice f t - slice g t) ε) := by
  refine Ev.forall_imp.mpr fun t ht => ?_
  obtain ⟨b, _, hb⟩ := exists_cv_mem isCompact_Icc ht
  evt [h.at_time ht hb (half_pos he), hg.at_time ht hb (half_pos he)] with h hg
  simpa only [sub_sub_sub_cancel_right, add_halves] using h.sub hg

theorem Stack.prod (h : Stack s a L f g) {u : ℋ (X 4 → F)} {v}
    (k : Stack s a L u v) :
    Stack s a L (fun x => (f x, u x)) (fun x => (g x, v x)) := by
  refine ⟨fun x hx y hy hp => (h.low x hx y hy hp).prodMk (k.low x hx y hy hp),
    (h.reg.and k.reg).mono (fun h x hx => (h.1 x hx).prodMk (h.2 x hx)), ?_⟩
  intro t ht b hb
  obtain ⟨f₁, f₂, h, h₁, h₂⟩ := h.high ht hb
  obtain ⟨u₁, u₂, k, k₁, k₂⟩ := k.high ht hb
  refine ⟨Fld.pair (f₁, u₁), Fld.pair (f₂, u₂),
    Fld.pair.continuous.continuousAt.tendsto.comp (h.prodMk_nhds k), ?_, ?_⟩
  · evt [h₁, k₁]; simp only [Fld.val_pair, h₁, k₁]; rfl
  · simp only [Fld.val_pair, h₂, k₂]; rfl

theorem Stack.const {x : ℋ E} {y} (h : Cv x y) : Stack s a L (fun _ => x) (fun _ => y) := by
  refine ⟨fun _ _ _ _ _ => .const h, .all (fun _ _ => contDiffAt_const), ?_⟩
  intro t _ b _
  exact ⟨_, _, h.post (Fld.const 3 s).continuous.continuousAt, .of_forall fun _ => rfl, rfl⟩

/-- Smooth composition through torus Sobolev fields. -/
theorem Stack.post [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (h : Stack s a L f g) (hs : 2 ≤ s) (G : E → F)
    (hf : Ev (∀ x ∈ W, CAt ⊤ G (f x))) (hg : ∀ x ∈ W, CAt ⊤ G (g x)) :
    Stack s a L (G ∘ f) (G ∘ g) := by
  refine ⟨fun x hx y hy hp => (h.low x hx y hy hp).smooth ((hg y hy).lower le_top),
    (hf.and h.reg).mono (fun h x hx => ((h.1 x hx).lower le_top).comp x (h.2 x hx)), ?_⟩
  have hs' : 0 < s := (by norm_num : (0 : ℝ) < 2).trans_le hs
  intro t ht b hb
  obtain ⟨u, v, h, hu, hv⟩ := h.high ht hb
  have hv' : ∀ x, CAt ⊤ G (v x) := by
    intro x
    rw [hv]
    exact hg _ (hb.mem_closed isClosed_Icc ht)
  refine ⟨Fld.post G u, Fld.post G v,
    h.post (Fld.cAt_post_top (lt_of_lt_of_le (by norm_num) hs) hv').continuousAt, ?_, ?_⟩
  · evt [ht, hf, hu]
    have hu' : ∀ x, CAt ⊤ G (u x) := by rw [hu]; exact fun _ => hf _ ht
    rw [Fld.val_post (u.has.post_top hs' hu'), hu]; rfl
  · rw [Fld.val_post (v.has.post_top hs' hv'), hv]; rfl

/-- Upgrade uniform slice convergence to varying-time, given path
continuity for the limit. -/
theorem Stack.of_path {k : ℕ}
    (hc : JetsCv 100 W f g) (hr : Ev (COn 100 f W)) (hg : HPath k I (slice g))
    (he : ∀ ε > 0, Ev (∀ t ∈ I, Torus.Bd k (slice f t - slice g t) ε)) :
    Stack k a L f g := by
  refine ⟨hc, hr, ?_⟩
  intro t ht b hb
  have hm := hb.mem_closed isClosed_Icc ht
  have cg := (hg.field b hm).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hb, ht⟩)
  have cd : Cv (Fld.bundle k (slice f t - slice g t)) 0 := by
    refine Metric.nhds_basis_closedBall.tendsto_right_iff.mpr (fun ε hε => ?_)
    evt [ht, he ε hε] with ht hd
    rw [Metric.mem_closedBall, dist_zero_right, ← Fld.bd_iff, Fld.val_bundle (hd t ht).has]
    exact hd t ht
  refine ⟨Fld.bundle k (slice f t - slice g t) + Fld.bundle k (slice g t), _,
    ?_, ?_, Fld.val_bundle (hg.has b hm)⟩
  · have h := cd.add cg
    rw [zero_add] at h
    exact h
  · evt [ht, he 1 zero_lt_one] with ht hd
    rw [Fld.val_add, Fld.val_bundle (hd t ht).has, Fld.val_bundle (hg.has t ht), sub_add_cancel]

theorem Stack.of_jets [FiniteDimensional ℝ E] {k : ℕ} (hk : 100 ≤ k)
    (hc : JetsCv k W f g) (hf : Ev (COn k f W ∧ SPer I f)) (hg : COn k g W ∧ SPer I g) :
    Stack k a L f g :=
  have hl : (100 : ℕ∞) ≤ k := by exact_mod_cast hk
  Stack.of_path (hc.lower hl) (hf.mono fun h => h.1.lower hl) (hPath_slice hg.1 hg.2)
    (fun _ => hc.slice_same (hf.mono fun h => h.2) hg.2)

end

/-! ## Torus validity

Expose the pointwise formula for local equation coefficients (`face`)
in terms of the packet, reading, first jet and slots. Reduce validity
to flux and bounds for this and the actuators. Sensor continuity is
easier; location and delay were accounted for from the start.
-/

variable {k : ℕ∞}

abbrev second (w : TenF) := slots w (pd 0 w)

theorem second_reg (h : CAt (k+2) w x) : CAt k (second w) x := by
  simpa only [SecondJet.fst] using (SecondJet.at_cAt h).fst

theorem second_per (hlt : a < a+L) (hp : SPer I v) (h : COn 2 v W) :
    SPer I (second v) := by
  intro t ht x z
  funext j
  simp only [slice, second, Slot.slots_pds]
  exact congrFun (hp.pds hlt h _ (by exact_mod_cast Slot.word_length j) _ ht _ _) _

def face (z : (Packet × Bus s₀) × FirstJet × Slots) :=
  r.sym.line z.1 z.2.1 z.2.2

theorem eqn (p w v) :
    (r.secant p w v).eqn =
      fun x => r.face ((r.pack p x, r.read w), first w x, second v x) := by
  funext x
  simp only [secant, freeze, QSym.secant, QSym.line_rebase]
  rfl

theorem principal (p w v) :
    (r.secant p w v).eqn.wp = fun x => r.sym.wp ((r.pack p x, r.read w), w x) := by
  rw [eqn]
  funext x
  exact QSym.line_p ..

namespace Prepared
variable {r} (h : r.Prepared p w v)
include h

theorem face_reg (hx : x ∈ W) :
    CAt k r.face ((r.pack p x, r.read w), first w x, second v x) :=
  QSym.line_reg fun _ hz => r.sym_reg (h.center _ hx _ hz) _

theorem good (hx : x ∈ W) : ((r.secant p w v).eqn.wp x).Good := by
  rw [principal]
  exact wp_good (h.center _ hx _ (right_mem_segment ..)).2

theorem sensor_cont (i) (hx : x ∈ W) : ContinuousAt (r.channel p w v i).sensor x :=
  (h.lead_reg x i).continuousAt.comp (f := fun x => (x, first v x, first w x))
    (continuousAt_id.prodMk <|
      (first_cAt (k := 1) (h.reg' x hx)).continuousAt.prodMk
        (first_cAt (k := 1) (h.reg x hx)).continuousAt)

end Prepared

theorem sensor_interior (h : (r.channel p w v i).sensor x ≠ 0) :
    x.tail ∈ interior (ball R) := by
  have hx := interior_mono r.core_box (r.sensor_inside h)
  apply mem_interior_iff_mem_nhds.mpr
  rw [← X.cons_tail x] at hx
  exact ((cAt_cons (k := 0) _ _).continuousAt.eventually
    (mem_interior_iff_mem_nhds.mp hx)).mono fun _ hy => hy.2

theorem islands_mono {b : ℝ} (hle : b ≤ R) : islands b ⊆ islands R :=
  fun _ ⟨z, hz⟩ => ⟨z, le_trans hz hle⟩

variable {r} in
theorem Prepared.valid (h : r.Prepared p w v)
    {s : ℝ} (hs : 6 ≤ s)
    (hf : Flux bc R I (r.secant p w v).eqn.wp)
    (he : Stacked (s-1) a L (r.secant p w v).eqn)
    (ha : ∀ i, Stacked (s-1) a L (r.channel p w v i).act) :
    (r.secant p w v).DomValid s bc (ball R) a (a+L) := by
  obtain ⟨hr, D, he⟩ := he
  have hi : (I).Nontrivial := ⟨_, r.left, _, r.right, r.lt.ne⟩
  have hwp (x) (hx : x ∈ W) : CAt 1 (r.secant p w v).eqn.wp x :=
    ((hr x hx).lower (by decide)).fst
  obtain ⟨M, hm⟩ := LinearEq.exists_low ordConnected_Icc isCompact_Icc hi
    hwp (fun _ hx => (hr _ hx).continuousAt.continuousWithinAt)
    (fun _ => h.good)
    (fun t ht => (he t ht).lower (by linarith only [hs]))
  have hd := r.proj.small.domain
  refine ⟨⟨r.lt.le, by linarith only [hs], ⟨M, D, ordConnected_Icc, isCompact_Icc, hm,
    (he _ r.left).nonneg, fun _ => by linarith only [hs], fun _ => he⟩, ?_⟩,
    hd, hf.outflow r.proj.small ?_, ?_, ?_⟩
  · intro f hf
    obtain ⟨i, rfl⟩ := r.of_mem hf
    exact ⟨fun _ hx => (h.sensor_cont i hx).continuousWithinAt,
      fun _ _ hs => hd.cube (interior_subset (r.sensor_interior hs)),
      fun _ hx => ((ha i).1 _ hx).continuousAt.continuousWithinAt, (ha i).2,
      fun _ _ _ hs _ ha => r.channel_delay hs ha⟩
  · exact fun t ht _ _ => congrArg Coeff.p ((he t ht).has.per _ _)
  · intro f hf
    obtain ⟨_, rfl⟩ := r.of_mem hf
    exact fun _ _ => r.sensor_interior
  · intro hs f hf
    obtain ⟨_, rfl⟩ := r.of_mem hf
    exact fun _ hx ho => r.channel_off hs hx (fun h => ho (islands_mono r.le h)) _ _ _ _

/-! ## Convergence to the reference -/

/-- A secant to be tested at level `n`. Neither input need solve the equation. -/
structure Test (n : ℕ) (δ : ℝ) (p : Payload) (w v : TenF) : Prop where
  allows : r.Allows δ p
  light : Light a L n δ w
  light' : Light a L n δ v
  smoother : JetsBd (n+2 : ℕ) v W δ

variable {n : ℕ} {δ μ : ℝ}

theorem test_ref (n) : r.Test n 0 r.ref 0 0 :=
  ⟨r.allows_ref, .zero le_rfl, .zero le_rfl, .zero⟩

variable {r} in
theorem Test.mono (h : r.Test n δ p w v) (hle : δ ≤ μ) : r.Test n μ p w v :=
  ⟨h.allows.mono hle, h.light.mono hle, h.light'.mono hle, h.smoother.mono hle⟩

variable {r} in
theorem Test.prepared (h : r.Test n δ p w v) (hm : r.Margin μ) (hd : δ ≤ μ) :
    r.Prepared p w v := by
  have seg (x) (hx : x ∈ W) (z) (hz : z ∈ segment ℝ (v x) (w x)) : ‖z‖ ≤ μ := by
    refine (mem_closedBall_zero_iff.mp ((convex_closedBall (0 : Ten ℝ) δ).segment_subset
      (mem_closedBall_zero_iff.mpr (h.light'.value hx))
      (mem_closedBall_zero_iff.mpr (h.light.value hx)) hz)).trans hd
  refine ⟨fun x hx => (h.allows.packet x hx).lower (by enat_omega),
    h.light.reg, h.light'.reg, fun x hx z hz => h.allows.safe hm hd hx (seg x hx z hz), ?_⟩
  intro x hx z hz
  exact hm.safe_ref hx (seg x hx.1 z hz)

theorem prepared_ref : r.Prepared r.ref 0 0 :=
  let ⟨_, h, hm⟩ := r.margin
  (r.test_ref m).prepared hm h.le

/-- Infinitesimal regime. Leave one extra index so when invoking
robustness at n, we also have validity at n+1 for the limit. -/
structure Regime (n : ℕ) (δ : ℋ ℝ) (p : ℋ Payload) (w v : ℋ TenF) : Prop where
  order : 101 ≤ n
  high : n ≤ m+1
  cv : Cv δ 0
  ev : Ev (r.Test n δ p w v)

theorem regime_ref (hn : 101 ≤ n) (hm : n ≤ m+1) : r.Regime n 0 r.ref 0 0 :=
  ⟨hn, hm, cv_const, .all (r.test_ref n)⟩

theorem small_cv {ε : ℋ ℝ} {u : ℋ TenF} (h : Ev (JetsBd k u W ε)) (hd : Cv ε 0) :
    JetsCv k W u 0 :=
  JetDom.cv (by simpa only [sub_zero] using JetDom.of_bd h) hd (fun _ _ => CAt.const _)

namespace Light
variable {ε : ℋ ℝ} {u : ℋ TenF} (h : Ev (Light a L n ε u)) (hd : Cv ε 0)
include h hd

theorem cv : JetsCv 102 W u 0 := small_cv (h.mono Light.jets) hd

theorem bus {s : ℝ} : Stack s a L (fun _ => r.read u) (fun _ => r.read 0) :=
  Stack.const (r.read_cv (fun x hx y hy hp => (cv h hd x hx y hy hp).lower (by decide))
    (fun _ hx => by simpa using r.cycle.temporal _ (r.core_box hx).2))

/-- Even in the rougher input, first jets are small at top slice order. -/
theorem stack (hn : 3 ≤ n) : Stack ↑(n-1 : ℕ) a L (first u) (first (0 : TenF)) := by
  let C := ‖YFld.jet (E := Ten ℝ) hn‖
  have cz : Cv (C * ε) 0 := by simpa using hd.const_mul C
  have e : first (0 : TenF) = 0 := funext first_zero
  refine Stack.of_path (fun x hx y hy hp => first_cv ((cv h hd x hx y hy hp).lower (by decide)))
    (h.mono fun h x hx => first_cAt ((h.jets.smooth x hx).lower (by decide)))
    (by rw [e]; exact HPath.zero) (fun _ hδ => ?_)
  evt [h, cz.ev (ge_mem_nhds hδ)] with h hb
  intro t ht
  have he : slice (first u) t = (ydata u t).jet :=
    funext fun x => (jet_ydata ((h.reg _ ht).diff (by decide))).symm
  rw [he, e, show slice (0 : X 4 → FirstJet) t = 0 from rfl, sub_zero]
  exact ((h.path.has t ht).jet_bd hn).mono
    ((mul_le_mul_of_nonneg_left (h.bound t ht) (norm_nonneg _)).trans hb)

end Light

namespace Regime

variable {r} {δ : ℋ ℝ} {p : ℋ Payload} {w v : ℋ TenF} (h : r.Regime n δ p w v)
include h

theorem prepared : Ev (r.Prepared p w v) := by
  obtain ⟨_, hμ, hm⟩ := r.margin
  evt [h.ev, h.cv.ev (ge_mem_nhds hμ)] with ht hd
  exact ht.prepared hm hd

theorem allows : Ev (r.Allows δ p) := h.ev.mono fun h => h.allows
theorem light : Ev (Light a L n δ w) := h.ev.mono fun h => h.light
theorem light' : Ev (Light a L n δ v) := h.ev.mono fun h => h.light'

theorem sensor_cv (i) (x : ℋ (X 4)) (hx : Ev (x ∈ W)) (y) (hc : Cv x y) :
    Cv ((r.channel p w v i).sensor x) ((r.channel r.ref 0 0 i).sensor y) := by
  have hy : y ∈ W := hc.mem_closed (isClosed_Icc.preimage (continuous_apply _)) hx
  have hn : 3 ≤ n := le_trans (by decide) h.order
  have hw := ((Light.stack h.light h.cv hn).low x hx y hy hc).val
  have hv := ((Light.stack h.light' h.cv hn).low x hx y hy hc).val
  exact Cv.post (hc.prodMk_nhds (hv.prodMk_nhds hw)) (r.prepared_ref.lead_reg y i).continuousAt

theorem second_stack : Stack ↑(n-1 : ℕ) a L (second v) (second (0 : TenF)) := by
  have hn := h.order
  have hk : (↑(n-1 : ℕ) : ℕ∞) + 2 ≤ ↑(n+2 : ℕ) := by enat_omega
  have hv := small_cv (h.ev.mono Test.smoother) h.cv
  have aux {p w v ε} (ht : r.Test n ε p w v) : COn ↑(n-1 : ℕ) (second v) W ∧ SPer I (second v) :=
    ⟨fun x hx => second_reg ((ht.smoother.smooth x hx).lower hk),
      second_per r.lt ht.light'.per ht.light'.reg⟩
  refine Stack.of_jets (by omega) ?_ (h.ev.mono aux) (aux (r.test_ref n))
  intro x hx y hy hp
  simpa only [SecondJet.fst] using (SecondJet.at_cv ((hv x hx y hy hp).lower hk)).fst

theorem pack_stack : Stack ↑(n-1 : ℕ) a L (r.pack p) (r.pack r.ref) := by
  have hm := h.high
  have hn := h.order
  have hk : (↑(n-1 : ℕ) : ℕ∞) ≤ ↑(m+10 : ℕ) := by enat_omega
  have aux {p ε} (ht : r.Allows ε p) : COn ↑(n-1 : ℕ) (r.pack p) W ∧ SPer I (r.pack p) :=
    ⟨ht.packet.lower hk, fun _ _ => per_hop (fun x _ z => ht.pack_hop x z)⟩
  exact Stack.of_jets (by omega)
    (fun x hx y hy hp => (r.pack_cv h.cv h.allows x hx y hy hp).lower hk)
    (h.allows.mono aux) (aux r.allows_ref)

-- Smooth postcomposition to get actuator and equation convergence.
-- These are the exact coefficients of our secant formula; for the
-- equation the Stack inputs record precisely the derivative budget.

theorem act_stack (i) :
    Stack (n-1) a L (r.channel p w v i).act (r.channel r.ref 0 0 i).act := by
  have hn := h.order
  rw [← Nat.cast_one, ← Nat.cast_sub (by omega)]
  have hp := h.pack_stack.prod (Light.stack h.light' h.cv (by omega))
  have hin := hp.prod ((Light.bus r h.light' h.cv).prod (Light.bus r h.light h.cv))
  exact hin.post (by exact_mod_cast show 2 ≤ n-1 from by omega) (r.gain i)
    (h.prepared.mono fun h _ hx => h.gain_reg hx i)
    (fun _ hx => r.prepared_ref.gain_reg hx i)

theorem eqn_stack : Stack (n-1) a L (r.secant p w v).eqn r.base.eqn := by
  have hn := h.order
  rw [← Nat.cast_one, ← Nat.cast_sub (by omega)]
  simp only [← r.secant_ref, eqn]
  have hp := h.pack_stack.prod (Light.bus r h.light h.cv)
  have hin := hp.prod ((Light.stack h.light h.cv (by omega)).prod h.second_stack)
  exact hin.post (by exact_mod_cast show 2 ≤ n-1 from by omega) r.face
    (h.prepared.mono fun h _ hx => h.face_reg hx)
    (fun _ hx => r.prepared_ref.face_reg hx)

theorem valid : Ev ((r.secant p w v).DomValid n bc (ball R) a (a+L)) := by
  have hn := h.order
  have hf : Ev (Flux bc R I (r.secant p w v).eqn.wp) := by
    simp only [principal]
    exact r.pack_flux h.cv h.allows (Light.cv h.light h.cv) (.inl rfl)
  have ha : Ev (∀ i, Stacked (n-1) a L (r.channel p w v i).act) :=
    eventually_all.mpr fun i => (h.act_stack i).stacked
  evt [hf, h.eqn_stack.stacked, ha, h.prepared] with hf he ha hp
  exact hp.valid (by exact_mod_cast show 6 ≤ n from by omega) hf he ha

theorem channels :
    CvList (LF.TorCv n a (a+L)) (r.secant p w v).channels r.base.channels := by
  rw [← r.secant_ref]
  simp only [secant]
  induction (Finset.univ (α := Keys s₀)).toList with
  | nil => exact .nil
  | cons i _ ih =>
    exact .cons ⟨fun _ _ hx hc => h.sensor_cv i _ hx _ hc,
      fun _ _ ht hb _ he => (h.act_stack i).at_time ht hb he⟩ ih

end Regime

theorem valid (hn : 101 ≤ n) (hm : n ≤ m+1) :
    r.base.DomValid n bc (ball R) a (a+L) := by
  rw [← r.secant_ref]
  exact (r.regime_ref hn hm).valid.exists.choose_spec

/-! ## The periodic leading block; Floquet input

The limiting block is the linearization of the rig. To apply the
robustness theorem:

* Supply a sufficiently regular, time-periodic backdrop for torus
  high-frequency propagation. These are the same local coefficients
  as the limit. Work with this version on the whole time axis,
  using the periodic Einstein settings.
* On the cylinder, the limiting block matches the physical one.
  So ray decay and compressed stability transfer (stability first
  transported in Sobolev index using ray decay).
* Feed in all the convergence from above.
-/

def echo : LinearEq IdS :=
  ((s₀.repeated a L).freeze g₀).eWave g₀ ∘ r.proj.move

theorem echo_spec :
    Cyl.Periodic r.echo L ∧ EqOn r.base.eqn r.echo W ∧ r.echo.Backdrop 25 univ := by
  obtain ⟨hr, hp, he⟩ := r.ok.e_periodic (l := 25) (by enat_omega)
    r.cycle.period r.cycle.periodic r.cycle.ends r.cycle.periodic_g
  have hp' : Cyl.Periodic r.echo L := by
    intro x
    simp only [echo, Function.comp_apply, Taper.move_shift]
    exact hp _
  have he' : EqOn r.base.eqn r.echo W :=
    fun _ hx => (r.ref_eqn hx).trans (he (r.proj.move_in hx))
  refine ⟨hp', he', ⟨fun x _ => (hr _ (r.proj.moved x)).comp x r.proj.move_cAt,
    fun _ _ => per_hop (fun _ _ _ => by simp [echo]), ?_⟩⟩
  intro x _
  obtain ⟨y, hy, j, rfl⟩ := fold_time a r.cycle.period x
  change (r.echo _).p.Good
  have hz := shift_periods (funext hp') j
  rw [show r.echo (y + X.cons _ _) = r.echo y from congrFun hz y, ← he' hy, ← r.secant_ref]
  exact r.prepared_ref.good hy

theorem ready (J) : HF.Ready r.echo J :=
  ⟨univ, isOpen_univ, subset_univ _, r.echo_spec.2.2⟩

open Wave.LinearBlock

theorem decay (h : Decay R a L s₀ g₀ n) :
    r.base.TorDecay r.echo n (ball R) a (a+L) :=
  torDecay_of r.proj.small.domain r.lt (r.ready _) (by
    rw [add_sub_cancel_left]; exact r.echo_spec.1)
    r.echo_spec.2.1 r.match_block.eqn h

theorem stable_compressed (hn : 101 ≤ n) (hm : n ≤ m) (hd : Decay R a L s₀ g₀ n) :
    IsStable (r.base.compressed n bc (ball R) a (a+L)) := by
  have hv := (r.cycle.piece.e (l := ↑(m+10 : ℕ)) (by enat_omega)).valid
  have hk : 200 ≤ m+10 := by have := r.order; omega
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast show 1 ≤ n from by omega
  have hn2 : (n : ℝ) + 10 ≤ ↑(m+10 : ℕ) := by exact_mod_cast Nat.add_le_add_right hm _
  rw [← hv.mono_eq hk hn1 hn2 (r.valid hn (by omega)) r.match_block]
  exact hv.stable_of_stable hk hn1 hn2 hd
    (hn1.trans (by exact_mod_cast hm)) (by exact_mod_cast le_rfl) r.stable

variable {r} in
/-- Robust convergence at the working index. -/
theorem Regime.robust {δ : ℋ ℝ} {p : ℋ Payload} {w v : ℋ TenF}
    (h : r.Regime n δ p w v) (hm : n ≤ m) :
    RobustCv r.echo n a (a+L) (r.secant p w v) r.base := by
  have hn := h.order
  have hv := (r.valid (n := n+1) (by omega) (by omega)).eqn
  rw [Nat.cast_add, Nat.cast_one] at hv
  refine RobustCv.of_smooth (h.valid.mono fun h => h.toTorValid)
    (r.valid hn h.high).toTorValid r.lt hv (r.ready _) r.echo_spec.2.1
    h.eqn_stack.low (fun _ he => h.eqn_stack.uniform ?_ he) h.channels
  simpa only [r.secant_ref] using (r.regime_ref hn h.high).eqn_stack

/-! ## Two quantitative consequences -/

theorem select {P : ℝ → ℝ → Prop} (h : ∀ δ c : ℋ ℝ, Tiny δ → Huge c → Ev (P δ c)) :
    ∃ δ > 0, ∃ C, 1 ≤ C ∧ P δ C := by
  obtain ⟨δ, hδ, C, hC, hall⟩ := quantify h
  exact ⟨δ, hδ, C, hC, hall δ ⟨hδ, le_rfl⟩⟩

/-- Solve estimates and hypotheses sufficient for exactness and validity. -/
structure Guard (n : ℕ) (C : ℝ) (p : Payload) (w v : TenF) : Prop where
  prepared : r.Prepared p w v
  valid : (r.secant p w v).DomValid n bc (ball R) a (a+L)
  bound : ∀ {z f d e}, (Y IdS).Bd n z d → (Y IdS).Mass n f (volume.restrict I) e →
    (Y IdS).Bd n ((r.secant p w v).run a (a+L) z f (a+L)) (C * (d + e))

/-- For all sufficiently small tests we have validity and a uniform
solve estimate. -/
theorem guard (hn : 101 ≤ n) (hm : n ≤ m) :
    ∃ δ > 0, ∃ C, 1 ≤ C ∧ ∀ {p w v}, r.Test n δ p w v → r.Guard n C p w v := by
  refine select fun δ c hd hc => Ev.forall_iff.mpr fun p => Ev.forall_iff.mpr fun w =>
    Ev.forall_imp.mpr fun v he => ?_
  have h : r.Regime n δ p w v := ⟨hn, by omega, hd.cv, he⟩
  obtain ⟨D, _, hb⟩ := (h.robust hm).uniform (h.valid.mono fun h => h.toTorValid)
    (r.valid hn h.high).toTorValid
  have hd : Ev (‖D‖ ≤ c) := hc.bound_one cv_const.dom
  evt [hb, hd, h.prepared, h.valid] with hb hd hp hv
  refine ⟨hp, hv, fun hz hf => (hb hz hf _ r.right).mono ?_⟩
  exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans hd) (add_nonneg hz.nonneg hf.nonneg)

theorem select_small {P : ℝ → Prop} (h : ∀ δ : ℋ ℝ, Tiny δ → Ev (P δ)) : ∃ δ > 0, P δ :=
  let ⟨_, hd, _, _, he⟩ := select (P := fun δ _ => P δ) (fun δ _ hd _ => h δ hd)
  ⟨_, hd, he⟩

/-- Small-norm product estimate with no joining hypotheses; each step
can be an arbitrary sufficiently small test. -/
theorem squeeze (hn : 101 ≤ n) (hm : n ≤ m) (hd : Decay R a L s₀ g₀ n)
    {q : ℝ} (hq : 0 < q) :
    ∃ N : ℕ, 0 < N ∧ ∃ δ > 0, ∀ {p : ℕ → Payload} {w v : ℕ → TenF},
      (∀ i < N, r.Test n δ (p i) (w i) (v i)) →
      ‖product n bc (ball R) a (a+L) (fun i => r.secant (p i) (w i) (v i)) N‖ ≤ q := by
  have he := (r.decay hd).contraction (r.valid hn (by omega))
    (r.stable_compressed hn hm hd) q hq
  obtain ⟨N, hn', he⟩ := ((eventually_gt_atTop 0).and he).exists
  refine ⟨N, hn', select_small (fun δ ht => Ev.forall_iff.mpr fun p => Ev.forall_iff.mpr fun w =>
    Ev.forall_imp.mpr fun v h => ?_)⟩
  have hr (i) (hi : i < N) : r.Regime n δ (p i) (w i) (v i) :=
    ⟨hn, by omega, ht.cv, h.mono fun h => h i hi⟩
  exact he (fun i => r.secant (p i) (w i) (v i)) (fun _ hi => (hr _ hi).valid)
    (fun _ hi => (hr _ hi).robust hm)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.E5.Rig

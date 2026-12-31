module

public import OAI.MathematicalPhysics.NewtonianGravity.One.Link.Design
public import OAI.MathematicalPhysics.NewtonianGravity.One.LinkSpec
public import OAI.MathematicalPhysics.NewtonianGravity.One.InputSpec
public import OAI.MathematicalPhysics.NewtonianGravity.One.Problem.StraightSpec
public import OAI.MathematicalPhysics.NewtonianGravity.One.Inverse
import OAI.MathematicalPhysics.NewtonianGravity.Jacobian
import OAI.MathematicalPhysics.NewtonianGravity.One.Jac
import OAI.MathematicalPhysics.NewtonianGravity.Est
import OAI.MathematicalPhysics.NewtonianGravity.VectorTactic.Vector
import OAI.MathematicalPhysics.NewtonianGravity.One.Weight
import OAI.MathematicalPhysics.NewtonianGravity.One.GeometryOps
import OAI.MathematicalPhysics.NewtonianGravity.One.Problem.Bridge.Basic

/-!
# Link estimates at an endpoint

First part of the geometric verification of the design. Size,
roundness, and volume factors of ellipsoids; then work at individual
endpoints to estimate mesh, local price, and aperture sizes.

* `World`: the basic asymptotic setup.
* `Site`, `Node`, `Cargo`: working ranges at one end of the edge,
  with and without node and key.

## Orders of magnitude for ellipsoids

Assume roundness: a given size for the map and reciprocal size for
lifting cost. We estimate the gauge, characteristic width, and
(by Gram determinants) volume factor in terms of this size.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.One.Link
open Filter Function MeasureTheory Module
open scoped FastNormed

variable {α : Type} {l : Filter α} {a w : α → ℝ}

section

variable {f g : α → ℝ}

theorem pow_le (h : ModLe l a f g) (n : ℕ) :
    ModLe l a (fun i => f i ^ n) (fun i => g i ^ n) := by
  induction n with
  | zero => simp only [pow_zero]; exact .refl ..
  | succ n ih => simp only [pow_succ]; exact ih.mul h

theorem pow_both (h : ModBoth l a f g) (n : ℕ) :
    ModBoth l a (fun i => f i ^ n) (fun i => g i ^ n) :=
  ⟨pow_le h.1 n, pow_le h.2 n⟩

variable {X : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [MeasureSpace X] [BorelSpace X] [Measure.IsAddHaarMeasure (volume : Measure X)]
  {F : α → X →L[ℝ] X}

theorem det_le (h : ModLe l a F w) :
    ModLe l a (fun i => (F i).det) (fun i => w i ^ finrank ℝ X) := by
  have n : ModLe l a (fun i => ‖F i‖) w := by growth [h]
  growth [pow_le n (finrank ℝ X), fun i => jac_eq_abs_det (F i),
    fun i => jac_le (F i) le_rfl]

end

variable {H X : Type}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- Well-shaped ellipsoid. -/
structure Shaped (l : Filter α) (a w : α → ℝ) (s : α → Ell H X) : Prop where
  pos : ∀ᶠ i in l, 0 < w i
  map : ModLe l a (fun i => (s i).map) w
  path : ∃ t : α → X × ℝ →L[ℝ] H,
    ModLe l a t (fun i => (w i)⁻¹) ∧ ∀ᶠ i in l, RightInverse (t i) (s i).map

namespace Shaped
variable {s : α → Ell H X} (h : Shaped l a w s)
include h

theorem surj : ∀ᶠ i in l, Surjective (s i).map :=
  let ⟨_, _, ht⟩ := h.path
  ht.mono fun _ hi => hi.surjective

theorem shape : ModLe l a (fun i => (s i).shape) w := by
  unfold Ell.shape
  growth [h.map, fun i =>
    (ContinuousLinearMap.fst ℝ X ℝ).opNorm_comp_le (s i).map]

theorem control : ModLe l a (fun i => (s i).control) w := by
  unfold Ell.control
  growth [h.map, fun i =>
    (ContinuousLinearMap.snd ℝ X ℝ).opNorm_comp_le (s i).map]

variable [CompleteSpace H] [CompleteSpace X]

theorem width_pos : ∀ᶠ i in l, 0 < (s i).width :=
  h.surj.mono fun _ => Ell.width_pos

variable [FiniteDimensional ℝ H] [FiniteDimensional ℝ X]

theorem factor_pos : ∀ᶠ i in l, 0 < (s i).factor :=
  h.surj.mono fun _ => Ell.factor_pos

theorem gauge (x : α → X × ℝ) :
    ModBoth l a (fun i => (s i).gauge (x i) * w i) x := by
  obtain ⟨t, m, ht⟩ := h.path
  growth [m, h.pos, h.map, fun i => (s i).gauge_nonneg (x i),
    ht.mono fun i hi => Ell.gauge_le hi.surjective (hi (x i)),
    h.surj.mono fun i hi => Ell.gauge_lower hi (x i)]

theorem width : ModBoth l a (fun i => (s i).width) w := by
  -- Measure gauge at unit control.
  have e : ∀ᶠ i in l, (s i).gauge (0, 1) ^ 2 = ((s i).width⁻¹) ^ 2 := by
    refine h.surj.mono fun i hi => ?_
    rw [Ell.gauge_sq hi, map_zero, norm_zero, zero_pow two_ne_zero, zero_add, Ell.standard,
      map_zero, sub_zero, one_div]
  growth [e, h.gauge fun _ => (0, 1)]

theorem sec : ModLe l a (fun i => sectionMap (s i).shape) (fun i => (w i)⁻¹) := by
  obtain ⟨t, m, ht⟩ := h.path
  refine ModLe.trans (.of_bound (ht.mono fun i hi => ?_)) m
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (t i)) fun x => ?_
  calc
    _ ≤ ‖t i (x, 0)‖ := section_shortest (Ell.surjective_shape hi.surjective)
      (congrArg Prod.fst (hi (x, 0)))
    _ ≤ ‖t i‖ * ‖(x, (0 : ℝ))‖ := (t i).le_opNorm _
    _ = _ := by rw [Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _)]

theorem mid : Moderate l a (fun i => (s i).mid) := by
  unfold Ell.mid
  growth [h.control, h.sec,
    fun i => (s i).control.opNorm_comp_le (sectionMap (s i).shape)]

end Shaped

variable [CompleteSpace H] [CompleteSpace X]

theorem norm_gram_le (F : H →L[ℝ] X) : ‖gram F‖ ≤ ‖F‖ ^ 2 :=
  (F.opNorm_comp_le _).trans_eq (by rw [dag, LinearIsometryEquiv.norm_map, sq])

variable [FiniteDimensional ℝ H] [FiniteDimensional ℝ X]

theorem norm_inverse_gram_le {F : H →L[ℝ] X} (h : Surjective F) :
    ‖(gram F).inverse‖ ≤ ‖sectionMap F‖ ^ 2 := by
  rw [← section_gram h]
  exact ((dag (sectionMap F)).opNorm_comp_le _).trans_eq (by
    rw [dag, LinearIsometryEquiv.norm_map, sq])

theorem det_identities {s : Ell H X} (h : Surjective s.map) :
    Ell.shapeFactor s.shape ^ 2 = (gram s.shape).det ∧
    Ell.shapeFactor s.shape ^ 2 * (gram s.shape).inverse.det = 1 := by
  let G := gram s.shape
  have hs := Ell.surjective_shape h
  have hp := Ell.shapeFactor_pos hs
  rw [Ell.shapeFactor_formula hs] at hp ⊢
  have hd : 0 < G.inverse.det := Real.sqrt_pos.mp (inv_pos.mp hp)
  rw [inv_pow, Real.sq_sqrt hd.le]
  refine ⟨(inv_eq_of_mul_eq_one_right ?_), inv_mul_cancel₀ hd.ne'⟩
  have e : G.inverse.comp G = ContinuousLinearMap.id ℝ X :=
    ContinuousLinearMap.ext fun x => (gram_invertible hs).inverse_apply_eq.mpr rfl
  have e' : G.inverse.det * G.det = 1 := by
    change LinearMap.det _ * LinearMap.det _ = _
    rw [← LinearMap.det_comp, ← ContinuousLinearMap.toLinearMap_comp, e]
    exact LinearMap.det_id
  exact e'

variable [MeasureSpace X] [BorelSpace X] [Measure.IsAddHaarMeasure (volume : Measure X)]

theorem Shaped.shapeFactor {s : α → Ell H X} (h : Shaped l a w s) :
    ModBoth l a (fun i => Ell.shapeFactor (s i).shape) (fun i => w i ^ finrank ℝ X) := by
  have f : ModLe l a (fun i => gram (s i).shape) (fun i => w i ^ 2) := by
    growth [h.shape, fun i => norm_gram_le (s i).shape]
  have g : ModLe l a (fun i => (gram (s i).shape).inverse) (fun i => (w i ^ 2)⁻¹) := by
    growth [h.sec, h.surj.mono fun i hi => norm_inverse_gram_le (Ell.surjective_shape hi)]
  have u := det_le f
  have v := det_le g
  simp only [inv_pow, pow_right_comm _ 2] at u v
  growth [u, v, h.surj.mono fun i hi => det_identities hi]

theorem Shaped.factor {s : α → Ell H X} (h : Shaped l a w s) :
    ModBoth l a (fun i => (s i).factor) (fun i => w i ^ (finrank ℝ X + 1)) := by
  simp only [pow_succ', Ell.factor]
  exact ⟨h.width.1.mul h.shapeFactor.1, h.width.2.mul h.shapeFactor.2⟩

end OAI.MathematicalPhysics.NewtonianGravity.One.Link

/-!
## Size and compatibility of the link ellipsoids

Each window reaches with moderate cost, so all pulses have the right
upper bound. We can plant any pair at a single edge with moderate cost in
width units. Thus `Shaped`. Seam and along-edge identities express exact
matching in the linearized problem.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.One.Link

/-- Bundle for use throughout this stage. -/
structure Setup (P : Problem) : Prop where
  layout : P.Layouts
  legible : P.Legible
  straight : P.Straight
  screen : P.ScreenOK
  input : P.GoodInput
  terminals : P.Terminals
  half : P.GoodHalf
  join : P.GoodJoin

open Problem Filter Set MeasureTheory
open scoped ENNReal FastNormed FastBox FastVolume

variable {P : Problem}

local notation "N" => (2 * P.period)

section

variable (q : P.Query)

/-- String of transfer maps from here. -/
def runM (j : ℕ) := (q.shift j).M

/-- Pulse from here. -/
def signal : ℕ → Transfer (X P) :=
  FIR.pulse N (fun i => Query.M ⟨q.x, i⟩) q.i

theorem signal_eq (j : ℕ) : signal q j =
    if j < N then FIR.bridge N (runM q) 0 (ContinuousLinearMap.fst ℝ (X P) ℝ) j
    else if j = N then .id ℝ _
    else FIR.bridge N (runM (q.shift N).next)
      (ContinuousLinearMap.fst ℝ (X P) ℝ ∘L runM q N) 0 (j - (N+1)) :=
  rfl

/-- Seed for this window. -/
def seed : H P →L[ℝ] X P × ℝ :=
  (q.shift N).w • FIR.row (FIR.slot N q.i)

theorem pulse_sum :
    (ell q .future).map = ∑ j ∈ Finset.range (2*N+1),
      signal (q.shift (-(j:ℤ))) j ∘L seed (q.shift (-(j:ℤ))) := rfl

end

/-- Scope for all the link estimates below. -/
structure World {α : Type} (l : Filter α) (q : α → P.Query) : Prop
    extends Scene l q, Setup P

variable {α : Type} {l : Filter α} {q : α → P.Query}
local notation "A" => fun i => Query.a (q i)
local notation "L" => fun i => Query.L (q i)
local notation "W" => fun i => Query.w (q i)
local notation "T" => fun i => Query.t (q i)

namespace World

variable (h : World l q)
include h

theorem reindex {β : Type} {l' : Filter β} {f : β → α} (hf : Tendsto f l' l) :
    World l' (q ∘ f) :=
  ⟨⟨h.query.comp hf⟩, h.toSetup⟩

theorem shift (j : ℤ) : World l (fun i => (q i).shift j) :=
  ⟨h.toScene.shift j, h.toSetup⟩

theorem next : World l (fun i => (q i).next) := h.shift 1

theorem pier (s : Side) : World l (fun i => (q i).pier s) :=
  ⟨h.toScene.pier s, h.toSetup⟩

theorem iso : ModIso l A (fun i => (q i).M) := h.straight.iso.reindex h.query

theorem bij : ∀ᶠ i in l, Function.Bijective (q i).M :=
  h.iso.invertible.mono fun _ ⟨e, he⟩ => he ▸ e.bijective

theorem unit_det : ModUnit l A (fun i => |(q i).M.det|) := by
  simp only [← jac_eq_abs_det]
  exact h.iso.jac

theorem mod_run (j : ℕ) : Moderate l A (fun i => runM (q i) j) :=
  (h.shift j).iso.moderate.scale (h.shift_scale j).1

theorem response : ∀ᶠ i in l, Function.Surjective (FIR.response N (runM (q i))) :=
  let ⟨_, _, r⟩ := h.straight.reach
  (h.query.eventually r).mono fun _ hr => FIR.surjective hr.2

theorem mod_sec : Moderate l A
    (fun i => sectionMap (FIR.response N (runM (q i)))) := by
  obtain ⟨B, m, r⟩ := h.straight.reach
  exact ((Moderate.const _).mul (m.comp_tendsto h.query)).of_le
    ((h.query.eventually r).mono fun _ hr => FIR.norm_section hr.2 (zero_le_one.trans hr.1))

private theorem evolve (j : ℕ) :
    Moderate l A (fun i => FIR.evolve N (runM (q i)) j) := by
  induction j with
  | zero => simp only [FIR.evolve]; exact .const _
  | succ j ih =>
    simp only [FIR.evolve]
    exact (Moderate.const _).clm_comp
      ((h.mod_run j).clm_comp (ih.clm_prod (.const _)))

private theorem bridge {a : α → ℝ} (hs : Subscale l A a)
    {x y : α → X P × ℝ →L[ℝ] X P} (hx : Moderate l a x) (hy : Moderate l a y)
    (j : ℕ) :
    Moderate l a (fun i => FIR.bridge N (runM (q i)) (x i) (y i) j) := by
  have hc : Moderate l a (fun i => FIR.controls N (runM (q i)) (x i) (y i)) :=
    (h.mod_sec.scale hs).clm_comp (hy.sub
      (((h.evolve N).scale hs).clm_comp ((Moderate.const _).clm_comp hx)))
  exact (((h.evolve j).scale hs).clm_comp (hx.clm_prod hc)).clm_prod
    ((Moderate.const _).clm_comp hc)

private theorem mod_signal (j : ℕ) :
    Moderate l A (fun i => signal (q i) j) := by
  simp only [signal_eq]
  split
  · exact h.bridge (.refl ..) (.const _) (.const _) _
  split
  · exact .const _
  · exact (h.shift N).next.bridge
      (((h.shift N).shift_scale 1).1.trans (h.shift_scale N).1)
      ((Moderate.const _).clm_comp (h.mod_run N)) (.const _) _

omit h in
private theorem mod_finite {E I : Type} [SeminormedAddCommGroup E] [Finite I]
    {a : α → ℝ} (f : I → E) (j : α → I) : Moderate l a (fun i => f (j i)) := by
  obtain ⟨c, hc⟩ := (finite_range (fun j => ‖f j‖)).bddAbove
  exact .of_bounded c (.of_forall fun i => hc ⟨j i, rfl⟩)

private theorem mod_seed : ModLe l A (fun i => seed (q i)) W := by
  have hrow : Moderate l A (fun i =>
      (FIR.row (FIR.slot N (q i).i) : H P →L[ℝ] X P × ℝ)) :=
    mod_finite _ _
  unfold seed
  growth [hrow, h.compare_shift P.w_regular N]

omit h in
private theorem mod_sum {E I : Type} [SeminormedAddCommGroup E]
    {a w : α → ℝ} {f : α → I → E} (hf : ∀ j, ModLe l a (fun i => f i j) w) (s : Finset I) :
    ModLe l a (fun i => ∑ j ∈ s, f i j) w := by
  classical
  induction s using Finset.induction with
  | empty => simp only [Finset.sum_empty]; exact ModLt.zero.le
  | insert _ _ hj ih => simp only [Finset.sum_insert hj]; exact (hf _).add ih

private theorem summand (j : ℕ) :
    ModLe l A (fun i => signal (q i) j ∘L seed (q i)) W := by
  growth [h.mod_seed, h.mod_signal j,
    fun i => (signal (q i) j).opNorm_comp_le (seed (q i))]

private theorem departing : Shaped l A W (fun i => ell (q i) .future) where
  pos := .of_forall fun i => (q i).w_pos
  map := by
    simp only [pulse_sum]
    refine mod_sum (fun j => (((h.shift _).summand j).scale (h.shift_scale _).1).trans
      (h.compare_shift P.w_regular _).1) _
  path := by
    refine ⟨fun i => (q i).w⁻¹ • FIR.plant N (q i).i, ?_, ?_⟩
    · have m : Moderate l A (fun i => (FIR.plant N (q i).i : X P × ℝ →L[ℝ] H P)) :=
        mod_finite FIR.insertRow _
      growth [m]
    · refine .of_forall fun i x => ?_
      rw [smul_apply, map_smul, Link.plant, inv_smul_smul₀ (q i).w_pos.ne']

theorem shaped (s : Side) : Shaped l A W (fun i => ell (q i) s) := by
  cases s
  · exact h.departing
  obtain ⟨t, m, ht⟩ := h.departing.path
  refine ⟨h.departing.pos, ?_, (fun i => t i ∘L (q i).M.inverse), ?_, ?_⟩
  · change ModLe l A (fun i => (q i).M ∘L (ell (q i) .future).map) W
    growth [h.iso.moderate, h.departing.map,
      fun i => (q i).M.opNorm_comp_le (ell (q i) .future).map]
  · growth [m, h.iso.moderate_inverse,
      fun i => (t i).opNorm_comp_le (q i).M.inverse]
  · filter_upwards [ht, h.iso.invertible] with i hi inv x
    change (q i).M ((ell (q i) .future).map (t i ((q i).M.inverse x))) = _
    rw [hi, inv.self_apply_inverse]

theorem gauge : ∀ᶠ i in l, ∀ x,
    (ell (q i) .past).gauge ((q i).M x) = (ell (q i) .future).gauge x := by
  filter_upwards [(h.shaped .past).surj, h.bij] with i hs hb
  exact Ell.gauge_comp (surj _) hs hb.injective (fun _ => rfl)

theorem factor_edge : ∀ᶠ i in l,
    (ell (q i) .past).factor = |(q i).M.det| * (ell (q i) .future).factor := by
  filter_upwards [(h.shaped .past).surj, h.bij] with i hs hb
  exact Ell.factor_comp (surj _) hs hb (fun _ => rfl)

/-- Shape seam across a processor. -/
theorem seam : ∀ᶠ i in l, (ell (q i) .past).shape = (ell (q i).next .future).shape := by
  -- The query filter means: eventually in experiment, for every index.
  -- Thus here we can use reachability simultaneously on all windows.
  have e : ∀ᶠ q in P.queries, Function.Surjective (FIR.response N (runM q)) :=
    response (q := id) ⟨⟨tendsto_id⟩, h.toSetup⟩
  filter_upwards [(P.query_iff.mp h.query).eventually (P.eventually_queries.mp e)] with i hi
  refine ContinuousLinearMap.ext fun z =>
    FIR.band_step N (fun j => Query.M ⟨(q i).x, j⟩)
      (FIR.seeds N (fun j => Query.w ⟨(q i).x, j⟩) FIR.row)
      hi (Nat.mul_pos (by decide) P.period_pos) (q i).i z

end World

/-!
## Node and aperture

Basic estimates at an endpoint: mesh, site guard, price density,
and budget for the cap width.
-/

/-!
### Indexing the mesh

Pitch, winding, node standardization; and interface to Joining.
-/

section

/-! #### Basic scales -/

theorem stride_bounds (q : P.Query) :
    (stride q : ℝ) ≤ q.w⁻¹ ∧ q.w⁻¹ ≤ (stride q : ℝ) * 2 := by
  have e : q.w⁻¹ = (2 : ℝ) ^ (P.W * q.n) := by
    rw [Query.w, Real.rpow_neg q.L_pos.le, inv_inv]
    change (2 ^ q.n : ℝ) ^ P.W = _
    rw [← Real.rpow_natCast_mul (by positivity), mul_comm]
  have hn := mul_nonneg P.margin.pos.le (Nat.cast_nonneg (α := ℝ) q.n)
  rw [e, stride, Nat.cast_pow, Nat.cast_ofNat]
  constructor
  · rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le one_le_two (Nat.floor_le hn)
  · rw [← pow_succ, ← Real.rpow_natCast, Nat.cast_add, Nat.cast_one]
    exact Real.rpow_le_rpow_of_exponent_le one_le_two (Nat.lt_floor_add_one _).le

namespace World

variable (h : World l q)
include h

theorem farL : Tendsto L l atTop := P.tendsto_L.comp h.query

theorem spanW : Tiny l A W ∧ ModUnit l L W :=
  ⟨h.tiny_w, P.w_unit.comp_tendsto h.query⟩

theorem spanT : ModLt l A T W ∧ ModUnit l L T :=
  ⟨by growth [h.tiny_w, fun i => (q i).t_le, fun i => (q i).t_pos],
    P.t_unit.comp_tendsto h.query⟩

theorem pitch_size :
    ModBoth l A (fun i => pitch (q i)) (fun i => ((q i).L * (q i).w)⁻¹) := by
  unfold pitch
  growth [h.spanW, fun i => stride_bounds (q i)]

theorem spanP :
    ModLt l A (fun i => pitch (q i)) W ∧
    ModLt l A (fun i => (q i).L⁻¹) (fun i => pitch (q i)) := by
  constructor <;>
    growth [h.pitch_size, h.spanW, h.farL, fun i => (q i).w_L]

theorem spin_size (s : Side) : ModBoth l A (fun i => spin (q i) s) T :=
  h.compare_pier P.t_regular s

theorem wind : ModUnit l A (fun i => (q i).ω) :=
  (h.layout.ω_unit.modUnit P.above_a).comp_tendsto h.query

theorem ω_pos : ∀ᶠ i in l, 0 < (q i).ω :=
  (h.query.eventually h.layout.exact).mono fun _ hi =>
    (inv_pos.mpr (P.layoutCap_pos _)).trans_le (hi.cap .future).wind.1

end World

section

variable (q : P.Query) (s : Side)

/-- Total winding at the seat center. -/
def centerWind (c : C P) := c.gr.zeta * q.ω

/-- Winding at node. -/
def winding (j : ℤ) := (j : ℝ) * pitch q

/-- Mesh latitude, and its corresponding center and unit in node units. -/
def latitude (j : ℤ) (c : C P) :=
  (ell q s).standard c.xi (control q j c)
def pole (c : C P) :=
  (q.ω + (ell q s).mid c.xi) / spacing q c.gr
def room (c : C P) := (ell q s).width / spacing q c.gr

variable {q} (j : ℤ) {c : C P}

theorem standard (hc : c.gr ∈ harbor q) :
    (j - pole q s c) / room q s c = latitude q s j c := by
  unfold room pole latitude Ell.standard control mesh
  est [spacing_pos hc]

theorem mesh_wind (hc : c.gr ∈ harbor q) :
    winding q j - centerWind q c = control q j c * c.gr.zeta := by
  unfold centerWind winding control mesh spacing
  est [zeta_pos hc]

theorem mesh_gap (q : P.Query) (c : C P) :
    gapPair q j c = q.fiberProj (c.1, winding q j) := by
  refine Prod.ext rfl ?_
  change control q j c = winding q j / c.gr.zeta - q.ω
  unfold winding control mesh spacing
  est

end

theorem span_pier (q : P.Query) (s : Side) (c : C P) :
    (spanAt q c).q s = q.pier s := by cases s <;> rfl

/-! #### Sites and nodes of the mesh -/

section
variable (l q)

/-- Working at one seat, at either end. -/
structure Site (c : α → C P) : Prop extends World l q where
  safe : ∀ᶠ i in l, (c i).gr ∈ harbor (q i)
  xi : ModLe l A (fun i => (c i).xi) W
  beta : ModLe l A (fun i => (c i).beta) W

/-- Specifying also a node, within the intended bounds on the control. -/
structure Node (j : α → ℤ) (c : α → C P) : Prop extends Site l q c where
  bound : ModLe l A (fun i => control (q i) (j i) (c i)) W

end

variable {j : α → ℤ} {c : α → C P}

theorem zeta_unit {g : α → G P} (h : ∀ᶠ i in l, g i ∈ harbor (q i)) :
    ModUnit l A (fun i => (g i).zeta) := by
  unfold Gr.zeta
  growth [h.mono fun _ hi => (Gr.rim_box (harbor_rim hi)).2.2.1,
    h.mono fun _ hi => (Gr.rim_box (harbor_rim hi)).2.2.2]

namespace Site

variable (h : Site l q c)
include h

theorem reindex {β : Type} {l' : Filter β} {f : β → α} (hf : Tendsto f l' l) :
    Site l' (q ∘ f) (c ∘ f) :=
  ⟨h.toWorld.reindex hf, hf.eventually h.safe, h.xi.comp_tendsto hf, h.beta.comp_tendsto hf⟩

theorem range : Bridge.Range l (fun i => spanAt (q i) (c i)) c where
  query := h.query
  valid := .of_forall fun i => ⟨(c i).gr.zeta, fun s => by rw [span_pier]; rfl⟩
  gr := h.safe.mono fun _ hi =>
    (Metric.mem_closedBall.mp (harbor_rim hi)).trans (by unfold Gr.width; est)
  xi := h.xi
  beta := h.beta

theorem stationed (s : Side) :
    Bridge.Stationed l (fun i => spanAt (q i) (c i)) s c :=
  h.join.stationed s h.range

theorem anchored : ∀ᶠ i in l,
    ∀ᶠ c' in nhds (c i), spanAt (q i) c' = spanAt (q i) (c i) := by
  filter_upwards [h.query.eventually (pier_cuts_ok h.screen), h.safe] with i hc hi
  exact continuousAt_id.fst.fst.snd.snd.tendsto.eventually (booking_fixed hc hi)

theorem secure (s : Side) (z : α → P.D.Z) (hz : ∀ᶠ i in l, ‖z i‖ ≤ 1/4) :
    ∀ᶠ i in l, Linkage.Secure ((q i).pier s) (c i, z i) := by
  have small : ∀ᶠ i in l, ‖(c i).xi‖ ≤ Real.sqrt (((q i).pier s).w) ∧
      ‖(c i).beta‖ ≤ Real.sqrt (((q i).pier s).w) := by
    growth [h.xi, h.beta, h.spanW, h.compare_pier P.w_regular s,
      fun i => ((q i).pier s).w_pos]
  filter_upwards [h.safe, hz, small] with i hg hi hs
  have hm := harbor_rim hg
  exact ⟨harbor_patch hg, Gr.time_range hm, Gr.dye_range hm, harbor_clear hg s,
    Gr.rim_box hm, hs.1, hs.2, hi, (harbor_visible hg s).2⟩

theorem zeta : ModUnit l A (fun i => (c i).gr.zeta) :=
  zeta_unit h.safe

theorem spacing_size :
    ModBoth l A (fun i => spacing (q i) (c i).gr) (fun i => pitch (q i)) := by
  unfold spacing
  growth [h.zeta]

theorem center_unit : ModUnit l A (fun i => centerWind (q i) (c i)) := by
  unfold centerWind
  growth [h.zeta, h.wind]

theorem pole_size (s : Side) :
    ModBoth l A (fun i => pole (q i) s (c i)) (fun i => (pitch (q i))⁻¹) := by
  unfold pole
  growth [h.spacing_size, h.wind, h.xi, (h.shaped s).mid, h.tiny_w]

theorem room_size (s : Side) :
    ModBoth l A (fun i => room (q i) s (c i)) (fun i => (q i).w / pitch (q i)) := by
  unfold room
  growth [h.spacing_size, (h.shaped s).width]

theorem of_latitude (s : Side)
    (hm : Moderate l A (fun i => latitude (q i) s (j i) (c i))) : Node l q j c := by
  unfold latitude Ell.standard at hm
  refine ⟨h, ?_⟩
  growth [hm, h.xi, (h.shaped s).width, h.spanW, (h.shaped s).mid]

end Site

namespace Node

variable (h : Node l q j c)
include h

theorem reindex {β : Type} {l' : Filter β} {f : β → α} (hf : Tendsto f l' l) :
    Node l' (q ∘ f) (j ∘ f) (c ∘ f) :=
  ⟨h.toSite.reindex hf, h.bound.comp_tendsto hf⟩

theorem positive : ∀ᶠ i in l, 0 < j i := by
  have b := h.bound
  unfold control mesh at b
  have hr : ∀ᶠ i in l, 0 < (j i : ℝ) := by
    growth [b, h.tiny_w, h.wind, h.ω_pos, h.safe.mono fun _ => spacing_pos]
  exact hr.mono fun _ hi => Int.cast_pos.mp hi

theorem winds : ∀ᶠ i in l,
    (spanAt (q i) (c i)).ωn (laps (q i) (j i)) = winding (q i) (j i) := by
  refine h.positive.mono fun i hi => ?_
  dsimp only [laps, Bridge.ωn, spanAt, Query.booking, winding, pitch]
  rw [Nat.cast_mul, ← Int.cast_natCast, Int.toNat_of_nonneg hi.le]
  est

theorem over : ModLe l A
    (fun i => winding (q i) (j i) - centerWind (q i) (c i)) W := by
  growth [h.bound, h.zeta, h.safe.mono fun i hi => mesh_wind (j i) hi]

theorem book {k : α → K P} (hk : ModLe l A k W) :
    Bridge.Booked l (fun i => spanAt (q i) (c i)) (fun i => laps (q i) (j i)) c k :=
  ⟨h.range, h.over.congr_left (h.winds.mono fun _ eq => congrArg (· - _) eq.symm), hk⟩

theorem level_mod (s : Side) :
    Moderate l A (fun i => level (q i) s (j i) (c i)) := by
  unfold level gapPair
  growth [h.spanW, h.xi, h.bound,
    (h.shaped s).gauge (fun i => ((c i).xi, control (q i) (j i) (c i)))]

theorem latitude_mod (s : Side) :
    Moderate l A (fun i => latitude (q i) s (j i) (c i)) :=
  (h.level_mod s).of_le ((h.shaped s).surj.mono fun _ hi => Ell.standard_le hi _ _)

end Node

theorem Site.of_over (h : Site l q c)
    (hm : ModLe l A (fun i => winding (q i) (j i) - centerWind (q i) (c i)) W) : Node l q j c :=
  ⟨h, by growth [hm, h.zeta, h.safe.mono fun i hi => mesh_wind (j i) hi]⟩

theorem Scene.radius_bounds (h : Scene l q) (p : Layer) :
    ∀ᶠ i in l, 0 < radius (q i) p ∧ radius (q i) p < 1 :=
  h.border.mono fun _ b => b.radius_range p

theorem World.admitted {p : Layer} (h : World l q)
    (ha : ∀ᶠ i in l, Admits (q i) p (j i) (c i)) : Node l q j c := by
  have ha' := ha.mono fun _ => admits_iff.mp
  have hl : Moderate l A (fun i => level (q i) .future (j i) (c i)) := by
    refine .of_bounded 1 ?_
    filter_upwards [ha', h.border] with i hi b
    unfold level
    rw [Real.norm_of_nonneg (Ell.gauge_nonneg ..)]
    exact (hi.2.1.trans (b.radius_range p).2).le
  have pair : ModLe l A (fun i => ((c i).xi, control (q i) (j i) (c i))) W := by
    unfold level gapPair at hl
    growth [hl, (h.shaped .future).gauge (fun i => ((c i).xi, control (q i) (j i) (c i)))]
  refine ⟨⟨h, (ha'.and h.border).mono (fun _ ⟨hi, b⟩ => b.sub hi.1),
    pair.fst, ?_⟩, pair.snd⟩
  growth [ha'.mono fun _ hi => hi.2.2, h.spin_size .future, h.spanT,
    h.radius_bounds p]

/-- Mesh-vs-gauge tolerance test. -/
theorem fits (r : Setup P) :
    ∀ᶠ q in P.queries, ∀ g ∈ harbor q, ∀ z : ℝ, |z| ≤ spacing q g →
      (ell q .future).gauge (0, z) ≤ coin q := by
  suffices ht : ∀ᶠ q in P.queries, ∀ x : G P × ℝ,
      x.1 ∈ harbor q ∧ |x.2| ≤ spacing q x.1 →
        (ell q .future).gauge (0, x.2) ≤ coin q from
    ht.mono fun _ hh g hg z hz => hh (g, z) ⟨hg, hz⟩
  apply every
  intro α l q x s hx
  have h : World l q := ⟨s, r⟩
  have hz := hx.mono fun _ hi => hi.2
  unfold spacing at hz
  unfold coin
  growth [hz, zeta_unit (hx.mono fun _ hi => hi.1),
    h.spanP, h.spanW, h.big, (h.shaped .future).gauge (fun i => (0, (x i).2))]

end

/-!
### Invariant price on the seat

On a site, the density of Input behaves as the natural density scale
times a tame unit. Likewise the ask (density divided by group weight).
-/

section

private theorem weight_sigma {g : G P} (hg : g ∈ Gr.rim _) : 0 < g.sigma :=
  one_half_pos.trans_le (Gr.rim_box hg).2.1.1

private theorem weight_cd {g : G P} (hg : g ∈ Gr.rim _) :
    ContDiffAt ℝ 1 (weight P) g :=
  (Gr.analyticAt_weight P.D.hd (weight_sigma hg) _).contDiffAt

theorem fair (P : Problem) : Gr.Fair (weight P) where
  smooth _ hg := (weight_cd hg).contDiffWithinAt
  pos _ hg := Gr.weight_pos P.D.hd (weight_sigma hg) _
  flat _ _ := by unfold weight; apply Gr.weight_angle <;> rfl

theorem World.levels (h : World l q) :
    Tiny l A (fun i => (q i).e) ∧ Tiny l A (fun i => (q i).ang) := by
  have hv := h.query.eventually P.query_valid
  constructor
  · growth [h.tiny_w, hv.mono fun i => (q i).e_le]
  · growth [h.tiny_w, hv.mono fun i => (q i).ang_le]

/-- Panel-dependent density on a seat, without the factor. -/
def rho (q : P.Query) (c : C P) :=
  (q.enc (q.panel c.gr.zeta)).rho q.e q.ang c

theorem density_eq (q : P.Query) (c : C P) :
    q.density c = q.factor * rho q c := by
  rw [q.factor_enc (q.panel c.gr.zeta)]
  rfl

theorem ask_eq (q : P.Query) (c : C P) :
    ask q c = q.factor * (rho q c / weight P c.gr) := by
  rw [ask, density_eq, mul_div_assoc]

namespace Site

variable {c : α → C P} (h : Site l q c)
include h

theorem rim : ∀ᶠ i in l, (c i).gr ∈ Gr.rim _ :=
  h.safe.mono fun _ hg => harbor_rim hg

theorem moderate : Moderate l A c :=
  (h.range.scene.moderate.prod (h.tiny_w.of_modLe h.xi).moderate).prod
    (h.tiny_w.of_modLe h.beta).moderate

theorem weight_good :
    (∀ᶠ i in l, 0 < weight P (c i).gr) ∧
    ModUnit l A (fun i => weight P (c i).gr) ∧
    Tame 1 l A (fun i => (c i).gr) (fun _ => weight P) := by
  have t : Tame 1 l A (fun i => (c i).gr) (fun _ => weight P) :=
    .of_compact Gr.rim_compact h.rim (fun _ => weight_cd)
  obtain ⟨b, hb, hb'⟩ := (fair P).lower
  exact ⟨h.rim.mono fun _ hg => (fair P).pos hg,
    by growth [t.moderate, hb, h.rim.mono fun _ => hb' _], t⟩

variable (s : Side)

theorem visit : Seating.Visit l (fun i => (q i).pier s)
    (fun i => ((q i).pier s).panel (c i).gr.zeta) (fun i => (c i).gr)
    (fun i => ((q i).pier s).e) (fun i => ((q i).pier s).ang) c where
  query := (h.pier s).query
  panel := .of_forall fun _ => ⟨_, rfl⟩
  box := h.rim.mono fun _ hg => Gr.rim_box hg
  energy := (h.pier s).levels.1
  angular := (h.pier s).levels.2
  seat := (h.tiny_w.of_modLe h.range.center_le).scale (h.pier_scale s).1

theorem anchor {c' : α → C P} (e : Tiny l A (fun i => c' i - c i)) :
    ∀ᶠ i in l, spanAt (q i) (c' i) = spanAt (q i) (c i) := by
  filter_upwards [h.safe, h.query.eventually (pier_cuts_ok h.screen),
    h.spend e.symm.fst.fst.snd.snd] with i hc hq he
  exact booking_near hq hc he

theorem rho_good :
    (∀ᶠ i in l, 0 < rho ((q i).pier s) (c i)) ∧
    ModUnit l A (fun i => rho ((q i).pier s) (c i)) ∧
    Tame 1 l A c (fun i => rho ((q i).pier s)) := by
  have v := h.visit s
  have t := h.input.tame v.toBatch
  have a := (h.pier_scale s).1
  let p i := (q i).pier s
  let y i := ((p i).e, (p i).ang, c i)
  have ty : Tiny l (fun i => (p i).a)
      (fun i => y i - (0, 0, Seat.center _ (c i).gr)) := by
    change Tiny _ _ (fun i =>
      ((p i).e - 0, (p i).ang - 0, c i - Seat.center _ (c i).gr))
    simp only [sub_zero]
    exact v.energy.prod (v.angular.prod v.seat)
  refine ⟨(h.input.warm v).mono (fun _ x => x.positive), ModUnit.scale ?_ a, ?_⟩
  · have g := t.rho.tiny (x' := y) ty
    change ModUnit l (fun i => ((q i).pier s).a)
      (fun i => rho ((q i).pier s) (c i))
    dsimp only [y, p] at g
    unfold rho
    growth [g, t.unit]
  · have pair : Tame 1 l A c (fun i u => (((q i).pier s).e, ((q i).pier s).ang, u)) :=
      (Tame.const (v.energy.moderate.scale a)).prod
        ((Tame.const (v.angular.moderate.scale a)).prod (Tame.id h.moderate))
    refine (pair.trans ((t.rho.move (x' := y) ty).scale a)).congr ?_
    refine ((h.reindex (micro_fst (l := l) (a := A) (x := c))).anchor
      (c' := Prod.snd) tiny_micro).mono fun i he => ?_
    have hp : ((q i.1).pier s).panel i.2.gr.zeta =
        ((q i.1).pier s).panel (c i.1).gr.zeta :=
      congrArg (fun b => b.p s) he
    rw [rho, hp]

theorem density_pos : ∀ᶠ i in l, 0 < ((q i).pier s).density (c i) := by
  refine (h.rho_good s).1.mono fun i hi => ?_
  rw [density_eq]
  exact mul_pos (Query.factor_pos _) hi

theorem density_tame :
    Tame 1 l A c (fun i => ((q i).pier s).density) (fun i => (q i).factor) := by
  have u : ModLe l A (fun i => ((q i).pier s).factor) (fun i => (q i).factor) :=
    (h.compare_pier P.factor_regular s).1
  exact ((Tame.const_weight u).mul (h.rho_good s).2.2).congr
    (.of_forall fun _ => (density_eq _ _).symm)

theorem density_size :
    ModBoth l A (fun i => ((q i).pier s).density (c i)) (fun i => (q i).factor) := by
  simp only [density_eq]
  growth [(h.rho_good s).2.1, h.compare_pier P.factor_regular s]

theorem ask_pos : ∀ᶠ i in l, 0 < ask ((q i).pier s) (c i) :=
  ((h.density_pos s).and h.weight_good.1).mono fun _ hi => div_pos hi.1 hi.2

theorem ask_tame :
    Tame 1 l A c (fun i => ask ((q i).pier s)) (fun i => (q i).factor) :=
  (h.density_tame s).div
    ((Tame.id h.moderate).fst.fst.trans h.weight_good.2.2) h.weight_good.2.1

theorem ask_size :
    ModBoth l A (fun i => ask ((q i).pier s) (c i)) (fun i => (q i).factor) := by
  unfold ask
  growth [h.density_size s, h.weight_good.2.1]

end Site

end

/-!
### Aperture budget

From the defining width balance, we size the aperture for the two-dimensional
middle label (`cap`) and that for the thick coordinates of the codec (`thick`).
Both are comparable to the spin width.
-/

section

open Module

section

variable (P)

theorem dimX : finrank ℝ (X P) = shapeDim P.D.p P.D.d :=
  finrank_shape P.hp P.D.hd

theorem dimB : finrank ℝ (B P) = spinDim P.D.d := by
  simp [B, Spinor, finrank_prod, V, spinDim]
  omega

theorem dimKey : spinDim P.D.d + 2 = 2 * P.D.d := by
  unfold spinDim
  have := P.D.two_le
  omega

theorem dimK : finrank ℝ (K P) = 2 * P.D.d := by
  change finrank ℝ (B P × ℝ × ℝ) = _
  rw [finrank_prod, dimB, finrank_prod, finrank_self]
  exact dimKey P

end

def thick (q : P.Query) (s : Side) (c : C P) :=
  (budgetZ q s c * q.L ^ P.D.d) ^ ((↑(2 * P.D.d) : ℝ)⁻¹)

theorem spinVol_eq (q : P.Query) (s : Side) :
    spinVol q s = spin q s ^ spinDim P.D.d := by rw [spinVol, power, dimB]

theorem spinVol_pos (q : P.Query) (s : Side) : 0 < spinVol q s :=
  pow_pos (spin_pos q s) _

private theorem ideal_budget (q : P.Query) :
    (q.L * q.w)⁻¹ /
      (q.factor * q.t ^ spinDim P.D.d * q.w ^ (shapeDim P.D.p P.D.d + 1)) =
    q.L⁻¹ ^ P.D.d * q.t ^ (2 * P.D.d) := by
  have e := q.balance
  rw [two_mul, add_assoc, dimKey, pow_add, pow_add q.w] at e
  rw [inv_pow, pow_succ]
  vector [q.factor_pos, q.t_pos, q.L_pos, q.w_pos, e,
    pow_pos q.w_pos (shapeDim P.D.p P.D.d), pow_pos q.t_pos (spinDim P.D.d),
    pow_pos q.L_pos P.D.d]

variable {c : α → C P}

theorem World.spinVol_size (h : World l q) (s : Side) :
    ModBoth l A (fun i => spinVol (q i) s) (fun i => (q i).t ^ spinDim P.D.d) := by
  simp only [spinVol_eq]
  exact pow_both (h.spin_size s) _

namespace Site
variable (h : Site l q c)
include h

theorem budget_pos (s : Side) : ∀ᶠ i in l, 0 < budgetZ (q i) s (c i) := by
  filter_upwards [h.safe, h.ask_pos s, (h.shaped s).factor_pos] with i hg ha hf
  exact div_pos (spacing_pos hg) (mul_pos (mul_pos ha (spinVol_pos _ _)) hf)

theorem budget_size (s : Side) :
    ModBoth l A (fun i => budgetZ (q i) s (c i))
      (fun i => (q i).L⁻¹ ^ P.D.d * (q i).t ^ (2 * P.D.d)) := by
  have f := (h.shaped s).factor
  rw [dimX] at f
  unfold budgetZ
  growth [f, h.ask_size s, h.spacing_size, h.pitch_size, h.spinVol_size s,
    fun i => ideal_budget (q i)]

theorem thick_pos (s : Side) : ∀ᶠ i in l, 0 < thick (q i) s (c i) :=
  (h.budget_pos s).mono fun i hb => Real.rpow_pos_of_pos (mul_pos hb (pow_pos (q i).L_pos _)) _

theorem thick_pow (s : Side) : ∀ᶠ i in l,
    thick (q i) s (c i) ^ (2 * P.D.d) = budgetZ (q i) s (c i) * (q i).L ^ P.D.d :=
  (h.budget_pos s).mono fun i hb =>
    Real.rpow_inv_natCast_pow (mul_pos hb (pow_pos (q i).L_pos _)).le
      (by have := P.D.two_le; omega)

theorem thick_size (s : Side) : ModBoth l A (fun i => thick (q i) s (c i)) T := by
  have e := h.thick_pow s
  have b := h.budget_size s
  rcases P.D.hd with d | d <;>
    norm_num only [d] at e b <;>
    growth [e, b, h.farL]

end Site

/-- A seat, node and key within shape-scale bounds. -/
structure Cargo (l : Filter α) (q : α → P.Query) (j : α → ℤ) (c : α → C P)
    (k : α → K P) : Prop extends Node l q j c where
  key : ModLe l (fun i => (q i).a) k (fun i => (q i).w)

variable {j : α → ℤ} {k : α → K P}

theorem Node.empty (h : Node l q j c) : Cargo l q j c (fun _ => 0) :=
  ⟨h, ModLt.zero.le⟩

namespace Cargo

variable (h : Cargo l q j c k)
include h

theorem reindex {β : Type} {l' : Filter β} {f : β → α} (hf : Tendsto f l' l) :
    Cargo l' (q ∘ f) (j ∘ f) (c ∘ f) (k ∘ f) :=
  ⟨h.toNode.reindex hf, h.key.comp_tendsto hf⟩

theorem booked :
    Bridge.Booked l (fun i => spanAt (q i) (c i)) (fun i => laps (q i) (j i)) c k :=
  h.book h.key

theorem flights (s : Side) :
    Bridge.Flights l (fun i => spanAt (q i) (c i)) s (fun i => laps (q i) (j i)) c k :=
  h.join.flights s h.booked

theorem D_size (s : Side) :
    ModBoth l A (fun i => D (q i) s (j i) (c i) (k i)) (fun i => (q i).L⁻¹ ^ P.D.d) :=
  (h.flights s).D

theorem D_pos (s : Side) : ∀ᶠ i in l, 0 < D (q i) s (j i) (c i) (k i) :=
  (h.flights s).exact.mono fun _ hi => hi.D_pos

theorem D_cont (s : Side) : ∀ᶠ i in l,
    ContinuousAt (Function.uncurry (D (q i) s (j i))) (c i, k i) := by
  filter_upwards [(h.flights s).exact, h.anchored] with i hi ha
  apply hi.D_cont.congr
  filter_upwards [continuousAt_fst.tendsto.eventually ha] with x hx
  unfold Function.uncurry D
  rw [hx]

end Cargo

namespace Node

variable (h : Node l q j c)
include h

private theorem base_pos (s : Side) : ∀ᶠ i in l,
    0 < D (q i) s (j i) (c i) 0 * spinVol (q i) s.flip :=
  (h.empty.D_pos s).mono fun _ hd => mul_pos hd (spinVol_pos _ _)

theorem cap_pos (s : Side) : ∀ᶠ i in l, 0 < cap (q i) s (j i) (c i) :=
  ((h.budget_pos s).and (h.base_pos s)).mono fun _ hb =>
    Real.sqrt_pos.mpr (div_pos hb.1 hb.2)

theorem cap_paid (s : Side) : ∀ᶠ i in l,
    D (q i) s (j i) (c i) 0 * (spinVol (q i) s.flip * cap (q i) s (j i) (c i) ^ 2)
      = budgetZ (q i) s (c i) := by
  filter_upwards [h.budget_pos s, h.base_pos s] with i hb hd
  rw [cap, Real.sq_sqrt (div_pos hb hd).le, ← mul_assoc, mul_div_cancel₀ _ hd.ne']

theorem cap_size (s : Side) :
    ModBoth l A (fun i => cap (q i) s (j i) (c i)) T := by
  have b := h.budget_size s
  simp only [← dimKey P, pow_add] at b
  growth [b, h.cap_paid s, h.spinVol_size s.flip, h.empty.D_size s, h.base_pos s]

theorem cap_ok : ∀ᶠ i in l, CapOK (q i) (j i) (c i) := by
  let s := Side.future
  filter_upwards [h.cap_pos s, h.safe, h.base_pos s, h.empty.D_cont s, h.ask_pos s,
    (h.ask_tame s).cd, (h.shaped s).factor_pos] with i hp hg hd dd ap da fp
  refine ⟨hp, ContinuousAt.sqrt (ContinuousAt.div ?_ ?_ hd.ne')⟩
  · exact (continuousAt_const.div continuousAt_id.fst.fst.snd.snd (zeta_pos hg).ne').div
      ((da.continuousAt.mul continuousAt_const).mul continuousAt_const)
      (mul_pos (mul_pos ap (spinVol_pos _ _)) fp).ne'
  · exact (dd.comp (f := fun v => (v, 0)) (continuousAt_id.prodMk continuousAt_const)).mul
      continuousAt_const

end Node

end

end OAI.MathematicalPhysics.NewtonianGravity.One.Link

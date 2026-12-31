module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.OutwardExactAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRSOutwardExactPane
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Outward.Exact.CorePrice
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRSOutwardExactShapeAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.House.Material
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.House.Cov
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Boiler.Steam
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Boiler.Plate
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.House.KnitWeft
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.House.CameraFacts
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Storm.Roll

/-!
# Carrying the chamber solver through the chart

Compare PRS III.G1 (feedback cost), III.I (use of stable inverses).
We prove that

* the Cartesian-chamber transports are isomorphisms of supported
  problems, at polynomial cost through high Sobolev levels;
* the chamber estimate for peeling, `Bearing`, still holds for the
  operator including the solver-only actuator, as this modification
  is cheap (we also show it's affordable for the energy argument);
* we can transport the mild solver back to Cartesian, with freedom to
  switch the principal part to that of a nearby rough metric.

The last solver is for exact correction. In its construction we let the
output multiplier change to keep the input multiplier fixed; this helps
match the principal part without losing derivatives to the multipliers.
Compare with the paraproduct operator in PRS III.I. Here we use estimates
directly in terms of the change of metric in spacetime Sobolev norms.

Notation:

* `pay`: polynomial budget for station in context; `lv`: macro budget.
* `ρ`: the larger of the working chamber radii, 0.13.
* `both`: apply a real operator to both components.
* `wind`: transport (see `Weave`, `Weft`).
* `Move`: negligible change of metric from station.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.House.Knit

set_option autoImplicit false

noncomputable section

open scoped VacuumCollapse.Extensions.Matrix FilterAll

open Ultra Cyl Storm Boiler Set Function EAlg Outward.Exact
open WJ Filter
open Render (VField)
open scoped Topology Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

sb_fix_matrix

local notation "lv" => Budget.level 1
local notation "ρ" => (0.13 : ℝ)

theorem leView : ρ ≤ 0.139 := by norm_num
theorem leCollar : ρ ≤ 0.1381 := by norm_num
theorem leExtend : ρ ≤ 0.14 := by norm_num

/-!
## Solver at the station
-/

/-! ### Elementary norms and displacement -/

section
variable {b : Bool} {B : Budget}

theorem mul_cost {r : Hy ℝ → Hy ℝ → Prop} [GRel r B]
    {a : Hy ℝ} {M : Hy (Mat 10 10)} {x : Hy (Ten ℝ)} {v : Hy (Ten ℝ)}
    (h : Ev (v = M *ᵥ x)) (hM : r ‖M‖ 1) (hx : ‖x‖ ≲[B] a) :
    r ‖v‖ a := by
  have hc := B.of_bound (Bound.const ‖(mulVecB : Mat 10 10 →L[ℝ] Ten ℝ →L[ℝ] Ten ℝ)‖)
  have h' := GRel.mul_left (GRel.mul_right hc hM) hx
  simp only [one_mul] at h'
  refine GRel.pre (B.of_bound (.of_le (.of_forall (norm_nonneg _)) ?_)) h'
  filter_upwards [h] with _ he
  rw [he]
  exact mulVecB.le_opNorm₂ M x

theorem symm_norm (u : Ground (Ten ℂ)) (i : Fin 2) (y : V 4) :
    ‖(spin.symm u i).uncurry y‖ ≤ ‖u.uncurry y‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j => le_trans ?_ (norm_le_pi_norm _ j)
  rw [Ground.uncurry_apply, spin_symm_apply]
  fin_cases i
  · exact Complex.abs_re_le_norm _
  · exact Complex.abs_im_le_norm _

theorem spin_norm (v : Fin 2 → Ground (Ten ℝ)) (y : V 4) :
    ‖(spin v).uncurry y‖ ≤ ‖(v 0).uncurry y‖ + ‖(v 1).uncurry y‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j => ?_
  rw [uncurry_spin]
  exact (Complex.norm_le_abs_re_add_abs_im _).trans
    (add_le_add (norm_le_pi_norm ((v 0).uncurry y) j) (norm_le_pi_norm ((v 1).uncurry y) j))

variable {M : Hy (V 4 → Mat 10 10)} {p : Hy ℕ} {u : Hy (Ground (Ten ℂ))}

def patch (P : ℝ) : Set (V 4) :=
  {y | y 0 ∈ Icc 0 P ∧ rad (sp y) ≤ 0.13}

theorem displacement_eq (p : ℕ) (h : Fabric) :
    Brick.displacement p b h = dn (patch (shift p)) 1 (h ∘ putAt b) := by
  rw [Brick.displacement, dn, show (0.130 : ℝ) = 0.13 by norm_num]
  simp only [Pi.one_apply, one_mul]
  rfl

theorem displacement_unwind (hM : ∀ x : Hy (V 4), ‖M x‖ ≲[B] 1)
    (hu : Ev (Continuous u.uncurry)) (i : Fin 2) :
    Brick.displacement p b (unwind b M u i) ≲[B] dn (cell (shift p)) 1 u.uncurry := by
  have hs (P : ℝ) : MeasurableSet (patch P) :=
    (isClosed_Icc.preimage (continuous_apply _)).measurableSet.inter
      (isClosed_le (continuous_rad.comp continuous_sp) continuous_const).measurableSet
  have hst (P : ℝ) : patch P ⊆ cell P :=
    fun _ hx => ⟨hx.1, Ha.mem_cube_of_rad (hx.2.trans (by norm_num))⟩
  simp only [displacement_eq]
  refine dn_compare_subset (.of_forall (hs _)) (filter_all _ => compact_cell _)
    (filter_all _ => hst _) (.of_forall continuousOn_const)
    (.of_forall fun _ _ => zero_le_one) (hu.mono fun h => h.continuousOn) ?_
  intro y hy
  simp only [Pi.one_apply, one_mul, sq, Function.comp_apply]
  suffices ‖unwind b M u i (putAt b y)‖ ≲[B] ‖u.uncurry y‖ from this.mul this
  refine mul_cost (x := (spin.symm u i).uncurry y) ?_ (hM (putAt b y)) ?_
  · exact hy.mono fun h => unwindR_apply b M _ (h.2.trans leExtend)
  · exact B.of_bound (.of_le (.of_forall (norm_nonneg _)) (.of_forall (symm_norm ..)))

theorem wind_point {P a : Hy ℝ} {r : Hy ℝ → Hy ℝ → Prop} [GRel r B]
    {f : Hy (Fin 2 → Fabric)}
    (hM : ∀ y : Hy (V 4), Ev (rad (sp y) ≤ ρ) → r ‖M (putAt b y)‖ 1)
    (hs : Ev (∀ i, support (f i) ⊆ zone b 0.13))
    (hf : ∀ (i : Fin 2) (x : Hy (V 4)), ‖f i x‖ ≲[B] a)
    (y : Hy (V 4)) (hy : Ev (y ∈ cell P)) :
    r ‖(wind b M f).uncurry y‖ a := by
  by_cases h : Ev (rad (sp y) ≤ 0.13)
  · have c (i : Fin 2) : r ‖(windR b M (f i)).uncurry y‖ a :=
      mul_cost (h.mono fun h => windR_apply b M _ (h.trans leExtend))
        (hM y h) (hf i (putAt b y))
    refine GRel.pre (B.of_bound (.of_le (.of_forall (norm_nonneg _)) ?_))
      (GRel.add (c 0) (c 1))
    exact .of_forall (spin_norm (fun i => windR b M (f i)) y)
  · refine GRel.pre (B.of_bound (Bound.of_ev_eq ?_)) GRel.zero
    filter_upwards [hy, hs, ev_not.mpr h] with _ hy hs h
    rw [norm_eq_zero]
    refine wind_inBall _ _ hs _ _ ?_
    rw [Ha.mem_outer, Ha.torRad_eq hy.2]
    exact not_le.mp h

end

theorem cd_point {b : Budget} {f : Hy Fabric} {a : Hy ℝ}
    (hf : f ≲g[b, cdGauge 0] a) (x : Hy (V 4)) : ‖f x‖ ≲[b] a :=
  let ⟨_, h, c⟩ := hf
  GRel.pre (.of_le (.of_forall (norm_nonneg _)) (h.mono fun g => CdBall.eval g _)) c

theorem wind_sub (b : Bool) (M M' : V 4 → Mat 10 10) (f : Fin 2 → Fabric) :
    wind b (M - M') f = wind b M f - wind b M' f := by
  rw [wind_eq, wind_eq, wind_eq, ← map_sub]
  congr 1
  funext i
  simp only [Pi.sub_apply, windR, LinearMap.comp_apply, ← map_sub]
  congr 1
  funext x
  simp only [Pi.sub_apply, multiply_apply, Matrix.sub_mulVec]

/-! ### Local conjugation formulas -/

def both (op : Fabric → Fabric) (h : Fin 2 → Fabric) (i : Fin 2) : Fabric :=
  op (h i)

abbrev wave (b : Bool) (g : Fabric) (d : VField) : Ground (LC SymIx ℝ) :=
  Ground.curry (Pof b g d)

def probe : Fin 2 → ℂ := ![1, -Complex.I]

theorem pairing_probe (u : Ground (Ten ℂ)) (i : Fin 2) :
    pairing u (probe i) = spin.symm u i := by
  funext t x j
  fin_cases i
  · exact pairing_re u t x j
  · exact pairing_im u t x j

theorem coat_component (b : Bool) (g : Fabric) (h : Fin 2 → Fabric) (i : Fin 2)
    {y : V 4} (hy : rad (sp y) ≤ 0.138) :
    (pairing (coat b g h) (probe i)).uncurry y = outL b g y *ᵥ h i (putAt b y) := by
  rw [pairing_probe, coat, wind_eq, spin.symm_apply_apply]
  exact coatR_apply b g _ hy

theorem coat_jet (b : Bool) (g : Fabric) (h : Fin 2 → Fabric) (i : Fin 2)
    {y : V 4} (hy : rad (sp y) ≤ ρ) :
    j2 (pairing (coat b g h) (probe i)).uncurry y =
      j2 (fun z => outL b g z *ᵥ h i (putAt b z)) y := by
  apply j2_congr
  have he : ∀ᶠ z in 𝓝 y, rad (sp z) < 0.138 :=
    (continuous_rad.comp continuous_sp).continuousAt (gt_mem_nhds
      (lt_of_le_of_lt hy (by norm_num)))
  exact he.mono fun _ h => coat_component _ _ _ _ h.le

/-- Use chamber covariance of the metric operator. -/
theorem conjugate_point [CovAPI] {b : Bool} {d : VField} {g : Fabric}
    {h : Fin 2 → Fabric}
    (hs : outSlice g) (hg : IsCd 2 g) (hd : IsCd 1 d) (hc : ∀ i, IsCd 2 (h i))
    (hu : (coat b g h).Class 2 univ) (i : Fin 2) {y : V 4} (hy : rad (sp y) ≤ ρ) :
    (spin.symm (feed b g (both (band d g) h)) i).uncurry y =
      (spin.symm (wcC (wave b g d) (coat b g h)) i).uncurry y := by
  rw [feed, wind_eq, spin.symm_apply_apply,
    windR_thread _ _ _ (hy.trans (by norm_num)),
    ← pairing_probe, ← op_off _ hu, pairing_op,
    Ground.uncurry_apply, mach_off _ (Class_pairing hu _) (mem_univ _) _,
    ← Ground.uncurry_apply (pairing _ _).j2, Ground.uncurry_j2, coat_jet _ _ _ _ hy,
    wave, Ground.curry_apply, tx_sp, Pof_apply _ _ _ (hy.trans (by norm_num))]
  have hz := putAt_ne b y
  exact (out_band (hs b y (hy.trans leView)) (hg.contDiffAt hz)
    (hd.contDiffAt hz) ((hc i).contDiffAt hz)).symm

theorem via_pair {u v : Ground (Ten ℂ)} {y : V 4}
    (h : ∀ i, (spin.symm u i).uncurry y = (spin.symm v i).uncurry y) :
    u.uncurry y = v.uncurry y := by
  funext j
  rw [← spin.apply_symm_apply u, ← spin.apply_symm_apply v, uncurry_spin, uncurry_spin, h, h]

theorem rooms_cd {s p : ℕ} {z : Circle} {A : Set (V 4)}
    {h : Fin 2 → Fabric} (hs : 8 ≤ s) (hh : (rooms p z A s).mem h) (i : Fin 2) :
    IsCd 2 (h i) :=
  h4_isCd (k := 2) (by omega) ((rooms_mem.mp hh).2.2 i)

/-! ### The station kit -/

/-- Shared resources for the estimates. -/
structure Kit (D : Desk) (G : Hy Fabric) (B : Hy Box) (R : Bool → Hy (V 4 → ℝ)) : Prop where
  raw : D.RawOK
  weight : D.WeightOK R
  gust : D.Gust G R
  mat : D.Material (Budget.poly 0 D.K) G

  band_run (b : Bool) (z : Hy Circle) (s : ℕ) : 8 ≤ s →
    Runs (Budget.poly 0 D.K) (rooms D.p z (zone b ρ) s) (rooms D.p z (zone b ρ) (s - 2))
      (both (band D.d G))
  box_run (b : Bool) (z : Hy Circle) (s : ℕ) : 8 ≤ s →
    Runs (Budget.poly 0 D.K) (rooms D.p z (zone b ρ) s) (rooms D.p z (zone b ρ) (s - 2))
      (both (B.addBand D.d G))
  hush : Brick.Hush D.p D.d G B
  bearing (b : Bool) (z : Hy Circle) : Bearing D.K D.P z ρ (wcC (wave b G D.d))
  plan (b : Bool) : PlanT D.K D.P ρ (wave b G D.d)
  pan (b : Bool) : Ev (Pan (0 : ℕ) D.p b G D.d)

theorem buildKit [PriceAPI] [Brick.Sense] [WeatherAPI] [MaterialAPI] [PlateAPI] [SteamAPI]
    {D : Desk} {G : Hy Fabric} {B : Hy Box} {R : Bool → Hy (V 4 → ℝ)}
    (hc : D.Cert B) (hr : D.WeightOK R) (hg : D.Gust G R) (hd : D.Dew G)
    (hf : Brick.Cuff B R) : Kit D G B R := by
  have raw := hc.toRawOK
  have fee := PriceAPI.gust raw hg
  have film := raw.report.gust hg
  have act := Outward.Exact.amp raw.p_std hc.std hc.playing film.level
  have radius : ρ ∈ Icc (0.12 : ℝ) 0.13 := ⟨by norm_num, le_rfl⟩
  refine {
    raw := raw
    weight := hr
    gust := hg
    mat := MaterialAPI.material raw film hg.echo
    band_run b z s hs := ?_
    box_run b z s hs := ?_
    hush := hc.hush hg.toGustLow hr hf
    bearing b z := ?_
    plan b := SteamAPI.plan raw hc.stock hr hg hd b radius
    pan b := ((PlateAPI.pantry raw).gust hr hg).pan b 0
  }
  · have r := fee.band (s := s - 2) (by omega) (wing_ev b)
    rw [Nat.sub_add_cancel (by omega : 2 ≤ s)] at r
    exact r.rooms
  · have r := fee.addBand act (s := s - 2) (by omega) b
    rw [Nat.sub_add_cancel (by omega : 2 ≤ s)] at r
    exact r.rooms
  · refine (SteamAPI.get raw hc.stock hr hg hd b radius ?_ ?_).1
    · exact .of_forall (Circle.norm_coe _).ge
    · simp only [Circle.norm_coe]; exact .rfl

variable {D : Desk}
local notation "pay" => Budget.poly 0 D.K

namespace Kit

variable {G : Hy Fabric} {B : Hy Box} {R : Bool → Hy (V 4 → ℝ)} (k : Kit D G B R)
include k

/-! ### Cost of the period -/

theorem level : lv ≤ pay := k.mat.film.level

theorem pos_ticks : Ev (0 < D.p) := k.raw.two_le_p.mono fun h => by omega

theorem cost_ticks : Nat.cast D.p ≲[pay] 1 :=
  (k.raw.p_std.map Nat.cast).level_bound.mono k.level

theorem pos : Ev (0 < D.P) :=
  k.pos_ticks.mono fun h => shift_pos (by exact_mod_cast h)

theorem upper : D.P ≲[lv] 1 :=
  (k.raw.p_std.map (fun p => shift p)).level_bound

theorem fund (z : Hy Circle) : Fund pay D.P z where
  pos := k.pos
  upper := k.upper.mono k.level
  lower := by
    have c : D.P⁻¹ ≲[pay] 1 :=
      (k.raw.p_std.map (fun p => (shift p)⁻¹)).level_bound.mono k.level
    have t := c.mul (.refl D.P)
    simp only [one_mul] at t
    exact ((pay).of_bound (.of_ev_eq
      (k.pos.mono fun h => (inv_mul_cancel₀ h.ne').symm))).trans t
  ne := .of_forall (Circle.coe_ne_zero _)
  zupper := by simp only [Circle.norm_coe]; exact .rfl
  zlower := by simp only [Circle.norm_coe]; exact .rfl

/-! ### Chamber transports -/

section Carry
variable [DilationAPI] [Micro.TorBoxAPI] [Pane] {b : Bool} {s : ℕ}
  {z : Hy Circle} {M : Hy (V 4 → Mat 10 10)} {a : Hy ℝ}

theorem wind_bound {f : Hy (Fin 2 → Fabric)}
    (hs : 8 ≤ s) (hM : M ≲g[pay, room D.p univ s] 1)
    (hf : f ≲g[pay, rooms D.p z (zone b ρ) s] a) :
    wind b M f ≲g[pay, shaped D.P z ρ s] a := by
  have h := hM.rooms_bilin hf (by omega) (filter_all _ => inter_subset_right) mulVecB
  simp only [one_mul] at h
  have supp := (rooms_gbound.mp hf).2.1
  refine GBound.to_shaped ?_ (supp.mono fun h => wind_inBall _ _ h)
  exact h.rooms_sector k.pos_ticks k.cost_ticks hs b

theorem unwind_bound {u : Hy (Ground (Ten ℂ))}
    (hs : 8 ≤ s) (hM : M ≲g[pay, room D.p univ s] 1)
    (hu : u ≲g[pay, shaped D.P z ρ s] a) (b : Bool) :
    unwind b M u ≲g[pay, rooms D.p z (zone b ρ) s] a := by
  have h := hu.from_shaped.rooms_sleeve k.pos_ticks k.cost_ticks hs b
  have g := hM.rooms_bilin h (by omega) (filter_all _ => inter_subset_right) mulVecB
  simp only [one_mul] at g
  obtain ⟨tw, -, cost⟩ := rooms_gbound.mp g
  exact rooms_gbound.mpr ⟨tw, hu.shaped_ball.mono fun h => unwind_support _ _ h, cost⟩

variable [ShapeAPI]

/-- The isomorphism using multipliers (from material ingredients)
and the Sobolev chart-composition theory. -/
theorem spread {M' : Hy (V 4 → Mat 10 10)} (z : Hy Circle) (hs : 8 ≤ s)
    (hM : M ≲g[pay, room D.p univ s] 1) (hM' : M' ≲g[pay, room D.p univ s] 1)
    (hr : Ev (Reverses b M M' ρ)) :
    Couple pay (rooms D.p z (zone b ρ) s) (shaped D.P z ρ s) (wind b M) (unwind b M') where
  forward := ⟨.of_forall ⟨fun _ _ => map_add .., fun _ _ _ => map_smul ..⟩,
    k.wind_bound hs hM⟩
  back := ⟨.of_forall ⟨fun _ _ => map_add .., fun _ _ _ => map_smul ..⟩,
    fun h => k.unwind_bound hs hM' h _⟩
  left := hr.mono fun hr _ hx => hr.unwind_wind leExtend (rooms_mem.mp hx).2.1
  right := by
    filter_upwards [hr, (k.fund z).rules (E := Ten ℂ)] with _ hr hw u hu
    obtain ⟨ball, shape⟩ := shaped_mem.mp hu
    exact hr.wind_unwind leExtend (hw.per shape) ball

theorem spread_feed (b : Bool) (z : Hy Circle) (s : ℕ) (hs : 8 ≤ s) :
    Couple pay (rooms D.p z (zone b ρ) s) (shaped D.P z ρ s) (feed b G) (unfeed b G) := by
  refine k.spread z hs ((k.mat.M b).cost s) ((k.mat.Minv b).cost s) ?_
  filter_upwards [k.mat.film.slice] with _ slice y hy
  rw [thread_apply _ _ (hy.trans leCollar), thread_apply _ _ (hy.trans leCollar)]
  exact Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr
    (outM_det (slice b y (hy.trans leView))))

theorem spread_coat (b : Bool) (z : Hy Circle) (s : ℕ) (hs : 8 ≤ s) :
    Couple pay (rooms D.p z (zone b ρ) s) (shaped D.P z ρ s) (coat b G) (uncoat b G) := by
  refine k.spread z hs ((k.mat.L b).cost s) ((k.mat.Linv b).cost s) ?_
  filter_upwards [k.mat.film.slice] with _ slice y hy
  rw [thread_apply _ _ (hy.trans leCollar), thread_apply _ _ (hy.trans leCollar)]
  exact Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr
    (outL_det (slice b y (hy.trans leView))))

end Carry

theorem feed_near [WeatherAPI] {H : Hy Fabric} (hh : D.Gust H R)
    (hd : CdNegl D.K (G - H)) (b : Bool) (p : Hy (Fin 2 → Fabric))
    (hs : Ev (∀ i, support (p i) ⊆ zone b ρ)) (hp : ∀ i : Fin 2, CdPoly D.K (p i))
    (y : Hy (V 4)) (hy : Ev (y ∈ cell D.P)) :
    ‖(feed b G p).uncurry y - (feed b H p).uncurry y‖ ≺₀[pay] 1 := by
  change ‖(wind b (thread b (outM b G)) p - wind b (thread b (outM b H)) p).uncurry y‖ ≺₀[pay] 1
  simp only [← wind_sub]
  refine wind_point ?_ hs (fun i => cd_point (hp i 0)) y hy
  have hf := k.raw.report.fade (k.raw.report.gust hh) hd
  intro x hx
  have h := (hf.M b (hx.mono fun h => h.trans leView) 0).2
  simp only [jnorm_zero, Pi.sub_apply] at h
  refine GRel.pre ((pay).of_bound (Bound.of_ev_eq ?_)) h.little
  filter_upwards [hx] with _ hx
  rw [Pi.sub_apply, thread_apply _ _ (hx.trans leCollar),
    thread_apply _ _ (hx.trans leCollar)]

variable [DilationAPI] [Micro.TorBoxAPI] [Pane] [ShapeAPI] [CovAPI]
variable {b : Bool} {z : Hy Circle} {s : ℕ}

/-- On supported twisted fields the lab operator is the chamber wave. -/
theorem conjugate {h : Hy (Fin 2 → Fabric)}
    (hs : 8 ≤ s) (hh : Ev ((rooms D.p z (zone b ρ) s).mem h)) :
    Ev (feed b G (both (band D.d G) h) = wcC (wave b G D.d) (coat b G h)) := by
  filter_upwards [hh, (k.spread_coat b z s hs).forward.maps, (k.fund z).rules (E := Ten ℂ),
    k.mat.film.slice, (k.gust.poly 2).mem, (k.mat.film.d 1).mem, k.pan b,
    (k.band_run b z s hs).maps] with _ hh mapcoat rules slice cg cd pan mapband
  obtain ⟨ball, shape⟩ := shaped_mem.mp (mapcoat h hh)
  obtain ⟨_, cg⟩ := cg
  obtain ⟨_, cd⟩ := cd
  refine eq_of_ball (feed_per _ _ _) (per_wcC pan.pde.per (coat_per _ _ _))
    (feed_inBall _ (rooms_mem.mp (mapband h hh)).2.1) (ball.wcC _)
    (fun y hy => via_pair (fun i => ?_))
  exact conjugate_point slice (CdBall.isCd cg) (CdBall.isCd cd) (rooms_cd hs hh)
    ((rules.cd shape).of_le (by omega)) i hy

/-! ### At displacement cost

Both D estimate (macro expense) and arbitrary shape estimates (polynomial
expense). This uses `Hush` of the auxiliary actuator. -/

/-- Cost of the auxiliary actuator term in the chamber operator. -/
theorem loss {u : Hy (Ground (Ten ℂ))}
    (hs : 8 ≤ s) (hu : Ev ((shaped D.P z ρ s).mem u)) (b : Bool) :
    let v : Hy (Ground (Ten ℂ)) := plate B D.d b G u - wcC (wave b G D.d) u
    dn (cell D.P) (R b) v.uncurry ≲[lv] xn (cell D.P) (R b) u.uncurry ∧
    ∀ j : ℕ, v ≲g[pay, shaped D.P z ρ j] dn (cell D.P) 1 u.uncurry := by
  intro v
  have cu : Ev (Continuous u.uncurry) := by
    filter_upwards [hu, (k.fund z).rules (E := Ten ℂ)] with _ hu hw
    refine continuous_iff_continuousAt.mpr fun y => ?_
    have h := hw.cd (shaped_mem.mp hu).2 (y 0) (mem_univ _) (sp y)
    rw [tx_sp] at h
    exact h.continuousAt
  let h : Hy (Fin 2 → Fabric) := uncoat b G u
  let f : Hy (Fin 2 → Fabric) := both (B.addBand D.d G) h - both (band D.d G) h
  let cash : Hy ℝ := dn (cell D.P) 1 u.uncurry
  have w := k.spread_coat b z s hs
  have hh : Ev ((rooms D.p z (zone b ρ) s).mem h) :=
    filter_all _ => (¡(w.back.maps)) u ¡hu
  have ff : Ev ((rooms D.p z (zone b ρ) (s - 2)).mem f) :=
    filter_all _ => rooms_valid.sub_mem ((¡((k.box_run b z s hs).maps)) _ ¡hh)
      ((¡((k.band_run b z s hs).maps)) _ ¡hh)
  have supp : Ev (∀ i, support (f i) ⊆ zone b ρ) :=
    ff.mono fun m => (rooms_mem.mp m).2.1
  -- Actuator term on the Cartesian side.
  have cost (j : ℕ) (i : Fin 2) : f i ≲g[lv, cdGauge j] cash := by
    let A : Hy ℝ := Brick.displacement D.p b (h 0) + Brick.displacement D.p b (h 1)
    have amt : A ≲[lv] cash :=
      GRel.add (displacement_unwind (k.mat.Linv b).low cu 0)
        (displacement_unwind (k.mat.Linv b).low cu 1)
    have paid := k.hush b z h A (hh.mono fun m => (rooms_mem.mp m).1)
      (hh.mono fun m => rooms_cd hs m)
      (by
        rw [show (0.130 : ℝ) = ρ by norm_num]
        exact hh.mono fun m => (rooms_mem.mp m).2.1)
      (.of_forall (fun i => by
        fin_cases i
        · exact le_add_of_nonneg_right (Real.sqrt_nonneg _)
        · exact le_add_of_nonneg_left (Real.sqrt_nonneg _))) j i
    refine (paid.trans amt).congr (.of_forall ?_)
    simp [f, both, Box.addBand_eq]
  have eq : Ev (feed b G f = v) := by
    filter_upwards [hu, w.right, k.conjugate hs hh] with _ hu inv e
    have e' : coat b G h = u := inv u hu
    unfold f v
    rw [map_sub, e, e']
    rfl
  constructor
  · have hw := k.weight.bound b
    refine Budget.Bound.trans ?_ (dn1_le_xn (k.weight.weight b) hw cu)
    refine dn_of_point (k.pos.mono fun h => h.le) k.upper hw (fun x hx => ?_)
    have c : ‖(feed b G f).uncurry x‖ ≲[lv] cash :=
      wind_point (fun _ _ => (k.mat.M b).low _) supp (fun i => cd_point (cost 0 i)) x hx
    refine Budget.Bound.trans ((lv).of_bound (Bound.of_ev_eq ?_)) c
    filter_upwards [eq] with _ e
    rw [e]
  · intro j
    have c : f ≲g[pay, rooms D.p z (zone b ρ) (j + 8)] cash :=
      rooms_gbound.mpr ⟨ff.mono (fun m => (rooms_mem.mp m).1), supp,
        fun i => ((cost _ i).mono k.level).cd_loc⟩
    exact (((k.spread_feed b z (j + 8) (by omega)).forward.bound c).congr eq).shaped_lower
      (by omega)

/-- Thus still agreement with the mild operator up to order zero. -/
theorem plating (b : Bool) (z : Hy Circle) :
    Bearing D.K D.P z ρ (plate B D.d b G) := by
  refine (k.bearing b z).transfer ?_ ?_
  · intro s hs
    exact ((k.spread_feed b z (s - 2) (by omega)).forward.comp
      ((k.box_run b z s (by omega)).comp (k.spread_coat b z s (by omega)).back)).linear
  · intro s hs j _ _ u a hu ua
    have ec := (ua.shaped_lower (Nat.zero_le j)).from_shaped
    exact ((k.loss (by omega) hu b).2 j).trans (((k.fund z).dn_iff ec.mem).mpr ec)

end Kit

/-!
## Rough solver

We next construct the Cartesian solver at varying metrics.
Station `G`, nearby rough metric `g`. First switch the chamber solver
(`fleet`); then carry it back, still via station `coat`.
Summation: `writes`.

Gauges at radius `ρ`: `Q` chamber; `Z` Cartesian pair; `Y` Cartesian real.
-/

/-! ### Changing principal matrix -/

/-- The principal coefficient for `g`, extended from the chamber
in a way that preserves symmetry and the 00-entry; equals the
original extension for `G`. -/
def headA (b : Bool) (G g : Fabric) : Ground (Mat 4 4) :=
  Ground.curry (aof b G) + sector b (thread b (outA b g) - thread b (outA b G))

theorem headA_base (b : Bool) (G : Fabric) :
    headA b G G = Ground.curry (aof b G) := by simp [headA]

theorem headA_apply (b : Bool) (G g : Fabric) {y : V 4}
    (hy : rad (sp y) ≤ ρ) :
    (headA b G g).uncurry y = outA b g y := by
  rw [headA, Ground.uncurry_apply, Pi.add_apply, Pi.add_apply, Ground.curry_apply,
    sector_apply _ _ _ (hy.trans leExtend), tx_sp, Pi.sub_apply,
    thread_apply _ _ (hy.trans leCollar), thread_apply _ _ (hy.trans leCollar),
    aof_apply _ _ (hy.trans (by norm_num))]
  exact add_sub_cancel _ _

theorem delta_shape (b : Bool) {G g : Fabric}
    (hG : outSlice G) (hg : outSlice g) (y : V 4) :
    let δ := (thread b (outA b g) - thread b (outA b G)) (putAt b y)
    δ.IsSymm ∧ δ 0 0 = 0 := by
  rw [Pi.sub_apply, thread, thread, getAt_putAt, ← smul_sub]
  by_cases h : threadCut b (putAt b y) = 0
  · rw [h, zero_smul]
    exact ⟨Matrix.isSymm_zero, rfl⟩
  · have hy := putAt_mem_zone.mp (threadCut_support b h)
    have u := (good_outU (hG b y (hy.trans (by norm_num)))).goodA
    have v := (good_outU (hg b y (hy.trans (by norm_num)))).goodA
    refine ⟨(v.1.1.sub u.1.1).smul _, ?_⟩
    rw [Matrix.smul_apply, Matrix.sub_apply, outA, outA, u.2, v.2, sub_self, smul_zero]

theorem headA_shape {b : Bool} {G g : Fabric}
    (hG : outSlice G) (hg : outSlice g) (ha : ∀ y, GoodA (aof b G y)) (t : ℝ) (x : V 3) :
    (headA b G g t x).IsSymm ∧ headA b G g t x 0 0 = -1 := by
  rw [headA, Pi.add_apply, Pi.add_apply, Ground.curry_apply, sector_def]
  have h := delta_shape b hG hg (tx t (wrap x))
  refine ⟨(ha _).1.1.add (h.1.smul _), ?_⟩
  rw [Matrix.add_apply, Matrix.smul_apply, h.2, smul_zero, add_zero]
  exact (ha _).2

/-! ### Using the chamber solvability estimate

The engine has its principal part switched. -/

section
variable {K P : Hy ℝ} {A : Hy (Ground (Mat 4 4))} {s : ℕ} {t lo : Hy Motor}

theorem engine_restore {u : Hy (Ground (Ten ℂ))} {a : Hy ℝ}
    (h : Engine K P ρ s A t lo) (hs : 0 < s) (hu : Ev ((shaped P 1 ρ s).mem u))
    (ht : t u ≲g[Budget.poly 0 K, shaped P 1 ρ (s - 1)] a) :
    u ≲g[Budget.poly 0 K, shaped P 1 ρ s] a := by
  obtain ⟨C, hc, hw⟩ := h.win
  obtain ⟨r, hr, ha⟩ := ht
  refine ⟨C * r, ?_, by simpa only [one_mul] using hc.mul ha⟩
  filter_upwards [hu, hw, hr] with _ hu hw hr
  simpa only [Nat.sub_add_cancel hs] using hw.estimate u hu ⟨_, hr⟩ (s - 1) (by omega) r hr

theorem engine_solve {f : Hy (Ground (Ten ℂ))} {a : Hy ℝ}
    (h : Engine K P ρ s A t lo) (hs : 0 < s) (hf : f ≲g[Budget.poly 0 K, shaped P 1 ρ (s - 1)] a) :
    ∃ u : Hy (Ground (Ten ℂ)), u ≲g[Budget.poly 0 K, shaped P 1 ρ s] a ∧ Ev (t u = f) := by
  obtain ⟨_, -, hw⟩ := h.win
  have ex : Ev (∃ u, (shaped P 1 ρ s).mem u ∧ t u = f) :=
    filter_all _ => (¡hw).ex f ¡(hf.mem)
  obtain ⟨u, hu⟩ := ev_exists.mp ex
  obtain ⟨hu, he⟩ := ev_and.mp hu
  exact ⟨u, engine_restore h hs hu (hf.congr (he.mono Eq.symm)), he⟩

end

local notation "Q" => shaped D.P 1 ρ
local notation "Move" => SmallMove pay D.p

section
variable (D) (G : Hy Fabric) (b : Bool)

/-- Chamber engines at varying settings. The lower order part `lo`
doesn't depend on the change of metric. -/
structure Fleet (t : Hy (Fabric → Motor)) (lo : Hy Motor) : Prop where
  baseline (s : ℕ) : 100000000 ≤ s →
    Runs pay (Q s) (Q s) (fun u => t G u - wcC (wave b G D.d) u)
  lower (s : ℕ) : 100000000 ≤ s → Runs pay (Q s) (Q (s - 1)) lo
  changeable {s : ℕ} {g : Hy Fabric} : 100000000 ≤ s → Move G s g →
    Engine D.K D.P ρ s (headA b G g) (t g) lo

variable {D G} {B : Hy Box} {R : Bool → Hy (V 4 → ℝ)}

theorem Kit.headA_close [Pane] (k : Kit D G B R) {g : Hy Fabric} {s : ℕ}
    (hs : 8 ≤ s) (hg : Move G s g) :
    headA b G g - Ground.curry (aof b G) ≺₀g[pay, shapeR D.P s] 1 := by
  simp only [headA, add_sub_cancel_left]
  exact ((k.mat.A b).tiny (by omega) hg).room_sector k.pos_ticks k.cost_ticks hs b

theorem Kit.fleet [Pane] (k : Kit D G B R) : ∃ t lo, Fleet D G b t lo := by
  obtain ⟨motor, lo, h⟩ := k.plan b
  -- Request principal part for each g, simultaneously
  refine ⟨fun g => motor (headA b G g), lo,
    ⟨?_, fun s hs => (h s hs).2.1, ?_⟩⟩
  · intro s hs
    simp only [headA_base]
    exact (h s hs).1
  · intro s g hs hg
    refine (h s hs).2.2 _ ⟨k.headA_close b (by omega) hg, ?_⟩
    filter_upwards [k.mat.film.slice, (k.mat.warm (by omega) hg).slice, k.pan b] with _ hG hg pan
    exact headA_shape hG hg pan.good

end

/-! ### Adjusting the outgoing multiplier

To match `bandPrin`, we might be tempted to carry via `coat` and `feed`
of the rough metric. Instead, we correct only the feed multiplier.
See also `Material.lower` for what happens in the principal term. -/

section

variable (b : Bool) (G g : Fabric)

/-- Feed multiplier for the rough solver at `g` near the station `G`. -/
def mix : V 4 → Mat 10 10 :=
  thread b (outL b G) * thread b (fun y => (outL b g y)⁻¹) * thread b (outM b g)

def unmix : V 4 → Mat 10 10 :=
  thread b (fun y => (outM b g y)⁻¹) * thread b (outL b g) * thread b (fun y => (outL b G y)⁻¹)

theorem mix_apply {y : V 4} (hy : rad (sp y) ≤ ρ) :
    mix b G g (putAt b y) = outL b G y * (outL b g y)⁻¹ * outM b g y := by
  simp only [mix, Pi.mul_apply, thread_apply _ _ (hy.trans leCollar)]

variable {G g}

theorem mixing (hG : outSlice G) (hg : outSlice g) :
    Reverses b (mix b G g) (unmix b G g) ρ := by
  intro y hy
  have h₁ := hG b y (hy.trans leView)
  have h₂ := hg b y (hy.trans leView)
  simp only [mix_apply _ _ _ hy, unmix, Pi.mul_apply, thread_apply _ _ (hy.trans leCollar)]
  have h₃ := isUnit_iff_ne_zero.mpr (outL_det h₁)
  have h₄ := isUnit_iff_ne_zero.mpr (outL_det h₂)
  rw [mul_assoc, mul_assoc (outL b G y), ← mul_assoc (outL b G y)⁻¹,
    Matrix.nonsing_inv_mul _ h₃, one_mul, mul_assoc, ← mul_assoc (outL b g y),
    Matrix.mul_nonsing_inv _ h₄, one_mul]
  exact Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (outM_det h₂))

theorem mixing_base (hG : outSlice G) :
    Reverses b (thread b (outM b G)) (unmix b G G) ρ := by
  intro y hy
  have h := mixing b hG hG y hy
  have h₁ := isUnit_iff_ne_zero.mpr (outL_det (hG b y (hy.trans leView)))
  rw [mix_apply _ _ _ hy, Matrix.mul_nonsing_inv _ h₁, one_mul] at h
  rw [thread_apply _ _ (hy.trans leCollar)]
  exact h

end

/-! ### Lipschitz costs -/

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Estimates for a pair of fields, size controlled by `c` and
difference scale `a`. -/
structure Variation (B : Budget) (p : Hy ℕ) (S : Set (V 4)) (s : ℕ)
    (a c : Hy ℝ) (f g : Hy (V 4 → E)) : Prop where
  base : f ≲g[B, room p S s] c
  second : g ≲g[B, room p S s] c
  diff : f - g ≲g[B, room p S s] a * c

namespace Variation

variable {B : Budget} {p : Hy ℕ} {S : Set (V 4)} {s : ℕ} {a c : Hy ℝ}

theorem fixed (a : Hy ℝ) {f : Hy (V 4 → E)} (hf : f ≲g[B, room p S s] c) :
    Variation B p S s a c f f :=
  ⟨hf, hf, by simp only [sub_self]; exact room_evValid.zero⟩

theorem sub {f g u v : Hy (V 4 → E)}
    (h : Variation B p S s a c f g) (h' : Variation B p S s a c u v) :
    Variation B p S s a c (f - u) (g - v) := by
  refine ⟨room_evValid.sub h.base h'.base, room_evValid.sub h.second h'.second,
    (room_evValid.sub h.diff h'.diff).congr ?_⟩
  exact .of_forall (sub_sub_sub_comm ..)

theorem warp {W : Hy (Fabric → V 4 → E)} {G g h : Hy Fabric}
    (hw : Warp B p G W) (hs : 4 ≤ s)
    (hg : SmallMove B p G s g) (hh : SmallMove B p G s h)
    (hc : g - h ≲g[B, room p univ s] a) :
    Variation B p univ s a 1 (W g) (W h) :=
  ⟨hw.shift hs hg, hw.shift hs hh, by simp only [mul_one]; exact hw.lip hs hg hh hc⟩

variable {E' E'' : Type} [FiniteDimensional ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [NormedAddCommGroup E''] [NormedSpace ℝ E''] [FiniteDimensional ℝ E'']
  [DilationAPI] [Micro.TorBoxAPI]

theorem bilin {f g : Hy (V 4 → E)} {u v : Hy (V 4 → E')}
    (h : Variation B p univ s a 1 f g) (h' : Variation B p S s a c u v)
    (hs : 4 ≤ s) (L : E →L[ℝ] E' →L[ℝ] E'') :
    Variation B p S s a c (fun x => L (f x) (u x)) (fun x => L (g x) (v x)) := by
  have t : Ev (univ ∩ S ⊆ S) := filter_all _ => inter_subset_right
  refine ⟨by simpa only [one_mul] using h.base.room_bilin h'.base hs t L,
    by simpa only [one_mul] using h.second.room_bilin h'.second hs t L, ?_⟩
  have c₁ := h.diff.room_bilin h'.base hs t L
  have c₂ := h.second.room_bilin h'.diff hs t L
  simp only [one_mul, mul_one] at c₁ c₂
  refine (room_evValid.add c₁ c₂).congr (.of_forall ?_)
  intro
  funext x
  simp

end Variation

end

/-! ### Coupling the rough feed -/

theorem move_lower {B : Budget} {p : Hy ℕ} {G g : Hy Fabric} {s t : ℕ}
    (h : SmallMove B p G s g) (ht : t ≤ s) : SmallMove B p G t g :=
  GBound.room_lower h ht

theorem move_base {B : Budget} {p : Hy ℕ} {G : Hy Fabric} {s : ℕ} :
    SmallMove B p G s G := by
  simp only [SmallMove, sub_self]
  exact room_evValid.zero

namespace Kit

variable {G : Hy Fabric} {B : Hy Box} {R : Bool → Hy (V 4 → ℝ)}

variable (k : Kit D G B R) [DilationAPI] [Micro.TorBoxAPI] {g h : Hy Fabric} {s : ℕ} {a : Hy ℝ}
include k

theorem mix_cost (b : Bool) (hs : 4 ≤ s)
    (hg : Move G s g) (hh : Move G s h) (hc : g - h ≲g[pay, room D.p univ s] a) :
    Variation pay D.p univ s a 1 (mix b G g) (mix b G h) ∧
    Variation pay D.p univ s a 1 (unmix b G g) (unmix b G h) := by
  constructor
  · have v := Variation.fixed a ((k.mat.L b).cost s)
    have w := v.bilin (.warp (k.mat.Linv b) hs hg hh hc) hs matrixMulB
    exact w.bilin (.warp (k.mat.M b) hs hg hh hc) hs matrixMulB
  · have v := Variation.warp (k.mat.Minv b) hs hg hh hc
    have w := v.bilin (.warp (k.mat.L b) hs hg hh hc) hs matrixMulB
    exact w.bilin (.fixed a ((k.mat.Linv b).cost s)) hs matrixMulB

theorem spread_mix [Pane] [ShapeAPI] (b : Bool)
    (hs : 8 ≤ s) (hg : Move G s g) :
    Couple pay (rooms D.p 1 (zone b ρ) s) (shaped D.P 1 ρ s)
      (wind b (mix b G g)) (unwind b (unmix b G g)) := by
  have hs' : 4 ≤ s := by omega
  have cost := k.mix_cost b hs' hg hg (a := 1) (by
    simp only [sub_self]
    exact room_evValid.zero)
  exact k.spread 1 hs cost.1.base cost.2.base
    (filter_all _ => mixing b ¡(k.mat.film.slice) ¡((k.mat.warm hs' hg).slice))

end Kit

/-! ### Transport and real descent -/

section
variable (b : Bool) (G g : Fabric) (t : Motor)

/-- Carry the engine; `t` here is its setting at `g`. -/
def carriage (h : Fin 2 → Fabric) : Fin 2 → Fabric :=
  unwind b (unmix b G g) (t (coat b G h))

def carriageR (h : Fabric) : Fabric :=
  carriage b G g t (fun _ => h) 0

theorem real_descent
    (ht : ∃ τ : Ground (Ten ℝ) → Ground (Ten ℝ), ∀ u w, pairing (t u) w = τ (pairing u w))
    (h : Fin 2 → Fabric) :
    carriage b G g t h = fun i => carriageR b G g t (h i) := by
  obtain ⟨τ, hτ⟩ := ht
  funext i
  change unwind _ _ _ _ = unwind _ _ _ _
  rw [unwind_eq, unwind_eq, ← pairing_probe, ← pairing_probe, hτ, hτ,
    pairing_probe, pairing_probe, coat, wind_eq, wind_eq, spin.symm_apply_apply,
    spin.symm_apply_apply]

end

theorem dup_mem {p s : ℕ} {A : Set (V 4)} {h : Fabric}
    (hh : (room p A s).mem h) : (rooms p 1 A s).mem (fun _ => h) := by
  obtain ⟨r, hr⟩ := hh
  rw [rooms_one]
  exact ⟨r, fun _ => hr⟩

/-- For the comparison with the Cartesian principal part.
`w` will be pulled back from the chamber lower-order term, and
`r` will be the lower-order error in transforming the Hessian. -/
def remainder (b : Bool) (G g : Fabric) (r : V 4 → Hess (Ten ℝ)) (w : Fabric) : Fabric :=
  multiply (unmix b G g) (w - fun x => boxJet (thread b (outA b g) x) (r x))

def realBack (b : Bool) (v : Ground (Ten ℂ)) : Fabric :=
  sleeve b (spin.symm v 0)

theorem cancellation (m : Mat 10 10) (a : Mat 4 4) (H r : Hess (Ten ℝ)) (w : Ten ℝ) :
    m *ᵥ (-boxJet a H + w) - m *ᵥ (-boxJet a (H - r)) = m *ᵥ (w - boxJet a r) := by
  rw [← Matrix.mulVec_sub]
  congr 1
  simp only [← boxJetL_apply, map_sub]
  abel

namespace Kit

variable {G : Hy Fabric} {B : Hy Box} {R : Bool → Hy (V 4 → ℝ)}

variable (k : Kit D G B R) {b : Bool} {g : Hy Fabric}
    {t : Hy (Fabric → Motor)} {lo : Hy Motor} (ht : Fleet D G b t lo)
    [DilationAPI] [Micro.TorBoxAPI] [Pane] [ShapeAPI]
local notation "Z" => rooms D.p 1 (zone b ρ)
local notation "Y" => room D.p (zone b ρ)
include k ht

theorem linear {s : ℕ} (hs : 100000000 ≤ s) (hg : Move G s g) :
    Ev (GLin (Y s) (carriageR b G g (t g))) := by
  have runs : Runs pay (Z s) (Z (s - 2)) (carriage b G g (t g)) :=
    (k.spread_mix b (by omega) (move_lower hg (by omega))).back.comp
      ((ht.changeable hs hg).runs.comp (k.spread_coat b 1 s (by omega)).forward)
  filter_upwards [runs.linear] with _ hl
  exact ⟨fun hx hy => congrFun (hl.add (dup_mem hx) (dup_mem hy)) 0,
    fun r _ hx => congrFun (hl.smul r (dup_mem hx)) 0⟩

theorem solve {s : ℕ} {a : Hy ℝ} {f : Hy Fabric} (hs : 100000000 ≤ s)
    (hg : Move G s g) (hf : f ≲g[pay, Y (s - 1)] a) :
    ∃ u : Hy Fabric, u ≲g[pay, Y s] a ∧ Ev (carriageR b G g (t g) u = f) := by
  have w := ht.changeable hs hg
  have c := k.spread_coat b 1 s (by omega)
  have m := k.spread_mix b (s := s - 1) (by omega) (move_lower hg (by omega))
  have ff : (fun _ => f) ≲g[pay, Z (s - 1)] a := rooms_one_gbound.mpr fun _ => hf
  obtain ⟨v, hv, he⟩ := engine_solve w (by omega) (m.forward.bound ff)
  refine ⟨uncoat b G v 0, rooms_one_gbound.mp (c.back.bound hv) 0, ?_⟩
  filter_upwards [w.real, hv.mem, c.right, he, ff.mem, m.left] with _ real hv cr he hf ml
  rw [← congrFun (real_descent b G g _ real (uncoat b G v)) 0, carriage,
    cr v hv, he, ml _ hf]

/-- Lower-level estimate. Knowing the transported operator on real
fields controls the complex engine output on fields with two equal
Cartesian components. -/
theorem estimate {n : ℕ} {a : Hy ℝ} {u : Hy Fabric} (hn : 100000000 ≤ n)
    (hg : Move G (n + 2) g) (hu : Ev ((Y (n + 2)).mem u))
    (h : carriageR b G g (t g) u ≲g[pay, Y n] a) :
    u ≲g[pay, Y (n + 1)] a := by
  have w := ht.changeable (by omega) hg
  have c := k.spread_coat b 1 (n + 2) (by omega)
  have m := k.spread_mix b (s := n) (by omega) (move_lower hg (by omega))
  let h₂ : Hy (Fin 2 → Fabric) := fun _ => u
  let v : Hy (Ground (Ten ℂ)) := coat b G h₂
  have hv : Ev ((Q (n + 2)).mem v) :=
    filter_all _ => (¡(c.forward.maps)) _ (dup_mem ¡hu)
  have bound : carriage b G g (t g) h₂ ≲g[pay, Z n] a := by
    refine rooms_one_gbound.mpr (fun i => h.congr ?_)
    filter_upwards [w.real] with _ real using (congrFun (real_descent b G g _ real h₂) i).symm
  have rhs : t g v ≲g[pay, Q n] a :=
    (m.forward.bound bound).congr <| filter_all _ =>
      (¡(m.right)) _ ((¡(w.runs.maps)) v ¡hv)
  have g₁ := ht.changeable (s := n + 1) (by omega) (move_lower hg (by omega))
  have v₁ := engine_restore g₁ (by omega) (hv.mono fun h => shaped_mem_lower h (by omega)) rhs
  have ans : h₂ ≲g[pay, Z (n + 1)] a :=
    ((k.spread_coat b 1 _ (by omega)).back.bound v₁).congr <|
      filter_all _ => (¡(c.left)) h₂ (dup_mem ¡hu)
  exact rooms_one_gbound.mp ans 0

/-- Comparison with `band`, at the station. -/
theorem offset [CovAPI] {s : ℕ} {a : Hy ℝ} {u : Hy Fabric} (hs : 100000000 ≤ s)
    (hu : u ≲g[pay, Y s] a) :
    carriageR b G G (t G) u - band D.d G u ≲g[pay, Y s] a := by
  have hs' : 8 ≤ s := by omega
  have hu₂ : (fun _ => u) ≲g[pay, Z s] a := rooms_one_gbound.mpr fun _ => hu
  have hv := (ht.baseline s hs).bound ((k.spread_coat b 1 s hs').forward.bound hu₂)
  have ans : (carriage b G G (t G) (fun _ => u) - both (band D.d G) (fun _ => u))
      ≲g[pay, Z s] a := by
    refine ((k.spread_mix b hs' move_base).back.bound hv).congr ?_
    filter_upwards [k.mat.film.slice, k.conjugate hs' hu₂.mem,
      ((k.band_run b 1 s hs').bound hu₂).mem] with _ hs e m
    rw [← e, map_sub, feed, (mixing_base b hs).unwind_wind leExtend (rooms_mem.mp m).2.1]
    rfl
  exact rooms_one_gbound.mp ans 0

/-! ### First-order remainder for the rough solver -/

omit ht [ShapeAPI] [DilationAPI] [Micro.TorBoxAPI] in
theorem realBack_cost {j : ℕ} {v : Hy (Ground (Ten ℂ))} {c : Hy ℝ}
    (hj : 8 ≤ j) (hv : v ≲g[pay, Q j] c) :
    realBack b v ≲g[pay, Y j] c := by
  have h := hv.from_shaped.rooms_sleeve (z := 1) k.pos_ticks k.cost_ticks hj b
  obtain ⟨echo, -, h⟩ := room_gbound.mp (rooms_one_gbound.mp h 0)
  refine room_gbound.mpr ⟨echo, ?_, h⟩
  exact hv.shaped_ball.mono fun h => sleeve_support b (spin_symm_inBall h 0)

/-- Lip for the difference from principal part. Use `Material.lower`
to identify this with `remainder`, in which the only dependence on
the change of metric is through multipliers. -/
theorem lower {j : ℕ} {h u : Hy Fabric} {a c : Hy ℝ}
    (hj : 100000000 ≤ j) (hg : Move G (j + 1) g) (hh : Move G (j + 1) h)
    (hd : g - h ≲g[pay, room D.p univ j] a) (hu : u ≲g[pay, Y (j + 1)] c) :
    (carriageR b G g (t g) u - bandPrin g u) -
      (carriageR b G h (t h) u - bandPrin h u) ≲g[pay, Y j] a * c := by
  let v : Hy (Ground (Ten ℂ)) := coat b G (fun _ => u)
  have hv : v ≲g[pay, Q (j + 1)] c :=
    (k.spread_coat b 1 _ (by omega)).forward.bound (rooms_one_gbound.mpr fun _ => hu)
  -- Real part of chamber lower term, pulled back.
  let w : Hy Fabric := realBack b (lo v)
  have hw : w ≲g[pay, Y j] c :=
    k.realBack_cost (j := j) (b := b) (by omega) ((ht.lower (j + 1) (by omega)).bound hv)
  obtain ⟨r, hr, symbol⟩ := k.mat.lower b (by omega) hu
  have cost : Variation pay D.p (zone b ρ) j a c
      (remainder b G g r w) (remainder b G h r w) := by
    have hj₄ : 4 ≤ j := by omega
    have hg' := move_lower hg (Nat.le_succ j)
    have hh' := move_lower hh (Nat.le_succ j)
    have vu := (k.mix_cost b hj₄ hg' hh' hd).2
    have va := Variation.warp (k.mat.A b) hj₄ hg' hh' hd
    have vf := (Variation.fixed a hw).sub (va.bilin (.fixed a hr) hj₄ (boxJetL (Ten ℝ)))
    exact vu.bilin vf hj₄ mulVecB
  suffices eq : ∀ l : Hy Fabric, Move G (j + 1) l → remainder b G l r w ≲g[pay, Y j] c →
      Ev (carriageR b G l (t l) u - bandPrin l u = remainder b G l r w) by
    refine cost.diff.congr ?_
    filter_upwards [eq g hg cost.base, eq h hh cost.second] with _ e e'
    rw [e, e']
  -- Now the identity. Both sides are supported; compare in the chamber.
  intro l hl hc
  have m := ht.changeable (by omega) hl
  filter_upwards [symbol, k.mat.film.slice, (k.mat.warm (by omega) hl).slice,
    m.principal, hv.mem, (m.runs.bound hv).shaped_ball, hc.mem] with _ sym sl sl' rule mem ball hr
  have hs : support (carriageR b G l (t l) u) ⊆ zone b ρ :=
    unwind_support b (unmix b G l) ball 0
  obtain ⟨hs', hm⟩ := sym l
  refine eq_of_zone ((support_sub ..).trans (union_subset hs hs')) (room_mem.mp hr).2.1 ?_
  intro y hy
  have p (x : Ground (Ten ℂ)) : pairing x 1 = spin.symm x 0 := pairing_probe x 0
  have jet : j2 (pairing v 1).uncurry y =
      j2 (fun z => outL b G z *ᵥ u (putAt b z)) y := coat_jet b G _ 0 hy
  have e : (pairing (t l v) 1).uncurry y =
      -boxJet ((headA b G l).uncurry y) (j2 (pairing v 1).uncurry y).2 +
        (pairing (lo v) 1).uncurry y := by
    rw [← Ground.uncurry_j2]
    exact rule v mem (y 0) (sp y)
  rw [jet, p, p, headA_apply _ _ _ hy] at e
  have bp : bandPrin l u (putAt b y) =
      unmix b G l (putAt b y) *ᵥ
        (mix b G l (putAt b y) *ᵥ bandPrin l u (putAt b y)) := by
    rw [Matrix.mulVec_mulVec, mixing b sl sl' y hy, Matrix.one_mulVec]
  rw [mix_apply _ _ _ hy, hm sl' y (hy.trans (by norm_num))] at bp
  have far := hy.trans leExtend
  rw [Pi.sub_apply, bp, carriageR, carriage, unwind_eq, unwindR_apply _ _ _ far, e,
    remainder, multiply_apply, Pi.sub_apply, thread_apply _ _ (hy.trans leCollar)]
  have ew : w (putAt b y) = (spin.symm (lo v) 0).uncurry y := sleeve_apply _ _ far
  rw [ew]
  exact cancellation ..

theorem writes [CovAPI] (n : ℕ) (hn : 1000000000 ≤ n) :
    Writes pay D.p D.d G (zone b ρ) n (fun g => carriageR b G g (t g)) where
  linear := k.linear ht (by omega)
  solve := k.solve ht (s := n + 2) (by omega)
  estimate := k.estimate ht (by omega)
  offset _ := k.offset ht (by omega)
  lower hj hg hh hd _ := k.lower ht (by omega)
    (move_lower hg (by omega)) (move_lower hh (by omega))
    (hd.room_lower (Nat.le_succ _))

end Kit

/-! ## Conclusion -/

public theorem provide [PriceAPI] [Brick.Sense] [WeatherAPI] [MaterialAPI] [PlateAPI] [SteamAPI]
    [DilationAPI] [Micro.TorBoxAPI] [Pane] [ShapeAPI] [CovAPI] : API where
  get hc hr hg hd hf := by
    have k := buildKit hc hr hg hd hf
    refine ⟨?_, ⟨k.spread_feed, k.spread_coat, k.plating, ?_⟩, fun _ => k.feed_near⟩
    · intro b n hn
      obtain ⟨_, _, ht⟩ := k.fleet b
      exact ⟨_, k.writes ht n hn⟩
    · exact fun b _ _ hu h => .inr fun g =>
        h ((g.mono (lv).base_le).trans (k.loss le_rfl (hu 8) b).1)

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.PRS] attribute [instance] SmoothBranching.PRS.House.Knit.provide

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.House.Knit

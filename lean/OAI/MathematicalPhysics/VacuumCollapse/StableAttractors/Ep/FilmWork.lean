module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdPacketFilm
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Epoch.EpochBundle
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.EpochLadder
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthPowerSym
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.SixthChannelsTuned
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdTuneLowAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeUncutHostAPI
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvBounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcReprice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAxes
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymExtras
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.CalcSymShort
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymSlope
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochRootPrice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthPlotAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewBasic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzTopology
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseCalc
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBd
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorJacExtra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.SixthStowPullEq
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.SixthStowPullOp
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Fill.Cushion
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.PolyRel.WaveEinsteinPolyTools

/-!
# FilmKit implementation

Work in absolute aligned coordinates or any translate (e.g., centering
at a vertex), treating these uniformly via a choice of `Origin`.

* Exact film via affine recipe. Geometry periodicity; epoch comparison.
* Symbol estimates; some also in low order without growing costs.
* Validity and plots propagated. Cleanliness by pullback identities.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FilmWork

set_option autoImplicit false
open Filter Set
open scoped Topology

@[expose] public section
noncomputable section

open scoped Dominance ER.PolyRel.Tactic Epoch Price

open Fifth Packet PS ER
open scoped Accelerate

epoch_bundle Desk where
  low := lowBook
  fir := tunedFIR
  host := uncutBook

/-! ## Point formula -/

-- Package LF variation into the linear slot of the recipe.
-- That slot takes also the Hessian, needed for connection pullback.

abbrev Pixels := Ten ℝ × Aux ℝ × Ten ℝ
abbrev Extra := (Mat 4 × ℝ) × Four (Four (X 4))
abbrev Aperture := Mat 4 × Mat 4

def actTen (j : Mat 4) (g : Ten ℝ) : Ten ℝ :=
  pack (Mat.pull (unpack g) j)

lemma actTen_smooth : ContDiff ℝ (↑(⊤ : ℕ∞)) (Function.uncurry actTen) :=
  packCLM.contDiff.comp (Mat.smooth_pull.comp
    ((unpackCLM.contDiff.comp contDiff_snd).prodMk contDiff_fst))

def actAux (j i : Mat 4) (h : Four (Four (X 4))) (a : Aux ℝ) : Aux ℝ :=
  Raw.aux (j.tp.mv (Raw.z a)) (fun k =>
    pack fun r s => ∑ l, i k l * (Mat.pull (unpack (Raw.conn a l)) j r s + h r s l))
    (i.mv (Raw.T a)) (j.tp.mv (Raw.b a))

/-- Film as function of j, its inverse and (remaining geometry, data). -/
def recipe (u : Aperture) (v : Extra × Pixels) : Glass.Film :=
  ((actTen u.1 v.2.1, v.1.1), actAux u.1 u.2 v.1.2 v.2.2.1, 0, actTen u.1 v.2.2.2)

lemma lin_pair {E F G : Type} [AddCommMonoid E] [Module ℝ E] [AddCommMonoid F] [Module ℝ F]
    [AddCommMonoid G] [Module ℝ G] {f : E → F} {g : E → G}
    (hf : IsLinearMap ℝ f) (hg : IsLinearMap ℝ g) :
    IsLinearMap ℝ (fun x => (f x, g x)) :=
  ((hf.mk' _).prod (hg.mk' _)).isLinear

lemma recipe_linear (u : Aperture) : IsLinearMap ℝ (recipe u) := by
  unfold recipe
  refine lin_pair (lin_pair ?_ ?_) (lin_pair ?_ (lin_pair ?_ ?_))
  · unfold actTen Mat.pull Mat.tp Mat.mm
    polylinear
  · exact ((LinearMap.fst ..).comp (LinearMap.fst ..)).isLinear
  · unfold actAux Mat.pull Mat.tp Mat.mm Mat.mv
    polylinear
  · exact (0 : _ →ₗ[ℝ] ℝ).isLinear
  · unfold actTen Mat.pull Mat.tp Mat.mm
    polylinear

def recipeCoeff (u : Aperture) : (Extra × Pixels) →L[ℝ] Glass.Film :=
  ((recipe_linear u).mk' _).toContinuousLinearMap

def pixelCoeff (u : Aperture) : FilmMap :=
  (recipeCoeff u).comp (ContinuousLinearMap.inr ..)

lemma recipeCoeff_smooth : ContDiff ℝ (↑(⊤ : ℕ∞)) recipeCoeff := by
  rw [contDiff_clm_apply_iff]
  intro y
  apply contDiff_iff_contDiffAt.mpr
  intro u
  change CAt ⊤ (fun v => recipe v y) u
  unfold recipe
  have ha : CAt ⊤ (fun v : Aperture => actAux v.1 v.2 y.1.2 y.2.2.1) u := by
    unfold actAux Mat.pull Mat.mm Mat.tp Mat.mv
    polysmooth
  have hg (g : Ten ℝ) : CAt ⊤ (fun v : Aperture => actTen v.1 g) u :=
    (actTen_smooth.comp (contDiff_fst.prodMk contDiff_const)).contDiffAt
  exact ((hg _).prodMk contDiffAt_const).prodMk
    (ha.prodMk (contDiffAt_const.prodMk (hg _)))

lemma pixelCoeff_smooth : ContDiff ℝ (↑(⊤ : ℕ∞)) pixelCoeff :=
  recipeCoeff_smooth.clm_comp contDiff_const

/-! ## Exact identities -/

/-- None for absolute aligned coordinates, some b for a shift. -/
abbrev Origin := Option (X 4)

/-- Absolute aligned coordinates from those relative to the given origin. -/
def align (b : Origin) (x : X 4) : X 4 :=
  match b with
  | none => x
  | some y => x + y

variable [Epoch]

section
variable [Cur]

def center (a : Bool) (i : ℤ) : Origin := some (vertexAt a i)

def front (b : Origin) (x : X 4) : X 4 := chart (align b x)

/-- Glass of Eulerian data. Explicit metric argument useful for the axis
reference (regular part, rather than nominal metric). -/
def snap (b : Origin) (g : TenF) (f : LF) : Glass :=
  Glass.ofFilm fun x => (viewGlass g (frozen f)).film (align b x)

/-- LF glass. In particular:
* record none f = glass f
* record (center a i) f = printGlass a i f -/
def record (b : Origin) (f : LF) : Glass := snap b (metric f) f

def angle (x : X 4) : ℝ := (uframe (x 0)).2

def aperture (x : X 4) : Aperture :=
  (jac chart x, (jac chart x).inv)

def extra (x : X 4) : Extra :=
  ((jac chart x, angle x), hes4 chart x)

def pixels (x : X 4) : Pixels :=
  (g0 x, frozenStar.a x, frozenStar.f x)

lemma metric_zero : metric 0 = g0 := add_zero _

lemma frozen_zero (h : TunedAt) : frozen 0 = frozenStar := by
  have hl : frozenStar.lam = 0 := h.freeze_lam _
  unfold frozen
  rw [show (fun x => ((0 : LF) x).2.1) = 0 from rfl,
    show (fun x => ((0 : LF) x).2.2) = 0 from rfl, add_zero, add_zero]
  rw [← hl]

lemma film_shift (b : Origin) (f : LF) (x : X 4) :
    (record b f).film x =
      recipeCoeff (aperture (align b x)) (extra (align b x), pixels (front b x) + f (front b x)) :=
  rfl

lemma nominal_shift (b : Origin) (x : X 4) :
    (record b 0).film x =
      recipeCoeff (aperture (align b x)) (extra (align b x), pixels (front b x)) := by
  rw [film_shift, Pi.zero_apply, add_zero]

lemma nominal_aux (b : Origin) (x : X 4) :
    (record b 0).fr.a x =
      (recipeCoeff (aperture (align b x))
        (extra (align b x), 0, frozenStar.a (front b x), 0)).2.1 := by
  change actAux _ _ _ (frozenStar.a (front b x) + 0) = _
  rw [add_zero]
  rfl

lemma affine (b : Origin) (f : LF) (x : X 4) :
    (record b f).film x =
      (record b 0).film x + pixelCoeff (aperture (align b x)) (f (front b x)) := by
  rw [film_shift, nominal_shift]
  change _ = _ + recipeCoeff _ (0, _)
  rw [← map_add]
  exact congrArg _ (Prod.ext (add_zero _).symm rfl)

lemma filmMap_eq (a : Bool) (x : X 4) :
    filmMap a x = pixelCoeff (aperture (x + vertexAt a 0)) := by
  let b := center a 0
  let A := pixelCoeff (aperture (align b x))
  have h : (fun v => (printGlass a 0 (fun _ => v)).film x) =
      fun v => (record b 0).film x + A v := funext fun v => affine b (fun _ => v) x
  rw [filmMap, h]
  exact (A.hasFDerivAt.const_add _).fderiv

lemma jac_front (b : Origin) (x : X 4) : jac (front b) x = jac chart (align b x) := by
  cases b with
  | none => rfl
  | some y => exact funext fun i => funext fun j =>
      congrFun (congrFun (pd_comp_add_right j chart y) x) i

lemma hes_front (b : Origin) (x : X 4) : hes4 (front b) x = hes4 chart (align b x) := by
  cases b with
  | none => rfl
  | some y => exact funext fun i => funext fun j =>
      congrFun (pds_comp_add_right [i, j] chart y) x

variable (b : Origin) (g : TenF) (f : LF)

lemma snap_j : (snap b g f).j = jac (front b) :=
  funext fun _ => (jac_front ..).symm

lemma snap_g : (snap b g f).g = pullTen (front b) g := by
  funext x
  rw [pullTen, jac_front]
  rfl

lemma snap_fr : (snap b g f).fr = pullFrozen (front b) (frozen f) := by
  unfold pullFrozen pullTen pullAux pullConn pullVec pullCov
  simp only [jac_front, hes_front]
  rfl

lemma chart_add (hc : Cyl.Periodic (chart-id) Δ) (x : X 4) :
    chart (x + X.cons Δ 0) = chart x + X.cons Δ 0 := by
  let v := X.cons Δ (0 : X 3)
  have h : chart (x+v) - (x+v) = chart x - x := hc x
  rw [sub_eq_iff_eq_add.mp h, ← add_assoc, sub_add_cancel]

lemma periodic_geometry (hc : Cyl.Periodic (chart - id) Δ) (hu : Function.Periodic uframe Δ) :
    Cyl.Periodic aperture Δ ∧ Cyl.Periodic extra Δ := by
  let v : X 4 := X.cons Δ 0
  have hj := jac_echo (chart_add hc)
  have hh := hes_echo (chart_add hc)
  constructor
  · intro x
    rw [aperture, hj]; rfl
  · intro x
    have ha : angle (x+v) = angle x := congrArg Prod.snd (hu (x 0))
    rw [extra, hj, ha, hh]; rfl

lemma shift_vertex {E : Type} {f : X 4 → E} (hf : Cyl.Periodic f Δ)
    (x : X 4) (a : Bool) (i : ℤ) :
    f (x + vertexAt a i) = f (x + vertexAt a 0) := by
  have hv : vertexAt a i = vertexAt a 0 + X.cons (mark i) 0 := by
    rw [vertexAt, vertexAt, mark_zero, add_zero, ← X.cons_add, add_zero]
  rw [hv, ← add_assoc]
  exact hf.int_mul i _

lemma periodic_pixels (h : TunedAt) (hg : Cyl.Periodic g0 Δ) : Cyl.Periodic pixels Δ := by
  intro x
  rw [pixels, hg, h.periodic_a, h.periodic_f]
  rfl

lemma nominal_periodic (hc : Cyl.Periodic (chart - id) Δ)
    (hu : Function.Periodic uframe Δ)
    (h : TunedAt) (hg : Cyl.Periodic g0 Δ) :
    Cyl.Periodic (glass 0).film Δ := by
  obtain ⟨ha, he⟩ := periodic_geometry hc hu
  have hnom (x : X 4) : (glass 0).film x =
      recipeCoeff (aperture x) (extra x, pixels (chart x)) := nominal_shift none x
  intro x
  rw [hnom, hnom x, ha, he, chart_add hc, periodic_pixels h hg]

lemma exact_of (hc : Cyl.Periodic (chart-id) Δ) (hu : Function.Periodic uframe Δ)
    (h : TunedAt) (hg : Cyl.Periodic g0 Δ) (hr : ∀ x, jac chart x 0 = dtCov) :
    FilmExact := by
  have ha := (periodic_geometry hc hu).1
  have hnom := nominal_periodic hc hu h hg
  have hb (a i) : printGlass a i 0 = printGlass a 0 0 :=
    congrArg Glass.ofFilm (funext fun x => shift_vertex hnom x a i)
  exact {
    jac a i f := snap_j (center a i) (metric f) _
    metric a i f := snap_g (center a i) (metric f) _
    frozen a i f := snap_fr (center a i) (metric f) _
    base := hb
    tensor a i := by rw [hb]; exact nom_tensor a
    row a i f x := hr _
    split a i f x := by
      rw [← hb a i, filmMap_eq, ← shift_vertex ha x a i]
      exact affine (center a i) f x
  }

end

/-! ## Cap estimates

For chart geometry we have a stronger "smooth" bound:
* ordinary through depth N+1 (enough degrees for the alignment tests);
* high cap well below z (so even a derivative will admit cap z).

Drift analogue (“Drive”): zeroth unrestricted, positive derivatives
as above, high gains one slope (for composing maps).
-/

section
variable {E F G ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

abbrev depth : ℕ∞ := (cfg.N : ℕ∞) + 1

lemma depth_ge : (1 : ℕ∞) ≤ depth := le_add_self

structure Smooth (f : ℋ (E → F)) (x : ℋ E) : Prop where
  low : ordinary.Sym depth f x 1 1
  high : K.Sym (z/5) 0 f x

variable {x : ℋ E} {f : ℋ (E → F)}

lemma z_pos : 0 < z := Epoch.tiny_pos _

lemma Smooth.zCap (h : Smooth f x) : K.Sym z 0 f x :=
  h.high.kcost (by linarith only [z_pos])

lemma Smooth.val (h : Smooth f x) : ordinary.Dom (f x) 1 :=
  h.low.val

lemma Smooth.pair (h : Smooth f x) {g : ℋ (E → G)} (hg : Smooth g x) :
    Smooth (fun y => (f y, g y)) x :=
  ⟨h.low.prodMk hg.low, h.high.prodMk hg.high⟩

lemma Smooth.congr (h : Smooth f x) {g : ℋ (E → F)} (he : Ev (g =ᶠ[𝓝 x] f)) :
    Smooth g x :=
  ⟨h.low.congr he, h.high.congr he⟩

omit [Epoch] in
lemma zpost {r : ℝ} (hf : K.Sym r 0 f x)
    [FiniteDimensional ℝ F] {v : F} (hv : Cv (f x) v) {g : F → G} (hg : CAt ⊤ g v) :
    K.Sym r 0 (fun y => g (f y)) x := by
  simp only [Scale.Sym, Real.rpow_zero] at hf ⊢
  exact hf.drift.post_smooth_cv hv hg

lemma Smooth.then [FiniteDimensional ℝ F] (hf : Smooth f x) {g : F → G}
    (hg : ContDiff ℝ (↑(⊤ : ℕ∞)) g) : Smooth (fun y => g (f y)) x := by
  obtain ⟨_, hv⟩ := hf.val.exists_cv
  exact ⟨hf.low.drift.post_smooth_cv hv (CAt.lower hg.contDiffAt le_top),
    zpost hf.high hv hg.contDiffAt⟩

lemma Smooth.pd [Ladder] (h : Smooth f x) (i : ι) : K.Sym z 0 (pd i f) x := by
  refine ((h.high.kpd i).drift.kpay (e := z) (b := 0) (by price only) (by price only)).sym ?_
  apply Gauge.Dom.of_ordinary
  simp only [Real.rpow_zero]
  exact h.low.bound_one [i] (by simp)

lemma smooth_of [Ladder] {s : ℋ ℝ} (hl : ordinary.Sym depth f x 1 1)
    (hh : K.g.Sym ⊤ f x (fun _ => RI) s) (hs : K.g.Dom (s * RI) (K.val ^ (z/5))) :
    Smooth f x := by
  constructor
  · exact hl
  · simp only [Scale.Sym, Real.rpow_zero]
    exact (hh.drift.reprice (fun _ => by dominance only)
      (fun _ => by simpa only [one_mul] using hs)).sym (.of_ordinary hl.val)

structure Drive (f : ℋ (E → F)) (x : ℋ E) : Prop where
  low : ordinary.Drift depth f x 1 1
  high : K.Wander (z/5) (-(z/5)) f x

lemma Drive.zCap (h : Drive f x) : K.Wander z (-z) f x :=
  h.high.kpay (by linarith only [z_pos]) (by simp)

lemma drive_id (x : ℋ E) : Drive (fun y => y) x := ⟨.id, .kid _⟩

lemma Drive.post {ι' : Type} [Axes F ι'] [Fintype ι'] (h : Drive f x)
    {g : ℋ (F → G)} (hg : Smooth g (f x)) : Smooth (fun y => g (f y)) x :=
  ⟨hg.low.comp h.low.fits_one, h.high.kthen hg.high⟩

lemma Drive.then {ι' : Type} [Axes F ι'] [Fintype ι'] (h : Drive f x)
    {g : ℋ (F → G)} (hg : Drive g (f x)) : Drive (fun y => g (f y)) x :=
  ⟨hg.low.comp h.low.fits_one, h.high.kthenD hg.high⟩

end

lemma drive_translation (x : ℋ (X 4)) (b : ℋ Origin) : Drive (align b) x := by
  let v : ℋ (X 4) := align b 0
  have he : (align b : ℋ (X 4 → X 4)) = ((fun y => y + v) : ℋ (X 4 → X 4)) := by
    funext _ y
    change align b y = y + align b 0
    cases b <;> simp [align]
  rw [he]
  exact ⟨(drive_id x).low.add (.const v), (drive_id x).high.add (.const v)⟩

lemma depth_le [Ladder] : depth ≤ ((root / 7 : ℕ) : ℕ∞) := by
  exact_mod_cast show Epoch.num alpha_stage + 1 ≤ root / 7 by price only

lemma count_le [Ladder] : depth + 2 ≤ kHost := by
  exact_mod_cast show Epoch.num alpha_stage + 1 + 2 ≤ kHost by unfold kHost; price only

/-- Estimates for chart and inverse. -/
structure Stock (f : ℋ (X 4 → X 4)) (x : ℋ (X 4)) : Prop where
  drive : Drive f x
  jac : Smooth (jac f) x
  hes : Smooth (hes4 f) x

lemma stock_of [Ladder] {f : ℋ (X 4 → X 4)} {x : ℋ (X 4)}
    (h : MapSpeed f x) : Stock f x := by
  have hd : Drive f x :=
    ⟨h.low.lower (le_self_add.trans count_le),
      h.high.reprice (fun _ => by dominance only) (fun _ => by dominance only)⟩
  have hlo' (i : Fin 4) : ordinary.Sym (depth + 1) (pd i f) x 1 1 := by
    simpa only [mul_one] using! h.low.pd (l := depth+1) i (by
      rw [add_assoc]
      exact count_le)
  have hp (i : Fin 4) : Smooth (pd i f) x :=
    smooth_of ((hlo' i).lower le_self_add) (h.high.pd i le_top) (by dominance only)
  have hj : Smooth (fun y i j => pd j f y i) x :=
    ⟨.pi fun i => .pi fun j => (hp j).low.apply i,
      .pi fun i => .pi fun j => (hp j).high.apply i⟩
  have hpp (i j : Fin 4) : Smooth (pd i (pd j f)) x :=
    smooth_of
      (by simpa only [Pi.one_apply, mul_one] using (hlo' j).pd i le_rfl)
      ((h.high.pd (l := ⊤) j le_top).pd i le_top) (by dominance only)
  exact ⟨hd, hj, .mk
    (.pi fun i => .pi fun j => (hpp i j).low)
    (.pi fun i => .pi fun j => (hpp i j).high)⟩

variable [Desk]

lemma host : UncutBook tuned :=
  Desk.host tuned (Ev.all tuned_norm)

lemma maps : MapBook uframe chart chartInv := host.raw.maps

lemma low : LowBook := Desk.low

variable [Ladder]

lemma chart_stock (x : ℋ (X 4)) : Stock chart x :=
  stock_of (maps.speed_chart x)

lemma inv_stock (x : ℋ (X 4)) : Stock chartInv x :=
  stock_of (maps.speed_inv x)

lemma jac_row : Ev (∀ x, jac chart x 0 = dtCov) :=
  Ev.forall_iff.mpr fun x =>
    ((chart_stock x).drive.high.uc 1 le_top).mono fun h => jac_time (CAt.diff1 h) (fun _ => rfl)

lemma jac_left : Ev (∀ x, (jac chartInv (chart x)).mm (jac chart x) = Mat.one 4) := by
  apply Ev.forall_iff.mpr
  intro x
  evt [(chart_stock x).drive.high.uc 1 le_top, (inv_stock (chart x)).drive.high.uc 1 le_top,
      maps.left] with h g hg
  exact jac_left_inv (CAt.diff1 g) (CAt.diff1 h) (.of_forall hg)

lemma jac_det : Ev (∀ x, (jac chart x).det ≠ 0) :=
  jac_left.mono fun h x => Mat.det_ne_of_left_inv (h x)

lemma aperture_smooth (x : ℋ (X 4)) : Smooth aperture x := by
  have h := chart_stock x
  refine h.jac.pair ?_
  refine (h.drive.post (inv_stock (chart x)).jac).congr ?_
  evt [jac_left] with he
  exact Eventually.of_forall fun y => Mat.inv_eq_left_inv (he y)

lemma angle_smooth (x : ℋ (X 4)) : Smooth angle x := by
  have hu (t : ℋ ℝ) : Smooth uframe t :=
    smooth_of ((maps.low t).lower (le_self_add.trans count_le))
      (maps.high t) (by dominance only)
  have ht : Drive (fun y => y 0) x := ⟨(drive_id x).low.apply 0, (drive_id x).high.apply 0⟩
  have h := ht.post (hu (x 0))
  exact ⟨h.low.snd, h.high.snd⟩

lemma extra_smooth (x : ℋ (X 4)) : Smooth extra x :=
  ((chart_stock x).jac.pair (angle_smooth x)).pair (chart_stock x).hes

lemma front_drive (b : ℋ Origin) (x : ℋ (X 4)) : Drive (front b) x :=
  (drive_translation x b).then (chart_stock _).drive

lemma stage (b : ℋ Origin) (x : ℋ (X 4)) : Smooth (fun y => extra (align b y)) x :=
  (drive_translation x b).post (extra_smooth (align b x))

lemma coeff (b : ℋ Origin) (x : ℋ (X 4)) :
    Smooth (fun y => recipeCoeff (aperture (align b y))) x :=
  (drive_translation x b).post ((aperture_smooth (align b x)).then recipeCoeff_smooth)

lemma slope_smooth (b : ℋ Origin) (x : ℋ (X 4)) :
    Smooth (fun y => pixelCoeff (aperture (align b y))) x :=
  (drive_translation x b).post ((aperture_smooth (align b x)).then pixelCoeff_smooth)

lemma map_sym (a : ℋ Bool) (x : ℋ (X 4)) : K.Sym z 0 (filmMap a) x :=
  (slope_smooth (center a 0) x).zCap.congr
    (Ev.all (Eventually.of_forall fun _ => filmMap_eq ..))

lemma data : Ev FilmExact := by
  evt [maps.periodic_chart, maps.periodic, Desk.fir.now, low.periodic, jac_row] with hc hu h hg hr
  exact exact_of hc hu h hg hr

/-! ## Film estimates -/

omit [Desk] [Ladder] in
lemma widen {a : ℋ Bool} {r : ℝ} {P : Patch ⟨K, r⟩}
    (hp : PrintPatch 20 a P) : PrintPatch 55 a P :=
  ⟨hp.slope, hp.valid, fun x hx =>
    Ev.mono (hp.inside x hx) (fun h i => mono_work (by norm_num) (h i))⟩

section
omit [Ladder]

lemma g0_sym (x : ℋ (X 4)) : K.Sym z 0 g0 x :=
  low.cap.all_sym z_pos.le x

lemma aux_sym {x : ℋ (X 4)} (hx : Ev (x ∈ Cyl.tube 1)) :
    K.Sym 0 0 frozenStar.a x :=
  Desk.fir.a.set_sym le_rfl x hx

lemma stress_sym (x : ℋ (X 4)) (c : ℝ) : K.Sym 0 c frozenStar.f x :=
  (Desk.fir.f.band (n := 0)).all_sym le_rfl x

lemma pixels_sym {x : ℋ (X 4)} (hx : Ev (x ∈ Cyl.tube 1)) :
    K.Sym z 0 pixels x :=
  (g0_sym x).prodMk (((aux_sym hx).prodMk (stress_sym x 0)).kcost z_pos.le)

end

variable {b : ℋ Origin} {x : ℋ (X 4)} {u r : ℝ} {P : Patch ⟨K, r⟩}

lemma nominalTube (hx : Ev (front b x ∈ Cyl.tube 1)) :
    K.Sym z 0 (record b 0).film x := by
  have hp := (front_drive b x).zCap.kthen (pixels_sym hx)
  have hc := (coeff b x).zCap
  have he := (stage b x).zCap
  exact ((hc.keval (he.prodMk hp)).kmono (by simp)).congr
    (Ev.all (Eventually.of_forall fun _ => nominal_shift ..))

lemma nominal (hx : Ev (front b x ∈ work u)) :
    K.Sym z 0 (record b 0).film x := by
  exact nominalTube (hx.mono fun h => h.1)

lemma diff {c : ℝ} {f : ℋ LF} (hf : K.Sym z c f (front b x)) :
    K.Sym z c ((record b f).film - (record b 0).film) x := by
  have h := (slope_smooth b x).zCap.keval ((front_drive b x).zCap.kthen hf)
  refine (h.kmono (by simp)).congr (Ev.all (Eventually.of_forall fun y => ?_))
  rw [Pi.sub_apply, affine, add_sub_cancel_left]

lemma plot (hx : Ev (front b x ∈ work u)) {f : ℋ (ℝ → LF)}
    (hf : K.Plot .arc (fun t => f t (front b x))) :
    K.Plot .arc (fun t => (record b (f t)).film x) := by
  have hp := hf.clm ⟨_, (slope_smooth b x).zCap.kval⟩
  exact ((Scale.Plot.const_bd (nominal hx).kval).add hp).congr
    fun _ _ => Ev.all (affine ..).symm

lemma print_shift (a : ℋ Bool) (i j : ℋ ℤ) {f g : ℋ LF}
    (h : K.Negl (f (fromPrint a i x) - g (fromPrint a j x))) :
    K.Negl ((printGlass a i f).film x - (printGlass a j g).film x) := by
  intro c
  have hb := (map_sym a x).kval.dom.eval (h c).dom
  simp only [Real.rpow_zero, one_mul] at hb
  apply (Scale.Bd.of_dom hb).congr
  evt [data] with hd
  rw [map_sub, hd.split a i, hd.split a j, add_sub_add_left_eq_sub]

variable {f : ℋ LF} {c : ℝ}

lemma field (hx : Ev (front b x ∈ work u)) (hf : K.Sym z (-c) f (front b x))
    (hc : 0 < c) : K.Sym z 0 (record b f).film x := by
  simpa only [Pi.sub_apply, sub_add_cancel] using
    ((diff hf).kmono (neg_nonpos.mpr hc.le)).add (nominal hx)

lemma optic_close (hf : K.Sym z (-c) f (front b x)) :
    K.Bd (-c) ((record b f).optic x - (record b 0).optic x) :=
  (diff hf).fst.kval

lemma valid {w : ℋ Z4} (hv : Glass.Valid (record b 0) w)
    (hf : K.Sym z (-c) f (front b w.1)) (hc : 0 < c) :
    Glass.Valid (record b f) w := by
  obtain ⟨s, hs, hg⟩ := hv
  have ho : Cv ((record b 0).optic w.1) s.1 := hs.post continuous_fst.continuousAt
  have ho' := ho.perturb_bd (optic_close hf) (neg_neg_of_pos hc)
  exact ⟨s, ho'.prodMk_nhds (hs.post continuous_snd.continuousAt), hg⟩

/-- Like a PrintPatch; arbitrary but fixed origin. -/
structure Suitable (b : ℋ Origin) (u : ℝ) {r : ℝ} (P : Patch ⟨K, r⟩) : Prop where
  slope : z ≤ P.d
  valid : Glass.Valid (record b 0) P.z
  inside (x : ℋ (X 4)) : P.near x → Ev (front b x ∈ work u)

omit [Epoch] [Desk] [Ladder] in
lemma near_center (P : Patch ⟨K, r⟩) : P.near P.z.1 := by
  unfold Patch.near
  simp only [sub_self]
  exact .zero

lemma fits (hp : Suitable b u P)
    (hf : ∀ x : ℋ (X 4), P.near x → K.Sym z (-c) f (front b x)) (hc : 0 < c) :
    P.Fits (record b f) where
  valid := valid hp.valid (hf _ (near_center P)) hc
  field x hx := (field (hp.inside x hx) (hf x hx) hc).kcost hp.slope
  time x _ := jac_row.mono fun h => h (align b x)

lemma arc (hp : Suitable b u P) {F : ℋ (ℝ → LF)}
    (hf : ∀ t : ℋ ℝ, K.Bd 0 t → ∀ x : ℋ (X 4), P.near x → K.Sym z (-c) (F t) (front b x))
    (hc : 0 < c)
    (hplot : ∀ x : ℋ (X 4), P.near x → K.Plot .arc (fun t => F t (front b x))) :
    P.Arc (fun t => record b (F t)) where
  fits t ht := fits hp (hf t ht) hc
  plot x hx := plot (hp.inside x hx) (hplot x hx)
  close := by
    have h (t : ℋ ℝ) (ht : K.Bd 0 t) := optic_close (hf t ht _ (near_center P))
    refine ⟨c, hc, fun t ht => ?_⟩
    simpa only [sub_sub_sub_cancel_right] using (h t ht).sub (h (show ℋ ℝ from 0) .zero)

/-! ## Cleanliness -/

def CompactMetric (g : ℋ TenF) (x : ℋ (X 4)) : Prop :=
  ∃ m, Cv (g x) m ∧ Temporal (unpack m)

omit [Epoch] [Desk] [Ladder] in
lemma CompactMetric.temporal {g : ℋ TenF} (h : CompactMetric g x) :
    Ev (Temporal (tensor g x)) := by
  obtain ⟨_, hg, ht⟩ := h
  exact ((hg.post continuous_unpack.continuousAt).ev ht.eventually).mono
    fun h => h (unpack_swap _)

omit [Ladder] in
lemma g0_compact (x : ℋ (X 4)) : CompactMetric g0 x :=
  Fill.shelf_cv low.temporal low.size x

omit [Ladder] in
lemma metric_compact (hf : K.Sym z (-c) f x) (hc : 0 < c) :
    CompactMetric (metric f) x := by
  obtain ⟨m, hm, ht⟩ := g0_compact x
  refine ⟨m, ?_, ht⟩
  simpa only [add_zero] using! hm.add (hf.fst.kval.cv_of_neg (neg_neg_of_pos hc))

omit [Epoch] [Desk] [Ladder] in
lemma closed_pull {φ : VecF} {x : X 4} {s : Frozen} (hφ : CAt 2 φ x)
    (ha : CAt 1 s.a (φ x))
    (hz : ∀ i j, pd i (Raw.z ∘ s.a) (φ x) j = pd j (Raw.z ∘ s.a) (φ x) i)
    (i j : Fin 4) :
    pd i (Raw.z ∘ (pullFrozen φ s).a) x j = pd j (Raw.z ∘ (pullFrozen φ s).a) x i := by
  have hv := (cAt_aux_iff.mp ha).1
  let v := Raw.z ∘ s.a
  change pd i (pullCov φ v) x j = pd j (pullCov φ v) x i
  have hs : Mat.Symm (grad4 v (φ x)) := hz
  have he : hes4 φ x i j = hes4 φ x j i := pd_comm i j hφ
  rw [pd_pullCov hφ hv, pd_pullCov hφ hv, hs.pull _ i j, he]

variable {m : ℝ}

lemma jac_front_val (b : ℋ Origin) (x : ℋ (X 4)) : K.g.Dom (jac (front b) x) 1 := by
  simp only [jac_front]
  exact Gauge.Dom.of_ordinary (chart_stock (align b x)).jac.val

lemma pullCov_bd {v : ℋ VecF} (hv : K.Bd m (v (front b x))) :
    K.Bd m (pullCov (front b) v x) := by
  apply Scale.Bd.of_dom
  simpa only [one_mul] using! (jac_front_val b x).tp.mv hv.dom

lemma pullTen_bd {g : ℋ TenF} (hg : K.Bd m (g (front b x))) :
    K.Bd m (pullTen (front b) g x) := by
  apply Scale.Bd.of_dom
  have h := (hg.dom.clm unpackCLM).pull (jac_front_val b x)
  simp only [one_mul, mul_one] at h
  exact h.clm packCLM

omit [Ladder] in
lemma eu_symbols (hx : Ev (x ∈ Cyl.tube 1)) (hf : K.Sym z (-c) f x) (hc : 0 < c) :
    K.Sym z 0 (metric f) x ∧ K.Sym z 0 (frozen f).a x ∧ Ev (Temporal (tensor (metric f) x)) :=
  let h := hf.kmono (neg_nonpos.mpr hc.le)
  ⟨(g0_sym x).add h.fst, ((aux_sym hx).kcost z_pos.le).add h.snd.fst,
    (metric_compact hf hc).temporal⟩

/-- Pull cleanliness, using bounded pullback operations at the point. -/
lemma pure (hx : Ev (front b x ∈ work u)) (hf : K.Sym z (-c) f (front b x))
    (hc : 0 < c) (he : EulerClean u m f) : FramePure m (record b f) x := by
  obtain ⟨hg, ha, ht⟩ := eu_symbols (hx.mono fun h => h.1) hf hc
  have hφ := (front_drive b x).high.uc
  have hj : Ev ((jac (front b) x).det ≠ 0) := by
    simp only [jac_front]
    exact jac_det.mono fun h => h _
  constructor <;> simp only [record, snap_fr, snap_g]
  · evt [he.closed _ hx, hφ 2 le_top, ha.uc 1 le_top] with he hφ ha
    exact closed_pull hφ ha he
  · exact Ev.all rfl
  · have h := View.Bd.bare_val (d := workV u) he.constraint _ hx
    apply (pullCov_bd h).congr
    evt [hφ 2 le_top, hj, hg.uc 1 le_top, ht] with hφ hj hg ht
    exact (C_pull hφ hj hg ht.lorentz.det _).symm
  · have h := View.Bd.bare_val (d := workV u) he.residual _ hx
    apply (pullTen_bd h).congr
    evt [hφ 3 le_top, hj, hg.uc 2 le_top, ht, ha.uc 1 le_top, jac_row]
      with hφ hj hg ht ha hr
    exact (F_pull hφ hj (by rw [jac_front]; exact hr _) hg ht.lorentz.det ha).symm
  · exact pullTen_bd (View.Bd.bare_val (d := workV u) he.stress _ hx)

omit [Epoch] [Desk] [Ladder] in
lemma clean {G : ℋ Glass} (h : ∀ x : ℋ (X 4), P.near x → FramePure m G x) :
    P.Clean m G where
  closed x hx := (h x hx).closed
  lam x hx := (h x hx).lam
  constraint x hx := (h x hx).constraint
  residual x hx := (h x hx).residual
  stress x hx := (h x hx).stress

lemma suitable {a : ℋ Bool} (hp : PrintPatch u a P) (i : ℋ ℤ) :
    Suitable (center a i) u P where
  slope := hp.slope
  inside x hx := Ev.mono (hp.inside x hx) (fun h => h i)
  valid := by
    obtain ⟨s, hv, hg⟩ := hp.valid
    refine ⟨s, hv.congr_ev ?_, hg⟩
    evt [data] with h
    change _ = (printGlass a i 0).view _
    rw [h.base a i]

/-! ## The kit for print coordinates -/

omit [Desk] [Ladder] in
lemma print_record [Cur] (a : Bool) (i : ℤ) :
    printGlass a i = record (center a i) := rfl

omit [Desk] [Ladder] in
lemma print_front [Cur] (a : Bool) (i : ℤ) :
    fromPrint a i = front (center a i) := rfl

-- Assemble by specializing the origin. Rewrite via print_record,
-- print_front to avoid expensive defeqs through these abbreviations.

lemma result : FilmKit := by
  refine {
    data := data
    euler := eu_symbols
    map_sym := map_sym
    shift a i j _ _ _ h := print_shift a i j h
    widen := widen
    nominal := ?_
    diff := ?_
    plot := ?_
    fits i _ _ _ hp _ _ hf hc := ?_
    arc i _ _ _ hp _ _ hf hc hplot := ?_
    clean i _ _ _ hp _ _ hf hc _ he := ?_
    pure := ?_
  } <;> simp only [print_front, print_record]
  · intro _ _ _ hx
    exact nominal hx
  · intro _ _ _ _ _ hf
    exact diff hf
  · intro _ _ _ hx _ hf
    exact plot hx hf
  · have hs := suitable hp i
    exact fits hs (fun x hx => hf.set_sym z_pos.le _ (hs.inside x hx)) hc
  · have hs := suitable hp i
    exact arc hs (fun t ht x hx => (hf t ht).set_sym z_pos.le _ (hs.inside x hx)) hc
      (fun x hx => hplot _ (hs.inside x hx))
  · exact clean fun x hx => pure ((suitable hp i).inside x hx)
      (hf.set_sym z_pos.le _ ((suitable (widen hp) i).inside x hx)) hc he
  · intro _ _ _ hx _ _ hf hc _ he
    exact pure hx hf hc he

/-! ## Sharper auxiliary estimate

No derivative loss at low order on the auxiliary component. Feed the
recipe with zero metric and zero stress (these pixels irrelevant).
-/

lemma aux_low {G : Gauge} {k : ℕ∞} (hk : k ≤ depth)
    (ha : G.Sym k frozenStar.a (front b x) 1 1) :
    G.Sym k (record b 0).fr.a x 1 1 := by
  have hav := ha.comp (((front_drive b x).low.lower hk).of_ordinary.fits_one)
  have hc := ((coeff b x).low.lower hk).of_ordinary (P := G)
  have he := ((stage b x).low.lower hk).of_ordinary (P := G)
  have hu := hc.eval (he.prodMk (.prodMk .zero (hav.prodMk .zero)))
  simp only [one_mul] at hu
  exact hu.snd.fst.congr (Ev.all (Eventually.of_forall (nominal_aux b)))

lemma aux_val (hx : Ev (front b x ∈ Cyl.tube 1)) :
    ordinary.Dom ((record b 0).fr.a x) 1 :=
  (aux_low (k := 0) bot_le (G := ordinary)
    ((Gauge.Drift.build0 ((aux_sym hx).uc.lower le_top)).sym (Desk.fir.a_ord _ hx))).val

lemma nom_grad_a (a : ℋ Bool) (x : ℋ (X 4)) (hx : Ev (fromPrint a 0 x ∈ Cyl.tube 1)) :
    K.Bd 0 (grad4 (nom a).a x) := by
  simp only [print_front] at hx
  have ha := aux_sym hx
  simp only [Scale.Sym, Real.rpow_zero] at ha
  have hu := aux_low depth_ge (ha.lower le_top)
  apply Scale.Bd.zero_iff.mpr
  change K.g.Dom (grad4 (printGlass a 0 0).fr.a x) 1
  simp only [print_record]
  exact .pi fun i => hu.bound_one [i] (by simp)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FilmWork

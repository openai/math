module
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcReprice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.CalcImplicit
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondSourceWeight
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBd
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.SecondPinnedChanges
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Opt.FrameMasks
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Algebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.CoordsCot
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeLevels
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeRimsGeom
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Opt.Front.Amb.AmbientLow
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewBasic
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdRibbonTubeMooring

/-!
# Outer estimates: parabolic high costs

Here we exploit the split estimates in the uncut construction, at the
parabolic widths in comoving coordinates. In particular aligned
estimates taken only through a modest number of *ordinary* derivatives
would not suffice, and using uniform high caps for the nice solution
near a punctured shell would be too expensive.

Even though the raw solution uses the *raw* alignment chart and
outer coordinates use a smooth version, the discrepancy is negligible
despite all negative powers of depth. See `Sight` and `front_fits`
below. We treat Profile bounds (for
variations) at the same time.

The motor calculation gives high estimates for both `jacobi` (placement
Jacobian in width units) and its inverse, at *isotropic* soft cost.
Using this and the visibility estimates just described, we can control
the needed other quantities (including ray field) at parabolic costs, but
with sizes degraded by inverse depth and light powers. Then `regenerate`
restores the low sizes, still at parabolic costs. The last step, accounting
for the two tiers of loss, also passes to the optical coordinates.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Opt.Front.Amb

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped Dominance VDom
section
open scoped EO Price

open Filter Topology ER Wedge Axial
open Ep (K H rates tuned cfg RI drum)
open scoped Accelerate

variable [Epoch]

/-- Inverse angular scale, with no N. -/
def par (d : ℝ) : X 4 := X.cons 1 (X.cons 1 (tVec rates d)⁻¹)

/-- Our standard parabolic cap for outer-coordinate estimates. -/
def base [Cur] (R : Region) (d : ℝ) : X 4 := fun i => light R * par d i

variable {R : Region} {d : ℋ ℝ}

lemma light_one [Cur] : 1 ≤ light R := by
  unfold light
  split <;> exact Real.one_le_rpow H.one_lt.le (Epoch.tiny_pos _).le

lemma light_pos (R : Region) : Ev (0 < light R) :=
  .all (lt_of_lt_of_le zero_lt_one light_one)

lemma light_dom (R : Region) : K.g.Dom (1 : ℋ ℝ) (light R) := by
  vdom [Ev.all (light_one (R := R))]

lemma light_modt (R : Region) : K.Modt (light R) := by unfold light; dominance

structure DepthOK (d : ℋ ℝ) : Prop where
  pos : Ev (0 < d)
  small : K.g.Dom d 1
  modt : K.Modt d⁻¹

variable [w : World] {j : Task} {a : ℋ ℝ} {q : ℋ (X 4)}
include w

lemma depthOK (h : Permit R j a q) : DepthOK (j.d a (q 0)) :=
  ⟨d_pos .., (location h).d.of_ordinary, by dominance only [h.depth, heavy_modt j]⟩

lemma DepthOK.par_floor (e : DepthOK d) (i) : K.g.Dom (1 : ℋ ℝ) (par d i) := by
  refine three .refl .refl ?_ i
  intro i
  simp only [par, X.cons_succ, Pi.inv_apply, tVec]
  dominance only [e.pos, e.small, (w.rates.weights i).2]

lemma DepthOK.par_ceiling (e : DepthOK d) (i) : K.g.Dom (par d i) d⁻¹ := by
  have b : K.g.Dom (1 : ℋ ℝ) d⁻¹ := by dominance only [e.pos, e.small]
  refine three b b ?_ i
  intro i
  simp only [par, X.cons_succ, Pi.inv_apply, tVec]
  dominance only [e.pos, e.small, (w.rates.weights i).1]

lemma DepthOK.base_floor (e : DepthOK d) (R : Region) (i) :
    K.g.Dom (light R) (base R d i) := by
  unfold base
  vdom [e.par_floor i]

lemma RI_price (R : Region) : K.g.Dom RI (light R) := by
  have := w.toLadder
  unfold light Ep.RI
  have h : Ep.σI ≤ if R = I then Epoch.tiny 70500000 else Epoch.tiny 22000000 := by
    split <;> price
  dominance! only [h]

lemma profile_price : K.g.Dom profileCap (light I) := by
  have := w.toLadder
  simp only [profileCap, light, I, ↓reduceIte]
  dominance only [show Epoch.tiny 71000000 ≤ Epoch.tiny 70500000 from by price]

/-! ## Placement: isotropic high cost -/

lemma map_high (R) (x : ℋ (X 4)) :
    K.g.Drift ⊤ φ x (fun _ => light R) (light R)⁻¹ :=
  (w.unc.nice.maps.speed_chart x).high.raise_iso (RI_price R)

lemma com_fit (h : Permit R j a q) (ht : j.tail) :
    K.g.Fits ⊤ (com Cyl.focus rates a) q (fun _ => light R) (fun _ => light R) :=
  have e := location h
  ((((e.com ht).cost e.narrow).of_ordinary).raise_unit (light_dom R)).fits_inv

lemma place_iso (h : Permit R j a q) :
    K.g.Drift ⊤ (j.place a) q (fun _ => light R) (light R)⁻¹ := by
  unfold Task.place
  split
  next ht =>
    exact (map_high R _).comp (com_fit h ht)
  exact Gauge.Drift.id.raise_unit (light_dom R)

lemma jac_step (h : Permit R j a q) (ht : j.tail) :
    K.g.Sym ⊤ (jac φ ∘ com Cyl.focus rates a) q (fun _ => light R) 1 :=
  ((map_high R _).along_jac_bound le_top (fun _ => by dominance only)).comp (com_fit h ht)

lemma DepthOK.base_one (e : DepthOK d) (R : Region) (i) :
    K.g.Dom (1 : ℋ ℝ) (base R d i) :=
  (light_dom R).trans (e.base_floor R i)

lemma motor_high (h : Permit R j a q) :
    K.g.Sym ⊤ (stage R j a).motor q (fun _ => light R) 1 := by
  have e := location h
  by_cases ht : j.tail
  · have g := ((e.shear ht).cost e.narrow).of_ordinary.cost (fun _ => light_dom R)
    exact (((jac_step h ht).mm g).mono (by vdom)).congr
      (e.legal.mono fun l => Eventually.of_forall (l.motor_tail ht))
  exact (Gauge.Sym.fixed (Mat.one 4)).congr
    (e.legal.mono fun l => Eventually.of_forall (l.motor_plain ht))

omit w [Epoch] in
lemma det_inv {A : ℋ (Mat 4)} (a : K.g.Dom A 1) (p : K.g.Dom (1 : ℋ ℝ) A.det) :
    K.g.Dom A.inv 1 := by
  have i : K.g.Dom A.det⁻¹ 1 := by dominance only [p]
  vdom +npow [a.mat_inv i]

omit w [Epoch] in
lemma diag_inv {v : X 4} (p : ∀ i, 0 < v i) :
    (diagonal v).inv = diagonal v⁻¹ := by
  apply Mat.inv_eq_left_inv
  ext i k
  rw [diag_mm]
  by_cases e : i = k
  · subst k
    simp [diagonal, Mat.one, (p i).ne']
  · simp [diagonal, Mat.one, e]

omit w [Epoch] in
lemma diag_sym {v : ℋ (X 4 → X 4)} {x c : ℋ (X 4)} {u : ℋ ℝ} {k : ℕ∞}
    (h : ∀ i, K.g.Sym k (fun y => v y i) x c u) :
    K.g.Sym k (diagonal ∘ v) x c u := by
  refine .pi fun i => .pi fun j => ?_
  simp only [Function.comp_apply, diagonal, Matrix.diagonal_apply]
  split
  · exact h _
  · exact .zero

omit w [Epoch] in
lemma untwist {v : X 4} (hp : ∀ i, 0 < v i) {J A : Mat 4} (h : J.mm (diagonal v) = A) :
    J.inv = (diagonal v).mm A.inv := by
  have d : (diagonal v).det ≠ 0 := by
    rw [det_diag]
    exact (Finset.prod_pos fun i _ => hp i).ne'
  rw [← h, Mat.inv_mm, ← Mat.mm_assoc, Mat.mm_inv d, Mat.one_mm]

section
local notation "D" => (j.d a (q 0))
local notation "C" => (fun _ => light R)
local notation "s" => (stage R j a)

variable (h : Permit R j a q)
include h

lemma motor_inv : K.g.Sym ⊤ (fun y => ((s).motor y).inv) q C 1 := by
  have u := motor_high h
  have d := (basic h).motor_det
  exact u.mat_inv (by dominance only [d]) (det_inv u.val d.of_ordinary)

omit w h in
lemma time_soft (q : ℋ (X 4)) : K.g.Drift ⊤ (fun y => y 0) q C 1 :=
  .coord_self 0 (by simpa using light_dom R)

lemma sides_high (i) :
    K.g.Sym ⊤ (fun y => (s).sides (y 0) i) q C 1 :=
  (Stage.sides_sym (s) (time_soft q) (location h).legal i).mono
    (location h |>.sides i).of_ordinary

lemma depth_floor : K.g.Dom D ((s).depth (q 0)) := by
  change K.g.Dom D (j.N * D)
  exact ((location h).one.of_ordinary.mul_real (.refl (a := D))).congr (.all (one_mul _))

lemma sides_floor (i) : K.g.Dom D ((s).sides (q 0) i) := by
  refine three ?_ (depth_floor h) ?_ i
  · exact (depthOK h).small
  intro i
  simp only [Stage.sides, X.cons_succ]
  dominance only [depth_floor h, (depthOK h).small, (location h).legal.mono fun l => l.depth (q 0)]

lemma sides_inv (i) :
    K.g.Sym ⊤ (fun y => ((s).sides (y 0) i)⁻¹) q C D⁻¹ := by
  have p := (location h).legal.mono fun l => l.sides (q 0) i
  exact ((Stage.sides_sym (s) (time_soft q) (location h).legal i).inv
    (by vdom) (p.mono (·.ne'))).mono (by dominance only [p, sides_floor h i, (depthOK h).pos])

lemma v_high (i) : K.g.Sym ⊤ (fun y => (s).V (y 0) i) q C 1 := by
  refine (Stage.V_sym (s) (time_soft q) i).mono ?_
  refine three .refl ?_ ?_ i
  · change K.g.Dom j.N 1; vdom [width_mag j]
  · intro i; simp only [Stage.V, X.cons_succ]; exact (location h |>.ti i).of_ordinary

lemma jacobi_high : K.g.Sym ⊤ (s).jacobi q C 1 :=
  (((motor_high h).mm (diag_sym (sides_high h))).mono (by vdom)).congr
    ((location h).legal.mono fun l => Eventually.of_forall l.jacobi_motor)

lemma jacobi_inv : K.g.Sym ⊤ (fun y => ((s).jacobi y).inv) q C D⁻¹ :=
  (((diag_sym (sides_inv h)).mm (motor_inv h)).mono (by vdom)).congr
    ((location h).legal.mono fun l => Eventually.of_forall fun y => by
      dsimp only
      rw [l.jacobi_motor, Mat.inv_mm, diag_inv (l.sides _)]
      rfl)

end

/-! ## Through an interior front -/

abbrev drumHere [Cur] := drum 58
def boxCap [Cur] (z : X 4) : X 4 := base I (drumHere.ρ z)
def relabel [Cur] (z : X 4) := uncom Cyl.focus rates (drumHere.offset z) ∘ ψ₀

omit w in
lemma box_label [Cur] (z y : X 4) :
    drumHere.boxMap z (relabel z y) = ψ₀ y :=
  com_uncom ..

/-- Raw location on the bulk or front; with the front comes depth matching. -/
structure Contact (d : ℋ ℝ) (y : ℋ (X 4)) : Prop where
  depth : DepthOK d
  inside : Ev (ψ₀ y ∈ interior ((drum 95).wedge ∩ (drum 95).punct))
  zone : Profile.bulk (ψ₀ y) ∨ Profile.front (ψ₀ y)
  match_hi : Profile.front (ψ₀ y) → K.g.Dom (drumHere.ρ (ψ₀ y)) d
  match_lo : Profile.front (ψ₀ y) → K.g.Dom d (drumHere.ρ (ψ₀ y))

lemma here (h : Permit I j a q) : Contact (j.d a (q 0)) (j.place a q) := by
  obtain ⟨u, b|⟨f, e, n⟩⟩ :=
    (halo h (j.place a q) (by simp only [sub_self]; dominance only)).2 rfl
  · exact ⟨depthOK h, u, .inl b, fun f => (f.1 b.2).elim, fun f => (f.1 b.2).elim⟩
  · exact ⟨depthOK h, u, .inr f, fun _ => e, fun _ => n⟩

/-- Visibility test. A map Y lands in a regular patch. Control Y and its
push into the aligned coordinates; on the front control it also in the
box coordinates (comoving coordinates anchored at front depth). Then Y
can receive sharp costs for the raw host and any variation profile. -/
structure Sight (d : ℋ ℝ) (Y : ℋ (X 4 → X 4)) (x : ℋ (X 4)) (c : ℋ (X 4)) : Prop
    extends Contact d (Y x) where
  place : K.g.Fits ⊤ Y x c (fun _ => light I)
  chart : K.g.Fits ⊤ (ψ₀ ∘ Y) x c (fun _ => light I)
  front : Profile.front (ψ₀ (Y x)) →
    K.g.Fits ⊤ (relabel (ψ₀ (Y x)) ∘ Y) x c (boxCap (ψ₀ (Y x)))

omit w in
lemma rho_pos {z : ℋ (X 4)} (f : Profile.front z) : Ev (0 < drumHere.ρ z) :=
  f.2.mono fun h => lt_of_lt_of_le (Real.rpow_pos_of_pos H.pos _) h.2.1

lemma rho_dom {z : ℋ (X 4)} (f : Profile.front z) :
    K.g.Dom (drumHere.ρ z) ‖drumHere.rel z‖ := by
  have b : K.g.Dom (drumHere.θ z) ‖drumHere.rel z‖ := by
    refine .pi fun i => ?_
    change K.g.Dom (drumHere.rel z i.succ) _
    vdom
  have s : Ev (‖drumHere.θ z‖ ≤ 0.25) := by
    rw [show (0.25 : ℝ) = 1/4 by norm_num]
    dominance! only [b, f.1]
  have t : Ev (drumHere.ρ z ≤ ‖drumHere.θ z‖) := s.mono fun u => w.rates.weights.rho_le_norm u
  vdom [rho_pos f, t, b]

lemma Contact.visible {y : ℋ (X 4)} (h : Contact d y) :
    ¬ K.Negl ‖drumHere.rel (ψ₀ y)‖ := by
  rcases h.zone with b|f
  · dominance! only [b.2]
  · dominance only [rho_dom f, h.match_lo f, h.depth.pos, h.depth.modt]

lemma front_tail (h : Permit I j a q) (f : Profile.front (ψ₀ (j.place a q))) :
    j.tail := by
  by_contra ht
  have lo := (here h).match_lo f
  simp only [Task.d, ite_eq_right ht, Pi.one_apply] at lo
  exact f.1 (by dominance! only [lo, rho_dom f])

namespace Sight

variable {Y : ℋ (X 4 → X 4)} {x c : ℋ (X 4)}
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {size : ℋ ℝ} {f g : ℋ (X 4 → F)}
  (s : Sight d Y x c)
include s

omit w in
lemma via_box (hf : Profile.front (ψ₀ (Y x)))
    (b : K.g.Sym ⊤ (f ∘ drumHere.boxMap (ψ₀ (Y x))) (drumHere.boxPt (ψ₀ (Y x)))
      (boxCap (ψ₀ (Y x))) size) :
    K.g.Sym ⊤ (f ∘ ψ₀ ∘ Y) x c size :=
  (b.comp (f := relabel (ψ₀ (Y x)) ∘ Y) (x := x) (s.front hf)).congr
    (.all (Eventually.of_forall fun z => congrArg f (box_label _ (Y z)).symm))

lemma profile (p : Profile size f g) : K.g.Sym ⊤ (f ∘ Y) x c size := by
  suffices t : K.g.Sym ⊤ ((f ∘ φ₀) ∘ ψ₀ ∘ Y) x c size from
    t.congr (w.unc.raw.maps.right.mono fun e =>
      Eventually.of_forall fun z => congrArg f (e (Y z)).symm)
  rcases s.zone with h|h
  · exact ((p.host_bulk _ h).cost fun _ => profile_price).comp (f := ψ₀ ∘ Y) s.chart
  refine s.via_box h ((p.host_front _ h).cost ?_)
  intro i
  cases i using three
  · simpa only [Profile.cost, X.cons_zero, boxCap, base, par, mul_one] using profile_price
  · simpa only [Profile.cost, cons_one, X.cons_zero, boxCap, base, par, mul_one] using profile_price
  · simp only [Profile.cost, X.cons_succ, boxCap, base, par, Pi.inv_apply, div_eq_mul_inv]
    exact profile_price.mul_right _

end Sight

lemma roll_cap {z : ℋ (X 4)} (f : Profile.front z) (i) :
    K.g.Dom (roll.slow.cap z i) (boxCap z i) := by
  cases i using three
  · simp only [boxCap, base, par, X.cons_zero, mul_one]; exact RI_price _
  · simp only [boxCap, base, par, cons_one, X.cons_zero, mul_one]; exact RI_price _
  rename_i i
  simp only [Slow.cap, twoCap, X.cons_succ, boxCap, base, par, Pi.inv_apply, div_eq_mul_inv]
  refine Gauge.Dom.trans ?_ ((RI_price I).mul_right _)
  refine .of_le ((rho_pos f).mono fun p => ?_)
  have b : 0 < roll.slow.wid z := by
    change 0 < Ep.stripe _ _
    rw [Ep.stripe_eq]; exact Real.rpow_pos_of_pos H.pos _
  have u : 0 ≤ RI * (tVec rates (drumHere.ρ z) i)⁻¹ :=
    mul_nonneg (Real.rpow_pos_of_pos H.pos _).le
      (inv_nonneg.mpr (Real.rpow_pos_of_pos p _).le)
  change ‖min (RI * (tVec rates (drumHere.ρ z) i)⁻¹) _‖ ≤ _
  rw [Real.norm_eq_abs, abs_of_nonneg (le_min u (inv_nonneg.mpr b.le))]
  exact (min_le_left _ _).trans (le_abs_self _)

lemma expand : Ev ((drum 95).wedge ⊆ (drum 100).wedge) := by
  obtain ⟨C, e⟩ := w.rims.point
  exact e.mono fun h => (h.drum_pair (Ep.levN 95) (Ep.levN 100) (by norm_num)).wedge

lemma Sight.host {Y : ℋ (X 4 → X 4)} {x c : ℋ (X 4)} (s : Sight d Y x c) :
    K.g.Sym ⊤ (g₀ ∘ Y) x c 1 := by
  let z : ℋ (X 4) := ψ₀ (Y x)
  have zz : Ev (z ∈ (drum 95).wedge ∩ (drum 95).punct) :=
    s.inside.mono fun e => interior_subset e
  rcases s.zone with f|f
  · exact ((w.unc.raw.host.high ⟨zz.mono (·.1), f.2⟩).cost fun _ => RI_price _).comp s.place
  suffices t : K.g.Sym ⊤ ((Ep.uDraftOn tuned).host ∘ ψ₀ ∘ Y) x c 1 by
    apply t.congr
    evt [s.inside, s.chart.uc.continuous, w.unc.raw.maps.right,
      expand, w.part.extends_host] with h co r e u
    filter_upwards [co (mem_interior_iff_mem_nhds.mp h)] with y hy
    exact (congrArg g₀ (r (Y y)).symm).trans (u (e hy.1))
  have b := w.inner.host z
  by_cases active : Ev (z ∈ roll.slow.active)
  · have r := ((b.regular (active.mono (·.1))).cost fun _ => RI_price I).comp
      (f := ψ₀ ∘ Y) (x := x) s.chart
    have e := b.tail (active.and (zz.mono (·.2)))
    have u : K.g.Dom (1 * drumHere.ρ z ^ Source.m rates) 1 := by
      unfold z; dominance only [rho_pos f, s.match_hi f, s.depth.small, w.rates.m_positive]
    have t := s.via_box f ((e.mono u).cost (roll_cap f))
    exact (t.add r).congr (.all (Eventually.of_forall fun _ => by simp))
  · have e : Ev (z ∈ roll.slow.ordinaryPart) := by
      evt [Ev.not_iff.mpr active, expand, zz] with n h e
      exact ⟨h e.1, n⟩
    exact ((b.ordinary e).cost fun _ => RI_price I).comp (f := ψ₀ ∘ Y) s.chart

/-! ## The comoving cap in raw visibility coordinates -/

def coef [Cur] (z : X 4) (i : Fin 3) (x : X 4) :=
  (depth rates (drumHere.offset z) (x 0))⁻¹ ^ wt rates i

omit w in
lemma relabel_eq [Cur] (z y : X 4) :
    relabel z y = X.cons (y 0) (fun i => coef z i y * (ψ₀ y i.succ - Cyl.focus i)) :=
  rfl

lemma depth_stamp [Cur] (z : X 4) (p : 0 < drumHere.ρ z) :
    depth rates (drumHere.offset z) (z 0) = drumHere.ρ z := by
  change Real.exp (rates.κ * (z 0 - (z 0 - Real.log (drumHere.ρ z) / rates.κ))) = _
  rw [sub_sub_cancel, mul_div_cancel₀ _ w.rates.pos.ne', Real.exp_log p]

lemma wt_bounds (i) : 0 < wt rates i ∧ wt rates i ≤ 1 := w.rates.weights.wt_mem i

namespace Contact

variable {y : ℋ (X 4)} (h : Contact d y) (f : Profile.front (ψ₀ y))
include h f

omit w in
lemma cost (i) : K.g.Dom (boxCap (ψ₀ y) i) (base I d i) := by
  refine Gauge.Dom.mul_real .refl ?_
  refine three .refl .refl ?_ i
  intro i
  simp only [par, X.cons_succ, Pi.inv_apply, tVec]
  dominance only [h.match_hi f, h.match_lo f, h.depth.pos, rho_pos f]

lemma weight {x : ℋ (X 4)} (hx : Ev (x 0 = y 0)) (i) :
    K.g.Sym ⊤ (coef (ψ₀ y) i) x 1 d⁻¹ := by
  let s : ℋ (Stage .wide rates) := stage I .wide (drumHere.offset (ψ₀ y))
  have u : K.g.Drift ⊤ (fun z => z 0) x 1 1 :=
    .coord_self 0 (by simp only [Pi.one_apply]; vdom)
  have p : Ev (0 < s.d (x 0)) := .all (s.d_pos _)
  have e : Ev (s.d (x 0) = drumHere.ρ (ψ₀ y)) := by
    evt [hx, rho_pos f] with e p
    rw [e]; exact depth_stamp (ψ₀ y) p
  exact (((Stage.d_sym s u).inv (by vdom) (p.mono (·.ne'))).drift.rpow
    .refl (p.mono fun a => inv_pos.mpr a) (wt rates i)).mono (by
      dominance only [p, e, h.match_lo f, h.depth.small, h.depth.pos,
        (wt_bounds i).1, (wt_bounds i).2])

end Contact

omit w in
lemma point_time [Cur] (j : Task) (a : ℝ) (q : X 4) : j.place a q 0 = q 0 := by
  rw [Task.place]; split <;> rfl

def dilCoeff [Cur] (a : ℝ) (z : X 4) (i : Fin 3) :=
  depth rates a (drumHere.offset z) ^ wt rates i

-- In the tail, relabeling through place is diagonal up to chart errors.

omit w in
lemma tail_formula [Cur] (hl : Function.LeftInverse ψ φ) (ht : j.tail)
    (a : ℝ) (z : X 4) (i : Fin 3) (x : X 4) :
    relabel z (j.place a x) i.succ =
      dilCoeff a z i * x i.succ - coef z i x * ((ψ - ψ₀) (j.place a x)) i.succ := by
  have e : ψ (j.place a x) = com Cyl.focus rates a x := by
    rw [Task.place, ite_eq_left ht]; exact hl _
  have b : dilCoeff a z i * x i.succ =
      coef z i x * (ψ (j.place a x) i.succ - Cyl.focus i) := by
    rw [e]
    have g := congrFun (uncom_change Cyl.focus rates a x (drumHere.offset z)) i.succ
    simp only [uncom, time_com, X.cons_succ] at g
    exact g.symm
  rw [relabel_eq, X.cons_succ, b, coef, point_time, ← coef, Pi.sub_apply, Pi.sub_apply]
  ring

lemma place_fit (h : Permit R j a q) :
    K.g.Fits ⊤ (j.place a) q (base R (j.d a (q 0))) (fun _ => light R) :=
  ((place_iso h).cost ((depthOK h).base_floor R)).fits_inv

lemma place_unit (h : Permit R j a q) :
    K.g.Fits ⊤ (j.place a) q (base R (j.d a (q 0))) 1 :=
  (place_fit h).cost_right (fun _ => light_dom R)

section Tail

local notation "Y" => (j.place a)
local notation "z" => ψ₀ (Y q)
local notation "D" => (j.d a (q 0))
local notation "C" => (base I D)

lemma delay (h : Permit I j a q) (ht : j.tail) (f : Profile.front (ψ₀ (j.place a q))) (i) :
    K.g.Dom (dilCoeff a (ψ₀ (j.place a q)) i) 1 := by
  have e := here h
  have s : Ev (depth rates a (drumHere.offset z) * drumHere.ρ z = D) := by
    evt [rho_pos f] with p
    rw [← depth_stamp _ p, depth_mul, Task.d, ite_eq_left ht]
    congr 1
    exact point_time ..
  unfold dilCoeff
  dominance only [s, e.match_lo f, rho_pos f, Ev.all (depth_pos rates a (drumHere.offset z)),
    (wt_bounds i).1]

lemma ghost (h : Permit I j a q) :
    K.g.Sym ⊤ ((ψ - ψ₀) ∘ Y) q C (D ^ 2 / light I) := by
  have e := depthOK h
  refine ((recover_evap (w.unc.smooth.inv (Y q)) ?_ ?_).of_ordinary).comp
    (f := Y) (place_unit h)
  · evt [e.pos, light_pos I] with p v
    positivity
  · dominance only [e.modt, light_modt I, e.pos, light_pos I]

lemma front_fits (h : Permit I j a q) (f : Profile.front z) :
    K.g.Fits ⊤ (relabel z ∘ Y) q C (boxCap z) := by
  have ht := front_tail h f
  have e := here h
  have lo := e.depth.base_one I
  have b (i) : K.g.Dom (boxCap z i) (C i) := e.cost f i
  refine .of_coord fun k => ⟨(C k)⁻¹, ?_, by dominance only [b k, lo k]⟩
  change K.g.Drift ⊤ (fun x => relabel z (Y x) k) q C (C k)⁻¹
  cases k using Fin.cases
  · simp only [relabel_eq, X.cons_zero, point_time]
    exact .coord_self 0 (by dominance! only [lo 0])
  rename_i i
  have ghostErr := ((e.weight f (x := q) (.all (point_time _ _ _).symm) i).cost lo).mul
    ((ghost h).apply i.succ)
  have lin : K.g.Drift ⊤ (fun x => dilCoeff a z i * x i.succ) q C (C i.succ)⁻¹ := by
    exact .smul_const (.coord_self i.succ (by dominance! only [lo i.succ])) (delay h ht f i)
  refine (lin.sub (ghostErr.drift.mono ?_)).congr ?_
  · unfold base
    dominance only [e.depth.par_ceiling i.succ, e.depth.par_floor i.succ, light_dom I]
  · exact w.unc.nice.maps.left.mono fun l => Eventually.of_forall (tail_formula l ht _ _ _)

end Tail

lemma sight (h : Permit I j a q) :
    Sight (j.d a (q 0)) (j.place a) q (base I (j.d a (q 0))) where
  toContact := here h
  place := place_fit h
  front := front_fits h
  chart := ((w.unc.raw.maps.speed_inv _).high.raise_iso (RI_price I)).fits_inv.comp (place_fit h)

/-! ## Removing the smoothing -/

lemma raw_error (h : Permit I j a q) :
    K.g.Sym ⊤ (I.host - g₀) (j.place a q) 1 1 := by
  have c := here h
  have u := w.unc.host_visible (c.inside.mono fun t => (interior_subset t).1) c.visible
  exact ((recover_evap u (.all zero_lt_one) (by dominance only)).of_ordinary).congr
    ((agree _ (inside h)).mono fun e => e.sub .rfl)

lemma exterior_high (hr : R ≠ I) (x : ℋ (X 4)) :
    K.g.Sym ⊤ R.host x (fun _ => light R) 1 := by
  obtain ⟨s, rfl⟩ : ∃ s : Cyl.Side, s.region = R := by
    cases R
    · contradiction
    · exact ⟨.inner, rfl⟩
    · exact ⟨.outer, rfl⟩
  have b := (w.climate.host_x s).all_sym (Epoch.tiny_pos _).le x
  have := w.toLadder
  have p : Ep.hostX ≤ Epoch.tiny 22000000 := by price
  have c : H.g.Dom (H.val ^ Ep.hostX) (light s.region) := by
    simp only [light, ite_eq_right hr]
    dominance only [p]
  have t := (b.cost fun _ => c).mono (t := 1) (by simp only [Real.rpow_zero]; exact .refl)
  refine ⟨t.uc, fun v hv hm => ?_⟩
  dominance! only [t.bound v hv hm]

lemma placed_high (h : Permit R j a q) :
    K.g.Sym ⊤ (R.host ∘ j.place a) q (base R (j.d a (q 0))) 1 := by
  by_cases hr : R = I
  · subst R
    exact (((raw_error h).comp (place_unit h)).add (sight h).host).congr
      (.all (Eventually.of_forall fun _ => by simp))
  exact (exterior_high hr _).comp (place_fit h)

/-! ## Crude estimates for renewal -/

def spike [Cur] (R : Region) (d : ℝ) := light R * d⁻¹ ^ 2

section
local notation "D" => (j.d a (q 0))
local notation "C" => (base R D)
local notation "s" => (stage R j a)

variable (h : Permit R j a q)
include h

lemma tensor_high : K.g.Sym ⊤ (tensor R.host ∘ j.place a) q C 1 :=
  (placed_high h).along_unpack

lemma undo : K.g.Sym ⊤ (fun y => (jac (j.place a) y).inv) q C D⁻¹ := by
  have u := (diag_sym (v_high h)).mm (jacobi_inv h)
  refine ((u.cost ((depthOK h).base_floor R)).mono (by vdom)).congr ?_
  exact (location h).legal.mono fun l =>
    Eventually.of_forall fun y => untwist (l.V _) ((s).jacobi_diag y).symm

lemma metric_crude : K.g.Sym ⊤ (s).metric q C D⁻¹ := by
  have p := (location h).legal.mono fun l => l.depth (q 0)
  have raiseCost := (depthOK h).base_floor R
  have time := (time_soft q).cost raiseCost
  exact (((Stage.depth_sym (s) time).inv (by vdom) (p.mono (·.ne'))).smul
    ((tensor_high h).pull ((jacobi_high h).cost raiseCost))).mono
      (by dominance only [p, depth_floor h, (depthOK h).pos])

lemma host_pds (v : List (Fin 4)) :
    K.g.Sym ⊤ (pds v R.host ∘ j.place a) q C (spike R D ^ v.length) := by
  induction v with
  | nil => simpa using! placed_high h
  | cons i v ih =>
    apply Gauge.Sym.congr (g := pds (i :: v) R.host ∘ j.place a)
      (f := fun y => ∑ l, (jac (j.place a) y).inv l i •
        pd l (pds v R.host ∘ j.place a) y)
    · refine .sum _ fun l _ => ((((undo h).apply l).apply i).smul
        (ih.pd l le_top)).mono ?_
      simp only [List.length_cons, pow_succ, base, spike]
      dominance only [(depthOK h).par_ceiling l]
    · evt [chart j, (w.climate.temper R).host.smooth] with e t
      exact Eventually.of_forall fun y => pd_pull
        (((t _ trivial).pds (k := ⊤) v le_top).diff le_top)
        ((e a y).reg.diff le_top) (e a y).det i

lemma align_high (ht : j.tail) :
    K.g.Sym ⊤ (align R ∘ com Cyl.focus rates a) q C 1 := by
  have t := tensor_high h
  unfold Task.place at t
  simp only [ite_eq_left ht] at t
  exact t.pull_bounded ((jac_step h ht).cost ((depthOK h).base_floor R))

end

/-- Axis to charge a phase derivative to; time (scale one) for momenta. -/
def axisCost : Dir → Fin 4 :=
  Sum.elim (fun _ => 0) (Sum.elim Fin.succ (fun _ => 0))

def phase [Cur] (R : Region) (d : ℝ) : Dir → ℝ := base R d ∘ axisCost

omit w in
lemma event_fit (z : ℋ Zone) (hc : ∀ i, K.g.Dom (1 : ℋ ℝ) (base R d i)) :
    K.g.Fits ⊤ point z (phase R d) (base R d) := by
  refine .of_inv fun i => ?_
  cases i using Fin.cases with
  | zero =>
    refine Gauge.Drift.coord_self (E := Zone) (.inl ()) ?_
    change K.g.Dom (1 : ℋ ℝ) ((base R d 0)⁻¹ * base R d 0)
    dominance only [hc 0]
  | succ i =>
    change K.g.Drift ⊤ (fun z => point z i.succ) _ _ _
    simp only [point, X.cons_succ]
    refine Gauge.Drift.coord_self (E := Zone) (.inr (.inl i)) ?_
    change K.g.Dom (1 : ℋ ℝ) ((base R d i.succ)⁻¹ * base R d i.succ)
    dominance only [hc i.succ]

namespace Flight
variable {z : ℋ Zone}

/-- The aligned momentum scaled back to unit size by a factor d. -/
def pilot [Cur] (j : Task) (a : ℝ) (u : Zone) : X 3 :=
  j.d a u.1 • dil rates (j.d a u.1)⁻¹ u.2.2

/-- Transform to aligned coordinates, also using Hamiltonian homogeneity. -/
lemma tail_ham (ht : j.tail) :
    Ev (∀ u, ham (j.metric a R) u =
      (Ray.ham (align R (com Cyl.focus rates a (point u))) 0 (pilot j a u) -
        pilot j a u ⬝ᵥ X.tail (pd 0 (com Cyl.focus rates a) (point u))) / j.d a u.1) := by
  have t : Ev (∀ x, Temporal (align R x)) := Ev.forall_iff.mpr fun x => (align_adm _ x).temporal
  evt [t, metric_tail (R := R) (a := a) ht] with t g
  intro u
  rw [g]
  change Ray.H _ 0 u.1 u.2 = _
  have ch := chart_com (k := ⊤) Cyl.focus rates a (Ray.event u.1 u.2)
  have e := ch.H_pull (G := align R) (t _) 0
  simp only [show (0 : X 4 → ℝ) ∘ com Cyl.focus rates a = 0 from rfl,
    Ray.H, ch.event_cot, Pi.zero_apply] at e
  rw [Ray.H, Pi.zero_apply, e, cot_com_at]
  unfold pilot Task.d
  rw [ite_eq_left ht, smul_dotProduct]
  have s := Ray.ham_dil (align R (com Cyl.focus rates a (point u))) 0
    (depth_pos rates a u.1).le (dil rates (depth rates a u.1)⁻¹ u.2.2)
  rw [mul_zero] at s
  rw [s, smul_eq_mul, ← mul_sub, mul_div_cancel_left₀ _ (depth_pos ..).ne']
  rfl

variable (h : Flight R j a z)
include h

local notation "D" => (j.d a (Prod.fst z))
local notation "P" => (phase R D)

lemma depth : DepthOK D := depthOK h.permit

lemma fit : K.g.Fits ⊤ point z P (base R D) := event_fit z (h.depth.base_one R)

lemma drift : K.g.Drift ⊤ (fun u => u) z P 1 :=
  Gauge.Drift.id.cost fun _ => h.depth.base_one _ _

lemma flight_depth : K.g.Sym ⊤ (fun u => j.d a u.1) z P D :=
  Stage.d_sym (stage R j a) h.drift.fst

lemma momentum : K.g.Sym ⊤ (fun u => u.2.2) z P 1 :=
  h.drift.snd.snd.sym h.high.of_ordinary

lemma pilot_high : K.g.Sym ⊤ (pilot j a) z P 1 := by
  have i := h.flight_depth.inv (by vdom) (h.depth.pos.mono (·.ne'))
  refine .pi fun l => ?_
  simp only [pilot, Pi.smul_apply, dil_apply, smul_eq_mul]
  exact (h.flight_depth.mul ((i.drift.rpow .refl
    (h.depth.pos.mono fun p => inv_pos.mpr p) _).mul (h.momentum.apply l))).mono
      (by dominance only [h.depth.pos, h.depth.small, (wt_bounds l).2])

lemma pilot_lo (ht : j.tail) : K.g.Dom (1 : ℋ ℝ) ‖pilot j a z‖ := by
  have e : Ev (pilot j a z 0 = z.2.2 0) :=
    h.depth.pos.mono fun p => by simp [pilot, p.ne']
  vdom [e, (h.south ht).2]

omit w h [Epoch] in
lemma ham_sym {c : ℋ (Dir → ℝ)} {g : ℋ (Zone → Mat 4)} {p : ℋ (Zone → X 3)}
    (hg : K.g.Sym ⊤ g z c 1) (hp : K.g.Sym ⊤ p z c 1)
    (a : ordinary.Adm (g z)) (b : K.g.Dom (1 : ℋ ℝ) ‖p z‖) :
    K.g.Sym ⊤ (fun x => Ray.ham (g x) 0 (p x)) z c 1 :=
  have a' : K.g.Adm (g z) := ⟨a.temporal, a.size.of_ordinary⟩
  (hg.twin.ham a' a' hp.twin b b).left

lemma ham_high : K.g.Sym ⊤ (ham (j.metric a R)) z P D⁻¹ := by
  by_cases ht : j.tail
  · have p := ham_sym ((align_high h.permit ht).comp h.fit) h.pilot_high
      (align_adm R _) (h.pilot_lo ht)
    have b : K.g.Sym ⊤ (pd 0 (com Cyl.focus rates a) ∘ point) z P 1 := by
      refine Gauge.Sym.comp ?_ h.fit
      have u := location h.permit
      exact ((((u.com ht).cost u.narrow).pd 0 le_top).mono (by vdom)).of_ordinary.cost
        (fun _ => h.depth.base_one _ _)
    refine Gauge.Sym.congr ?_ ((tail_ham ht).mono fun e => Eventually.of_forall e)
    refine ((p.sub ?_).div h.flight_depth (by vdom)
      (h.depth.pos.mono (·.ne'))).mono (by vdom)
    exact .sum _ fun i _ => ((h.pilot_high.apply i).mul (b.apply i.succ)).mono (by vdom)
  have b : K.g.Sym ⊤ (tensor R.host ∘ point) z P 1 := by
    have v := (tensor_high h.permit).comp h.fit
    simpa [Task.place, ht] using v
  simp only [Task.metric, Task.place, ite_eq_right ht, pullMetric_id]
  exact (ham_sym b h.momentum (adm _ _) h.lo.of_ordinary).mono
    (by dominance only [h.depth.pos, h.depth.small])

lemma field_crude : K.g.Sym ⊤ (j.field a R) z P (spike R D) := by
  refine ham_rhs h.ham_high (fun i => ?_)
  simp only [phase, spike, base, Function.comp_apply]
  dominance only [h.depth.par_ceiling (axisCost i)]

end Flight

/-! ## Renewal at the outer widths -/

structure Comparable (d e : ℋ ℝ) : Prop where
  pos : Ev (0 < d)
  pos' : Ev (0 < e)
  low : ordinary.Dom d e
  high : ordinary.Dom e d

omit w in
lemma light_exp (R : Region) : ¬ K.g.Dom (light R) 1 := by
  unfold light
  have h : 0 < if R = I then Epoch.tiny 70500000 else Epoch.tiny 22000000 := by
    split <;> exact Epoch.tiny_pos _
  dominance! only [h]

omit w in
lemma comparable {q' : ℋ (X 4)} (j : Task) (a : ℋ ℝ)
    (gap : K.g.Dom (q'-q) (light R)⁻¹) :
    Comparable (j.d a (q 0)) (j.d a (q' 0)) := by
  have b : ordinary.Dom (q'-q) 1 := by dominance only [gap, light_exp R, light_pos R]
  exact ⟨d_pos .., d_pos ..,
    Case.compare_d _ _ _ _ (by vdom [b]),
    Case.compare_d _ _ _ _ (by vdom [b])⟩

lemma reopen {q' : ℋ (X 4)} (h : Permit R j a q)
    (gap : K.g.Dom (q'-q) (light R)⁻¹) :
    Permit R j a q' := by
  have e := comparable j a gap
  constructor
  · dominance only [h.depth, e.low, e.pos, e.pos']
  · intro ht
    obtain ⟨r, d, n⟩ := h.deep ht
    refine ⟨r, fun k => (e.high.mul_right _).cv_zero (d k), ?_⟩
    have b : ordinary.Dom (q'-q) 1 := by dominance only [gap, light_exp R, light_pos R]
    refine .pi fun i => ?_
    have a : ordinary.Dom (q i.succ) j.N := by
      change ordinary.Dom (X.tail q i) _
      vdom [n]
    change ordinary.Dom (q' i.succ) _
    vdom [a, b, width j]
  · obtain ⟨r, m, p, s⟩ := h.stencil
    refine ⟨r/2, by dominance only [m], p.mono (fun p => by positivity), fun y hy => s y ?_⟩
    have g : Ev (‖q'-q‖ ≤ r/2) := by dominance only [m, p, gap, light_exp R, light_pos R]
    evt [hy, g]
    rw [← dist_eq_norm] at g
    exact (dist_triangle y q' q).trans (by linarith only [hy, g])

lemma Flight.reopen {z z' : ℋ Zone} (h : Flight R j a z)
    (gap : K.g.Dom (z'-z) (light R)⁻¹) :
    Comparable (j.d a z.1) (j.d a z'.1) ∧ Flight R j a z' := by
  have u : K.g.Dom (point z' - point z) (light R)⁻¹ := by
    refine .pi fun i => ?_
    cases i using Fin.cases <;> simp only [point, Pi.sub_apply, X.cons_zero, X.cons_succ] <;>
      vdom [gap]
  have e : ¬ ordinary.Dom (1 : ℋ ℝ) ‖z'-z‖ := by
    dominance only [gap, light_exp R, light_pos R]
  refine ⟨comparable j a u, Amb.reopen h.permit u, by vdom [e, h.high], by vdom [e, h.lo], ?_⟩
  intro ht
  obtain ⟨p, b⟩ := h.south ht
  constructor <;> vdom [p, b, e]

omit w in
lemma base_le {e : ℋ ℝ} (p : Comparable d e) (R : Region) (i) :
    K.g.Dom (base R e i) (base R d i) := by
  unfold base
  refine Gauge.Dom.refl.mul_real (three .refl .refl ?_ i)
  intro k
  simp only [par, X.cons_succ, Pi.inv_apply, tVec]
  dominance only [p.pos, p.pos', p.low, p.high]

/-- From value bound and high estimates with larger size, at nearby
points (given with comparable depths). Renew in parabolic widths. -/
lemma regenerate {E ι F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι] [Fintype ι]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℋ (E → F)} {x : ℋ E}
    (tag : ι → Fin 4) (hd : DepthOK d) (n : ℕ) (b : ℝ)
    (h : ∀ y : ℋ E, K.g.Dom (y-x) (light R)⁻¹ → ∃ e : ℋ ℝ, Comparable d e ∧
      K.g.Dom (f y) (e ^ b) ∧ K.g.Sym ⊤ f y (base R e ∘ tag) (spike R e ^ n)) :
    K.g.Sym ⊤ f x (base R d ∘ tag) (d ^ b) := by
  have u (y : ℋ E) (hy : K.g.Box (base R d ∘ tag) (y-x) 1) : K.g.Dom (y-x) (light R)⁻¹ := by
    refine .of_coord fun i => ?_
    have a := hy i
    simp only [Function.comp_apply] at a
    dominance only [a, hd.base_floor R (tag i), light_dom R]
  obtain ⟨k, m⟩ : K.Modt (spike R d ^ n / d ^ b) := by
    unfold spike
    dominance only [hd.pos, hd.modt, hd.small, light_modt R, light_pos R]
  refine Gauge.renew_box (fun i => ?_) ⟨k, fun y hy => ?_⟩ (fun y hy => ?_)
  · simp only [Function.comp_apply]
    dominance only [hd.base_one R (tag i)]
  · obtain ⟨e, p, -, v⟩ := h y (u y hy)
    refine (v.cost (fun _ => base_le p R _)).mono ?_
    unfold spike at m ⊢
    dominance only [p.pos, p.pos', p.low, p.high, m, light_pos R]
  · obtain ⟨e, p, b, -⟩ := h y (u y hy)
    dominance only [p.pos, p.pos', p.low, p.high, b]

lemma metric_high (h : Permit R j a q) :
    K.g.Sym ⊤ (stage R j a).metric q (base R (j.d a (q 0))) 1 := by
  refine (regenerate (R := R) id (depthOK h) 1 0 ?_).mono
    (by simp only [Real.rpow_zero]; exact .refl)
  intro y hy
  have g := reopen h hy
  simp only [Real.rpow_zero, pow_one]
  refine ⟨_, comparable j a hy, (ready g).metric.val.of_ordinary,
    (metric_crude g).mono ?_⟩
  unfold spike
  dominance only [(depthOK g).pos, (depthOK g).small, light_dom R]

lemma host_low (h : Permit R j a q) (v : List (Fin 4)) (hv : v.length ≤ 2) :
    ordinary.Sym 67 (pds v R.host ∘ j.place a) q 1 1 := by
  have e := basic h
  exact ((e.host.pds v (by enat_omega)).mono (by vdom)).comp
    ((e.place.cost (location h).narrow).lower (by decide)).fits_one

lemma host_high (h : Permit R j a q) (v : List (Fin 4)) (hv : v.length ≤ 2) :
    K.g.Sym ⊤ (pds v R.host ∘ j.place a) q (base R (j.d a (q 0))) 1 := by
  refine (regenerate (R := R) id (depthOK h) v.length 0 ?_).mono
    (by simp only [Real.rpow_zero]; exact .refl)
  intro y hy
  have g := reopen h hy
  simp only [Real.rpow_zero]
  exact ⟨_, comparable j a hy, (host_low g v hv).val.of_ordinary, host_pds g v⟩

lemma Flight.field_high {z} (h : Flight R j a z) :
    K.g.Sym ⊤ (j.field a R) z (phase R (j.d a z.1)) (j.d a z.1 ^ weak) := by
  refine regenerate axisCost h.depth 1 weak ?_
  intro y hy
  obtain ⟨e, g⟩ := h.reopen hy
  simp only [pow_one]
  exact ⟨_, e, g.low.1.val.of_ordinary, g.field_crude⟩

lemma Flight.angular_high {z} (h : Flight R j a z) :
    K.g.Sym ⊤ (angular R j a) z (phase R (j.d a z.1)) (j.d a z.1 ^ (0.8 : ℝ)) := by
  refine regenerate axisCost h.depth 1 _ ?_
  intro y hy
  obtain ⟨e, g⟩ := h.reopen hy
  simp only [pow_one]
  exact ⟨_, e, g.low.2.val.of_ordinary, .pi (fun _ => g.field_crude.fst.apply _)⟩

end

/-!
# Accounting in straight panels

Use the ledgers to pass through the parametrization of a panel into
outer coordinates. In a quick crossing we have the necessary caps
in those coordinates; in long panels the sharp tier needs only
a fixed finite order, so the low ordinary estimates suffice there.

Throughout, when working with one tier we have the luxury of one
fixed loss per derivative and **no** loss on the sizes.
-/

open Filter Topology ER Wedge Axial
open Ep (K H rates)
open scoped Accelerate

/-! ## Cap switch -/

variable [Epoch] {R : Region} {j : Task} {b : Bill} {a : ℋ ℝ} {q : ℋ (X 4)}

namespace Limits
variable [World] (h : Permit R j a q) (p : Paid R j b.book)

local notation "D" => (j.d a (q 0))
local notation "C" => (j.cap a (q 0))
include h

lemma fast (f : j.quick) (i) : K.g.Dom (par D i) (C i) := by
  simp only [Task.cap, ite_eq_left f]
  refine three .refl .refl ?_ i
  intro i
  simp only [par, X.cons_succ, Pi.inv_apply, Task.ti]
  by_cases t : j.tail
  · simp only [ite_eq_left t]
    simp only [tVec, show (1 : ℝ) / 2 = 0.5 by norm_num]
    dominance only [(depthOK h).pos, width_mag j, width j]
  · simp only [ite_eq_right t, Task.d, tVec, Pi.one_apply, Real.one_rpow]
    exact .refl

lemma floor (i) : K.g.Dom (1 : ℋ ℝ) (C i) := by
  by_cases f : j.quick
  · exact ((depthOK h).par_floor i).trans (fast h f i)
  · simp only [Task.cap, ite_eq_right f, Pi.one_apply]
    exact .refl

include p

lemma fund (t : Tier) (f : j.quick ∨ t = .coarse) (i) :
    K.g.Dom (par D i) (b.book.loss t 0 * C i) := by
  by_cases e : j.quick
  · exact ((b.book.paid t 0).mul_real (fast h e i)).congr (.all (one_mul _))
  obtain rfl := f.resolve_left e
  refine ((depthOK h).par_ceiling i).trans (h.depth.trans ?_)
  exact ((floor h i).mul_left _).congr
    (p.coarse.mono fun d => (mul_one _).trans d)

lemma soft_upper (t : Tier) (i) :
    K.g.Dom (light R) (b.book.loss t 500 * C i) := by
  have light := (b.book.rich t 0).congr p.sharp
  dominance! only [floor h i, light, b.book.growth t (by decide : 0 ≤ 500)]

lemma upper (t : Tier) (f : j.quick ∨ t = .coarse) (l) (hl : 1 ≤ l) (i) :
    K.g.Dom (base R D i) (b.book.loss t l * C i) := by
  have light := (b.book.rich t 0).congr p.sharp
  unfold base
  dominance! only [fund h p t f i, light, b.book.wide t 0, b.book.paid t 0, b.book.growth t hl]

lemma either (t : Tier) (n l : ℕ) (hl : 1 ≤ l) :
    (b.book.order t n ≤ n ∧ ∀ i, K.g.Dom (1 : ℋ ℝ) (b.book.loss t l * C i)) ∨
    ∀ i, K.g.Dom (base R D i) (b.book.loss t l * C i) := by
  by_cases f : j.quick ∨ t = .coarse
  · exact .inr (upper h p t f l hl)
  left
  constructor
  · rw [Ledger.order, p.full, ite_eq_right f]
  · intro i; exact ((b.book.paid t l).mul_real (floor h i)).congr (.all (one_mul _))

end Limits

lemma tax (b : Bill) (t : Tier) (i) (s : ℋ ℝ) :
    K.g.Dom s (b.book.loss t i * s) :=
  ((b.book.paid t i).mul_right s).congr (.all (one_mul s))

namespace Flight

lemma phase_fee [Cur] (j : Task) (a t : ℝ) :
    j.phaseCap a t = j.cap a t ∘ axisCost := by
  have h : j.cap a t 0 = 1 := by unfold Task.cap; split <;> rfl
  funext v
  rcases v with _|(_|_)
  · exact h.symm
  · rfl
  · exact h.symm

variable [World] {z : ℋ Zone} (h : Flight R j a z) (p : Paid R j b.book)
include h p

lemma turn {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : ℋ (Zone → F)} {s : ℋ ℝ}
    (lo : ordinary.Sym 64 g z 1 s)
    (hi : K.g.Sym ⊤ g z (phase R (j.d a z.1)) s) :
    b.book.Ink 60 100 g z (j.phaseCap a z.1) s := by
  intro t
  simp only [phase_fee]
  refine Gauge.Sym.mono ?_ (tax b t _ _)
  rcases Limits.either h.permit p t 60 100 (by decide) with ⟨n, c⟩ | c
  · exact (lo.of_ordinary.lower (n.trans (by decide))).cost (fun i => c (axisCost i))
  · exact (hi.lower le_top).cost (fun i => c (axisCost i))

lemma flowing : Flowing R j a b.book z where
  low := h.low.1
  angular := h.low.2
  field := h.turn p h.low.1 h.field_high
  wide := h.turn p h.low.2 h.angular_high

end Flight

/-! ## Through a straight panel -/

def fee [Cur] (b : Bill) (t : Tier) : X 4 := fun _ => b.book.loss t 501

lemma fee_one (b : Bill) (t : Tier) (i) :
    K.g.Dom (1 : ℋ ℝ) (fee b t i) :=
  b.book.paid t 501

lemma close {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {g : ℋ (X 4 → F)}
    {s : ℋ ℝ} {x : ℋ (X 4)}
    (h : ∀ t, K.g.Sym (b.book.order t 34) g x (fee b t) s) :
    b.book.Ink 34 600 g x 1 s := by
  intro t
  refine ((h t).mono (tax b t _ _)).cost ?_
  intro i
  simpa using! b.book.growth t (show 501 ≤ 600 by decide)

/-- Taking the panel estimates at one point. -/
structure Meeting (k : Case R j b) (x : ℋ (X 4)) : Prop where
  pay : Paid R j b.book
  dom : Ev (x ∈ k.p.dom)

namespace Meeting

variable {k : Case R j b} {x : ℋ (X 4)} (m : Meeting k x) (t : Tier)
local notation "n" => (b.book.order t 34)
local notation "L" => (fee b t)
local notation "pt" => (k.v.q x)
local notation "cap" => (j.cap k.a (pt 0))
local notation "D" => (j.d k.a (pt 0))
include m

lemma builds : Builds j k.a k.v b.book x := k.fit.builds x m.dom

lemma place : Permit R j k.a pt := k.fit.place x m.dom

lemma pass : K.g.Fits n k.v.q x L (fun i => b.book.loss t 500 * cap i) := by
  have h : b.book.Route 34 500 k.v.q x 1 cap := by
    intro i
    exact ⟨_, (m.builds.path i).lower (by decide), by dominance only⟩
  simpa using! h.fits t

variable [w : World]
include w

lemma plot : Plot K.g k.s k.v k.p.toPack x := k.plotK x m.dom

lemma basis : K.g.Sym n (k.s.basis k.v) x L 1 := by
  have i := m.builds.basis.lower (show 34 ≤ 35 by decide)
  simpa using! i.sharp t m.plot.low.val (tax b t _ _)

lemma basis_inv : K.g.Sym n (fun z => (k.s.basis k.v z).inv) x L 1 :=
  (m.basis t).mat_inv (by dominance only [m.plot.tight])
    (det_inv (m.basis t).val m.plot.tight)

lemma carry {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : ℋ (X 4 → F)} {s : ℋ ℝ}
    (lo : ordinary.Sym 67 g pt 1 s)
    (hi : K.g.Sym ⊤ g pt (base R D) s) :
    K.g.Sym n (g ∘ k.v.q) x L s := by
  refine Gauge.Sym.comp ?_ (m.pass t)
  rcases Limits.either m.place m.pay t 34 500 (by decide) with ⟨l, c⟩ | c
  · exact (lo.of_ordinary.lower (l.trans (by decide))).cost c
  · exact (hi.lower le_top).cost c

lemma iso : K.g.Fits n k.v.q x L (fun _ => light R) :=
  (m.pass t).cost_right (Limits.soft_upper m.place m.pay t)

lemma y : K.g.Drift n k.p.host.y x L 1 :=
  (((place_iso m.place).lower le_top).comp (m.iso t)).mono (by dominance only [light_dom R])

lemma host (v : List (Fin 4)) (hv : v.length ≤ 2) :
    K.g.Sym n (pds v k.p.host.g ∘ k.p.host.y) x L 1 :=
  m.carry t (host_low m.place v hv) (host_high m.place v hv)

lemma aux (v : List (Fin 4)) :
    K.g.Sym n (pds v k.p.host.a ∘ k.p.host.y) x L 1 :=
  ((((w.climate.temper R).aux.low _).of_ordinary.pds v le_top).mono
    (by vdom)).comp (m.y t).fits_one

lemma metric : K.g.Sym n (k.s.metric ∘ k.v.q) x L 1 :=
  m.carry t (m.plot.metric.cost m.plot.narrow) (metric_high m.place)

lemma jacobi : K.g.Sym n (k.s.jacobi ∘ k.v.q) x L 1 :=
  ((jacobi_high m.place).lower le_top).comp (m.iso t)

lemma J : K.g.Sym n (Sheaf.jac k.p) x L 1 := by
  refine .pi fun i => .pi fun r => ?_
  refine (((((m.jacobi t).mm (m.basis t)).apply i).apply r).mono (by vdom)).congr ?_
  evt [m.plot.script, m.plot.legal] with s l
  exact s.column l i r

lemma g : K.g.Sym n (Sheaf.hostm k.p) x L 1 := by
  refine .pi fun i => .pi fun r => ?_
  refine (((((m.metric t).pull (m.basis t)).apply i).apply r).mono (by vdom)).congr ?_
  evt [m.plot.script, m.plot.legal] with s l
  exact s.metric l i r

lemma gain : Ev (k.p.d x = D) := by
  change Ev (j.d k.a (k.v.lag + x 1) = D)
  by_cases h : j.tail
  · exact m.plot.script.mono fun s => congrArg _ (s.clock h).self_of_nhds.symm
  · simp [Task.d, h]

lemma U (i) : K.g.Sym n (fun z => k.s.U k.v z i) x L 1 := by
  refine ((Stage.TU k.s k.v x K.g L (fee_one b t _)).2 i |>.lower le_top).mono ?_
  refine three .refl .refl ?_ i
  intro i
  simp only [Stage.U, X.cons_succ, Stage.T]
  by_cases h : j.quick
  · simp only [ite_eq_left h, Pi.one_apply]; exact .refl
  simp only [ite_eq_right h]
  refine (m.plot.ti i).of_ordinary.congr ?_
  by_cases e : j.tail
  · exact m.plot.script.mono fun s => by rw [(s.clock e).self_of_nhds]
  · simp [Stage.ti, e]

lemma inv : K.g.Sym n (fun z => (k.p.host.J z).inv) x L ((k.p.d x)⁻¹ ^ 4) := by
  have y := ((jacobi_inv m.place).lower le_top).comp (m.iso t)
  have h := (diag_sym (m.U t)).mm ((m.basis_inv t).mm y)
  refine (h.mono (by
    dominance only [m.gain, (depthOK m.place).pos, (depthOK m.place).small])).congr ?_
  evt [m.plot.script, m.plot.legal] with s l
  filter_upwards [s.jac l] with z hz
  rw [untwist (l.U _ z) hz, Mat.inv_mm]
  rfl

lemma base : Sheaf.Base b.book k.p x where
  mild := k.mildK x m.dom
  budget := (m.plot.one.of_ordinary.mul_right _).congr (.all (one_mul _))
  unit i := by
    refine Ledger.Ink.of_sym ?_
    have h := (Stage.TU k.s k.v x K.g 1 .refl).2 i
    -- unit is written with cases rather than cons.
    have eq : ∀ [Cur], Frame.unit k.p.toPack i = fun z => k.s.U k.v z i := by
      intro; funext z; fin_cases i <;> rfl
    simp only [eq]
    exact h
  depth := Ledger.Ink.of_sym (Stage.TU k.s k.v x K.g 1 .refl).1
  g := close fun t => .pi fun _ => .pi fun _ => (m.host t [] (by decide)).apply _
  aux := close fun t => m.aux t []
  dg i _ := close fun t => (m.host t [i] (by simp)).apply _
  da i _ := close fun t => (m.aux t [i]).apply _
  jac := close fun t => m.J t
  jacInv := close fun t => m.inv t
  m := close fun t => m.g t

lemma sigma : K.g.Sym n k.p.host.σ x L j.heavy ∧ K.g.Sym n k.p.host.σ⁻¹ x L j.heavy := by
  let z : ℋ (X 4 → ℝ) := fun u =>
    if R = .exterior then k.p.host.y u 0 - k.v.mark else k.v.mark - k.p.host.y u 0
  change K.g.Sym n (fun u => R.rho (k.p.host.y u) * Real.exp (z u)) x L j.heavy ∧
    K.g.Sym n (fun u => (R.rho (k.p.host.y u) * Real.exp (z u))⁻¹) x L j.heavy
  have r := w.climate.temper R
  obtain ⟨δ, hd, p⟩ := r.rho_pos
  have pos := p.mono (fun h => h (k.p.host.y x))
  have d : K.g.Drift n z x L 1 := by
    by_cases e : R = Region.exterior
    · simp only [z, ite_eq_left e]
      exact ((m.y t).apply 0).sub (.const _)
    · simp only [z, ite_eq_right e]
      exact .sub (.const _) ((m.y t).apply 0)
  have u : K.g.Sym n (fun u => R.rho (k.p.host.y u)) x L 1 :=
    ((r.rho.low _).of_ordinary.lower le_top).comp (m.y t).fits_one
  have f := (u.mul (d.exp .refl)).mono (t := Real.exp (z x)) (by vdom)
  have bound : K.g.Dom (Real.exp |z x|) j.heavy := by
    refine m.builds.growth.congr (.all ?_)
    intro
    have h : k.p.host.y x 0 = pt 0 := point_time ..
    dsimp only [z]
    rw [h]
    split
    · rfl
    · rw [abs_sub_comm]
  have ep : Ev (0 < Real.exp (z x)) := .all (Real.exp_pos _)
  have inv := f.inv (by dominance only [hd, pos]) (by dominance only [hd, pos, ep])
  constructor
  · exact f.mono ((Gauge.Dom.of_le (.all (by simp [le_abs_self]))).trans bound)
  · exact inv.mono ((Gauge.Dom.of_le (.all (by simp [← Real.exp_neg, neg_le_abs]))).trans bound)

omit w in
lemma full (f : j.quick) : (⊤ : ℕ∞) ≤ n := by
  rw [Ledger.order, m.pay.full, ite_eq_left (Or.inl f)]

lemma profile {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {h g : ℋ (X 4 → F)} {z : ℋ ℝ}
    (f : j.quick) (r : R = I) (p : Profile z h g) :
    K.g.Sym ⊤ (h ∘ k.p.host.y) x (fun _ => k.p.R) z := by
  subst R
  have s := (sight m.place).profile p
  have u := ((s.lower le_top).cost
    (Limits.upper m.place m.pay .sharp (.inl f) 500 (by decide))).comp (m.pass .sharp)
  exact (u.lower (m.full .sharp f)).cost fun _ => b.book.growth .sharp (show 501 ≤ 980 by decide)

omit w in
lemma mild_price (e : j = .short) (i) : K.g.Dom (fee b .sharp i) Mild.loss := by
  subst j
  obtain rfl := (m.place.deep rfl).1
  refine (b.book.growth .sharp (show 501 ≤ 1200 by decide)).trans ?_
  exact Gauge.Dom.trans (by dominance! only [(m.pay.large .sharp 1200).1]) m.pay.budget

lemma path : b.book.Stroke 34 600 k.p.host.y x 1 1 := by
  intro t
  refine ((m.y t).mono (tax b t _ _)).cost fun _ => ?_
  simpa using! b.book.growth t (show 501 ≤ 600 by decide)

end Meeting

variable [World]

lemma Case.charted (k : Case R j b) (p : Paid R j b.book) :
    Charted R j k.a k.v b.book k.p := by
  have m (x : ℋ (X 4)) (hx : Ev (x ∈ k.p.dom)) : Meeting k x := ⟨p, hx⟩
  refine {
    host := k.host
    act := k.act
    flat := k.flat
    base := fun x hx => ⟨(m x hx).base, k.mild x hx⟩
    path := fun x hx => (m x hx).path
    sigma := fun x hx =>
      ⟨close fun t => ((m x hx).sigma t).1, close fun t => ((m x hx).sigma t).2⟩
    lines := ?_
    fields := ?_
    shift := k.shift }
  · intro f r _ _ _ _ _ _ u x hx; exact (m x hx).profile f r u
  · rintro rfl v hv
    constructor <;> intro x hx
    · refine ⟨((((k.plot x hx).host_low v hv).mask Frame.oneU.ofTang).lower (by decide)).cost ?_,
        (((m x hx).host .sharp v hv).lower ((m x hx).full .sharp rfl)).cost
          ((m x hx).mild_price rfl)⟩
      exact fun i => .of_le (.all (by intro; rw [k.uc_quick rfl]; exact le_rfl))
    · refine ⟨((((k.plot x hx).aux_low v hv).mask Frame.oneU.ofTang).lower (by decide)).cost ?_,
        (((m x hx).aux .sharp v).lower ((m x hx).full .sharp rfl)).cost
          ((m x hx).mild_price rfl)⟩
      exact fun i => .of_le (.all (by intro; rw [k.uc_quick rfl]; exact le_rfl))

lemma ambient (p : Paid R j b.book) : Ambient R j b.book where
  smooth := by
    evt [temporal R j] with g
    exact fun a => ⟨fun x _ => (g a x).smooth, fun x => (g a x).eventually_temporal.self_of_nhds,
      point_time j a⟩
  flows _ _ h hi lo s := Flight.flowing ⟨h, hi, lo, s⟩ p
  chart a v dummy l Ω w h := Case.charted ⟨a, v, dummy, l, Ω, w, h⟩ p

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Opt.Front.Amb

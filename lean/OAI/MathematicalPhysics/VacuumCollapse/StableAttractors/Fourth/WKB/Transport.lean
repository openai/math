module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.WKB.Pack
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.WKB.Tube
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoRaySymbol
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzSlice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcLift
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.Tame.CalcEstTame
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstPi
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ev
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode.Box
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode.Variation
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode.BoundedProp
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Propagation of leading amplitudes

In short ray coordinates from the seam, this reduces to ordinary variation
of constants. For the estimates we include the source in a homogenized
system after one scalar normalization: this makes the coefficient
small relative to inverse duration.

* `tame_prop`: short-segment ODE estimate for propagators.
* `block`, `coeff`: homogenized system matrix and its pullback to ray coordinates.
* `Setup`: seed and forcing term plus normalization. Estimate the matrix
  (`prices`) and propagator (`ray`).
* `rise` (in ray coordinates) gives global `sol`; show it's the amplitude
  we want, in particular `eq_tube` (equation in spacetime).
* Internal export `Pilot.rise` used in Solve.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.WKB

open scoped Accelerate FastAdditive

set_option autoImplicit false

noncomputable section

namespace Transport
open Extensions
open scoped Dominance Est Price

open _root_.Filter Topology Set
open scoped EstAuto

variable {R K : Scale} {σ : ℝ}

section Ode
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

open _root_.Function

variable {s t : ℋ ℝ} {A : ℋ (X 3 → ℝ → F →L[ℝ] F)} {y : ℋ (X 3)}

/-- On a short segment, tame coefficients give tame propagators. -/
lemma tame_prop (hd : Ev (|t - s| * R.val ≤ 1)) (hσ : 0 ≤ σ)
    (h : ∀ r : ℋ ℝ, Ev (r ∈ uIcc s t) →
      K.Tame (y, r) σ 0 (uncurry A) ∧ R.Bd 0 (A y r)) :
    Ev (Ode.Coeff (A y) s t) ∧
    K.Tame (y, s, t) σ 0 (fun z => Ode.prop (A z.1) z.2.1 z.2.2) := by
  have hc : Ev (∀ r ∈ uIcc s t, CAt ⊤ (uncurry A) (y, r)) :=
    Ev.forall_imp.mpr fun r hr => (h r hr).1.smooth
  have ha : Ev (Ode.Coeff (A y) s t) := by
    evt [hc]
    intro r hr
    exact ((hc r hr).chain ((CAt.const y).prodMk contDiffAt_id)).lower (show 0 ≤ _ from le_top)
  refine ⟨ha, hc.mono fun h => Ode.contDiffAt_prop_param h, ?_⟩
  -- Gronwall is affordable: duration times the crude coefficient bound R is controlled.
  have hdt : ordinary.Dom ((t - s) * R.val) 1 :=
    .of_le (hd.mono fun hd => by price! only [hd, R.one_lt])
  have hp : Ode.PropSmall K.g (A y) s t := (Ode.Mass.const hdt).propSmall ha
    (fun r hr => .of_le (((h r hr).2.ev_lt R.val_mag.lo zero_lt_one).mono (·.le)))
  have hl : K.g.Dom (t - s) 1 := .of_le (hd.mono fun hd => by price! only [hd, R.one_lt])
  have ht : K.g.Dom (1 : ℋ ℝ) (K.val ^ σ) := ((K.const_bd 1).mono hσ).dom
  simpa only [Sum.elim_lam_const_lam_const, Real.rpow_zero] using
    Ode.sym_prop_one (k := ⊤) (c := fun _ => K.val ^ σ) (A := A) (p := y) hl ht
      (fun r hr => by
        simpa only [Sum.elim_lam_const_lam_const, Real.rpow_zero] using (h r hr).1.sym) hp

lemma prop_snd {s t : ℝ} {B : ℝ → (F × ℝ) →L[ℝ] (F × ℝ)}
    (h : Ode.Coeff B s t) (hz : ∀ r x, (B r x).2 = 0) (x) :
    (Ode.prop B s t x).2 = x.2 := by
  have hd (r) (hr : r ∈ uIcc s t) :
      HasDerivWithinAt (fun u => (Ode.prop B s u x).2) 0 (uIcc s t) r := by
    rw [← hz r (Ode.prop B s r x)]
    exact ((h.mono left_mem_uIcc hr).hasDerivAt_apply x).snd_val.hasDerivWithinAt
  simpa [sub_eq_zero] using
    (convex_uIcc s t).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f' := fun _ => 0) hd (fun _ _ => (norm_zero (E := ℝ)).le)
      left_mem_uIcc right_mem_uIcc

end Ode

variable {ι F : Type} [Fintype ι] [NormedAddCommGroup F] [NormedSpace ℝ F]

abbrev State (ι F : Type) := (ι → F) × ℝ
abbrev Endo (ι F : Type) [Fintype ι] [NormedAddCommGroup F] [NormedSpace ℝ F] :=
  State ι F →L[ℝ] State ι F

section Blocks

open ContinuousLinearMap

def seat (j : ι) : State ι F →L[ℝ] F :=
  (proj j).comp (fst ℝ _ _)

variable (ι F)

def column (k : ι) : (ι → F) →L[ℝ] State ι F →L[ℝ] F :=
  (smulRightL ℝ _ _ (snd ℝ _ _)).comp (proj k)

def stack : (ι → State ι F →L[ℝ] F) →L[ℝ] Endo ι F :=
  (compL ℝ _ _ _ (inl ℝ _ _)).comp (piEquivL ℝ _ (fun _ => F)).toContinuousLinearMap

lemma stack_apply (b : ι → State ι F →L[ℝ] F) (z) :
    stack ι F b z = ((fun k => b k z), 0) := rfl

end Blocks

open Wave
section Coeff

variable (l : Lot) (P : LinearEq ι) (f : X 4 → ι → F) (S : ℝ) (x : X 4)

def vector : X 4 :=
  (ell 1 (P x).p).mv (cov l.φ x)

def focus : ℝ :=
  ∑ i, ∑ j, ell 1 (P x).p i j * pds [i, j] l.φ x

def matrix (i : Fin 4) (k j : ι) : ℝ :=
  cov l.φ x i * (P x).low (some i) k j

/-- Along a ray, solve `T a = f` as a homogeneous ODE on `State`. Adjoin
the constant `S` of magnitude `c` (as a power) to state `a`, replacing the
inhomogeneous term `f` by the column `S⁻¹ • f`. -/
def block : Endo ι F :=
  stack ι F fun k => (2 * vector l P x 0)⁻¹ •
    (((∑ i, ∑ j, matrix l P x i k j • seat j) - focus l P x • seat k) +
      column ι F k (S⁻¹ • f x))

lemma block_apply (z) :
    block l P f S x z =
      ((2 * vector l P x 0)⁻¹ •
        (((fun k => ∑ i, ∑ j, matrix l P x i k j • z.1 j) - focus l P x • z.1) +
          z.2 • (S⁻¹ • f x)), 0) := by
  rw [block, stack_apply]
  refine Prod.ext (funext fun k => ?_) rfl
  simp only [smul_apply, add_apply, sub_apply, sum_apply]
  rfl

def coeff (y : X 3) (t : ℝ) : Endo ι F := block l P f S (l.event (y, t))

end Coeff

variable {l : ℋ Lot} {P : ℋ (LinearEq ι)}
    {g : ℋ (X 3 → ι → F)} {f : ℋ (X 4 → ι → F)} {S : ℋ ℝ} {c : ℝ}

structure Setup (R K : Scale) (σ c : ℝ) (l : ℋ Lot) (P : ℋ (LinearEq ι))
    (g : ℋ (X 3 → ι → F)) (f : ℋ (X 4 → ι → F)) (S : ℋ ℝ) :
    Prop extends Pilot R K l σ P where
  seed : Seed K l σ c g
  force : Amp K l σ c f
  weight : K.Mag c S
  pays : Ev (∀ x ∈ l.all, ‖f x‖ ≤ S)

theorem setup (h : Pilot R K l σ P)
    (hg : Seed K l σ c g) (hf : Amp K l σ c f) :
    ∃ S : ℋ ℝ, Setup R K σ c l P g f S := by
  obtain ⟨u, hu, hp⟩ := Gauge.Dom.uniform (x := f)
    (p := fun x => x ∈ l.all) (a := fun _ => K.val ^ c)
    (fun x hx => (hf.tame x hx).val.dom)
  refine ⟨u * |K.val ^ c|, h, hg, hf, ?_, hp.mono (·.2)⟩
  have hum : K.Mag 0 u :=
    ⟨Scale.Bd.zero_iff.mpr hu, .of_ge (by evt [hp]; rw [Real.rpow_zero]; price! only [hp.1])⟩
  dominance only [hum, K.pow_mag c]

/-- The block depends tamely on its inputs; we allow precomposition by `z`
so pointwise bounds are also instances (freeze inputs by taking `z` constant). -/
lemma tame_block {x : ℋ (X 4)} (z : ℋ (X 4 → X 4))
    (hp : K.Tame x σ 0 (fun y => P (z y)))
    (hd : K.Tame x σ 0 (fun y => cov l.φ (z y)))
    (hh : ∀ i j, K.Tame x σ 0 (fun y => pds [i, j] l.φ (z y)))
    (hv : K.Lo 0 (2 * vector l P (z x) 0))
    (hf : K.Tame x σ 0 (fun y => S⁻¹ • f (z y))) :
    K.Tame x σ 0 (fun y => block l P f S (z y)) := by
  have hel := tame_ell hp (K.const_bd 1)
  have ht : K.Tame x σ 0 (fun y => 2 * vector l P (z y) 0) := by
    dsimp only [vector, Mat.mv]
    est
  dsimp only [block, matrix, focus, Coeff.low]
  est [ht.inv hv]

namespace Setup

variable (h : Setup R K σ c l P g f S)
include h

section
variable {x : ℋ (X 4)} (hx : Seam.Core l.b x)
include hx

lemma ell_eq :
    Ev (ell 1 (P x).p = ((l.b.g x).inv 0 0)⁻¹ • (l.b.g x).inv) :=
  h.ell_core hx ((h.wp.and (h.zone hx)).mono fun h => h.1 x h.2)

lemma vector_eq :
    Ev (vector l P x = ((l.b.g x).inv 0 0)⁻¹ • Seam.vel l.b.g l.s l.p x) := by
  evt [h.ell_eq hx] with he
  rw [vector, he, Mat.smul_mv]
  rfl

lemma vector_lo : R.Lo 0 (2 * vector l P x 0) := by
  have hv := h.vel_mag h.seam (Ev.all le_rfl) hx h.mag
  have hz := h.zone hx
  have ad := (Ray.dom_of_size ((h.temporal.and hz).mono fun a => a.1 x a.2)
    (Scale.Bd.zero_iff.mp (h.size x hz))).1
  have hb := Scale.Bd.zero_iff.mpr ad.inv
  have hb0 : R.Bd 0 ((l.b.g x).inv 0 0) := by est
  have he : Ev (vector l P x 0 = ((l.b.g x).inv 0 0)⁻¹ * Seam.vel l.b.g l.s l.p x 0) :=
    (h.vector_eq hx).mono fun e => congrFun e 0
  dominance! only [hv, hb0, he, ad.temporal.mono fun t => t.inv_zero_neg.ne]

lemma prices : K.Tame x σ 0 (block l P f S) ∧ R.Bd 0 (block l P f S x) := by
  have hlo := (Scale.Lift.of_le h.r_le_k).lo (h.vector_lo hx)
  constructor
  · apply tame_block (fun y => y) (h.tame x (h.zone hx)) (h.tame_cov hx)
      (h.tame_hess hx) hlo
    exact ((Scale.Tame.const h.weight.lo.inv).smul (h.force.tame x hx.1)).mono (by price)
  · have hf : R.Bd 0 (S⁻¹ • f x) := by
      apply Scale.Bd.zero_iff.mpr
      apply Gauge.Dom.of_le
      evt [hx.1, h.weight.lo.ne_zero, h.pays] with hx hs hp
      rw [norm_smul]
      price! only [hs, hp x hx]
    exact (tame_block (σ := σ) (x := x) (fun _ => x)
      (.const (h.low x (h.zone hx))) (.const (h.bd_cov hx))
      (fun i j => .const (h.bd_hess hx i j)) (h.vector_lo hx) (.const hf)).val

end

variable [CompleteSpace F]

lemma ray {y : ℋ (X 3)} (hy : Seam.Near l.b y) {t : ℋ ℝ} (ht : Ev (t ∈ l.b.I)) :
    Ev (Ode.Coeff (coeff l P f S y) l.s t) ∧
    K.Tame (y, l.s, t) σ 0 (fun z => Ode.prop (coeff l P f S z.1) z.2.1 z.2.2) := by
  have hd : Ev (|t - l.s| * R.val ≤ 1) := by
    evt [ht, h.seam, h.duration, h.radius] with ht hs hd hr
    exact (hd _ ht _ hs).trans hr.2
  apply tame_prop hd h.nonneg
  intro r hr
  have hr' : Ev (r ∈ l.b.I) := by
    evt [ht, h.seam, h.interval, hr] with ht hs hI hr
    exact hI.uIcc_subset hs ht hr
  have hx := h.core_event hy hr'
  obtain ⟨he, hw⟩ := h.event hy hr'
  exact ⟨(h.prices hx).1.comp he hw, (h.prices hx).2⟩

end Setup

section Sol

variable (l : Lot) (P : LinearEq ι)
    (g : X 3 → ι → F) (f : X 4 → ι → F) (S : ℝ)

def rise (z : X 3 × ℝ) : ι → F :=
  (Ode.prop (coeff l P f S z.1) l.s z.2 (g z.1, S)).1

def sol (x : X 4) : ι → F :=
  if dist (X.tail x) l.b.x < 3*l.b.r/4 then rise l P g f S (l.coords x) else 0

lemma rise_self (y : X 3) : rise l P g f S (y, l.s) = g y := by
  simp [rise]

variable [CompleteSpace F] (y : X 3) (t : ℝ)
    (hc : Ode.Coeff (coeff l P f S y) l.s t)
include hc

lemma rise_deriv (hs : S ≠ 0) :
    let x := l.event (y, t)
    let w := vector l P x
    let a := rise l P g f S (y, t)
    HasDerivAt (fun u => rise l P g f S (y, u))
      ((2*w 0)⁻¹ • (((fun k => ∑ i, ∑ j, matrix l P x i k j • a j) -
        focus l P x • a) + f x)) t := by
  have hd := (hc.hasDerivAt_apply (g y, S)).fst_val
  have he : (Ode.prop (coeff l P f S y) l.s t (g y, S)).2 = S :=
    prop_snd hc (fun r z => by rw [coeff, block_apply]) _
  rw [coeff, block_apply, he, smul_smul, mul_inv_cancel₀ hs, one_smul] at hd
  exact hd

lemma rise_zero (hz : g y = 0) (hf : ∀ u ∈ uIcc l.s t, f (l.event (y, u)) = 0) :
    rise l P g f S (y, t) = 0 := by
  unfold rise
  have he := hc.eq_prop_apply (f := fun _ => (0, S)) (fun r hr => by
    have he : coeff l P f S y r (0, S) = 0 := by
      rw [coeff, block_apply, hf r hr]
      ext <;> simp
    rw [he]
    exact hasDerivWithinAt_const ..)
  rw [hz, ← he]

end Sol

/-- Label derivatives cancel against the transport vector. -/
lemma label_sum (l : Lot) {x w : X 4}
    {a : X 4 → F} {u : X 3 × ℝ → F} {v : F}
    (ha : a =ᶠ[𝓝 x] u ∘ l.coords)
    (hc : CAt ⊤ l.coords x) (hu : CAt ⊤ u (l.coords x))
    (hz : fderiv ℝ (fun x => (l.coords x).1) x w = 0)
    (hv : HasDerivAt (fun r => u ((l.coords x).1, r)) v (x 0)) :
    (∑ i, (2*w i) • pd i a x) = (2*w 0) • v := by
  let L := fderiv ℝ (fun x => (l.coords x).1) x
  let dt : (X 4) →L[ℝ] ℝ := .proj 0
  have hd : HasFDerivAt l.coords (L.prod dt) x :=
    (hc.diff le_top).fst.hasFDerivAt.prodMk dt.hasFDerivAt
  let B := fderiv ℝ u (l.coords x)
  have ht : HasFDerivAt u B (l.coords x) := (hu.diff le_top).hasFDerivAt
  have hv' : v = B (0, 1) :=
    hv.unique (ht.comp_hasDerivAt (x 0) (hasDerivAt_pair_right (l.coords x).1 _))
  have he := ((ht.comp x hd).congr_of_eventuallyEq ha).fderiv
  have hvect : (L.prod dt) ((2 : ℝ) • w) = (2*w 0) • (0, 1) := by
    rw [map_smul]
    exact Prod.ext (by simp [L, hz]) (by simp [dt])
  have hr := (fderiv_eq_sum a x ((2 : ℝ) • w)).symm
  rw [he, ContinuousLinearMap.comp_apply, hvect, map_smul, ← hv'] at hr
  exact hr

namespace Setup

variable [CompleteSpace F] (h : Setup R K σ c l P g f S)
include h

lemma tame_rise {y : ℋ (X 3)} (hy : Seam.Near l.b y) {t : ℋ ℝ} (ht : Ev (t ∈ l.b.I)) :
    K.Tame (y, t) σ c (rise l P g f S) := by
  have hid : K.Wander σ (-σ) (fun z => z) (y, t) := .kid _
  have hfst := hid.clm (ContinuousLinearMap.fst ℝ _ _)
  have hsnd := hid.clm (ContinuousLinearMap.snd ℝ _ _)
  have hg := (h.seed.tame y (Ev.all trivial)).comp (f := Prod.fst) (x := (y, t))
    (Ev.all contDiffAt_fst) hfst
  have hp := (h.ray hy ht).2.comp (f := fun z => (z.1, l.s, z.2)) (x := (y, t))
    (Ev.all (contDiffAt_fst.prodMk ((CAt.const l.s).prodMk contDiffAt_snd)))
    (hfst.prodMk ((Gauge.Drift.const l.s).prodMk hsnd))
  exact ((hp.eval (hg.prodMk (.const h.weight.bd))).fst).mono (by price)

lemma rise_off {y : ℋ (X 3)} (hy : Seam.Near l.b y) (hz : Ev (y ∉ l.D))
    {t : ℋ ℝ} (ht : Ev (t ∈ l.b.I)) :
    Ev (rise l P g f S (y, t) = 0) := by
  have hg : Ev (g y = 0) :=
    (h.seed.support.and hz).mono fun h => h.1 y trivial h.2
  have hf : Ev (∀ u ∈ l.b.I, f (l.event (y, u)) = 0) := by
    refine Ev.forall_imp.mpr fun u hu => ?_
    evt [hz, h.event_tube hy hu, h.force.support, hu] with hz he hf hu
    exact hf _ hu (he.not.mpr hz)
  evt [(h.ray hy ht).1, hg, hf, ht, h.seam, h.interval] with hc hg hf ht hs hI
  exact rise_zero _ _ _ _ _ _ _ hc hg (fun u hu => hf u (hI.uIcc_subset hs ht hu))

omit [CompleteSpace F] in
lemma germ {x : ℋ (X 4)} (hx : Ev (x ∈ l.tube)) :
    Ev (sol l P g f S =ᶠ[𝓝 x] rise l P g f S ∘ l.coords) := by
  evt [hx, h.tube_dist, h.radius] with hx ht hr
  have hc : Continuous (fun z : X 4 => dist (X.tail z) l.b.x) :=
    continuous_id.xtail.dist continuous_const
  have hd : dist (X.tail x) l.b.x < 3*l.b.r/4 := by price only [ht _ hx, hr]
  exact (hc.continuousAt.eventually (gt_mem_nhds hd)).mono fun z hz => ite_eq_left hz

lemma amp : Amp K l σ c (sol l P g f S) := by
  apply h.toGood.amp
  · intro x hx
    have hc := h.core_tube hx
    have hr := h.tame_rise (h.coords_near hc) hc.1
    exact (hr.comp (f := l.coords) (h.coords hc).1 (h.coords hc).2).congr (h.germ hx)
  · intro x hx hz
    by_cases hd : Ev (dist (X.tail x) l.b.x < 3*l.b.r/4)
    · have hc : Seam.Core l.b x :=
        ⟨hx, 3/4, by norm_num, hd.mono (fun hh => by price! only [hh])⟩
      have hu : Ev ((l.coords x).1 ∉ l.D) := by
        evt [hz, h.coords_tube hc] with hz he
        exact he.not.mp hz
      evt [hd, h.rise_off (h.coords_near hc) hu hx] with hd hr
      rw [sol, ite_eq_left hd]
      exact hr
    · exact (Ev.not_iff.mpr hd).mono fun h => ite_eq_right h

lemma data : Ev (slice (sol l P g f S) l.s = g) := by
  have hh : Ev (∀ y, sol l P g f S (X.cons l.s y) = g y) := by
    refine Ev.forall_iff.mpr fun y => ?_
    by_cases hy : Ev (y ∈ l.D)
    · have hx : Ev (X.cons l.s y ∈ l.tube) :=
        (h.seam_tube.and hy).mono fun h => (h.1 y).mpr h.2
      have hn : Seam.Near l.b y := by
        simpa only [X.tail_cons] using (h.core_tube hx).2
      evt [h.germ hx, h.foot_self h.seam hn h.p_ne] with hg he
      have hc : l.coords (X.cons l.s y) = (y, l.s) := Prod.ext he rfl
      rw [hg.eq_of_nhds, Function.comp_apply, hc, rise_self]
    · evt [Ev.not_iff.mpr hy, h.amp.support, h.seed.support, h.seam, h.seam_tube]
        with hy ha hg hs ht
      exact (ha _ hs ((ht y).not.mpr hy)).trans (hg y trivial hy).symm
  exact hh.mono fun h => funext h

lemma eq_tube {x : ℋ (X 4)} (hx : Ev (x ∈ l.tube)) :
    Ev (T P l.φ (sol l P g f S) x = f x) := by
  have hc := h.core_tube hx
  have hn := h.coords_near hc
  evt [h.germ hx, h.event_coords hc, h.weight.lo.ne_zero,
    (h.ray hn hc.1).1, (h.tame_rise hn hc.1).smooth, (h.coords hc).1,
    h.vector_eq hc, (h.vector_lo hc).ne_zero, h.valid hc]
    with hg he hs hr hu hc hv hlo hvalid
  let w := vector l P x
  let a := sol l P g f S
  let b : ι → F := fun k => ∑ i, ∑ j, matrix l P x i k j • a x j
  let v := b - focus l P x • a x + f x
  have hd : HasDerivAt (fun t => rise l P g f S ((l.coords x).1, t))
      ((2*w 0)⁻¹ • v) (x 0) := by
    have h₁ := rise_deriv l P g f S _ _ hr hs
    have e₁ : l.event ((l.coords x).1, x 0) = x := he
    have e₂ : rise l P g f S ((l.coords x).1, x 0) = a x := hg.eq_of_nhds.symm
    rw [e₁, e₂] at h₁
    exact h₁
  have hz : fderiv ℝ (fun y => (l.coords y).1) x w = 0 := by
    unfold w
    rw [hv, map_smul]
    exact (congrArg (_ • ·) hvalid.trans).trans (smul_zero _)
  have hsum := label_sum l hg hc hu hz hd
  change (∑ i, (2*w i) • pd i a x) + focus l P x • a x - b = f x
  have hsum' : (∑ i, (2*w i) • pd i a x) = v :=
    hsum.trans (smul_inv_smul₀ hlo _)
  rw [hsum']
  unfold v
  abel

lemma eq : Ev (Set.EqOn (T P l.φ (sol l P g f S)) f l.all) := by
  refine Ev.forall_imp.mpr fun x hx => ?_
  by_cases ht : Ev (x ∈ l.tube)
  · exact h.eq_tube ht
  · rw [← Ev.not_iff] at ht
    evt [hx, ht, (h.t_amp h.amp).support, h.force.support] with hx ht h₁ h₂
    rw [h₁ x hx ht, h₂ x hx ht]

omit [CompleteSpace F] in
lemma closed_ret (hf : Ev (l.Ret f)) :
    Ev (∀ x ∈ l.all, x 0 ≤ l.s → f x = 0) := by
  evt [hf, h.force.smooth, h.open_all] with hf hs ho
  intro x hx ht
  have hz : Tendsto (fun t => X.cons t (X.tail x)) (𝓝[<] (x 0)) (𝓝 x) := by
    have h : Tendsto (fun t => t) (𝓝[<] (x 0)) (𝓝 (x 0)) :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    simpa only [X.cons_tail] using h.xcons (tendsto_const_nhds (x := X.tail x))
  refine tendsto_nhds_unique ((hs x hx).continuousAt.tendsto.comp hz)
    (tendsto_const_nhds.congr' ?_)
  filter_upwards [self_mem_nhdsWithin, hz.eventually (ho.eventually_mem hx)]
    with t (ht' : t < x 0) hx
  exact (hf _ hx (ht'.trans_le ht)).symm

lemma ret : Ev (g = 0 → l.Ret f → l.Ret (sol l P g f S)) := by
  refine Ev.imp_iff.mpr fun hg => Ev.imp_iff.mpr fun hf =>
    Ev.forall_imp.mpr fun x hx => Ev.imp_iff.mpr fun ht => ?_
  by_cases hu : Ev (x ∈ l.tube)
  · have hc := h.core_tube hu
    evt [hg, h.closed_ret hf, hx, ht, h.seam, h.interval, h.germ hu,
      (h.ray (h.coords_near hc) hc.1).1] with hg hf hx ht hs hI he hr
    exact he.eq_of_nhds.trans (rise_zero _ _ _ _ _ _ _ hr (by rw [hg]; rfl) (by
      intro u hu
      have hle : u ≤ l.s := by
        rw [uIcc_of_ge ht.le] at hu
        exact hu.2
      exact hf _ (hI.uIcc_subset hs hx hu) hle))
  · evt [hx, Ev.not_iff.mpr hu, h.amp.support] with hx hu ha
    exact ha x hx hu

end Setup

end Transport

open Wave

public theorem Pilot.rise {ι F : Type} [Fintype ι] [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] {R K : Scale} {σ c : ℝ}
    {l : ℋ Lot} {P : ℋ (LinearEq ι)}
    {g : ℋ (X 3 → ι → F)} {f : ℋ (X 4 → ι → F)}
    (h : Pilot R K l σ P) (hg : Seed K l σ c g) (hf : Amp K l σ c f) :
    ∃ a : ℋ (X 4 → ι → F),
      Amp K l σ c a ∧ Ev (slice a l.s = g) ∧
      Ev (Set.EqOn (T P l.φ a) f l.all) ∧
      Ev (g = 0 → l.Ret f → l.Ret a) := by
  obtain ⟨S, hs⟩ := Transport.setup h hg hf
  exact ⟨_, hs.amp, hs.data, hs.eq, hs.ret⟩

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.WKB
